import FIFO::*;
import RVUtil::*;
import Params::*;
import Vector::*;
import Memory::*;

`include "BlueLeanDefs.bsv"

`define NUM_REG 32

interface Top;
    // method Action doFetch();
    method ActionValue#(CommitInst) getCommitInst();
endinterface

(* synthesize *)
module mktop_pipelined(Top);
    SimpleBRAM#(Bit#(30), Word) iMem <- mkSimpleBRAM;
    SimpleBRAM#(Bit#(30), Word) dMem <- mkSimpleBRAM;

    `FIFO#(Mem) ireq <- `MK_FIFO;
    `FIFO#(Mem) dreq <- `MK_FIFO;

    `FIFO#(Mem) toImem <- `MK_FIFO;
    `FIFO#(Mem) fromImem <- `MK_FIFO;
    `FIFO#(Mem) toDmem <- `MK_FIFO;
    `FIFO#(Mem) fromDmem <- `MK_FIFO;

    `FIFO#(F2D) f2d <- `MK_FIFO;
    `FIFO#(D2E) d2e <- `MK_FIFO;
    `FIFO#(E2W) e2w <- `MK_FIFO;

    `FIFO#(CommitInst) retiredInst <- `MK_FIFO;

    `REG#(Bit#(32)) pc <- `MK_REG(32'h0000000);
    Vector#(`NUM_REG, `REG#(Bit#(32))) rf <- replicateM(`MK_REG(0));
    Vector#(`NUM_REG, `REG#(Bit#(2))) sb <- replicateM(`MK_REG(0));
    `REG#(Bit#(1)) ep <- `MK_REG(0);

    `REG#(Bool) hcf <- `MK_REG(False);

    rule fetch if (!hcf);
        Bit#(32) pcFetched = pc;
        let ppc = pcFetched + 4;
        f2d.enq(F2D{
            pc: pcFetched,
            ppc: ppc,
            iEp: ep
        });
        pc <= ppc;

        let req = Mem {
            byte_en : 0,
            addr : pcFetched,
            data : 0
        };
        toImem.enq(req);
    endrule

    rule requestI;
        let req = toImem.first(); toImem.deq();
        ireq.enq(req);
        iMem.put(
            req.byte_en != 0,
            truncate(req.addr >> 2),
            req.data
        );
    endrule

    rule responseI;
        let x <- iMem.read();
        let req = ireq.first(); ireq.deq();
        req.data = x;
        fromImem.enq(req);
    endrule

    rule requestD;
        let req = toDmem.first(); toDmem.deq();
        dreq.enq(req);
        dMem.put(
            req.byte_en != 0,
            truncate(req.addr >> 2),
            req.data
        );
    endrule

    rule responseD;
        let x <- dMem.read();
        let req = dreq.first(); dreq.deq();
        req.data = x;
        fromDmem.enq(req);
    endrule

    rule decode if (fromImem.first() matches Mem { byte_en: .*, addr: .*, data: .instr } &&&
                    (((f2d.first().iEp == ep) &&
                     ((decodeInst(instr).valid_rs1 && sb[getInstFields(instr).rs1] == 0) || !decodeInst(instr).valid_rs1) &&
                     ((decodeInst(instr).valid_rs2 && sb[getInstFields(instr).rs2] == 0) || !decodeInst(instr).valid_rs2)) ||
                     f2d.first().iEp != ep));
        let fromFetch = f2d.first();
        let decodedInst = decodeInst(instr);
        let rdIdx = getInstFields(instr).rd;
        let rs1Idx = getInstFields(instr).rs1;
        let rs2Idx = getInstFields(instr).rs2;
        let rs1 = rs1Idx == 0 || !decodedInst.valid_rs1 || !decodedInst.legal ? 0 : rf[rs1Idx];
        let rs2 = rs2Idx == 0 || !decodedInst.valid_rs2 || !decodedInst.legal ? 0 : rf[rs2Idx];

        if (f2d.first().iEp == ep) begin
            let immVal = getImmediate(decodedInst);
            d2e.enq(D2E {
                dInst: decodedInst,
                pc: fromFetch.pc,
                ppc: fromFetch.ppc,
                iEp: fromFetch.iEp,
                rv1: rs1,
                rv2: rs2
            });
            sb[rdIdx] <= sb[rdIdx] + (decodedInst.valid_rd && decodedInst.legal && rdIdx != 0 ? 1 : 0);
        end
        f2d.deq();
        fromImem.deq();
    endrule

    rule execute if (d2e.first() matches D2E { dInst: .dInst, pc: .dPc, ppc: .ppc, iEp: .iEp, rv1: .rv1, rv2: .rv2 });
        d2e.deq();
        if (iEp != ep) begin
            let rdIdx = getInstFields(dInst.inst).rd;
            sb[rdIdx] <= sb[rdIdx] + (dInst.valid_rd && dInst.legal && rdIdx != 0 ? -1 : 0);
        end
        else begin
            let imm = getImmediate(dInst);
            let isUnsigned = 0;
            let funct3 = getInstFields(dInst.inst).funct3;
            let size = funct3[1:0];
            let addr = rv1 + imm;
            Bit#(2) offset = addr[1:0];
            let data = isControlInst(dInst) ? dPc + 4 : execALU32(dInst.inst, rv1, rv2, imm, dPc);

            if (isMemoryInst(dInst)) begin
                let shiftAmount = {offset, 3'b0};
                let byteEn = case (size) matches
                                2'b00: 4'b0001 << offset;
                                2'b01: 4'b0011 << offset;
                                2'b10: 4'b1111 << offset;
                             endcase;
                data = rv2 << shiftAmount;
                addr = {addr[31:2], 2'b0};
                isUnsigned = funct3[2];
                let typeMem = (dInst.inst[5] == 1) ? byteEn : 0;
                let req = Mem {
                        byte_en : typeMem,
                        addr : addr,
                        data : data
                    };
                toDmem.enq(req);
            end

            if (dInst.legal) begin
                let nextPC = execControl32(dInst.inst, rv1, rv2, getImmediate(dInst), dPc).nextPC;
                ep <= ep + (nextPC != ppc ? -1 : 0);
                pc <= nextPC != ppc ? nextPC : pc;
                e2w.enq(E2W{
                    memBusiness: MemBusiness{ isUnsigned: unpack(isUnsigned), size: size, offset: offset },
                    data: data,
                    dInst: dInst,
                    pc: dPc
                });
            end else begin
                hcf <= True;
                ep <= ep + 1;
                pc <= 0;
            end
        end
    endrule

    rule writeback if (e2w.first() matches E2W { memBusiness: .memBusiness, data: .e2wData, dInst: .dInst, pc: .ePc });
        let data = e2wData;
        e2w.deq();
        if (isMemoryInst(dInst)) begin
            let resp = fromDmem.first(); fromDmem.deq();
            let memData = resp.data;
            memData = memData >> {memBusiness.offset, 3'b0};
            data = case ({pack(memBusiness.isUnsigned), memBusiness.size}) matches
                       3'b000 : signExtend(memData[7:0]);
                       3'b001 : signExtend(memData[15:0]);
                       3'b100 : zeroExtend(memData[7:0]);
                       3'b101 : zeroExtend(memData[15:0]);
                       3'b010 : memData;
                   endcase;
        end
        let fields = getInstFields(dInst.inst);
        let rdIdx = fields.rd;
        let isValidRd = dInst.valid_rd && dInst.legal && rdIdx != 0;
        sb[rdIdx] <= sb[rdIdx] + (isValidRd ? -1 : 0);
        rf[rdIdx] <= isValidRd ? data : rf[rdIdx];
        retiredInst.enq(CommitInst {
            pc: ePc,
            inst: dInst.inst,
            rd: rdIdx,
            data: dInst.valid_rd ? data : 0
        });
        // retiredInst = tagged Valid CommitInst {
        //     pc: ePc,
        //     inst: dInst.inst,
        //     rd: rdIdx,
        //     data: dInst.valid_rd ? data : 0
        // };
    endrule

    // method Action doFetch() if (!hcf);
    //     Bit#(32) pcFetched = pc;
    //     let ppc = pcFetched + 4;
    //     f2d.enq(F2D{
    //         pc: pcFetched,
    //         ppc: ppc,
    //         iEp: ep
    //     });
    //     pc <= ppc;

    //     let req = Mem {
    //         byte_en : 0,
    //         addr : pcFetched,
    //         data : 0
    //     };
    //     toImem.enq(req);
    // endmethod

    method ActionValue#(CommitInst) getCommitInst();
        retiredInst.deq();
        return retiredInst.first();
        // retiredInst <= tagged Invalid;
        // return inst;
    endmethod

endmodule

