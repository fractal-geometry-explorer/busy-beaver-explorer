import BusyBeaver.BB6.Halt.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF
import BusyBeaver.BB6.Halt.M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB
import BusyBeaver.BB6.Halt.M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA
import BusyBeaver.BB6.NonHalt.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF
import BusyBeaver.BB6.NonHalt.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH
import BusyBeaver.BB6.NonHalt.M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH
import BusyBeaver.BB6.NonHalt.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD
import BusyBeaver.BB6.NonHalt.M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB
import BusyBeaver.BB6.NonHalt.M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC
import BusyBeaver.BB6.NonHalt.M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE
import BusyBeaver.BB6.NonHalt.M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC
import BusyBeaver.BB6.NonHalt.M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB
import BusyBeaver.BB6.NonHalt.M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA
import BusyBeaver.BB6.NonHalt.M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC
import BusyBeaver.BB6.NonHalt.M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH
import BusyBeaver.BB6.NonHalt.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC
import BusyBeaver.BB6.NonHalt.M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH
import BusyBeaver.BB6.NonHalt.M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH
import BusyBeaver.BB6.NonHalt.M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA
import BusyBeaver.BB6.NonHalt.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF
import BusyBeaver.BB6.NonHalt.M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH
open Turing
#check @BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.is_halt
#print axioms BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.is_halt
#eval IO.println ("TABLE M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.is_halt
#print axioms BusyBeaver.M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.is_halt
#eval IO.println ("TABLE M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.is_halt
#print axioms BusyBeaver.M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.is_halt
#eval IO.println ("TABLE M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.is_not_halt
#print axioms BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.is_not_halt
#eval IO.println ("TABLE M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.is_not_halt
#print axioms BusyBeaver.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.is_not_halt
#eval IO.println ("TABLE M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.is_not_halt
#print axioms BusyBeaver.M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.is_not_halt
#eval IO.println ("TABLE M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LDHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.is_not_halt
#print axioms BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.is_not_halt
#eval IO.println ("TABLE M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.is_not_halt
#print axioms BusyBeaver.M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.is_not_halt
#eval IO.println ("TABLE M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.is_not_halt
#print axioms BusyBeaver.M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.is_not_halt
#eval IO.println ("TABLE M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.is_not_halt
#print axioms BusyBeaver.M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.is_not_halt
#eval IO.println ("TABLE M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.is_not_halt
#print axioms BusyBeaver.M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.is_not_halt
#eval IO.println ("TABLE M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.is_not_halt
#print axioms BusyBeaver.M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.is_not_halt
#eval IO.println ("TABLE M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.is_not_halt
#print axioms BusyBeaver.M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.is_not_halt
#eval IO.println ("TABLE M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.is_not_halt
#print axioms BusyBeaver.M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.is_not_halt
#eval IO.println ("TABLE M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH.is_not_halt
#print axioms BusyBeaver.M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH.is_not_halt
#eval IO.println ("TABLE M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC.is_not_halt
#print axioms BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC.is_not_halt
#eval IO.println ("TABLE M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.is_not_halt
#print axioms BusyBeaver.M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.is_not_halt
#eval IO.println ("TABLE M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.is_not_halt
#print axioms BusyBeaver.M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.is_not_halt
#eval IO.println ("TABLE M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.is_not_halt
#print axioms BusyBeaver.M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.is_not_halt
#eval IO.println ("TABLE M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.is_not_halt
#print axioms BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.is_not_halt
#eval IO.println ("TABLE M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH.is_not_halt
#print axioms BusyBeaver.M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH.is_not_halt
#eval IO.println ("TABLE M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
