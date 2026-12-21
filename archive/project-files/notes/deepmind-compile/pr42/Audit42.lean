import BusyBeaver.BB6.Halt.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA
import BusyBeaver.BB6.Halt.M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF
import BusyBeaver.BB6.Halt.M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF
import BusyBeaver.BB6.NonHalt.M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF
import BusyBeaver.BB6.NonHalt.M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA
import BusyBeaver.BB6.NonHalt.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE
import BusyBeaver.BB6.NonHalt.M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC
import BusyBeaver.BB6.NonHalt.M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE
import BusyBeaver.BB6.NonHalt.M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF
import BusyBeaver.BB6.NonHalt.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH
import BusyBeaver.BB6.NonHalt.M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB
import BusyBeaver.BB6.NonHalt.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH
import BusyBeaver.BB6.NonHalt.M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA
open Turing
#check @BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.is_halt
#print axioms BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.is_halt
#eval IO.println ("TABLE M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF.is_halt
#print axioms BusyBeaver.M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF.is_halt
#eval IO.println ("TABLE M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RD_1RC0LF_0LA0RB_1REHHH_1LB1RA_0LE0LF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF.is_halt
#print axioms BusyBeaver.M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF.is_halt
#eval IO.println ("TABLE M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LAHHH_0RA0RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.is_not_halt
#print axioms BusyBeaver.M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.is_not_halt
#eval IO.println ("TABLE M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA.is_not_halt
#print axioms BusyBeaver.M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA.is_not_halt
#eval IO.println ("TABLE M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.is_not_halt
#print axioms BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.is_not_halt
#eval IO.println ("TABLE M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC.is_not_halt
#print axioms BusyBeaver.M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC.is_not_halt
#eval IO.println ("TABLE M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.is_not_halt
#print axioms BusyBeaver.M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.is_not_halt
#eval IO.println ("TABLE M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.is_not_halt
#print axioms BusyBeaver.M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.is_not_halt
#eval IO.println ("TABLE M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.is_not_halt
#print axioms BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.is_not_halt
#eval IO.println ("TABLE M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB.is_not_halt
#print axioms BusyBeaver.M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB.is_not_halt
#eval IO.println ("TABLE M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.is_not_halt
#print axioms BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.is_not_halt
#eval IO.println ("TABLE M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#check @BusyBeaver.M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA.is_not_halt
#print axioms BusyBeaver.M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA.is_not_halt
#eval IO.println ("TABLE M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
