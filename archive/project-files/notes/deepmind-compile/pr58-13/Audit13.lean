import BusyBeaver.BB6.Accelerations.StackReduction.M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF
import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH
open Turing
#print axioms BusyBeaver.M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.has_stack_reduction
#eval IO.println ("TABLE M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD.has_stack_reduction
#eval IO.println ("TABLE M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD.has_stack_reduction
#eval IO.println ("TABLE M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH.has_stack_reduction
#eval IO.println ("TABLE M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA.has_stack_reduction
#eval IO.println ("TABLE M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF.has_stack_reduction
#eval IO.println ("TABLE M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH.has_stack_reduction
#eval IO.println ("TABLE M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.has_stack_reduction
#eval IO.println ("TABLE M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.has_stack_reduction
#eval IO.println ("TABLE M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.has_stack_reduction
#eval IO.println ("TABLE M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.has_stack_reduction
#eval IO.println ("TABLE M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF.has_stack_reduction
#eval IO.println ("TABLE M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH.has_stack_reduction
#eval IO.println ("TABLE M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
