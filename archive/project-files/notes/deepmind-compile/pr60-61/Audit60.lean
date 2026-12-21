import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA
open Turing
#print axioms BusyBeaver.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH.has_odometer_reduction
#eval IO.println ("TABLE M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH.has_odometer_reduction
#eval IO.println ("TABLE M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH.has_odometer_reduction
#eval IO.println ("TABLE M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH.has_odometer_reduction
#eval IO.println ("TABLE M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH.has_odometer_reduction
#eval IO.println ("TABLE M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA.has_odometer_reduction
#eval IO.println ("TABLE M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
