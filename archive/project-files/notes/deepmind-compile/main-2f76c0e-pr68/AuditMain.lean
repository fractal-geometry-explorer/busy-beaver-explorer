import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LAHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH
import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RBHHH_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA
import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD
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
#print axioms BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.is_word_run_cryptid
#eval IO.println ("TABLE M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.is_word_run_cryptid
#eval IO.println ("TABLE M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
#print axioms BusyBeaver.M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD.is_word_run_cryptid
#eval IO.println ("TABLE M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD " ++ String.intercalate "_" ((List.finRange 6).map fun q => String.join ((List.finRange 2).map fun a => match BusyBeaver.M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD.machine.transition q a with | none => "---" | some (w, d, s) => toString w.val ++ (match d with | .left => "L" | .right => "R") ++ toString (Char.ofNat (65 + s.val)))))
