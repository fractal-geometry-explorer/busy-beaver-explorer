import BusyBeaver.BB6.Equivalences.SegPair1RB1LA
import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH
import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH
open BusyBeaver
namespace BusyBeaver.SegPair_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF
#print target_B
example : target_A = BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target := rfl
example : target_B = BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.target := rfl
theorem dm_pair : IsHalt BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target ↔
    IsHalt BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.target := halts_iff_pair
#print axioms dm_pair
#eval (List.range 7).map fun k => (iterWordMacro next k s0).map (fun s => (s.2.1.length, s.2.2.length))
end BusyBeaver.SegPair_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF
