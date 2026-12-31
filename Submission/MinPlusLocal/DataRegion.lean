import Submission.MinPlusLocal.Check0
import Submission.MinPlusLocal.Check6
import Submission.MinPlusLocal.OuterA
import Submission.MinPlusLocal.OuterB
import Submission.MinPlusLocal.CoreA
import Submission.MinPlusLocal.CoreB
import Submission.MinPlusLocal.CoreC
namespace MinPlus38.Cert

def region : Nat → Region
  | 0 => reg0
  | 1 => reg1
  | 2 => reg2
  | 3 => reg3
  | 4 => reg4
  | 5 => reg5
  | 6 => reg6
  | 13 => reg13
  | 14 => reg14
  | 15 => reg15
  | 16 => reg16
  | 17 => reg17
  | 18 => reg18
  | 19 => reg19
  | 20 => reg20
  | _ => reg0

theorem data_ok (n : Nat) : (region n).pass = true := by
  unfold region
  split
  · exact reg0_ok
  · exact reg1_ok
  · exact reg2_ok
  · exact reg3_ok
  · exact reg4_ok
  · exact reg5_ok
  · exact reg6_ok
  · exact reg13_ok
  · exact reg14_ok
  · exact reg15_ok
  · exact reg16_ok
  · exact reg17_ok
  · exact reg18_ok
  · exact reg19_ok
  · exact reg20_ok
  · exact reg0_ok

end MinPlus38.Cert
