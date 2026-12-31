/- 1.81838 decision bridge, derived from the existing MinPlus source and
   Joseph Bebel's Apache-2.0 upstream proof. See NOTICE. -/
import Submission.EndStatement
import Submission.MinPlusLocal.ThreeSum38

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((90919 : Rat) / 50000) :=
  MinPlus38.threeSum

#print axioms Race.bound
