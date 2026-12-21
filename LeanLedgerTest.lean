import LeanLedger

open LeanLedger

example : replay 100 [-40, 15, -75] = some 0 := by decide

-- A positive net change cannot repair an earlier overdraft.
example : replay 10 [-11, 100] = none := by decide

example : replay (-1) [] = none := by decide

example : replay 0 [] = some 0 := by decide

example : replay 10 ([-10] ++ [8, -7]) = some 1 := by decide

example : requiredOpening [-11, 100, -20] = 11 := by decide

example : requiredOpening [10, -5] = 0 := by decide

#print axioms LeanLedger.replay_eq_some_iff
#print axioms LeanLedger.replay_append
#print axioms LeanLedger.requiredOpening_le_iff
