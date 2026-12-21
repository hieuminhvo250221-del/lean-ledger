import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Replay of signed balance changes

The initial balance and every intermediate balance must be nonnegative.
Amounts are integers in minor units. A debit is a negative change.
-/

namespace LeanLedger

/-- Every prefix, including the empty prefix, leaves a nonnegative balance. -/
def PrefixSafe (opening : Int) (entries : List Int) : Prop :=
  ∀ n : Nat, 0 ≤ opening + (entries.take n).sum

/-- Apply entries in order. Return none at the first invalid balance. -/
def replay (opening : Int) (entries : List Int) : Option Int :=
  if 0 ≤ opening then
    match entries with
    | [] => some opening
    | entry :: rest => replay (opening + entry) rest
  else
    none

private theorem prefixSafe_cons {opening entry : Int} {rest : List Int} :
    PrefixSafe opening (entry :: rest) ↔
      0 ≤ opening ∧ PrefixSafe (opening + entry) rest := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, ?_⟩
    intro n
    simpa [add_assoc] using h (n + 1)
  · rintro ⟨hOpening, hRest⟩ n
    cases n with
    | zero => simpa using hOpening
    | succ n => simpa [add_assoc] using hRest n

/-- Replay succeeds precisely when all prefixes are safe and returns the exact sum. -/
theorem replay_eq_some_iff {opening closing : Int} {entries : List Int} :
    replay opening entries = some closing ↔
      PrefixSafe opening entries ∧ closing = opening + entries.sum := by
  induction entries generalizing opening with
  | nil =>
      by_cases h : 0 ≤ opening <;> simp [replay, PrefixSafe, h, eq_comm]
  | cons entry rest ih =>
      by_cases h : 0 ≤ opening
      · simp [replay, h, ih, prefixSafe_cons, add_assoc]
      · simp [replay, h, prefixSafe_cons]

/-- Replaying consecutive batches is equivalent to replaying their concatenation. -/
theorem replay_append (opening : Int) (first second : List Int) :
    replay opening (first ++ second) =
      (replay opening first).bind (fun middle => replay middle second) := by
  induction first generalizing opening with
  | nil =>
      cases second <;> by_cases h : 0 ≤ opening <;> simp [replay, h]
  | cons entry rest ih =>
      by_cases h : 0 ≤ opening
      · simpa [replay, h] using ih (opening := opening + entry)
      · simp [replay, h]

/-- The least opening balance that allows the whole stream to be replayed. -/
def requiredOpening : List Int → Int
  | [] => 0
  | entry :: rest => max 0 (requiredOpening rest - entry)

/-- The computed minimum characterizes every safe opening balance. -/
theorem requiredOpening_le_iff (opening : Int) (entries : List Int) :
    requiredOpening entries ≤ opening ↔ PrefixSafe opening entries := by
  induction entries generalizing opening with
  | nil => simp [requiredOpening, PrefixSafe]
  | cons entry rest ih =>
      rw [requiredOpening, max_le_iff, prefixSafe_cons, ← ih (opening + entry)]
      rw [sub_le_iff_le_add, add_comm opening entry]

end LeanLedger
