import Search

/-! # Lab 8, the Lean half: your file, begun by a colleague -/

def firstIdx (t : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match firstIdx t xs with
    | some i => some (i + 1)
    | none => if x = t then some 0 else none

theorem test_dup : firstIdx 4 [4, 2, 4] = some 0 := by decide

theorem firstIdx_hit : hit firstIdx := sorry

theorem firstIdx_missing : missing firstIdx := sorry

theorem firstIdx_earliest : earliest firstIdx := sorry
