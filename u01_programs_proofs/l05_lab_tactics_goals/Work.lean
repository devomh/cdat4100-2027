import Orders

/-!
# Checkpoint, part A: your file

Four facts about orders and budgets. A colleague wrote the first proof, and
Lean refuses it. The other three are yours: put steps in the place of `sorry`.
-/

theorem fits_year (xs : List Nat) (m t y : Nat) :
    total xs ≤ m ∧ total xs ≤ t → m ≤ y → total xs ≤ y := by
  intro h hy
  apply fits_more xs t y
  · exact h.2

theorem fits_parts (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → x ≤ b ∧ total xs ≤ b := by
  intro h
  constructor
  · sorry
  · sorry

theorem still_approved (approved : Prop) (x : Nat) (xs : List Nat) (b : Nat) :
    (total xs ≤ b → approved) → total (x :: xs) ≤ b → approved := by
  sorry

theorem fits_second (x y : Nat) (xs : List Nat) (b : Nat) :
    total (x :: y :: xs) ≤ b → y ≤ b ∧ total xs ≤ b := by
  sorry
