import Totals

/-!
# Lab 3, first half: your file

Four facts about orders and their totals. A colleague wrote the first proof,
and it stops. The other three are yours: put steps in the place of `sorry`.
-/

theorem any_total : ∀ b : Nat, ∃ xs : List Nat, total xs = b := by
  intro b
  exists [10]

theorem same_fits (xs ys : List Nat) (b : Nat) (h : total xs = total ys) :
    total xs ≤ b → total ys ≤ b := by
  intro hx
  sorry

theorem swap_first (x y : Nat) (xs : List Nat) :
    total (x :: y :: xs) = total (y :: x :: xs) := by
  rw [total_next]
  rw [total_next]
  sorry

theorem one_more_approved (approved : List Nat → Prop) (x b : Nat)
    (rule : ∀ ys, approved ys → approved (x :: ys)) :
    (∃ ys, approved ys ∧ total ys = b) →
      ∃ ys, approved ys ∧ total ys = x + b := by
  sorry
