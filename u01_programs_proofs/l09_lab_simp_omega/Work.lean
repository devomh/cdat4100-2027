import Coupons

/-!
# Lab 4, first half: your file
-/

theorem off_fits (xs : List Nat) (budget : Nat) (h : total xs ≤ budget) :
    total (off xs) ≤ budget := by
  omega

theorem off_most (xs : List Nat) :
    total xs ≤ total (off xs) + xs.length := by
  sorry

theorem off_not_exact :
    ¬ ∀ xs : List Nat, total (off xs) + xs.length = total xs := by
  sorry
