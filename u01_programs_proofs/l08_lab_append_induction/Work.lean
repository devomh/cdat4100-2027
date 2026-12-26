import Joined

/-!
# Lab 3, second half: your file
-/

theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  cases xs with
  | nil =>
    rw [List.nil_append]
    rw [total_empty]
    rw [Nat.zero_add]
  | cons x xs =>
    rw [List.cons_append]
    rw [total_next]
    rw [total_next]
    rw [Nat.add_assoc]

theorem total_swap (xs ys : List Nat) :
    total (xs ++ ys) = total (ys ++ xs) := by
  sorry

theorem only_total (f : List Nat → Nat) (h0 : f [] = 0)
    (h : ∀ x xs, f (x :: xs) = x + f xs) :
    ∀ xs, f xs = total xs := by
  sorry
