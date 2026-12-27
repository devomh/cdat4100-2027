/-! # An insertion, and two facts about it -/

/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

/-- Lesson 14's lemma: an insertion keeps the values. -/
theorem ins_perm (x : Nat) (xs : List Nat) : (ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    unfold ins
    split
    · exact List.Perm.refl (x :: y :: ys)
    · have h1 : (y :: ins x ys).Perm (y :: x :: ys) := List.Perm.cons y ih
      have h2 : (y :: x :: ys).Perm (x :: y :: ys) := List.Perm.swap x y ys
      exact List.Perm.trans h1 h2

/-- The supplied lemma: an insertion into an ordered list keeps the order. -/
theorem ins_ordered (x : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (ins x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [ins]
  | cons y ys ih =>
    cases h with
    | cons hy hys =>
      unfold ins
      split
      · rename_i hxy
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hy hys)
        intro z hz
        rcases List.eq_or_mem_of_mem_cons hz with e | hz2
        · rw [e]
          exact hxy
        · exact Nat.le_trans hxy (hy z hz2)
      · rename_i hxy
        refine List.Pairwise.cons ?_ (ih hys)
        intro z hz
        have hz2 : z ∈ x :: ys := List.Perm.subset (ins_perm x ys) hz
        rcases List.eq_or_mem_of_mem_cons hz2 with e | hz3
        · rw [e]
          omega
        · exact hy z hz3
