import Lemmas

/-!
# Lab 6, last part: insertion sort is correct

Your file. The proof of `isort_ordered` is a colleague's.
-/

/-- Sort the rest, then insert the first element. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

theorem isort_perm (xs : List Nat) : (isort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    unfold isort
    have h1 : (ins x (isort xs)).Perm (x :: isort xs) := ins_perm x (isort xs)
    have h2 : (x :: isort xs).Perm (x :: xs) := List.Perm.cons x ih
    exact List.Perm.trans h1 h2

theorem isort_ordered (xs : List Nat) : (isort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    unfold isort
    apply ins_ordered

theorem isort_correct (xs : List Nat) :
    (isort xs).Pairwise (· ≤ ·) ∧ (isort xs).Perm xs := sorry
