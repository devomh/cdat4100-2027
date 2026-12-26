/-!
# Lab 6, second part: insertion sort gives a permutation

Your file. The proof of `isort_perm` is a colleague's. Two facts are still
to be proved.
-/

/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

/-- Sort the rest, then insert the first element. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

theorem in_order : (isort [4, 2, 4]).Pairwise (· ≤ ·) := by decide

theorem ins_perm (x : Nat) (xs : List Nat) : (ins x xs).Perm (x :: xs) := sorry

theorem isort_perm (xs : List Nat) : (isort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    unfold isort
    have h1 : (ins x (isort xs)).Perm (x :: isort xs) := ins_perm x xs
    have h2 : (x :: isort xs).Perm (x :: xs) := List.Perm.cons x ih
    exact List.Perm.trans h1 h2

theorem ins_twice (a b : Nat) (xs : List Nat) :
    (ins a (ins b xs)).Perm (a :: b :: xs) := sorry
