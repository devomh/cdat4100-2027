/-!
# Lab 6, first part: insertion sort, and two tests of it

Your file. `ins` is a colleague's. The two facts about lengths are still to
be proved.
-/

/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else ins x ys

/-- Sort the rest, then insert the first element. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

theorem in_order : (isort [4, 2, 4]).Pairwise (· ≤ ·) := by decide

theorem keeps : (isort [4, 2, 4]).Perm [4, 2, 4] := by decide

theorem ins_length (x : Nat) (xs : List Nat) :
    (ins x xs).length = xs.length + 1 := sorry

theorem isort_length (xs : List Nat) : (isort xs).length = xs.length := sorry
