import Candidates

/-!
# Lab 1, part A: your file

Exercise 1 changes `accepts`: join more tests with `&&`.
Exercise 2 changes `impostor` and `witness`.
The six facts at the end are finished: `by decide` has Lean compute each one.
Leave them as they are.
-/

def accepts (sort : List Nat → List Nat) : Bool :=
  sort [3, 1, 2] == [1, 2, 3]

def impostor (xs : List Nat) : List Nat :=
  sort4 xs

def witness : List Nat := [4, 2, 4]

theorem keeps_sort1 : accepts sort1 = true := by decide
theorem rejects_sort2 : accepts sort2 = false := by decide
theorem rejects_sort3 : accepts sort3 = false := by decide
theorem rejects_sort4 : accepts sort4 = false := by decide
theorem accepts_impostor : accepts impostor = true := by decide
theorem impostor_is_wrong : meetsSpec impostor witness = false := by decide
