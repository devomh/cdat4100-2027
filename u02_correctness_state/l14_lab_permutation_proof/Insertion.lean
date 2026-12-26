/-! # Insertion sort, and a wrong insertion -/

/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

/-- Sort the rest, then insert the first element. -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

/-- It forgets the element that it goes past. -/
def insDrop (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else insDrop x ys
