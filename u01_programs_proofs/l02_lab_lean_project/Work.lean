/-!
# Lab 1, part B: your file

Two functions, and seven finished facts about them: `by decide` has Lean compute
each one. Change the functions where they are wrong. Leave the facts as they are.
-/

/-- Is each element at most the next one? -/
def isOrdered : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: _ => x ≤ y

/-- The running totals of a list, starting from `t`. -/
def totals (t : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (t + x) :: totals t xs

theorem ordered_empty : isOrdered [] = true := by decide
theorem ordered_one : isOrdered [7] = true := by decide
theorem ordered_repeat : isOrdered [1, 2, 2, 5] = true := by decide
theorem unordered_front : isOrdered [2, 1, 3] = false := by decide
theorem unordered_back : isOrdered [1, 3, 2] = false := by decide
theorem totals_start : totals 4 [0, 3] = [4, 7] := by decide
theorem totals_ordered : isOrdered (totals 0 [2, 3, 1]) = true := by decide
