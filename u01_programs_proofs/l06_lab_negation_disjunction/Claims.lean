/-!
# Orders, budgets and lesson 01's wrong sort

An order is a list of prices, and it fits the budget `b` when its total is at
most `b`. The concept page of lesson 06 uses this file, and so does the lab.
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- If an order fits, it fits without its first product. -/
theorem fits_tail (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → total xs ≤ b :=
  fun h => Nat.le_trans (Nat.le_add_left (total xs) x) h

/-- Puts `x` in an ordered list, unless it is already there. -/
def insOnce (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insOnce x ys

/-- Lesson 01's fourth candidate: a wrong sort. -/
def sort4 : List Nat → List Nat
  | [] => []
  | x :: xs => insOnce x (sort4 xs)
