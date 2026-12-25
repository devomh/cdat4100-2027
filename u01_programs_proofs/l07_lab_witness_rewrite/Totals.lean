/-!
# Orders and their totals, the shelf, and two of lesson 01's candidates

An order is a list of prices. The pages and the lab of lesson 07 use this file.
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- Lesson 04's fact: the total with one more product in front. -/
theorem total_next (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := rfl

/-- The order with the one price `b + 1` does not fit the budget `b`. -/
theorem one_over (b : Nat) : ¬ total [b + 1] ≤ b := Nat.not_succ_le_self b

/-- The units of product `i` of a shelf, if there is such a product. -/
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookup xs n

/-- Lesson 01's second candidate: a wrong sort. -/
def sort2 (_ : List Nat) : List Nat := []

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
