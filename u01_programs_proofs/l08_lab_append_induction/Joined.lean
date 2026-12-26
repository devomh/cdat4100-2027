/-!
# Orders and their totals, and three functions of lesson 03
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- The total of an empty order. -/
theorem total_empty : total [] = 0 := rfl

/-- Lesson 04's fact: the total with one more product in front. -/
theorem total_next (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := rfl

/-- The first `n` elements of a list, or all of them if there are fewer. -/
def firstN : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: firstN n xs

/-- Each element, doubled. -/
def doubles : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: doubles xs

/-- The units of product `i` of a shelf, if there is such a product. -/
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookup xs n
