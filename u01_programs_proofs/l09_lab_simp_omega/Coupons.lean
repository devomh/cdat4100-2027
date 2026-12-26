/-!
# Orders, their totals, and a coupon
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- Lesson 04's fact. -/
theorem total_next (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := rfl

/-- Lesson 08's fact. -/
theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    exact (Nat.zero_add (total ys)).symm
  | cons x xs ih =>
    rw [List.cons_append, total_next, total_next, Nat.add_assoc, ih]

/-- The first `n` elements of a list. -/
def firstN : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: firstN n xs

/-- Each element, doubled. -/
def doubles : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: doubles xs

/-- A coupon: one dollar off each price. A free product stays free. -/
def off : List Nat → List Nat
  | [] => []
  | x :: xs => (x - 1) :: off xs
