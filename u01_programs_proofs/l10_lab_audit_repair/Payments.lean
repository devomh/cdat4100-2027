/-!
# Orders, a coupon, and an order paid in two parts
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- Lesson 04's fact. -/
theorem total_next (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := rfl

/-- Each element, doubled. -/
def doubles : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: doubles xs

/-- Lesson 09's lemma. -/
theorem total_doubles (xs : List Nat) :
    total (doubles xs) = 2 * total xs := by
  induction xs with
  | nil =>
    simp [doubles, total]
  | cons x xs ih =>
    simp only [doubles, total]
    omega

/-- A coupon: one dollar off each price. -/
def off : List Nat → List Nat
  | [] => []
  | x :: xs => (x - 1) :: off xs

/-- The lemma of lesson 09's lab. -/
theorem off_le (xs : List Nat) : total (off xs) ≤ total xs := by
  induction xs with
  | nil =>
    simp [off]
  | cons x xs ih =>
    simp only [off, total]
    omega

/-- The first `n` elements of a list. -/
def firstN : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: firstN n xs

/-- The others: the list without its first `n` elements. -/
def restN : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => restN n xs
