/-!
# Orders and budgets

An order is a list of prices, and it fits the budget `b` when its total is at
most `b`. `total` is lesson 03's. The concept page of lesson 05 uses this file,
and so does the lab.
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- If an order fits, its first product alone fits. -/
theorem fits_head (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → x ≤ b :=
  fun h => Nat.le_trans (Nat.le_add_right x (total xs)) h

/-- If an order fits, it fits without its first product. -/
theorem fits_tail (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → total xs ≤ b :=
  fun h => Nat.le_trans (Nat.le_add_left (total xs) x) h

/-- An order that fits a budget fits any budget that is at least as large. -/
theorem fits_more (xs : List Nat) (b c : Nat) :
    total xs ≤ b → b ≤ c → total xs ≤ c :=
  fun h hc => Nat.le_trans h hc
