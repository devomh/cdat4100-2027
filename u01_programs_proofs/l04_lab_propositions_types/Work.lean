/-!
# Lab 2, part B: your file

A `lookup` that a colleague wrote, the three tests that it passes, and five
facts. Where a fact has `sorry`, its proof is still to write.
-/

/-- The units of product `i`, if there is such a product. -/
def lookup : List Nat → Nat → Option Nat
  | [], 0 => none
  | [], _ + 1 => some 0
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookup xs n

-- What lesson 03's contract asked of `lookup`.
#guard lookup [] 0 == none
#guard lookup [5, 0, 8] 3 == none
#guard [0, 1, 2].map (lookup [5, 0, 8]) == [some 5, some 0, some 8]

theorem lookup_empty (i : Nat) : lookup [] i = none := rfl

theorem lookup_first (x : Nat) (xs : List Nat) :
    lookup (x :: xs) 0 = some x := sorry

theorem lookup_next (x : Nat) (xs : List Nat) (i : Nat) :
    lookup (x :: xs) (i + 1) = lookup xs i := sorry

theorem missing_next (x : Nat) (xs : List Nat) (i : Nat) :
    lookup xs i = none → lookup (x :: xs) (i + 1) = none := fun h => h

theorem missing_both (x : Nat) (xs : List Nat) (i j : Nat) :
    lookup xs i = none ∧ lookup xs j = none →
      lookup (x :: xs) (i + 1) = none ∧ lookup (x :: xs) (j + 1) = none := sorry
