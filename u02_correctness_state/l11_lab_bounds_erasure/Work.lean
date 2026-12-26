import Shelves

/-!
# Lab 5, first half: sell one unit of a product

Your file. `sell` is a colleague's, and Lean refuses it. The four facts are
still to be proved.
-/

/-- The shelf after one unit of product `i` is sold. -/
def sell : (xs : List Nat) → (i : Nat) → i < xs.length → List Nat
  | x :: xs, 0, _ => (x - 1) :: xs
  | x :: xs, i + 1, h => x :: sell xs i h

theorem lookup_inside (xs : List Nat) :
    ∀ (i : Nat) (h : i < xs.length), lookup xs i = some (pick xs i h) := sorry

theorem lookup_outside (xs : List Nat) :
    ∀ i : Nat, xs.length ≤ i → lookup xs i = none := sorry

theorem lookup_at (xs : List Nat) (i : Fin xs.length) :
    lookup xs i.1 = some (pickAt xs i) := sorry

theorem sell_one (xs : List Nat) :
    ∀ (i : Nat) (h : i < xs.length),
      lookup (sell xs i h) i = some (pick xs i h - 1) := sorry
