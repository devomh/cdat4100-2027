import Stock

/-!
# Lab 5, second half: a search and its measure

Your file. `find` is a colleague's, and Lean refuses it. The measure and the
three facts are still to be written.
-/

/-- The measure of the search. -/
def remaining (xs : List Nat) (i : Nat) : Nat := sorry

theorem remaining_next (xs : List Nat) (i : Nat) (h : i < xs.length) :
    remaining xs (i + 1) < remaining xs i := sorry

/--
The position of a product with `t` units, from position `i` on, if it finds
one.
-/
def find (t : Nat) (xs : List Nat) (i : Nat) : Option Nat :=
  if i = xs.length then none
  else if lookup xs i = some t then some i
  else find t xs (i + 1)

theorem find_off (t : Nat) (xs : List Nat) (i : Nat) (h : xs.length ≤ i) :
    find t xs i = none := sorry

theorem find_here (t : Nat) (xs : List Nat) (i : Nat) (h : i < xs.length)
    (e : pick xs i h = t) : find t xs i = some i := sorry
