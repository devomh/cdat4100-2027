/-!
# Three functions that claim to sort, and do not

`sort2` and `sort3` are lesson 01's. `sort5` is new.
-/

/-- Always the empty list. -/
def sort2 (_ : List Nat) : List Nat := []

/-- The numbers from 0 on, as many as the list has elements. -/
def sort3 (xs : List Nat) : List Nat := List.range xs.length

/-- The list as it came. -/
def sort5 (xs : List Nat) : List Nat := xs
