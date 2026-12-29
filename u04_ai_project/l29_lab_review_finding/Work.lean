def each (n k : Nat) : Nat := n / k

/-- The case of the assistant's Finding 1. -/
def cookies : Nat := 8
def children : Nat := 3

theorem finding :
    ¬ cookies - children * each cookies children < children := by
  decide
