/-- The function of the project `share`, as its `Work.lean` has it. -/
def each (n k : Nat) : Nat := n / k

/-- The case of the finding: so many cookies, for so many children. -/
def cookies : Nat := sorry
def children : Nat := sorry

/-- In this case the cookies that are left are not fewer than the children:
claim 2 of the report is false. -/
theorem finding : ¬ cookies - children * each cookies children < children :=
  sorry
