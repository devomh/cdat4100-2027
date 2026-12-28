/-! # A waiting line: the contract, a draft -/

/-- The line `q` after person `p` gives up a place. The first place of `p` is
taken out, and everybody else stays, in the same order. If `p` is not in the
line, the line stays as it is. -/
def cancel (p : Nat) (q : List Nat) : List Nat := sorry

theorem cancel_absent (p : Nat) (q : List Nat) (h : ¬ p ∈ q) :
    cancel p q = q := sorry

theorem cancel_length (p : Nat) (q : List Nat) (h : p ∈ q) :
    (cancel p q).length + 1 = q.length := sorry
