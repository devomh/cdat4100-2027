/-! # A waiting line: your file, with a colleague's try -/

def cancel (_ : Nat) (q : List Nat) : List Nat := q

theorem cancel_absent (p : Nat) (q : List Nat) (_ : ¬ p ∈ q) :
    cancel p q = q := by
  rfl

theorem cancel_length (p : Nat) (q : List Nat) (_ : p ∈ q) :
    (cancel p q).length + 1 = q.length := by
  simp only [cancel]
  omega
