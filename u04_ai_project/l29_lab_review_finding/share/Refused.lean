/-! Two faulty candidates, each with the clause that it breaks. -/

def fits (f : Nat → Nat → Nat) : Prop := ∀ n k, k * f n k ≤ n

def most (f : Nat → Nat → Nat) : Prop := ∀ n k, n - k * f n k < k

def all (n _ : Nat) : Nat := n

def nobody (_ _ : Nat) : Nat := 0

theorem all_refused : ¬ fits all := by
  intro h
  have h2 := h 1 2
  contradiction

theorem nobody_refused : ¬ most nobody := by
  intro h
  have h2 := h 5 0
  contradiction
