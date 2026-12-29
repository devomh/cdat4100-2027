/-! Two faulty candidates, each with the clause that it breaks. -/

def fits (f : Nat → Nat → Nat) : Prop := ∀ i w, i ≤ 8 → i + f i w ≤ 8

def most (f : Nat → Nat → Nat) : Prop := ∀ i w, f i w < w → 8 ≤ i + f i w

def allIn (_ w : Nat) : Nat := w

def noneIn (_ _ : Nat) : Nat := 0

theorem allIn_refused : ¬ fits allIn := by
  intro h
  have h2 := h 8 1 (by decide)
  contradiction

axiom noneIn_empty : ¬ 8 ≤ 0 + noneIn 0 1

theorem noneIn_refused : ¬ most noneIn := by
  intro h
  exact noneIn_empty (h 0 1 (by decide))
