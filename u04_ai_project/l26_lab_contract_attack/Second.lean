/-! # For Exercise 3: a function that somebody hands you -/

def cancel (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: q =>
    if x = p then (if p ∈ q then x :: cancel p q else q)
    else x :: cancel p q

theorem cancel_absent (p : Nat) (q : List Nat) (h : ¬ p ∈ q) :
    cancel p q = q := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    simp at h
    have hx : ¬ x = p := by omega
    simp [cancel, hx, ih h.2]

theorem cancel_length (p : Nat) (q : List Nat) (h : p ∈ q) :
    (cancel p q).length + 1 = q.length := by
  induction q with
  | nil => contradiction
  | cons x q ih =>
    by_cases hq : p ∈ q
    · by_cases hx : x = p
      · simp [cancel, hx, hq, ih hq]
      · simp [cancel, hx, ih hq]
    · simp [hq] at h
      simp [cancel, ← h, hq]
