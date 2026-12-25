import Claims

/-!
# Checkpoint, part B: your file

Four facts about orders and budgets. A colleague wrote the first proof, and
Lean refuses it. The other three are yours: put steps in the place of `sorry`.
-/

theorem not_always_more :
    ¬ ∀ (x : Nat) (xs : List Nat), total xs < total (x :: xs) := by
  intro h
  have h1 : total [4] < total [3, 4] := h 3 [4]
  contradiction

theorem still_fits_one (x : Nat) (xs : List Nat) (m t : Nat) :
    total (x :: xs) ≤ m ∨ total (x :: xs) ≤ t →
      total xs ≤ m ∨ total xs ≤ t := by
  intro h
  cases h with
  | inl hm =>
    sorry
  | inr ht =>
    sorry

theorem still_too_much (x : Nat) (xs : List Nat) (b : Nat) :
    ¬ total xs ≤ b → ¬ total (x :: xs) ≤ b := by
  sorry

theorem was_approved (approved : Prop) (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b ∨ approved → ¬ total xs ≤ b → approved := by
  sorry
