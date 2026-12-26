import Payments

/-!
# Lab 4, second half: a colleague's file, now yours
-/

theorem off_fits (xs : List Nat) (budget : Nat) (h : total xs ≤ budget) :
    total (off xs) ≤ budget := by
  have h2 := off_le xs
  omega

/-- The two parts add up to the whole. -/
theorem two_parts (xs : List Nat) :
    ∀ n, total (firstN n xs) + total (restN n xs) = total xs := by
  induction xs with
  | nil =>
    intro n
    cases n with
    | zero =>
      simp [firstN, restN, total]
    | succ n =>
      simp [firstN, restN, total]
  | cons x xs ih =>
    intro n
    cases n with
    | zero =>
      simp [firstN, restN, total]
    | succ n =>
      sorry

theorem rest_fits (xs : List Nat) (n budget : Nat) (h : total xs ≤ budget) :
    total (restN n xs) ≤ budget := by
  have h2 := two_parts xs n
  omega

/-- Proved in the first half of Lab 4. -/
axiom off_most (xs : List Nat) : total xs ≤ total (off xs) + xs.length

/-- The first `n` products are `n` products. -/
theorem first_length (xs : List Nat) : ∀ n, (firstN n xs).length = n := by
  sorry

theorem saves (xs : List Nat) (n : Nat) :
    total (firstN n xs) ≤ total (off (firstN n xs)) + n := by
  have h1 := off_most (firstN n xs)
  have h2 := first_length xs n
  omega

#print axioms off_fits
#print axioms rest_fits
#print axioms saves
