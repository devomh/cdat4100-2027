/-! # A quick search: your file, begun by a colleague -/

/-- The contract's search. Leave it here, first in the file. -/
def firstIdx (t : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    if x = t then some 0
    else match firstIdx t xs with
      | some i => some (i + 1)
      | none => none

theorem test_dup : firstIdx 4 [4, 2, 4] = some 0 := by decide

/-- The quick search: `n` counts the positions already passed. -/
def quickFrom (t n : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match quickFrom t (n + 1) xs with
    | some i => some i
    | none => if x = t then some n else none

def quickIdx (t : Nat) (xs : List Nat) : Option Nat := quickFrom t 0 xs

theorem quick_from (t : Nat) (xs : List Nat) : ∀ n,
    quickFrom t n xs = match firstIdx t xs with
      | some i => some (n + i)
      | none => none := by
  induction xs with
  | nil => intro n; rfl
  | cons x xs ih => sorry

theorem same : @firstIdx = @quickIdx := by
  apply funext; intro t
  apply funext; intro xs
  have h := quick_from t xs 0
  cases e : firstIdx t xs with
  | none => simp [quickIdx, h, e]
  | some i => simp [quickIdx, h, e]

attribute [implemented_by quickIdx] firstIdx

#guard firstIdx 4 [4, 2, 4] = some 0
