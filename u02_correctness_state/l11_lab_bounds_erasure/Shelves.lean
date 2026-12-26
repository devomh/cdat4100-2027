/-!
# A shelf, a list of units in stock, and the position of a product on it
-/

/-- Lesson 03's function: the units of product `i`, if there is one. -/
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => lookup xs i

/-- A bound for a list with an element in front gives a bound for the rest. -/
theorem bound_next (x : Nat) (xs : List Nat) (i : Nat)
    (h : i + 1 < (x :: xs).length) : i < xs.length := by
  simp only [List.length_cons] at h
  omega

/-- The units of product `i`, given a proof that there is one. -/
def pick : (xs : List Nat) → (i : Nat) → i < xs.length → Nat
  | x :: _, 0, _ => x
  | x :: xs, i + 1, h => pick xs i (bound_next x xs i h)

/-- The same, for a position that brings its proof. -/
def pickAt (xs : List Nat) (i : Fin xs.length) : Nat :=
  pick xs i.1 i.2

/-- Each element, doubled. -/
def doubles : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: doubles xs

/-- Doubling changes no length. -/
theorem length_doubles (xs : List Nat) : (doubles xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [doubles, ih]
