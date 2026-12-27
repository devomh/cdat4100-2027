/-! # A search for the first occurrence -/

/-- Lesson 03's function: the value at position `i`, if there is one. -/
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => lookup xs i

def hit (f : Nat → List Nat → Option Nat) : Prop :=
  ∀ t xs i, f t xs = some i → lookup xs i = some t

def earliest (f : Nat → List Nat → Option Nat) : Prop :=
  ∀ t xs i, f t xs = some i → ∀ j, j < i → lookup xs j ≠ some t

def missing (f : Nat → List Nat → Option Nat) : Prop :=
  ∀ t xs, f t xs = none → ∀ j, lookup xs j ≠ some t
