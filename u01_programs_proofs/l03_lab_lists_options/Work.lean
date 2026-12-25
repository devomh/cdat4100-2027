/-!
# Lab 2, part A: your file

Two functions to write, and five finished facts about them: `by decide` has Lean
compute each one. Leave the facts as they are.
-/

/-- The units of product `i`, if there is such a product. -/
def lookup : List Nat → Nat → Option Nat
  | _, _ => none

/-- The units of two products together, if both exist. -/
def addTwo : List Nat → Nat → Nat → Option Nat
  | _, _, _ => none

theorem lookup_empty : lookup [] 0 = none := by decide
theorem lookup_past : lookup [5, 0, 8] 3 = none := by decide
theorem lookup_each :
    [0, 1, 2].map (lookup [5, 0, 8]) = [some 5, some 0, some 8] := by decide
theorem addTwo_first : addTwo [5, 0, 8] 3 0 = none := by decide
theorem addTwo_second : addTwo [5, 0, 8] 0 3 = none := by decide
