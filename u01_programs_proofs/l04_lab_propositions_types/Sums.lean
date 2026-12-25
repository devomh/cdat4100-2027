/-!
# Functions to state facts about

The concept page and the exercises of lesson 04 use this file. `total` and
`firstN` are lesson 03's.
-/

/-- The sum of a list. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- The first `n` elements, or all of them when there are fewer. -/
def firstN : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: firstN n xs

/-- Every list of `n` values below `k`. -/
def allLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k =>
    (List.range k).flatMap (fun x => (allLists n k).map (fun xs => x :: xs))

/-- On how many of these lists do `f` and `g` give different numbers? -/
def differences (f g : List Nat → Nat) (inputs : List (List Nat)) : Nat :=
  (inputs.filter (fun xs => f xs != g xs)).length
