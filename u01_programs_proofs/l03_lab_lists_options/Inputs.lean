/-!
# Many lists to test a function on

The concept page of lesson 03 uses this file. The lab's functions are in
`Work.lean`.
-/

/-- Every list of `n` values below `k`. -/
def allLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k =>
    (List.range k).flatMap (fun x => (allLists n k).map (fun xs => x :: xs))

/-- On how many of these lists do `f` and `g` give different numbers? -/
def differences (f g : List Nat → Nat) (inputs : List (List Nat)) : Nat :=
  (inputs.filter (fun xs => f xs != g xs)).length
