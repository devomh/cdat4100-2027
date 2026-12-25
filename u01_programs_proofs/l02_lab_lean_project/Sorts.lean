/-!
# Two of lesson 01's candidates, and what they use

Lesson 02 reads this file. The lab's two functions are in `Work.lean`.
-/

/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def sort1 : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sort1 xs)

/-- Like `ins`, but a value already in an ordered list is not put in again. -/
def insOnce (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insOnce x ys

def sort4 : List Nat → List Nat
  | [] => []
  | x :: xs => insOnce x (sort4 xs)

/-- Every list of `n` values below `k`. -/
def allLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k =>
    (List.range k).flatMap (fun x => (allLists n k).map (fun xs => x :: xs))

/-- On how many of these lists do `f` and `g` give different results? -/
def differences (f g : List Nat → List Nat) (inputs : List (List Nat)) : Nat :=
  (inputs.filter (fun xs => f xs != g xs)).length
