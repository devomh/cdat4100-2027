/-!
# Four functions that claim to sort, and the checks for them

Lesson 01 calls these functions without reading them. Lesson 02 reads the file.
-/

/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def sort1 : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sort1 xs)

def sort2 (_ : List Nat) : List Nat := []

def sort3 (xs : List Nat) : List Nat := List.range xs.length

/-- Like `ins`, but a value that is already there is not put in again. -/
def insOnce (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insOnce x ys

def sort4 : List Nat → List Nat
  | [] => []
  | x :: xs => insOnce x (sort4 xs)

/-- Is each element at most the next one? -/
def isOrdered : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x ≤ y && isOrdered (y :: rest)

/-- Is each element of one list in the other, both ways? -/
def sameMembers (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

/-- Is what `sort` returns for `xs` ordered, and a permutation of `xs`? -/
def meetsSpec (sort : List Nat → List Nat) (xs : List Nat) : Bool :=
  isOrdered (sort xs) && (sort xs).isPerm xs

/-- Every list of `n` values below `k`. -/
def allLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k =>
    (List.range k).flatMap (fun x => (allLists n k).map (fun xs => x :: xs))

/-- On how many of these lists does `sort` not meet the specification? -/
def failures (sort : List Nat → List Nat) (inputs : List (List Nat)) : Nat :=
  (inputs.filter (fun xs => !meetsSpec sort xs)).length
