/-! # The lab's counter: its cap can change -/

structure Counter where
  count : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- `resize k`: the cap becomes `k`. -/
inductive Update where
  | enter (n : Nat)
  | leave (n : Nat)
  | resize (k : Nat)

def within (c : Counter) : Prop := c.count ≤ c.cap

def next (f : Counter → Update → Option Counter) (c : Counter) (u : Update) :
    Counter :=
  match f c u with
  | some d => d
  | none => c

def run (f : Counter → Update → Option Counter) (c : Counter) :
    List Update → Counter
  | [] => c
  | u :: us => run f (next f c u) us
