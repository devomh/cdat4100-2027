/-! # The room's counter, as lesson 16 left it: for the pages -/

structure Counter where
  count : Nat
  cap : Nat
  deriving Repr, DecidableEq

inductive Update where
  | enter (n : Nat)
  | leave (n : Nat)

def step (c : Counter) : Update → Option Counter
  | .enter n =>
    if c.count + n ≤ c.cap then some ⟨c.count + n, c.cap⟩ else none
  | .leave n =>
    if n ≤ c.count then some ⟨c.count - n, c.cap⟩ else none
