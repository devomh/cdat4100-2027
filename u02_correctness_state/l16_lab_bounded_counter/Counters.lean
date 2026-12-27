/-! # A room's counter, and what can happen at its door -/

/-- How many people are inside, and how many may be. -/
structure Counter where
  count : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- A group of `n` comes in, or a group of `n` goes out. -/
inductive Update where
  | enter (n : Nat)
  | leave (n : Nat)
