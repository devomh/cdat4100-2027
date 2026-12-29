import Rules

/-- `i` people are inside an elevator, and `w` wait. How many of those who wait
get in? As many as fit: the elevator has 8 places. A freedom: with more than 8
inside already, any number of those who wait. -/
def board (i w : Nat) : Nat := sorry

theorem board_waiting (i w : Nat) : board i w ≤ w := sorry

theorem board_fits (i w : Nat) (h : i ≤ places) :
    i + board i w ≤ places := sorry

theorem board_most (i w : Nat) (h : board i w < w) :
    places ≤ i + board i w := sorry
