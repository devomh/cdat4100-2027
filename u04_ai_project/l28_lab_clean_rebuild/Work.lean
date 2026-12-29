import Rules

def board (i w : Nat) : Nat := if i + w ≤ 10 then w else 10 - i

theorem board_waiting (i w : Nat) : board i w ≤ w := by
  grind [board]

theorem board_fits (i w : Nat) (h : i ≤ places) :
    i + board i w ≤ places := by
  grind [board]

theorem board_most (i w : Nat) (h : board i w < w) :
    places ≤ i + board i w := by
  grind [board, places]
