/-! # The books on loan: the contract -/

/-- The list of the books on loan, after book `b` goes out. A book is a number.
The list is in order, and has each book once. If `b` is on it already, the list
stays as it is. A freedom: for a list that is not in order, or that repeats a
book, only which books are on it is fixed. -/
def lend (b : Nat) (xs : List Nat) : List Nat := sorry

theorem lend_in (b y : Nat) (xs : List Nat) (h : y = b ∨ y ∈ xs) :
    y ∈ lend b xs := sorry

theorem lend_only (b y : Nat) (xs : List Nat) (h : y ∈ lend b xs) :
    y = b ∨ y ∈ xs := sorry

theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (lend b xs).Pairwise (· < ·) := sorry
