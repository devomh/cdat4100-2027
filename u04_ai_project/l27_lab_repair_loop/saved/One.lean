def lend (b : Nat) : List Nat → List Nat
  | [] => [b]
  | x :: xs => if b < x then b :: x :: xs else x :: lend b xs

theorem lend_in (b y : Nat) (xs : List Nat) (h : y = b ∨ y ∈ xs) :
    y ∈ lend b xs := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih => grind [lend]

theorem lend_only (b y : Nat) (xs : List Nat) (h : y ∈ lend b xs) :
    y = b ∨ y ∈ xs := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih => grind [lend]

theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·))
    (_ : ¬ b ∈ xs) : (lend b xs).Pairwise (· < ·) := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih =>
    have h2 := lend_only b
    grind [lend, List.pairwise_cons]
