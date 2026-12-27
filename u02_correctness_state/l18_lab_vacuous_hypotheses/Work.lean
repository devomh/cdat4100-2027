/-! # The lab of lesson 18: your file, begun by a colleague -/

def discount (t : Nat) : Nat :=
  if 50 ≤ t then 5
  else if 100 ≤ t then 15
  else 0

theorem small (t : Nat) (h : t < 50) : discount t = 0 := by
  simp only [discount]
  split
  · omega
  · split
    · omega
    · rfl

theorem medium (t : Nat) (h1 : 50 ≤ t) (h2 : t < 100) : discount t = 5 := by
  simp only [discount]
  split
  · rfl
  · omega

theorem large (t : Nat) (h1 : ¬ 50 ≤ t) (h2 : 100 ≤ t) :
    discount t = 15 := by
  simp [discount, h1, h2]

theorem test_120 : discount 120 = 15 := by decide
