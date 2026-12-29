def each (n k : Nat) : Nat := n / k

theorem each_fits (n k : Nat) : k * each n k ≤ n := by
  exact Nat.mul_div_le n k

theorem each_most (n k : Nat) (h : 0 < k) : n - k * each n k < k := by
  have h2 := Nat.div_add_mod n k
  have h3 := Nat.mod_lt n h
  simp only [each]
  omega
