/-- `n` cookies for `k` children. How many does each child get? The same
number for all, and as many as there are cookies for. -/
def each (n k : Nat) : Nat := sorry

theorem each_fits (n k : Nat) : k * each n k ≤ n := sorry

theorem each_most (n k : Nat) (h : 0 < k) : n - k * each n k < k := sorry
