import Caps

/-! # Lab 7, second part: your file, begun by a colleague -/

def step (c : Counter) : Update → Option Counter
  | .enter n =>
    if c.count + n ≤ c.cap then some ⟨c.count + n, c.cap⟩ else none
  | .leave n =>
    if n ≤ c.count then some ⟨c.count - n, c.cap⟩ else none
  | .resize k => some ⟨c.count, k⟩

theorem next_within (c : Counter) (u : Update) (h : within c) :
    within (next step c u) := by
  cases u with
  | enter n =>
    by_cases hn : c.count + n ≤ c.cap
    · simp [next, step, hn]
      exact hn
    · simp [next, step, hn]
      exact h
  | leave n =>
    by_cases hn : n ≤ c.count
    · simp [next, step, hn]
      simp only [within] at h
      simp only [within]
      omega
    · simp [next, step, hn]
      exact h
  | resize k =>
    simp [next, step]

theorem run_within (us : List Update) :
    ∀ c, within c → within (run step c us) := by
  sorry
