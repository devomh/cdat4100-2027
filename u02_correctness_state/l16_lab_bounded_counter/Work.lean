import Counters

/-!
# Lab 7, first part: a room's counter

Your file. `step` and the four proofs are a colleague's.
-/

/-- The answer to an update: `some` of the next counter, or `none`. -/
def step (c : Counter) : Update → Option Counter
  | .enter n => some ⟨c.count + n, c.cap⟩
  | .leave n =>
    if n ≤ c.count then some ⟨c.count - n, c.cap⟩ else none

theorem enter_accepted (c : Counter) (n : Nat) (h : c.count + n ≤ c.cap) :
    step c (.enter n) = some ⟨c.count + n, c.cap⟩ := by
  simp [step]

theorem enter_rejected (c : Counter) (n : Nat) (h : c.cap < c.count + n) :
    step c (.enter n) = none := by
  simp only [step]

theorem leave_accepted (c : Counter) (n : Nat) (h : n ≤ c.count) :
    step c (.leave n) = some ⟨c.count - n, c.cap⟩ := by simp [step, h]

theorem leave_rejected (c : Counter) (n : Nat) (h : c.count < n) :
    step c (.leave n) = none := by simp [step, h]
