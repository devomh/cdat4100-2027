/-! # The room's counter, as lesson 17 left it: for the pages -/

structure Counter where
  count : Nat
  cap : Nat
  deriving Repr, DecidableEq

inductive Update where
  | enter (n : Nat)
  | leave (n : Nat)

def step (c : Counter) : Update → Option Counter
  | .enter n =>
    if c.count + n ≤ c.cap then some ⟨c.count + n, c.cap⟩ else none
  | .leave n =>
    if n ≤ c.count then some ⟨c.count - n, c.cap⟩ else none

def within (c : Counter) : Prop := c.count ≤ c.cap

def next (f : Counter → Update → Option Counter) (c : Counter) (u : Update) :
    Counter :=
  match f c u with
  | some d => d
  | none => c

def run (f : Counter → Update → Option Counter) (c : Counter) :
    List Update → Counter
  | [] => c
  | u :: us => run f (next f c u) us

theorem next_within (c : Counter) (u : Update) (h : within c) :
    within (next step c u) := by
  simp only [within] at h
  cases u with
  | enter n =>
    by_cases hn : c.count + n ≤ c.cap <;> simp [within, next, step, hn, h]
  | leave n =>
    by_cases hn : n ≤ c.count <;> simp [within, next, step, hn] <;> omega

theorem run_within (us : List Update) :
    ∀ c, within c → within (run step c us) := by
  induction us with
  | nil =>
    intro c h
    exact h
  | cons u us ih =>
    intro c h
    exact ih (next step c u) (next_within c u h)
