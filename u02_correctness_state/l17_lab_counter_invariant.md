---
title: "Lab: An Invariant of the Counter: from One Update to Every Run"
unit: "II"
lesson: 17
type: lab
tags: [lean, invariant, induction, state, transition-function]
difficulty: intermediate
duration: "45 mins"
---

# Lab: An Invariant of the Counter: from One Update to Every Run

**Goal:** find why a colleague's new update breaks the proof about one step, correct it, and prove that a room within
its cap stays within its cap after every run. It goes with the concept page,
[An Invariant of the Counter: from One Update to Every Run](l17_concept_counter_invariant.qmd).

This is the second part of Lab 7, and its end. The first part was
[the lab of L16](l16_lab_bounded_counter.md).

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l17_lab_counter_invariant`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|---------|
| `Work.lean` | **your file**: `step` and two proofs, begun by a colleague |
| `Caps.lean` | supplies the lab's counter, its three updates, and `within`, `next` and `run` |
| `Contract.lean` | states `step` and two facts about it; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Counters.lean` | the counter of lesson 16, for the concept page and the exercise page |
| `lakefile.toml` | lists the four modules as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and the two files of types stay as they are. The contract
and your file both import `Caps.lean`. `Caps.lean` and `Counters.lean` each declare a `Counter` and an `Update`, so no
file imports both.

**The new update.** The room can now get another cap. `Caps.lean` has a third update, `.resize k`: the cap becomes `k`.

```{.lean .norun}
inductive Update where
  | enter (n : Nat)
  | leave (n : Nat)
  | resize (k : Nat)
```

In the same file, `within`, `next` and `run` are as on the concept page.

**The task.** The contract leaves `step` as a hole and asks for two facts about it:

```{.lean .norun}
theorem next_within (c : Counter) (u : Update) (h : within c) :
    within (next step c u) := sorry

theorem run_within (us : List Update) :
    ∀ c, within c → within (run step c us) := sorry
```

The first is the theorem about one step: one update keeps `within`. The second is the theorem about every run.

In the lab's folder, build:

```bash
lake build
```

The build prints 3 warnings about `sorry` in `Contract.lean`, one for the hole and one for each fact. Then it fails in
`Work.lean`, as planned. It also gives one warning there, for the `sorry` of `run_within`: that proof is still to write.

When nothing is left to prove, you run `lake comparator`, which checks your file against the contract. It needs what it
needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

This is the line that the colleague wrote in `step`, for the new update:

```{.lean .norun}
  | .resize k => some ⟨c.count, k⟩
```

And this is the last case of the colleague's proof of `next_within`:

```{.lean .norun}
  | resize k =>
    simp [next, step]
```

Find the error in what the build printed:

~~~text
error: Work.lean:29:13: unsolved goals
case resize
c : Counter
h : within c
k : Nat
⊢ within { count := c.count, cap := k }
~~~

Read it in four parts:

- **Where.** Line 29 of `Work.lean` is in `next_within`, in the case of the new update. Lean accepts the other two
  cases, `enter` and `leave`: they are those of
  [section 3 of the concept page](l17_concept_counter_invariant.qmd#c3-step).
- **What the step did.** `simp [next, step]` computed the counter after the colleague's `resize`: the same count, and
  the cap `k`.
- **What is left.** The goal says that this new counter is within its cap.
- **What is at hand.** Only `h`, which is about the old cap. Nothing at hand says anything about `k`.

Exercise 1 starts from this goal.

## Your Turn

Exercises 1 and 2 use sections 1 to 4 of the concept page. Leave Exercise 3 until you have read
[section 5](l17_concept_counter_invariant.qmd#c5-stronger).

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: The case of the new update

**(a)** On paper: write `within` out in the goal of Step 1. Then find a counter within its cap and a value of `k` after
which it is not. What has to change, the proof or `step`? Why?

**(b)** In `step`, put these two lines in the place of the line of `resize`, with the blank filled in. The goal says
which condition is missing.

```{.lean .norun}
  | .resize k =>
    if ____ then some ⟨c.count, k⟩ else none
```

**(c)** Finish the case `resize` of `next_within`, with the form of the two cases above it. Say what closes each of its
goals, and why. Then run `lake build` again: the only message left in `Work.lean` is the warning of `run_within`.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Written out, the goal is `c.count ≤ k`.

For example, take 4 inside, cap 5, and `k` 2. The counter before is within its cap. After the colleague's `resize`
the count is 4 and the cap is 2, and 4 is not at most 2.

`step` has to change. At those values everything at hand is true and the goal is false, so no step of a proof can close
it.

**(b)** The condition is the goal itself, that the people inside fit under the new cap:

```{.lean .norun}
  | .resize k =>
    if c.count ≤ k then some ⟨c.count, k⟩ else none
```

**(c)** Again there is one block for the accepted update and one for the rejected one:

```{.lean .norun}
  | resize k =>
    by_cases hn : c.count ≤ k
    · simp [next, step, hn]
      exact hn
    · simp [next, step, hn]
      exact h
```

- **Accepted.** The goal is `within` of the counter with the cap `k`. Written out it is `c.count ≤ k`, and that is
  `hn`, the condition itself.
- **Rejected.** The state after the update is `c`, the counter before. The goal is `within c`, and that is `h`.
::::::

### Exercise 2: Every run, and the verdict

**(a)** Before you write: look at the proof of `run_within` in
[section 4 of the concept page](l17_concept_counter_invariant.qmd#c4-every). Which of its lines, if any, have to change
for the third update?

**(b)** Close that page and prove `run_within` in `Work.lean`, in the place of the `sorry`.

**(c)** Run `lake build`, until it passes with no warning in `Work.lean`. Then run comparator:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(d)** Make a file `Try.lean` in the lab's folder, with the first line `import Work`. In it, state and prove
`from_full`: a room that starts full, with `k` inside and cap `k`, is within its cap after every run. Check it with
`lake lean Try.lean`.

**(e)** "A room that starts empty with cap 5 never has more than 5 inside." Is it still true with `resize`? Give a
proof or a list of updates. Does your answer agree with `run_within`?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** None. The proof knows the door only by `next_within`, and that theorem now covers the third update too.

**(b)** The same proof as on the concept page:

```{.lean .norun}
theorem run_within (us : List Update) :
    ∀ c, within c → within (run step c us) := by
  induction us with
  | nil =>
    intro c h
    exact h
  | cons u us ih =>
    intro c h
    simp only [run]
    exact ih (next step c u) (next_within c u h)
```

**(c)** The 3 warnings in `Contract.lean` stay, since its holes are still there.

**(d)** Use the theorem about every run at the start `⟨k, k⟩`. Its last argument is a proof that the start is within
its cap:

```{.lean .norun}
theorem from_full (k : Nat) (us : List Update) : within (run step ⟨k, k⟩ us) :=
  run_within us ⟨k, k⟩ (by simp [within])
```

`lake lean Try.lean` prints nothing: Lean accepts the file.

**(e)** With `resize` it is false. Raise the cap first, and then let in a group of 7:

```{.lean .norun}
#eval run step ⟨0, 5⟩ [.resize 9, .enter 7]
```

~~~text
{ count := 7, cap := 9 }
~~~

It agrees with `run_within`. That theorem compares the count with the cap at that moment, not with the cap at the
start, and 7 is at most 9.
::::::

### Exercise 3: Two classmates

Work on paper and in your `Try.lean`. Your `Work.lean` stays as it is, so you do not run comparator on the classmates'
files: you predict what it says.

**Eva** writes another answer to a new cap that is too small. This is the case of `resize` in her `step`, with your
condition in the blank:

```{.lean .norun}
  | .resize k =>
    if ____ then some ⟨c.count, k⟩ else some ⟨k, k⟩
```

She says: "if the new cap is too small, the count goes down with it".

**(a)** Define her function in `Try.lean` with the name `evict`, with your lines for `enter` and `leave`. Predict its
answer to `.resize 2` at 4 inside, cap 5. Then check it with `#eval`. How many people are in the room?

**(b)** Does one step of `evict` keep `within`? Prove it, or give a counter and an update that lose it. Her file states
the two theorems as yours does. Predict comparator's verdict on it, and say why.

**(c)** Find a statement that the contract could add, true of your `step` and false of `evict`. Prove it for your
`step`, and prove its negation for `evict` at values of your choice.

**(d)** **Ivan's** `step` is yours. His `run_within` states this:

```{.lean .norun}
theorem run_within (u : Update) :
    ∀ c, within c → within (run step c [u])
```

Is it true? Of which lists does it speak? Predict comparator's verdict on his file, and say why.

**(e)** Write a report of at most three sentences: what is proved of your `step`, what the contract leaves open, and
what is assumed about the real door.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It answers:

~~~text
some { count := 2, cap := 2 }
~~~

There are still 4 people in the room. A new cap makes nobody leave, so the count is wrong about the room.

**(b)** Yes. In your proof of `next_within`, with `evict` in the place of `step`, only the last goal changes. The new
counter is `⟨k, k⟩`, and `simp [within]` closes that goal:

```{.lean .norun}
    · simp [next, evict, hn]
      simp [within]
```

Her file builds with no warning, and comparator accepts it, though the count is wrong. Her two theorems have the
contract's statements, and `step` is a hole, which any function of its type can fill.

**(c)** One possible statement is that a new cap below the count is rejected:

```{.lean .norun}
theorem resize_rejected (c : Counter) (k : Nat) (h : k < c.count) :
    step c (.resize k) = none := by
  have hn : ¬ c.count ≤ k := by omega
  simp [step, hn]
```

It is false of `evict`, for example at 4 inside, cap 5, and the new cap 2:

```{.lean .norun}
theorem evict_accepts : ¬ evict ⟨4, 5⟩ (.resize 2) = none := by decide
```

**(d)** It is true, and it speaks only of lists with one update. It is `next_within` again. The induction that takes it
to every list is still to be done, so it is not the contract's statement.

His file builds with no warning, because what it states is proved. Comparator turns it away:

~~~text
error: Challenge and solution theorem statement do not match: 'run_within'
~~~

**(e)** For example:

> From a counter within its cap, every run of `step` ends within its cap. The contract leaves open which updates are
> accepted, and with what answer: it also accepts a `step` that always answers `none`. We assume that the program at the
> real door computes `step`.
::::::

## Summary

The model got a third update, and this is what changed in `Work.lean`:

| Part | What the third update changed |
|---|-------|
| `step` | one case: `resize`, with its condition |
| `next_within` | one case: `resize`, accepted or rejected |
| `run_within` | nothing: its proof uses `next_within`, and not the cases of `step` |

- The colleague's `resize` had no condition. The goal that was left could be false with everything at hand true, so the
  repair was in `step` and not in the proof.
- What you proved: from a counter within its cap, every run ends within its cap, the cap of that moment.
- What the contract leaves open: which updates are accepted, and with what answer. Its two facts say only that the count
  stays at most the cap.
