---
title: "Lab: A Bounded Counter: a State, Its Updates, and What a Rejection Says"
unit: "II"
lesson: 16
type: lab
tags: [lean, state, transition-function, model, specification]
difficulty: intermediate
duration: "45 mins"
---

# Lab: A Bounded Counter: a State, Its Updates, and What a Rejection Says

**Goal:** correct a colleague's model of a room's door, prove what it does when a group enters, and judge a model that
answers in another way. It goes with the concept page,
[A Bounded Counter: a State, Its Updates, and What a Rejection Says](l16_concept_bounded_counter.qmd).

This is the first part of Lab 7. Lesson 17 goes on with it.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l16_lab_bounded_counter`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|---------|
| `Work.lean` | **your file**: `step` and four proofs, all written by a colleague |
| `Counters.lean` | supplies the two types, `Counter` and `Update` |
| `Contract.lean` | states `step` and four facts about it; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `lakefile.toml` | lists the three modules, `Counters`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and `Counters.lean` stay as they are. The contract and
your file both import `Counters.lean`, so they speak of the same two types.

**The task.** The contract gives the type of `step`, the transition function, and leaves the function as a hole:

```{.lean .norun}
def step : Counter → Update → Option Counter := sorry
```

It also asks for the four statements of
[section 3 of the concept page](l16_concept_bounded_counter.qmd#c3-statements), two for each update:

| Statement | What it says |
|---|-------|
| `enter_accepted` | A group that fits is added |
| `enter_rejected` | A group that does not fit is rejected |
| `leave_accepted` | A group that can leave is taken off the count |
| `leave_rejected` | A group larger than the count is rejected |

Work first from your own notes and from these pages, and open a closed box after an attempt.

In the lab's folder, build:

```bash
lake build
```

The build prints 5 warnings about `sorry` in `Contract.lean`, one for the hole and one for each statement. Then it
fails in `Work.lean`, as planned.

When nothing is left to prove, you run `lake comparator`, which checks your file against the contract. It needs what it
needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

This is the line of `enter` in the colleague's `step`, in `Work.lean`:

```{.lean .norun}
  | .enter n => some ⟨c.count + n, c.cap⟩
```

And this is the colleague's proof that a group that does not fit is rejected:

```{.lean .norun}
theorem enter_rejected (c : Counter) (n : Nat) (h : c.cap < c.count + n) :
    step c (.enter n) = none := by
  simp only [step]
```

Find the error in what the build printed:

~~~text
error: Work.lean:20:32: unsolved goals
c : Counter
n : Nat
h : c.cap < c.count + n
⊢ some { count := c.count + n, cap := c.cap } = none
~~~

Read it in three parts:

- **Where.** Line 20 of `Work.lean` is in `enter_rejected`. Its proof ends with a goal still open.
- **What the step did.** `simp only [step]` put the colleague's line in the goal, in the place of `step c (.enter n)`.
  That line answers `some`, whatever `h` says.
- **What is left.** The statement wants `none`, and `some` of a counter is never `none`. The hypothesis does not help:
  `h` can hold, as Exercise 1 shows.

So no step closes this goal. As in [section 5 of lesson 14](l14_concept_permutation_proof.qmd#c5-wrong-ins), a longer
proof is not the repair: the function or the statement has to change.

The build also gives one warning in `Work.lean`. This is its first line:

~~~text
warning: Work.lean:15:48: Variable name `h` is not explicitly referenced.
~~~

Line 15 is in `enter_accepted`. Lean accepts that proof, and the proof does not use its hypothesis. Exercise 1 says
what that means.

## Your Turn

Exercises 1 and 2 use sections 2 to 4 of the concept page. Leave Exercise 3 until you have read
[section 5](l16_concept_bounded_counter.qmd#c5-halves).

### Exercise 1: A condition for the door

**(a)** On paper: there are 4 people inside, the cap is 5, and a group of 2 comes. What does the colleague's `step`
answer? What should it answer?

**(b)** `enter_accepted` is proved with no use of `h`. What does that say about the colleague's `step`?

**(c)** In `Work.lean`, put these two lines in the place of the line of `enter`, with the blank filled in:

```{.lean .norun}
  | .enter n =>
    if ____ then some ⟨c.count + n, c.cap⟩ else none
```

Run `lake build` again. The warning of Step 1 is gone, and two proofs stop. In `enter_accepted`, which goal is left, and
what at hand says it? Repair that proof with one name more in the brackets. Leave the other proof for Exercise 2.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It answers `some { count := 6, cap := 5 }`: 6 people in a room for 5, a counter over its cap. It should answer
`none`. At this counter and this group `h` holds, so the goal of Step 1 is false there.

**(b)** It lets every group in. The statement holds for every `n`, with or without `h`, so the proof has no need to ask
whether the group fits.

**(c)** The condition is that the group fits:

```{.lean .norun}
  | .enter n =>
    if c.count + n ≤ c.cap then some ⟨c.count + n, c.cap⟩ else none
```

In `enter_accepted` the goal left is `c.count + n ≤ c.cap`, the condition. The hypothesis `h` says exactly that, and
`simp` does not use it until you name it:

```{.lean .norun}
  simp [step, h]
```

The proof that needed no hypothesis now needs it: the function asks a question, and `h` answers it. The build still
fails, at `enter_rejected` only.
::::::

### Exercise 2: The rejection, and the verdict

**(a)** Finish the proof of `enter_rejected`. Keep `simp only [step]`, and add the steps after it, with one block for
each branch. Before the last step of each block, say what is at hand, and whether the case can happen.
[Section 4 of the concept page](l16_concept_bounded_counter.qmd#c4-proofs) has a proof of the same form.

**(b)** Run `lake build`, until it passes with no warning in `Work.lean`. Then run comparator:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(c)** Make a file `Try.lean` in the lab's folder, with `import Work` as its first line. In it, prove
`step ⟨4, 5⟩ (.enter 2) = none` from `enter_rejected`, with no branch. Run it:

```bash
lake lean Try.lean
```

**(d)** In `Try.lean`, state `enter_rejected` again under another name, with `h` left out, and give it your proof of
(a). Which step fails? Is the new statement true? When you have answered, take this theorem out of `Try.lean`:
Exercise 3 uses the same file.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `split` leaves one goal for each branch of the `if`:

```{.lean .norun}
  simp only [step]
  split
  · omega
  · rfl
```

- **First block.** At hand are the condition, `c.count + n ≤ c.cap`, and `h`, which says `c.cap < c.count + n`. They
  contradict each other, so this case cannot happen. `omega` finds the contradiction, and that closes the goal, though
  the goal itself is not about numbers.
- **Second block.** At hand is that the condition is false. This case can happen, and the goal is `none = none`, so
  `rfl` closes it.

**(b)** The 5 warnings in `Contract.lean` stay, since its holes are still there.

**(c)** Give the statement its counter, its group and a proof of its hypothesis:

```{.lean .norun}
theorem two_more : step ⟨4, 5⟩ (.enter 2) = none :=
  enter_rejected ⟨4, 5⟩ 2 (by decide)
```

The third argument proves `5 < 4 + 2`. The branches were settled once, in the proof of `enter_rejected`, for every
counter and every group.

**(d)** `omega`, in the first block. With no `h`, nothing at hand contradicts the condition, so the case can happen. The
new statement is false: at 3 inside, cap 5, a group of 1 is let in.
::::::

### Exercise 3: The room is full

Do this one on paper and in your `Try.lean`. Your `Work.lean` stays as it is.

Ana, a classmate, writes another answer for a group that does not fit. In the case of `enter`, her line ends in
`else some ⟨c.cap, c.cap⟩`. She says: "if a group does not fit, the room is full". She changes one of the contract's
four statements, and her file builds with no warning.

**(a)** In `Try.lean`, define her function with the name `fill`. Predict its answer at 3 inside, cap 5, when a group of
4 comes, and then check with `#eval`. If the group stays outside, how many people are inside?

**(b)** Which of the contract's four statements does `fill` meet? For each one that it fails, prove the negation at a
counter of your choice.

**(c)** Ana says: "my count is never over the cap, if it was not over before". Is that true of `fill`? Would that
sentence do as the specification of the door? Defend your answer with a function from the concept page.

**(d)** The statement that she changed is `enter_rejected`. Its conclusion is now:

```{.lean .norun}
    step c (.enter n) = some ⟨c.cap, c.cap⟩
```

Predict comparator's verdict on her file.

**(e)** Write a report of at most three sentences: what is proved of your `step`, whether the contract leaves anything
open about its answers, and one thing about the real door that is assumed.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Her function:

```{.lean .norun}
def fill (c : Counter) : Update → Option Counter
  | .enter n =>
    if c.count + n ≤ c.cap then some ⟨c.count + n, c.cap⟩ else some ⟨c.cap, c.cap⟩
  | .leave n =>
    if n ≤ c.count then some ⟨c.count - n, c.cap⟩ else none
```

It answers `some { count := 5, cap := 5 }`. If the group stays outside, there are still 3 people inside: the count says
5, and it is wrong about the room.

**(b)** All but `enter_rejected`. One counter is enough to show that it fails:

```{.lean .norun}
theorem fill_fails : ¬ fill ⟨3, 5⟩ (.enter 4) = none := by decide
```

**(c)** It is true of `fill`. It would not do as the specification: `shut`, `loose` and `stay` meet it too, and each of
them fails at least one of the four statements. `shut`, of
[section 5 of the concept page](l16_concept_bounded_counter.qmd#c5-halves), lets nobody in and nobody out. `loose` and
`stay`, of [section 3](l16_concept_bounded_counter.qmd#c3-answers), answer `some` when a group larger than the count
wants to leave.

**(d)** Comparator turns her file away:

~~~text
error: Challenge and solution theorem statement do not match: 'enter_rejected'
~~~

This is what it prints for such a file; you do not run it here. Her build passes because her statement is true of her
function. It is not the contract's statement, and comparator compares the two.

**(e)** For example: "For every counter and every group, `step` answers with the new count and the same cap when the
condition holds, and with `none` when it does not. The contract leaves nothing open about its answers. It is assumed
that the program at the real door computes `step`." Another thing that is assumed: that the count is the number of
people inside.
::::::

## Summary

The four statements, in words, each one for every counter and every group:

| Statement | When | What `step` answers |
|---------------|-----------------------------|----------------------------------|
| `enter_accepted` | the group fits | the count with the group added, same cap |
| `enter_rejected` | the group does not fit | `none` |
| `leave_accepted` | the group is not larger than the count | the count with the group taken off, same cap |
| `leave_rejected` | the group is larger than the count | `none` |

- **The failure was in the function.** The colleague's `step` had no condition on `enter`, so a rejection could not be
  proved. With the condition, the two proofs about `enter` need `h`.
- **A rejection is a statement of its own.** Ana's function meets the other three, and it reports a full room when the
  room is not full.
- **What the contract leaves open:** about the answers of `step`, nothing: two functions that meet the four statements
  give the same answer to every update of every counter. About the door, everything: no theorem here says that the
  count is the number of people in the room.
