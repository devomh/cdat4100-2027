---
title: "Lab: Tactics and the Goal View: Proofs in Steps"
unit: "I"
lesson: 5
type: lab
tags: [tactic, goal, intro, apply, constructor, have, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: Tactics and the Goal View: Proofs in Steps

**Goal:** read the goal that a colleague's proof left open, repair that proof, and write three more in steps. This lab
goes with the concept page, [Tactics and the Goal View: Proofs in Steps](l05_concept_tactics_goals.qmd).

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercises 3 and 4 are for
afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l05_lab_tactics_goals`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: four facts, the first with a colleague's proof |
| `Contract.lean` | states the same four facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Orders.lean` | the concept page's module: `total`, `fits_head`, `fits_tail` and `fits_more` |
| `lakefile.toml` | lists the three modules, `Orders`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean`, `comparator.json` or `Orders.lean`. Your work goes in `Work.lean`.

**The task.** An order `xs` is a list of prices, and it fits the budget `b` when `total xs ≤ b`. There are four facts
about orders and budgets:

- `fits_year` has a colleague's proof, which Lean refuses. You repair it.
- `fits_parts`, `still_approved` and `fits_second` have `sorry`. You prove them.

This is part A of the checkpoint of week 3, and it is not graded: the verdict is Lean's and comparator's, and the
closed boxes are your feedback. Work first from your own notes and from these pages, and open a box after an attempt.
The lab of lesson 06 is part B.

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 4 warnings about `sorry` in `Contract.lean`, one for each hole, and 3 in `Work.lean`, one for each
proof still to write. They are expected. The build also fails, in `Work.lean`. That is planned, and Step 1 reads the
message.

The second command, `lake comparator`, waits for Exercise 3, when no proof is missing. It needs what it needed in
[the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user (not root) and the
program `bubblewrap`.

## Step 1: Read the open goal

These are the lines of the build that matter:

~~~text
error: Work.lean:11:58: unsolved goals
case a
xs : List Nat
m t y : Nat
h : total xs ≤ m ∧ total xs ≤ t
hy : m ≤ y
⊢ t ≤ y
~~~

They are about the first fact of `Work.lean`, `fits_year`. An order fits the month's budget, `m`, and the trip's
budget, `t`. The month's budget is at most the year's, `y`. So the order fits the year's budget. This is the
colleague's proof:

```{.lean .norun}
theorem fits_year (xs : List Nat) (m t y : Nat) :
    total xs ≤ m ∧ total xs ≤ t → m ≤ y → total xs ≤ y := by
  intro h hy
  apply fits_more xs t y
  · exact h.2
```

Read the message against it:

- **Where.** Line 11, column 58, is the `by` of this proof. The proof that starts there is not finished.
- **What is at hand.** The order `xs`, the three numbers `m`, `t` and `y`, and two hypotheses: `h`, a pair of facts, and
  `hy`.
- **What is open.** `t ≤ y`: the trip's budget is at most the year's.
- **The label.** `case a` says that a step left several goals, and that this is one of them.

Is the proof unfinished, or did it take a wrong turn? Exercise 1 decides.

## Your Turn

### Exercise 1: The colleague's three steps

**(a)** On paper, write the goals still open in the whole proof after each of the colleague's three steps. Then check
them. Copy the fact and its proof to `Scratch.lean`, under the line `import Orders`, leave out the lines after one step,
and run `lake lean Scratch.lean`. You can also use the panel, but at the end of a block it speaks of that block only.

**(b)** Can the open goal be proved from what is at hand? Look for a case: an order and three budgets for which `h` and
`hy` hold and `t ≤ y` does not.

**(c)** Decide: is the proof unfinished, or did it take a wrong turn, and at which step? In `Work.lean`, finish the
proof or repair it, with the statement unchanged. Run `lake build`, and go on until it passes.

:::: {.callout-tip collapse="true" title="Answer"}
**(a)** After each step, in the whole proof:

| Step | Open goals |
|---|-------|
| `intro h hy` | one, `total xs ≤ y`, with the hypotheses `h` and `hy` new at hand |
| `apply fits_more xs t y` | two, `total xs ≤ t` and `t ≤ y` |
| `· exact h.2` | one, `t ≤ y` |

The last one is the goal in the build's message. At the end of that line the panel shows `no goals`: it speaks of the
block, and the block is done.

**(b)** No. Take the order `[3, 4]`, with $m = 10$, $t = 50$ and $y = 20$. Its total is 7, so it fits the month's budget
and the trip's, and `h` holds. The month's budget is at most the year's, so `hy` holds. But the trip's budget, 50, is
above the year's, 20: `t ≤ y` does not hold.

**(c)** It took a wrong turn, at the second step. That step goes through the trip's budget, and nothing at hand compares
the trip's budget with the year's. The first step, `intro`, was right. Go through the month's budget:

```{.lean .norun}
theorem fits_year (xs : List Nat) (m t y : Nat) :
    total xs ≤ m ∧ total xs ≤ t → m ≤ y → total xs ≤ y := by
  intro h hy
  apply fits_more xs m y
  · exact h.1
  · exact hy
```

The statement was true all the time. Now the build passes, and `Work.lean` still has its 3 warnings, for the proofs
still to write.
::::

### Exercise 2: Two parts, and a rule

In `Work.lean`, `sorry` stands in the place of a step. It closes a goal for now, so you can work on each goal alone.
Then no goal is open, and Lean reports no error, only a warning. The proof is not done while a `sorry` is in it.

**(a)** In `fits_parts`, `intro`, `constructor` and the two blocks are already there:

```{.lean .norun}
theorem fits_parts (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → x ≤ b ∧ total xs ≤ b := by
  intro h
  constructor
  · sorry
  · sorry
```

What is the goal at each `sorry`? Which fact of `Orders.lean` gives it? Put a proof in the place of each `sorry`.

**(b)** `still_approved` has an empty start:

```{.lean .norun}
theorem still_approved (approved : Prop) (x : Nat) (xs : List Nat) (b : Nat) :
    (total xs ≤ b → approved) → total (x :: xs) ≤ b → approved := by
  sorry
```

Here `approved` is any proposition, and the rule says: if the order `xs` fits, then it is approved. What we know is that
the order with one more product, `x`, fits. On paper: what does `intro rule h` leave? Whose conclusion is that? Then
write the steps, with `intro`, `apply` and `exact`.

Run `lake build`. One warning is left in `Work.lean`.

:::: {.callout-tip collapse="true" title="Answer"}
**(a)** The first goal is `x ≤ b`, and `fits_head x xs b` gives it. The second is `total xs ≤ b`, and
`fits_tail x xs b` gives it. Each fact asks for a proof of `total (x :: xs) ≤ b`, which is `h`:

```{.lean .norun}
theorem fits_parts (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → x ≤ b ∧ total xs ≤ b := by
  intro h
  constructor
  · exact fits_head x xs b h
  · exact fits_tail x xs b h
```

In each block, `apply` with the fact and then `exact h` serves as well as the one `exact`.

**(b)** `intro rule h` leaves `approved`, and that is the conclusion of the rule. So `apply rule` leaves
`total xs ≤ b`. Then `apply fits_tail x xs b` leaves `total (x :: xs) ≤ b`, and that is `h`:

```{.lean .norun}
theorem still_approved (approved : Prop) (x : Nat) (xs : List Nat) (b : Nat) :
    (total xs ≤ b → approved) → total (x :: xs) ≤ b → approved := by
  intro rule h
  apply rule
  apply fits_tail x xs b
  exact h
```
::::

### Exercise 3: Two products in front

The last fact is `fits_second`. If an order with `x` and `y` in front fits, then `y` alone fits, and so does the rest,
`xs`:

```{.lean .norun}
theorem fits_second (x y : Nat) (xs : List Nat) (b : Nat) :
    total (x :: y :: xs) ≤ b → y ≤ b ∧ total xs ≤ b := by
  sorry
```

**(a)** After `intro h`, what does `fits_parts x (y :: xs) b h` prove? Why does it not close the goal?

**(b)** One fact about the order `y :: xs` is enough for both parts. State it with `have`, with a name of your own, and
prove it. The form is in [section 3 of the concept page](l05_concept_tactics_goals.qmd#c3-have).

**(c)** Finish the proof. Run `lake build`, now with no warning in `Work.lean`. Then:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

:::: {.callout-tip collapse="true" title="Answer"}
**(a)** It proves `x ≤ b ∧ total (y :: xs) ≤ b`. The goal is `y ≤ b ∧ total xs ≤ b`. The first part speaks of `x`, not
of `y`, and the second speaks of an order that still has `y`.

**(b)** The fact is `total (y :: xs) ≤ b`: the order fits without `x`. Its proof is `fits_tail x (y :: xs) b h`.

**(c)** With that fact, `fits_parts` for `y` and `xs` closes the goal:

```{.lean .norun}
theorem fits_second (x y : Nat) (xs : List Nat) (b : Nat) :
    total (x :: y :: xs) ≤ b → y ≤ b ∧ total xs ≤ b := by
  intro h
  have rest : total (y :: xs) ≤ b := fits_tail x (y :: xs) b h
  exact fits_parts y xs b rest
```

Another way to finish, after `have`, is `constructor`, with `fits_head` in one block and `fits_tail` in the other. Then
`rest` is used twice:

```{.lean .norun}
  constructor
  · exact fits_head y xs b rest
  · exact fits_tail y xs b rest
```
::::

### Exercise 4: A shortcut

Keep a copy of your finished `Work.lean`, outside the project's folder.

**(a)** Another colleague comes to the goal `t ≤ y` of Step 1 and adds it to the statement of `fits_year`. Do the same in
`Work.lean`:

- write `(ht : t ≤ y)` after `(m t y : Nat)`, before the colon;
- put back the first colleague's three steps;
- end with one more block, `· exact ht`.

Predict what `lake build` says, and what `lake comparator` says. Then run both.

**(b)** Is the new statement true? What does the contract's fact say that this one does not? Give a case.

**(c)** Undo the change: put your copy back. Now write the proof of `fits_parts` as a term, as in lesson 04. Predict
comparator's verdict, and run it.

:::: {.callout-tip collapse="true" title="Answer"}
**(a)** The build passes: with `ht` at hand, the open goal can be closed. Comparator turns the file away. Its last line
is:

~~~text
error: Challenge and solution theorem statement do not match: 'fits_year'
~~~

The "challenge" is the contract, and the "solution" is `Work.lean`.

**(b)** It is true: Lean accepts its proof. But it asks for more than the contract's fact. It says nothing of an order
whose trip's budget is above the year's, and the contract's fact does. The case of Exercise 1 is one: the order
`[3, 4]`, with $m = 10$, $t = 50$ and $y = 20$.

**(c)** Comparator accepts it:

```{.lean .norun}
theorem fits_parts (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b → x ≤ b ∧ total xs ≤ b :=
  fun h => ⟨fits_head x xs b h, fits_tail x xs b h⟩
```

Comparator compares the statements, and has the proof checked. A proof is a term, however it was written: the steps
build one too.
::::

## Summary

- `fits_year` was true, and Lean refused its proof. The message printed the goal that was left open, `t ≤ y`. One case
  showed that this goal could not be proved from what was at hand, so the repair was to go back to the step that left it.
- With a `sorry` in the place of a step, the build can pass. The proof is still not done.
- When comparator answers `Your solution is okay!`, it has established four facts, as `Contract.lean` states them. A
  statement with one more hypothesis is another statement, and comparator turns it away.
- Comparator takes the meaning of `total` as given. `total` and the three facts about it come from `Orders.lean`, which
  the contract and `Work.lean` both import, so a change to `total` there changes the contract as well. Comparator could
  still answer `Your solution is okay!`, about four other facts. That is why you do not edit that file.
