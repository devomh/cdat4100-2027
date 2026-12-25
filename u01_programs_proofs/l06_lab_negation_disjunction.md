---
title: "Lab: Negation and Disjunction: Proving That a Claim Fails"
unit: "I"
lesson: 6
type: lab
tags: [negation, disjunction, contradiction, cases, counterexample, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: Negation and Disjunction: Proving That a Claim Fails

**Goal:** repair a colleague's proof that a claim fails, and write three more proofs, with "not" and with "or". This lab
goes with the concept page,
[Negation and Disjunction: Proving That a Claim Fails](l06_concept_negation_disjunction.qmd).

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercises 3 and 4 are for
afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l06_lab_negation_disjunction`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: four facts, the first with a colleague's proof |
| `Contract.lean` | states the same four facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Claims.lean` | the concept page's module; this lab uses its `total` and `fits_tail` |
| `lakefile.toml` | lists the three modules, `Claims`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean`, `comparator.json` or `Claims.lean`. Your work goes in `Work.lean`.

**The task.** As in part A, an order `xs` is a list of prices, and it fits the budget `b` when `total xs ≤ b`. There are
four facts about orders and budgets:

- `not_always_more` has a colleague's proof, which Lean refuses. You repair it.
- `still_fits_one`, `still_too_much` and `was_approved` have `sorry`. You prove them.

This is part B of the checkpoint of week 3, and it is not graded: the verdict is Lean's and comparator's, and the
closed boxes are your feedback. Work first from your own notes and from these pages, and open a box after an attempt.
Part A was [the lab of L05](l05_lab_tactics_goals.md).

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

## Step 1: Read the refusal

Somebody claims: "with one more product, an order always costs more". The first fact of `Work.lean`, `not_always_more`,
says that this claim fails. A colleague tried to prove it:

```{.lean .norun}
theorem not_always_more :
    ¬ ∀ (x : Nat) (xs : List Nat), total xs < total (x :: xs) := by
  intro h
  have h1 : total [4] < total [3, 4] := h 3 [4]
  contradiction
```

These are the lines of the build that matter:

~~~text
error: Work.lean:14:2: Tactic `contradiction` failed

h : ∀ (x : Nat) (xs : List Nat), total xs < total (x :: xs)
h1 : total [4] < total [3, 4]
⊢ False
~~~

Read the message against the proof:

- **Where.** Line 14 of `Work.lean` is the last step, `contradiction`. Lean accepted the two steps before it.
- **What is at hand.** `h` is the claim, for every product `x` and every order `xs`. `h1` is what the claim says of one
  case: a product of price 3 in front of the order `[4]`.
- **What is left to prove.** The conclusion is `False`, so what is at hand has to contradict itself. The form of such a
  proof is in [section 3 of the concept page](l06_concept_negation_disjunction.qmd#c3-case).
- **What failed.** `contradiction` looked for that contradiction and did not find one.

Is the statement false, or is the proof at fault? Exercise 1 decides.

## Your Turn

### Exercise 1: The colleague's case

**(a)** Compute the two totals in `h1`. Is `h1` true? What would `contradiction` need?

**(b)** On paper, look for a product and an order for which the claim fails. Which prices can do it?

**(c)** Repair the proof in `Work.lean`, with the statement unchanged. Run `lake build`, and correct the proof until the
build passes.

::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The totals are 4 and 7, so `h1` says that $4 < 7$, and that is true. `contradiction` would need an `h1` that
cannot hold. This case meets the claim; it does not break it.

**(b)** One more product makes the total grow by its price: `total (x :: xs)` is `x + total xs`. So only the price 0
breaks the claim. The new product is a free sample, and any order will do. With `[4]`, the totals are 4 and 4, and no
number is less than itself.

**(c)** The statement was true, and the proof tried the wrong case. The case changes in two places: in what `h1` says,
and in what `h` is given.

```{.lean .norun}
theorem not_always_more :
    ¬ ∀ (x : Nat) (xs : List Nat), total xs < total (x :: xs) := by
  intro h
  have h1 : total [4] < total [0, 4] := h 0 [4]
  contradiction
```

Your order may be another one. The statement does not say which case breaks the claim, and comparator does not ask.

The build passes now, with the warnings for the three proofs still to write.
:::::

### Exercise 2: Two budgets, and an order that does not fit

**(a)** An order with the product `x` in front fits the month's budget, `m`, or the trip's, `t`. So it fits one of the
two without `x`. That is `still_fits_one`, and `intro` and the two branches are already there:

```{.lean .norun}
theorem still_fits_one (x : Nat) (xs : List Nat) (m t : Nat) :
    total (x :: xs) ≤ m ∨ total (x :: xs) ≤ t →
      total xs ≤ m ∨ total xs ≤ t := by
  intro h
  cases h with
  | inl hm =>
    sorry
  | inr ht =>
    sorry
```

What is at hand in each branch, and which side can be proved from it? Put steps in the place of each `sorry`. The fact
`fits_tail`, in `Claims.lean`, says that an order that fits a budget also fits it without its first product.

**(b)** If an order does not fit, it does not fit with one more product either. That is `still_too_much`, from an empty
start:

```{.lean .norun}
theorem still_too_much (x : Nat) (xs : List Nat) (b : Nat) :
    ¬ total xs ≤ b → ¬ total (x :: xs) ≤ b := by
  sorry
```

First, on paper: the conclusion after the arrow is a negation. What does a second name after `intro` take in, and what
is left to prove? Then write the steps.

Run `lake build`. When both proofs are done, it passes, and one warning is left in `Work.lean`.

If you need the forms again, `left`, `right` and `cases` are in
[section 2 of the concept page](l06_concept_negation_disjunction.qmd#c2-cases), and `apply` with a negation is in
[section 1 of the concept page](l06_concept_negation_disjunction.qmd#c1-use).

::::: {.callout-tip collapse="true" title="Answer"}
**(a)** In the first branch, `hm : total (x :: xs) ≤ m` is at hand. It speaks of the month's budget, so the side to
prove is the left one, and `fits_tail x xs m` gives it. In the second, `ht : total (x :: xs) ≤ t` is at hand, the side
is the right one, and `fits_tail x xs t` gives it.

```{.lean .norun}
theorem still_fits_one (x : Nat) (xs : List Nat) (m t : Nat) :
    total (x :: xs) ≤ m ∨ total (x :: xs) ≤ t →
      total xs ≤ m ∨ total xs ≤ t := by
  intro h
  cases h with
  | inl hm =>
    left
    exact fits_tail x xs m hm
  | inr ht =>
    right
    exact fits_tail x xs t ht
```

**(b)** `intro hn h` takes in two things: `hn : ¬ total xs ≤ b`, and `h : total (x :: xs) ≤ b`, that the order with `x`
fits. What is left is `False`. Then `apply hn` leaves `total xs ≤ b`, and `fits_tail x xs b h` proves it.

```{.lean .norun}
theorem still_too_much (x : Nat) (xs : List Nat) (b : Nat) :
    ¬ total xs ≤ b → ¬ total (x :: xs) ≤ b := by
  intro hn h
  apply hn
  exact fits_tail x xs b h
```
:::::

### Exercise 3: Who let it through?

An order is sent only if it fits the budget or the director approves it. This one was sent, and it does not fit even
without its first product. So the director approved it. That is `was_approved`, where `approved` is the proposition "the
director approved the order":

```{.lean .norun}
theorem was_approved (approved : Prop) (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b ∨ approved → ¬ total xs ≤ b → approved := by
  sorry
```

**(a)** The proof will have a branch for each side of the "or". Which branch cannot happen, and why? In that branch, are
a proposition and its negation both at hand?

**(b)** Write the proof, from the empty start. Run `lake build`, now with no warning in `Work.lean`. Then:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

::::: {.callout-tip collapse="true" title="Answer"}
The rule says "only if". So from "it was sent" follows "it fits, or the director approved it", and that is the
disjunction in the statement. If the rule said "if", it would not follow.

**(a)** The first one. There the order fits with `x`, so by `fits_tail` it fits without `x`, and `hn` says that it does
not. But the two are not both at hand yet: `hn` speaks of `xs`, and the hypothesis of the branch speaks of `x :: xs`.
That is why `contradiction` alone is refused there.

**(b)** One proof goes through `exfalso`:

```{.lean .norun}
theorem was_approved (approved : Prop) (x : Nat) (xs : List Nat) (b : Nat) :
    total (x :: xs) ≤ b ∨ approved → ¬ total xs ≤ b → approved := by
  intro h hn
  cases h with
  | inl hfit =>
    exfalso
    apply hn
    exact fits_tail x xs b hfit
  | inr ha => exact ha
```

In the second branch the approval is at hand, `ha`, and it is the goal.

The first branch can also put the missing fact at hand, and then `contradiction` closes it:

```{.lean .norun}
  | inl hfit =>
    have rest : total xs ≤ b := fits_tail x xs b hfit
    contradiction
```
:::::

### Exercise 4: What the colleague's case is good for

Keep a copy of your finished `Work.lean`, outside the project.

**(a)** The colleague wants to keep the case with 3 and `[4]`. Make two changes in `not_always_more`:

- in the statement, exchange the two sides of `<`, so that it says `total (x :: xs) < total xs`;
- in the proof, put the colleague's case back in the place of yours, with its sides exchanged too:
  `have h1 : total [3, 4] < total [4] := h 3 [4]`.

Predict what `lake build` says, and what `lake comparator` says. Then run both. What does the new statement say?

**(b)** Put your finished file back, statement and proof, and run `lake comparator` again. Its last line must be
`Your solution is okay!`.

Another colleague reads your fact and concludes: "so one more product never makes an order cost more". Is that what it
says? Write the colleague's conclusion in Lean, and decide whether it holds.

**(c)** Prove your answer to (b), in `Scratch.lean`, the file that you made in the lab's folder in
[section 1 of the concept page](l06_concept_negation_disjunction.qmd#c1-not). If you do not have it yet, make it now
in that folder, with this first line:

```{.lean .norun}
import Claims
```

Write the proof below that line, and run the file:

```bash
lake lean Scratch.lean
```

When Lean accepts the proof, this command prints no error about it.

::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The build passes. Now `h1` says that $7 < 4$, which cannot hold, so `contradiction` closes the goal. Comparator
turns the file away. Its last line is:

~~~text
error: Challenge and solution theorem statement do not match: 'not_always_more'
~~~

The new statement is true, and it says something else: one more product does not always make an order cost less. The
build compares a proof with the statement above it. Comparator also compares that statement with the contract's.

**(b)** No. The colleague's conclusion is "never":

```{.lean .norun}
∀ (x : Nat) (xs : List Nat), ¬ total xs < total (x :: xs)
```

It fails, and the first colleague's case breaks it: with 3 in front of `[4]`, the order costs more. Your fact says "not
always", and that leaves room for the cases that cost more.

**(c)** The case that was no use in Exercise 1 is the one to give here:

```{.lean .norun}
theorem not_never :
    ¬ ∀ (x : Nat) (xs : List Nat), ¬ total xs < total (x :: xs) := by
  intro h
  have h1 : ¬ total [4] < total [3, 4] := h 3 [4]
  contradiction
```
:::::

## Summary

- `not_always_more` was true, and Lean refused its proof: the case in it did not break the claim. The repair was another
  case, with the statement unchanged.
- "Not always" and "never" are two statements. The case that did not serve for the first one refutes the second.
- When comparator answers `Your solution is okay!`, it has established four facts, as `Contract.lean` states them. One of
  them is that a claim fails. If you change a statement to suit a proof, the build can pass, and comparator turns the
  file away.
- Comparator takes the meaning of `total` as given. It comes from `Claims.lean`, which the contract and `Work.lean` both
  import, so a change to `total` there changes the contract as well. Comparator could still answer
  `Your solution is okay!`, about four other facts. That is why you do not edit that file.
- With part A and part B, the six proofs of the checkpoint are done: three in each part, besides the two that you
  repaired.
