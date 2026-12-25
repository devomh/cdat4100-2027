---
title: "Lab: For Every, There Is: A Witness, and Equals for Equals"
unit: "I"
lesson: 7
type: lab
tags: [for-every, there-is, witness, rewriting, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: For Every, There Is: A Witness, and Equals for Equals

**Goal:** repair a colleague's proof that stops, and write three more proofs about orders and what they cost.
This lab goes with the concept page,
[For Every, There Is: A Witness, and Equals for Equals](l07_concept_witness_rewrite.qmd).

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercises 3 and 4 are for
afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l07_lab_witness_rewrite`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: four facts, the first with a colleague's proof |
| `Contract.lean` | states the same four facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Totals.lean` | the concept page's module; this lab uses its `total` and `total_next` |
| `lakefile.toml` | lists the three modules, `Totals`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean`, `comparator.json` or `Totals.lean`. Your work goes in `Work.lean`.

**The task.** This is the first half of Lab 3; lesson 08 has the second. An order `xs` is a list of prices, and
`total xs` is what it costs. There are four facts:

- `any_total` has a colleague's proof, which stops. You repair it.
- `same_fits`, `swap_first` and `one_more_approved` have `sorry`. You prove them.

Work first from your own notes and from these pages, and open a closed box after an attempt.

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

You have a gift card and want to spend it to the last cent. Is there an order that costs exactly that? The first fact
of `Work.lean`, `any_total`, says yes, for any amount `b`. A colleague tried to prove it:

```{.lean .norun}
theorem any_total : ∀ b : Nat, ∃ xs : List Nat, total xs = b := by
  intro b
  exists [10]
```

These are the lines of the build that matter:

~~~text
error: Work.lean:10:64: unsolved goals
b : Nat
⊢ total [10] = b
~~~

Read the message against the proof:

- **Where.** Line 10, column 64, is the `by` of this theorem (Lean counts columns from 0). The proof that starts there
  is not finished. Lean refused neither of its two steps.
- **What is at hand.** A number, `b`, and nothing about it.
- **What is left to prove.** The order `[10]`, the colleague's witness, costs `b`.

Is the proof only unfinished, or did it take a wrong turn? Exercise 1 decides.

## Your Turn

### Exercise 1: The colleague's order

**(a)** For which `b` is the open goal true? Can it be proved with what is at hand?

**(b)** The proof has two steps. Which one was the wrong turn, and which one was right? Then, on paper, write an order
that costs 25, one that costs 0, and one that costs `b`.

**(c)** Repair the proof in `Work.lean`, with the statement unchanged. Run `lake build` until it passes.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** For one amount only, 10. Here `b` is any number, and nothing at hand says that it is 10, so the goal cannot be
proved. No step after `exists [10]` can finish this proof.

**(b)** `intro b` was right: the claim is about every amount, so the proof takes one in. The wrong turn was the
witness, which was given as if the amount were known. For 25 and for 0, the orders `[25]` and `[]` serve. The witness
comes after `b`, so it can use `b`: the order `[b]`. Its total is `b + 0`, and Lean computes that this is `b`.

**(c)** Only the witness changes:

```{.lean .norun}
theorem any_total : ∀ b : Nat, ∃ xs : List Nat, total xs = b := by
  intro b
  exists [b]
```

Other orders serve too, such as `[b, 0]`. The statement does not say which order it is, and comparator does not ask.

The build now passes. `Work.lean` still has 3 warnings, for the three proofs still to write. The forms are in
[section 2 of the concept page](l07_concept_witness_rewrite.qmd#c2-order).
::::::

### Exercise 2: Equal totals

If you need the forms again, they are in
[section 3 of the concept page](l07_concept_witness_rewrite.qmd#c3-back).

**(a)** `same_fits`: two orders cost the same, and one of them fits the budget `b`; so the other one does. The first
step is there:

```{.lean .norun}
theorem same_fits (xs ys : List Nat) (b : Nat) (h : total xs = total ys) :
    total xs ≤ b → total ys ≤ b := by
  intro hx
  sorry
```

Which side of `h` is in the goal? Put steps in the place of `sorry`. When Lean accepts them, prove it a second time,
now by rewriting the hypothesis `hx`.

**(b)** `swap_first`: the first two products of an order change places, and the total does not change. The first two
rewrites are there:

```{.lean .norun}
theorem swap_first (x y : Nat) (xs : List Nat) :
    total (x :: y :: xs) = total (y :: x :: xs) := by
  rw [total_next]
  rw [total_next]
  sorry
```

On paper, write the goal after them, and then the goal after two more rewrites with `total_next`. Then write the
proof. Its last step is a rewrite with a fact of Lean's library, `Nat.add_left_comm`, which says
`n + (m + k) = m + (n + k)`.

Run `lake build`. One warning is left in `Work.lean`.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The goal is `total ys ≤ b`, and it has the right side of `h`, `total ys`. So the rewrite goes from right to
left, and the goal becomes what `hx` says:

```{.lean .norun}
theorem same_fits (xs ys : List Nat) (b : Nat) (h : total xs = total ys) :
    total xs ≤ b → total ys ≤ b := by
  intro hx
  rw [← h]
  exact hx
```

The second way leaves the goal as it is. The hypothesis has the left side of `h`, so there the rewrite goes from left
to right, and `hx` becomes `total ys ≤ b`. The last two steps are then:

```{.lean .norun}
  rw [h] at hx
  exact hx
```

**(b)** After the two rewrites that are there, the left side is done:

~~~text
⊢ x + (y + total xs) = total (y :: x :: xs)
~~~

After two more, the right side is done too:

~~~text
⊢ x + (y + total xs) = y + (x + total xs)
~~~

`Nat.add_left_comm` exchanges `x` and `y` on the left. Then both sides are the same, and `rw` closes the goal:

```{.lean .norun}
theorem swap_first (x y : Nat) (xs : List Nat) :
    total (x :: y :: xs) = total (y :: x :: xs) := by
  rw [total_next]
  rw [total_next]
  rw [total_next]
  rw [total_next]
  rw [Nat.add_left_comm]
```
::::::

### Exercise 3: One more, and still approved

The last fact is about approved orders. Here `approved` is any property of an order, and there is one rule: an approved
order stays approved with a product of price `x` in front. The fact says that if there is an approved order that costs
`b`, then there is one that costs `x + b`:

```{.lean .norun}
theorem one_more_approved (approved : List Nat → Prop) (x b : Nat)
    (rule : ∀ ys, approved ys → approved (x :: ys)) :
    (∃ ys, approved ys ∧ total ys = b) →
      ∃ ys, approved ys ∧ total ys = x + b := by
  sorry
```

**(a)** On paper: after `intro h`, what does `obtain` give? Which order is the new witness?

**(b)** What is left to prove after the witness, and in how many parts?

**(c)** Write the proof. This time no step is there. Run `lake build`, now with no warning in `Work.lean`. Then run the
second command:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It gives an order, `ys`, and `hy`, which is a pair: `ys` is approved, and `ys` costs `b`. The new witness is
`x :: ys`, the same order with the product in front.

**(b)** A pair, so two parts:

- `x :: ys` is approved. The rule says so, with `ys` and `hy.1`.
- `x :: ys` costs `x + b`. A rewrite with `total_next` leaves `x + total ys = x + b`, and a rewrite with `hy.2`
  closes it.

**(c)** The names `h`, `ys` and `hy` are ours; yours may be others.

```{.lean .norun}
theorem one_more_approved (approved : List Nat → Prop) (x b : Nat)
    (rule : ∀ ys, approved ys → approved (x :: ys)) :
    (∃ ys, approved ys ∧ total ys = b) →
      ∃ ys, approved ys ∧ total ys = x + b := by
  intro h
  obtain ⟨ys, hy⟩ := h
  exists x :: ys
  constructor
  · exact rule ys hy.1
  · rw [total_next]
    rw [hy.2]
```

The order `[x + b]` costs the right amount too, and it does not serve: nobody says that it is approved, so the first
part could not be proved.

Lesson 08 uses such a step, from an order to the same order with one more product.
::::::

### Exercise 4: What the colleague's order is good for

Keep a copy of your finished `Work.lean` before you start.

**(a)** The colleague wants to keep the order `[10]`, and changes the fact instead. Do the same in `any_total`:

- in the statement, write `∃ b : Nat` in the place of `∀ b : Nat`;
- in the proof, write `exists 10` in the place of `intro b`, and then `exists [10]`.

Predict what `lake build` says, and what `lake comparator` says. Then run both. What does the new statement say?

**(b)** Put your finished file back, and run `lake comparator` again. Its last line must be `Your solution is okay!`.
Another colleague reads your fact and concludes: "so there is one order that costs any amount you ask for". Write this
conclusion in Lean. Is that what your fact says?

**(c)** In `Scratch.lean`, in the lab's folder, prove your answer to (b), as a theorem `no_one_order`. The first line
of the file is `import Totals`, and you run it with `lake lean Scratch.lean`. Hint: ask that order for two amounts.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The build passes: the new statement is true, and its proof is complete. Comparator turns the file away, and
its last line is:

~~~text
error: Challenge and solution theorem statement do not match: 'any_total'
~~~

The new statement says that some amount has an order that costs it. That is one example, and the contract asks for every
amount.

**(b)** No. The conclusion is `∃ xs : List Nat, ∀ b : Nat, total xs = b`, one order for all the amounts, and an order
has one total. In `any_total` the "for every" comes first: for each amount there is an order, and the order changes
with `b`. The two are compared in
[section 2 of the concept page](l07_concept_witness_rewrite.qmd#c2-order).

**(c)** The conclusion fails:

```{.lean .norun}
theorem no_one_order : ¬ ∃ xs : List Nat, ∀ b : Nat, total xs = b := by
  intro h
  obtain ⟨xs, hxs⟩ := h
  have h0 : total xs = 0 := hxs 0
  have h1 : total xs = 1 := hxs 1
  rw [h0] at h1
  contradiction
```

The claim gives an order `xs` that costs 0 and also costs 1. `rw [h0] at h1` puts the first in the second, and `h1`
becomes `0 = 1`, which is a contradiction.
::::::

## Summary

- The colleague's proof of a true fact stopped, because its witness served for one amount only. A witness that comes
  after `intro b` can use `b`.
- You rewrote a goal and a hypothesis with an equality, in both directions, and a goal with two facts, `total_next` and
  `Nat.add_left_comm`.
- You opened a "there is", and made the next witness from the one that it gave.
- `lake build` passed with a weaker statement in the place of `any_total`. Comparator compared it with the contract and
  turned the file away.

**What comparator established:** `Work.lean` proves four facts, as `Contract.lean` states them. **What it takes as
given:** the meaning of `total`. It comes from `Totals.lean`, which the contract and `Work.lean` both import, so
comparator does not judge it. Read that definition yourself, and do not edit the file. Lesson 08 ends Lab 3.
