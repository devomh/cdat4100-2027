---
title: "Lab: simp, omega and the Missing Lemma"
unit: "I"
lesson: 9
type: lab
tags: [simp, omega, lemma, induction, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: simp, omega and the Missing Lemma

**Goal:** find the sentence that `omega` lacks, prove it as a lemma, and then prove two more facts about a coupon.
This lab goes with the concept page,
[simp, omega and the Missing Lemma](l09_concept_simp_omega.qmd).

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 1; Exercises 2 to 4 are for
afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l09_lab_simp_omega`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: three facts, the first with `omega` as its proof |
| `Contract.lean` | states the same three facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Coupons.lean` | the concept page's module; this lab uses its `total` and its `off` |
| `lakefile.toml` | lists the three modules, `Coupons`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean`, `comparator.json` or `Coupons.lean`. Your work goes in `Work.lean`.

**The task.** This is the first half of Lab 4. An order is a list of prices, and `total xs` is what the order `xs`
costs. A shop gives a coupon, `off`, which takes one dollar off each price:

```{.lean .norun}
/-- A coupon: one dollar off each price. A free product stays free. -/
def off : List Nat → List Nat
  | [] => []
  | x :: xs => (x - 1) :: off xs
```

A free product stays free, since in `Nat` `0 - 1` is 0. So `off [3, 0, 5]` is `[2, 0, 4]`. There are three facts to
prove:

| Fact | What it says |
|---|-------|
| `off_fits` | an order that fits a budget also fits it with the coupon |
| `off_most` | the coupon saves at most one dollar for each product |
| `off_not_exact` | it does not always save that much |

Work first from your own notes and from these pages, and open a closed box after an attempt.

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 3 warnings about `sorry` in `Contract.lean`, one for each hole, and 2 in `Work.lean`, one for each
proof still to write. They are expected. The build also fails, in `Work.lean`. That is planned, and Step 1 reads the
message.

The second command, `lake comparator`, waits for Exercise 3, when no proof is missing. It needs what it needed in
[the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user (not root) and the
program `bubblewrap`.

## Step 1: Read what omega could not exclude

An order fits the budget. Does it still fit with the coupon? The first fact of `Work.lean`, `off_fits`, says yes, and
leaves the proof to `omega`:

```{.lean .norun}
theorem off_fits (xs : List Nat) (budget : Nat) (h : total xs ≤ budget) :
    total (off xs) ≤ budget := by
  omega
```

These are the lines of the build that matter:

~~~text
error: Work.lean:9:2: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 0
  b ≥ 0
  a ≥ 0
  a - b ≥ 0
  a - c ≤ -1
where
 a := ↑budget
 b := ↑(total xs)
 c := ↑(total (off xs))
~~~

Read it as in [section 3 of the concept page](l09_concept_simp_omega.qmd#c3-message), from the bottom up:

- **The letters.** `a` is the budget, `b` is what the order costs, and `c` is what it costs with the coupon. The last
  two are calls, so for `omega` they are [two unknowns](l09_concept_simp_omega.qmd#c2-unknown).
- **`a - c ≤ -1`.** The budget is less than the cost with the coupon. This is the goal, supposed false.
- **`a - b ≥ 0`.** The budget is at least the cost of the order. This is the hypothesis `h`.
- **The first three lines.** Each number is at least 0, as every `Nat` is.

So this is the possibility that `omega` could not exclude: the order fits the budget, and with the coupon it does not.
For example, `a`, `b` and `c` can be 10, 10 and 12. These numbers meet all five lines, and no line has both `b` and
`c`.

Can an order do that? Exercise 1 asks you.

## Your Turn

### Exercise 1: The sentence that is missing

**(a)** Can what the message shows happen? Try an order with a free product, and one more of your own. If it can
happen, give the order. If it cannot, say in one sentence why.

**(b)** Write your sentence in Lean, as a lemma about every `xs`, above `off_fits` in `Work.lean`. The lemma does not
mention a budget. You choose its name.

**(c)** Prove the lemma by induction, with `simp`, `simp only` and `omega`. The proof in
[section 3 of the concept page](l09_concept_simp_omega.qmd#c3-lemma) has this form.

**(d)** Put the lemma at hand in the proof of `off_fits`. The statement of `off_fits` does not change. Run
`lake build` until it passes.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** No. For example, `[3, 0, 5]` costs 8, and with the coupon it costs 6. No price goes up with the coupon, so the
total does not go up.

**(b)** and **(c)** Here the lemma is called `off_le`:

```{.lean .norun}
theorem off_le (xs : List Nat) : total (off xs) ≤ total xs := by
  induction xs with
  | nil =>
    simp [off]
  | cons x xs ih =>
    simp only [off, total]
    omega
```

In the case `nil`, `off []` is `[]`, so the two sides are the same. In the case `cons`, `simp only [off, total]`
leaves this goal:

~~~text
⊢ x - 1 + total (off xs) ≤ x + total xs
~~~

The two calls that are left, `total (off xs)` and `total xs`, are the ones in `ih`, and `omega` uses `ih` to close the
goal.

**(d)** One line is new in `off_fits`:

```{.lean .norun}
theorem off_fits (xs : List Nat) (budget : Nat) (h : total xs ≤ budget) :
    total (off xs) ≤ budget := by
  have h2 := off_le xs
  omega
```

The build now passes. `Work.lean` still has 2 warnings, for the two proofs still to write.
::::::

### Exercise 2: A dollar for each product, at most

The second fact says that the coupon saves at most one dollar for each product. The number of products is `xs.length`,
from lesson 01:

```{.lean .norun}
theorem off_most (xs : List Nat) :
    total xs ≤ total (off xs) + xs.length := by
  sorry
```

**(a)** Prove it from the start, by induction. The library's `List.length_cons` says that `(x :: xs).length` is
`xs.length + 1`. Run `lake build`: one warning is left in `Work.lean`.

**(b)** In the base case, write `simp? [total]` in the place of your step, and build. Which facts did it use? What
does each one do there?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The form is that of Exercise 1, with one more name for `simp only`:

```{.lean .norun}
theorem off_most (xs : List Nat) :
    total xs ≤ total (off xs) + xs.length := by
  induction xs with
  | nil =>
    simp [total]
  | cons x xs ih =>
    simp only [off, total, List.length_cons]
    omega
```

**(b)** The build prints this suggestion (the line number depends on your file):

~~~text
info: Work.lean:24:4: Try this:
  [apply] simp only [total, List.length_nil, Nat.add_zero, Nat.zero_le]
~~~

In the base case the goal is `total [] ≤ total (off []) + [].length`.

| Fact | What it does there |
|---|-------|
| `total` | puts 0 for `total []` |
| `List.length_nil` | puts 0 for `[].length` |
| `Nat.add_zero` | takes away the `+ 0` on the right |
| `Nat.zero_le` | closes what is left, `0 ≤ total (off [])`: 0 is at most any number |

The definition of `off` is not in the list: this step did not need the value of `off []`. Now put your own step back.
::::::

### Exercise 3: One possibility, and then another

A colleague claims that the coupon saves exactly one dollar for each product. In Lean, for every `xs`:

```{.lean .norun}
total (off xs) + xs.length = total xs
```

**(a)** Use `Scratch.lean`, in the lab's folder, the file that you made for the concept page (if you have none, make
it). Keep its first line, `import Coupons`, and take out the rest. State the claim there as a theorem, `off_claim`, with
`omega` as its proof, and run:

```bash
lake lean Scratch.lean
```

What does the message suppose? Can that happen?

**(b)** Copy your `off_most`, with its proof, above `off_claim`, and put `have h2 := off_most xs` before `omega`. Run
the file again. What does the message suppose now? Find an order that does it.

**(c)** The third fact of `Work.lean` says that the claim fails:

```{.lean .norun}
theorem off_not_exact :
    ¬ ∀ xs : List Nat, total (off xs) + xs.length = total xs := by
  sorry
```

Prove it with your order, as [lesson 06 refutes a claim](l06_concept_negation_disjunction.qmd#c3-case). Run
`lake build`, now with no warning in `Work.lean`. Then run:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The message ends like this:

~~~text
  a - b - c ≥ 1
where
 a := ↑(total xs)
 b := ↑(total (off xs))
 c := ↑xs.length
~~~

It supposes that the order costs more than the other two numbers together: the cost with the coupon and the number of
products. That cannot happen, by `off_most`. This does not make the claim true: an equality can also fail on the other
side.

**(b)** Now the message ends like this:

~~~text
  a + b - c ≥ 1
where
 a := ↑(total (off xs))
 b := ↑xs.length
 c := ↑(total xs)
~~~

The letters have moved: `c` is `total xs` now, and `a` and `b` are the other two. So the message supposes that the
order costs less than the two together. The order `[0]` does that: with the coupon it costs 0, it has 1 product, and
0 + 1 is more than 0. Any order with a free product serves, because the coupon takes nothing off a free product.

**(c)** With the order `[0]`:

```{.lean .norun}
theorem off_not_exact :
    ¬ ∀ xs : List Nat, total (off xs) + xs.length = total xs := by
  intro h
  have h0 : total (off [0]) + [0].length = total [0] := h [0]
  contradiction
```

`h` is the claim for every order, and `h0` is the claim for `[0]`. The left side of `h0` computes to 1 and the right
side to 0, so `contradiction` closes the goal.
::::::

### Exercise 4: A lemma that nobody proved

Keep a copy of your finished `Work.lean`.

**(a)** Replace the proof of your lemma of Exercise 1 by `sorry`. Predict: at which theorem does the build warn, and
what does `lake comparator` say? Then run both.

**(b)** Put your proof back. A colleague has another way: no lemma, and its sentence, about this `xs`, as one more
hypothesis `h2` of `off_fits`. Try it: `omega` closes the goal. What does comparator say, and why is this not the same
as the lemma?

**(c)** Put your finished file back, and run `lake comparator` again. Its last line must be `Your solution is okay!`.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The build passes. It warns once in `Work.lean`, at the lemma, and not at `off_fits`, whose proof uses the
lemma. Comparator turns the file away, and its last line is:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

`sorryAx` is what `sorry` leaves in the place of a proof. The contract does not name your lemma, and comparator still
finds the `sorry`, because `off_fits` rests on the lemma.

**(b)** The colleague's `off_fits`:

```{.lean .norun}
theorem off_fits (xs : List Nat) (budget : Nat) (h : total xs ≤ budget)
    (h2 : total (off xs) ≤ total xs) : total (off xs) ≤ budget := by
  omega
```

The build passes here too, and with no warning in `Work.lean`. Comparator's last line is:

~~~text
error: Challenge and solution theorem statement do not match: 'off_fits'
~~~

This is another statement. It asks whoever uses it for a proof of `h2`, for their own order. The lemma gives that proof
once, for every order. A hypothesis is for what may fail, as `m ≤ n` in
[section 3 of the concept page](l09_concept_simp_omega.qmd#c3-message); `h2` cannot fail.

**(c)** Comparator accepts the file again: the lemma has its proof, and `off_fits` has its own statement.
::::::

## Summary

- **`omega` refused a true statement.** What it supposed cannot happen, but nothing at hand said so. The missing
  sentence was a lemma about `total (off xs)` and `total xs`, proved by induction.
- **A refusal can also point at a false claim.** With `off_most` at hand, what `omega` supposed of the colleague's
  claim does happen, for the order `[0]`.
- **A `sorry` in a lemma leaves unproved whatever rests on it.** The build warns only at the lemma, and comparator
  turns the file away.

You can now find a `sorry` with the build's warnings and with comparator. How to ask Lean itself what a theorem rests on
is for lesson 10, which ends Lab 4.
