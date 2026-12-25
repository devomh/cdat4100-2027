---
title: "Lab: Propositions as Types: Proofs of Implications and Conjunctions"
unit: "I"
lesson: 4
type: lab
tags: [proposition, proof, rfl, implication, conjunction, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: Propositions as Types: Proofs of Implications and Conjunctions

**Goal:** repair a function that passes its tests, and prove facts about it that hold for every shelf and every position.
This lab goes with the concept page,
[Propositions as Types: Proofs of Implications and Conjunctions](l04_concept_propositions_types.qmd). It is part B of
Lab 2; [the lab of L03](l03_lab_lists_options.md) has part A.

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercise 3 is for afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l04_lab_propositions_types`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: a function `lookup`, three tests of it, and five facts |
| `Contract.lean` | states what is asked of you; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Sums.lean` | the module that the concept page uses; the lab's facts do not use it |
| `lakefile.toml` | lists the three modules, `Sums`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean` or `comparator.json`. Your work goes in `Work.lean`.

**The task.** As in lesson 03, a shelf is a list of units in stock, and `lookup xs i` gives the units of product `i` of
the shelf `xs`, if there is such a product. This time a colleague wrote `lookup`. The contract has five facts about it:

- `lookup_empty`, `lookup_first` and `lookup_next` say what `lookup` is.
- `missing_next` and `missing_both` are about a product that is missing.

In `Work.lean`, three of the five facts have `sorry`: a proof still to write.

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 6 warnings about `sorry` in `Contract.lean`, one for each hole, and 3 in `Work.lean`, one for each
proof still to write. They are expected. The build also fails, in `Work.lean`. That is planned, and Step 1 reads the
message.

The second command, `lake comparator`, waits for Step 2, when the build passes. It needs what it needed in
[the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user (not root) and the
program `bubblewrap`.

## Step 1: Read the failure

These are the lines of the build that matter:

~~~text
error: Work.lean:20:0: Not a definitional equality: the left-hand side
  lookup [] i
is not definitionally equal to the right-hand side
  none
~~~

A second message, at the same line, says the same in another form, as in
[section 1 of the concept page](l04_concept_propositions_types.qmd#c1-rfl).

Line 20 of `Work.lean` is this fact:

```{.lean .norun}
theorem lookup_empty (i : Nat) : lookup [] i = none := rfl
```

It says that the empty shelf gives `none` at every position `i`. Lean computed both sides and did not bring them to the same expression. (In
lesson 03, the fact of this name spoke of position 0 alone.)

Now see the three tests above it. The build has no message about them, so they passed:

```{.lean .norun}
-- What lesson 03's contract asked of `lookup`.
#guard lookup [] 0 == none
#guard lookup [5, 0, 8] 3 == none
#guard [0, 1, 2].map (lookup [5, 0, 8]) == [some 5, some 0, some 8]
```

Two of them reach the empty shelf. The first one asks for `lookup [] 0` directly. The second one, `lookup [5, 0, 8] 3`,
goes down the shelf and ends at `lookup [] 0` too. So both reach the empty shelf at position 0, and nobody asked about
another position.

There are two possible reasons for the refusal. The function may be wrong, or the statement may be true and `rfl` not
enough to prove it, as in [section 1 of the concept page](l04_concept_propositions_types.qmd#c1-stuck). Exercise 1 finds
out.

## Your Turn

### Exercise 1: Repair lookup, and prove two facts

**(a)** Read the colleague's `lookup`. Find a position at which the empty shelf does not give `none`. Check it with
`#eval` in `Work.lean`, on a line below the three tests, and run `lake build`. Which position of the shelf `[5, 0, 8]`
shows the same mistake?

**(b)** Take out your `#eval`. Repair `lookup`, so that Lean accepts `lookup_empty` with `rfl`. Leave the fact as it is.

**(c)** Prove `lookup_first` and `lookup_next`: put a proof in the place of `sorry`. Run `lake build`, and go on until it
passes.

**(d)** Could more `#guard`s take the place of `lookup_empty`?

::: {.callout-tip collapse="true" title="Answer"}
**(a)** Any position but 0. For example, `lookup [] 1` gives `some 0`: "0 units left" of a product that does not exist.
The second case of the function, `| [], _ + 1 => some 0`, gives that answer.

On the shelf `[5, 0, 8]`, position 4 shows it, and so does each position after it. This is the trace of position 4:

| Call | Case |
|------|------|
| `lookup [5, 0, 8] 4` | the fourth |
| `lookup [0, 8] 3` | the fourth |
| `lookup [8] 2` | the fourth |
| `lookup [] 1` | the second |
| `some 0` | |

So the function is wrong, and the statement was false for it.

**(b)** Write one case for `[]`, in the place of two:

```{.lean .norun}
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookup xs n
```

Perhaps you kept the two cases and changed the second one to `| [], _ + 1 => none`. Then the function is right too, and
`rfl` is still refused. With two cases for `[]`, Lean cannot choose one for an unknown `i`, as with `firstN n []` on the
concept page.

**(c)** The proof is `rfl`, twice:

```{.lean .norun}
theorem lookup_first (x : Nat) (xs : List Nat) :
    lookup (x :: xs) 0 = some x := rfl

theorem lookup_next (x : Nat) (xs : List Nat) (i : Nat) :
    lookup (x :: xs) (i + 1) = lookup xs i := rfl
```

Each fact is one case of `lookup`, so Lean needs one step.

**(d)** No. Each `#guard` speaks only of the positions written in it. A `lookup` that goes wrong only at a later position
passes them all. The fact `lookup_empty` speaks of every position.
:::

## Step 2: Built, and not proved

After Exercise 1 the build passes. One warning is left in `Work.lean`, for `missing_both`. Ask the judge:

```bash
lake comparator
```

It turns the file away. This is its last line:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

Lean takes `sorry` as a proof of anything, so the build goes on, with a warning. Comparator does not permit it. A build
that passes with that warning has not proved the fact.

Before you write the last proof, read a finished one, `missing_next`:

```{.lean .norun}
theorem missing_next (x : Nat) (xs : List Nat) (i : Nat) :
    lookup xs i = none → lookup (x :: xs) (i + 1) = none := fun h => h
```

The statement is an implication. If product `i` is missing from `xs`, then after a new product `x` in front, product
`i + 1` is missing. The proof is a function, `fun h => h`. Read it by its types:

| Part | What it proves |
|------|------|
| `h`, what comes in | `lookup xs i = none` |
| what must go out | `lookup (x :: xs) (i + 1) = none` |

The two statements look different, and `h` serves for both. Lean takes one step in the second one, with the last case of
`lookup`: `lookup (x :: xs) (i + 1)` becomes `lookup xs i`. Then it is the same statement as the first. That step is the
one that `lookup_next` states.

## Your Turn Again

### Exercise 2: Two missing products

This is the last proof still to write:

```{.lean .norun}
theorem missing_both (x : Nat) (xs : List Nat) (i j : Nat) :
    lookup xs i = none ∧ lookup xs j = none →
      lookup (x :: xs) (i + 1) = none ∧ lookup (x :: xs) (j + 1) = none := sorry
```

It says: if products `i` and `j` are both missing from `xs`, then after a new product in front, `i + 1` and `j + 1` are
both missing.

**(a)** On paper: what comes in, and what are its two parts? What must go out?

**(b)** What does `missing_next x xs i` prove? What does it ask for next?

**(c)** Write the proof: a `fun` and a pair, with `missing_next` in each part.
[Section 3 of the concept page](l04_concept_propositions_types.qmd#c3-pair) says how to type the brackets. Run
`lake build`. When it passes with no warning in `Work.lean`, run the judge:

```bash
lake comparator
```

Its last line must be this one:

~~~text
Your solution is okay!
~~~

::: {.callout-tip collapse="true" title="Answer"}
**(a)** A proof `h` of a conjunction comes in, and it is a pair:

| Part | What it proves |
|------|------|
| `h.1` | `lookup xs i = none` |
| `h.2` | `lookup xs j = none` |

A pair must go out too: first a proof of the part about `i + 1`, then a proof of the part about `j + 1`.

**(b)** This implication:

```{.lean .norun}
lookup xs i = none → lookup (x :: xs) (i + 1) = none
```

It asks next for a proof of `lookup xs i = none`, and that is `h.1`.

**(c)** This is the proof:

```{.lean .norun}
theorem missing_both (x : Nat) (xs : List Nat) (i j : Nat) :
    lookup xs i = none ∧ lookup xs j = none →
      lookup (x :: xs) (i + 1) = none ∧ lookup (x :: xs) (j + 1) = none :=
  fun h => ⟨missing_next x xs i h.1, missing_next x xs j h.2⟩
```

Lean accepts `fun h => h` here too, for the reason of Step 2: it takes the step of `lookup` in each part. The longer
proof uses only what `missing_next` states, so it does not depend on how `lookup` is written.
:::

### Exercise 3: What each fact is for

Copy your finished `Work.lean` to a new file, `Trial.lean`, in the same folder. In the copy, take out the three
`#guard`s: this exercise is about what the five facts ask. Run the copy with this command:

```bash
lake lean Trial.lean
```

**(a)** In `Trial.lean`, put the `lookup` that always answers `none`, with one case, `| _, _ => none`. Predict for which
of the five statements Lean refuses the proof. Then run it.

**(b)** A colleague finds `lookup_first` too general, and puts this fact in its place:

```{.lean .norun}
theorem first_five : lookup [5, 0, 8] 0 = some 5 := rfl
```

Write a wrong `lookup` that meets it and the other four facts.

**(c)** What does `lookup_first 5 [0, 8]` prove?

::: {.callout-tip collapse="true" title="Answer"}
**(a)** For `lookup_first` alone. It is the one fact that asks for a value, `some x`. Of the other four, `lookup_empty`
asks for `none`, `lookup_next` says that two answers are the same, and `missing_next` and `missing_both` ask for `none`
again.

**(b)** For example, the repaired `lookup` with `some 5` in its second case:

```{.lean .norun}
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | _ :: _, 0 => some 5
  | _ :: xs, n + 1 => lookup xs n
```

With this one, every product that is on a shelf has 5 units.

**(c)** It proves `lookup [5, 0, 8] 0 = some 5`, the colleague's fact. The general fact gives the colleague's, and not
the other way round: the function of (b) meets `first_five` and does not meet `lookup_first`.
:::

## Summary

- The colleague's `lookup` passed the three tests of lesson 03, and it was wrong. Lean refused the proof of
  `lookup_empty`, a fact about every position.
- A build that passes with a `sorry` in `Work.lean` has not proved that fact. Comparator turns the file away.
- When comparator answers `Your solution is okay!`, it has established five facts about your `lookup`, as the contract
  states them.
- `lookup_empty`, `lookup_first` and `lookup_next` leave room for no other function: any function that meets these
  three facts gives the same answers as this `lookup`, on every shelf and at every position. That is proved by
  induction, the subject of lesson 08.
