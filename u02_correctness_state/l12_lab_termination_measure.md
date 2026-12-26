---
title: "Lab: Calls That End: Structural Recursion and a Measure"
unit: "II"
lesson: 12
type: lab
tags: [recursion, termination, measure, contracts, comparator]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Calls That End: Structural Recursion and a Measure

**Goal:** repair a search that Lean refuses, state its measure, prove three facts about them, and find what those facts
leave out. This lab goes with the concept page,
[Calls That End: Structural Recursion and a Measure](l12_concept_termination_measure.qmd).

The build of this lab fails at the start. That is planned, and Step 1 reads the failure. In class you go as far as
Exercise 1; Exercises 2 to 4 are for afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l12_lab_termination_measure`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: a colleague's `find`, which Lean refuses; its measure and three facts are still to write |
| `Contract.lean` | states `remaining`, `find` and the three facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Stock.lean` | `lookup`, `bound_next` and `pick`, from lesson 11's `Shelves.lean` |
| `lakefile.toml` | lists the three modules, `Stock`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and `Stock.lean` stay as they are.

**The task.** This is the second half of Lab 5. A shelf is a list of units in stock, and a product is a position on it,
counted from 0. `find t xs i` looks for a product with `t` units on the shelf `xs`, from position `i` on. It gives the
position where it finds one, or `none`. `remaining xs i` is the measure of the search, stated as a function. The
contract gives the types of the two functions and leaves both as holes:

```{.lean .norun}
def remaining (xs : List Nat) (i : Nat) : Nat := sorry

def find (t : Nat) (xs : List Nat) (i : Nat) : Option Nat := sorry
```

It also asks for three facts:

| Fact | What it says |
|---|-------|
| `remaining_next` | on the shelf, the measure goes down from `i` to `i + 1` |
| `find_off` | off the shelf, the search answers `none` |
| `find_here` | if product `i` has `t` units, the search from `i` answers `some i` |

Work first from your own notes and from these pages, and open a closed box after an attempt.

In the lab's folder, build:

```bash
lake build
```

The build prints 5 warnings about `sorry` in `Contract.lean`, one for each hole. Then it fails in `Work.lean`, as
planned.

When nothing is left to prove, you run `lake comparator`, which checks your file against the contract. It needs what it
needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

This is `find` as the colleague left it, in `Work.lean`:

```{.lean .norun}
/--
The position of a product with `t` units, from position `i` on, if it finds
one.
-/
def find (t : Nat) (xs : List Nat) (i : Nat) : Option Nat :=
  if i = xs.length then none
  else if lookup xs i = some t then some i
  else find t xs (i + 1)
```

Find the error in what the build printed. It begins with these lines:

~~~text
error: Work.lean:20:4: fail to show termination for
  find
~~~

And it ends with these:

~~~text
t : Nat
xs : List Nat
i : Nat
h✝¹ : ¬i = xs.length
h✝ : ¬lookup xs i = some t
⊢ i + 1 < i
~~~

Read it in three parts:

- **No argument is taken apart.** Between the two pieces, Lean goes through the arguments. `t` and `xs` do not change
  from call to call, and `i + 1` is not a part of `i`.
- **The measure that Lean tried.** Then it tried `i` as the measure. The last line is the goal: `i + 1` would have to be
  less than `i`. That is false for every `i`.
- **What is at hand.** The two hypotheses are the two conditions that lead to the recursive call: `i` is not the length
  of the shelf, and `lookup` did not find `t` units. The mark `✝` says that nobody gave the hypothesis a name.

The message says that Lean has no proof that the calls end. It does not say whether they end, and that is the question
of Exercise 1.

The build also warns 4 times about `sorry` in `Work.lean`: once for the placeholder of `remaining`, and once for each of
the three facts. Leave them for Exercises 2 and 3.

## Your Turn

### Exercise 1: Does it end?

The shelf is `[5, 0, 8]`, and the search looks for 7.

**(a)** On paper, trace the colleague's `find` from position 0, and then from position 4. Which positions do the
recursive calls get?

**(b)** Take `xs.length - i` as the measure, and write the goal for the recursive call. Is it true at `i = 4`, with the
two conditions at hand? What has to change: the function, the measure or the proof?
([Section 2 of the concept page](l12_concept_termination_measure.qmd#c2-diagnose) has a function to compare with.)

**(c)** Repair `find` in `Work.lean`. Put these three lines in the place of the three after `:=`, and fill in the two
blanks. Leave out `lookup`.

```{.lean .norun}
  if h : ____ then
    if ____ = t then some i else find t xs (i + 1)
  else none
```

Then run `lake build`. What is left?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** From 0, the calls get 1, 2 and 3. At 3 the first condition holds, and the answer is `none`. From 4, they get 5,
6, 7 and so on: the position only goes up, so it is never 3 again.

**(b)** The goal is:

```{.lean .norun}
xs.length - (i + 1) < xs.length - i
```

At 4 both sides are 0, because a subtraction of natural numbers does not go below 0. The goal says $0 < 0$, which is
false. Both conditions hold there: 4 is not 3, and `lookup` answers `none`, not `some 7`.

The function has to change. No measure can serve: from 0 the calls end, but from 4 they go on.

**(c)** The blanks are `i < xs.length` and `pick xs i h`:

```{.lean .norun}
def find (t : Nat) (xs : List Nat) (i : Nat) : Option Nat :=
  if h : i < xs.length then
    if pick xs i h = t then some i else find t xs (i + 1)
  else none
```

The build passes. In `Work.lean`, 4 warnings are left: `remaining` and the three facts. You wrote no measure: with the
condition `i < xs.length` there, Lean finds one by itself. Exercise 2 states it.
::::::

### Exercise 2: State the measure

**(a)** Define `remaining` in `Work.lean`: put a number computed from `xs` and `i` in the place of its `sorry`. Then
give its values on `[5, 0, 8]` for `i` from 0 to 4. Use `Scratch.lean`, in the lab's folder, the file that you made for
the concept page (if you have none, make it). Take out what it has, and make `import Work` its first line. Add five
lines such as `#eval remaining [5, 0, 8] 0`, and run `lake lean Scratch.lean`.

**(b)** Prove `remaining_next`. Where do you use `h`?

**(c)** Add two lines at the end of `find`: `termination_by remaining xs i`, and a `decreasing_by` that uses your fact.
([Section 2 of the concept page](l12_concept_termination_measure.qmd#c2-write) shows where the two lines go.) Run
`lake build`.

**(d)** Which of these would also serve for `remaining`: `xs.length`, `i`, `xs.length + 5 - i`?

**(e)** A classmate's finished file defines `remaining` as 0 for every shelf and every position. It states
`remaining_next` with `≤` in the place of `<`. Its `find` has `termination_by xs.length - i` and `decreasing_by omega`.
Does the file build? What does comparator say?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The measure is the number of products from position `i` on:

```{.lean .norun}
def remaining (xs : List Nat) (i : Nat) : Nat := xs.length - i
```

Lean repeats the warnings of `Work.lean`, and then it gives the values, from position 0 to position 4:

~~~text
3
2
1
0
0
~~~

**(b)** Put the definition in the goal, and `omega` proves what is left:

```{.lean .norun}
theorem remaining_next (xs : List Nat) (i : Nat) (h : i < xs.length) :
    remaining xs (i + 1) < remaining xs i := by
  unfold remaining
  omega
```

You use `h` in `omega`, which reads the hypotheses. Without `h` the claim fails: at position 3 of
`[5, 0, 8]`, the measure is 0, and at position 4 it is 0 again.

**(c)** The goal after `decreasing_by` is what `remaining_next` says for this shelf and this position. `h` is the
condition of the first `if`:

```{.lean .norun}
termination_by remaining xs i
decreasing_by exact remaining_next xs i h
```

The build passes. In `Work.lean`, 2 warnings are left: `find_off` and `find_here`.

**(d)** Only the last one. At the recursive call `xs.length` stays as it is, and `i` goes up. `xs.length + 5 - i` goes
down at that call, and any natural number that does so serves.

**(e)** It builds, and no warning in `Work.lean` is about `sorry`. (If the file keeps the names `xs`, `i` and `h`, Lean
warns that they are not referenced. That is not an error.) The classmate's `remaining_next` is true, since 0 is at
most 0. And `find` has its own measure: it does not use the fact. The build does not compare the file with the
contract. Only comparator sees the change:

~~~text
error: Challenge and solution theorem statement do not match: 'remaining_next'
~~~
::::::

### Exercise 3: Two lines of the search

**(a)** Prove `find_off`. Which line of `find` is it about?
([Section 3 of the concept page](l12_concept_termination_measure.qmd#c3-line) proves a line of the same kind.)

**(b)** Prove `find_here`. Two conditions are at hand: `h`, that the position is on the shelf, and `e`, that its product
has `t` units.

**(c)** Run `lake build`. When no warning is left in `Work.lean`, run:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(d)** For a moment, put `sorry` after `decreasing_by`, in the place of your proof. What does the build say? And
comparator? Then put your proof back.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It is about the last line, the one after the last `else`:

```{.lean .norun}
theorem find_off (t : Nat) (xs : List Nat) (i : Nat) (h : xs.length ≤ i) :
    find t xs i = none := by
  have h2 : ¬ i < xs.length := by omega
  unfold find
  simp [h2]
```

`simp` needs the condition in the form `¬ i < xs.length`, the one that the `if` asks about. With `simp [h]` in the last
line, it does not close the goal.

**(b)** This one is about `some i`:

```{.lean .norun}
theorem find_here (t : Nat) (xs : List Nat) (i : Nat) (h : i < xs.length)
    (e : pick xs i h = t) : find t xs i = some i := by
  unfold find
  simp [h, e]
```

`h` chooses the first `then`, and `e` chooses the second.

**(c)** The build gives no warning in `Work.lean`; the 5 warnings in `Contract.lean` stay, since the holes of the
contract are still there. Comparator accepts the file.

**(d)** The build passes, with warnings about `sorry` at `find`. Comparator turns the file away:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

`find_off` and `find_here` have their proofs, and no `sorry` in them. But each fact about `find` rests on the open
proof.
::::::

### Exercise 4: A search that does not search

Keep a copy of your finished `Work.lean` before you start. In the place of `find t xs (i + 1)`, a classmate writes
`none`. They take out the two last lines of `find`, `termination_by` and `decreasing_by`, and say: "It needs no measure,
and comparator accepts it."

**(a)** Why does this `find` need no measure?

**(b)** Make the same change in `Work.lean`. Run `lake build`, then `lake comparator`, with your proofs as they are. Is
the classmate right about comparator?

**(c)** Use `Scratch.lean` again, with `import Work` as its first line. What does the classmate's `find` give for 8 on
`[5, 0, 8]`, from position 0? Put your copy back in `Work.lean`. What does yours give?

**(d)** State the fact that the contract lacks. Call it `find_next`: it says what `find` does when product `i` is on the
shelf and has another number of units. Then find a number, a shelf and a position for which the classmate's `find` breaks
it.

**(e)** With your own `find`, prove `find_next`, at the end of `Work.lean`. Then run `lake build`: no warning may be
left in `Work.lean`. Comparator does not check this for you: it accepts a file with one more theorem, even when the proof
of that theorem is `sorry`.

**(f)** Write a report of at most four sentences: what is proved, what the measure says, and one thing that the contract
does not say.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It has no recursive call, so there are no calls that have to end.

**(b)** Yes. The file builds, and comparator accepts it with the proofs unchanged:

~~~text
Your solution is okay!
~~~

`find_off` is about positions off the shelf, and `find_here` is about a product with `t` units. No fact of the contract
speaks of going on to the next position.

**(c)** The line for `Scratch.lean` is:

```{.lean .norun}
#eval find 8 [5, 0, 8] 0
```

The classmate's `find` looks at product 0, which has 5 units, and stops:

~~~text
none
~~~

Yours goes on, and finds product 2:

~~~text
some 2
~~~

**(d)** The search from `i` gives what the search from `i + 1` gives:

```{.lean .norun}
theorem find_next (t : Nat) (xs : List Nat) (i : Nat) (h : i < xs.length)
    (e : pick xs i h ≠ t) : find t xs i = find t xs (i + 1) := sorry
```

The classmate's `find` breaks it for 8, `[5, 0, 8]` and position 1. The left side, `find 8 [5, 0, 8] 1`, is `none`:
product 1 has 0 units, not 8. The right side, `find 8 [5, 0, 8] 2`, is `some 2`.

**(e)** The goal has two calls, and the one to open is the first. Here `rw [find]` does it:

```{.lean .norun}
theorem find_next (t : Nat) (xs : List Nat) (i : Nat) (h : i < xs.length)
    (e : pick xs i h ≠ t) : find t xs i = find t xs (i + 1) := by
  rw [find]
  simp [h, e]
```

With `unfold find` in its place, Lean opens both calls, and `simp [h, e]` does not close the goal.

**(f)** One possible report:

> For every number, every shelf and every start, two answers of the search are proved: `none` off the shelf, and the
> start itself when its product has `t` units. The measure says that the calls end. There are at most as many recursive
> calls as products left from the start on. The contract does not say that the search goes on to the next position, and
> it accepts a `find` that does not.
::::::

## Summary

The three facts, and what each one says:

| Fact | For which positions | What it says |
|----|-------|--------|
| `remaining_next` | every `i` on the shelf | the measure goes down from `i` to `i + 1` |
| `find_off` | every `i` off the shelf | the search answers `none` |
| `find_here` | every `i` on the shelf whose product has `t` units | the search answers `some i` |

- **The build failed because of the function.** Its condition, `i = xs.length`, stops the search at one position only.
  From a position past the end the calls go on, so no measure can serve.
- **The condition and the measure go together.** `xs.length - i` goes down while `i < xs.length`, and that is the
  condition of the repaired `find`.
- **What the contract lets through.** Comparator accepted a `find` that never looks at a second product. It has no
  recursive call, and the three facts are proved for it. Still, it answers `none` for 8 on `[5, 0, 8]`, from position 0.

Lab 5 ends here. Lesson 13 defines insertion sort.
