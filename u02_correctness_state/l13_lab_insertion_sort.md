---
title: "Lab: Insertion Sort, and What It Must Do: Ordered and a Permutation"
unit: "II"
lesson: 13
type: lab
tags: [lean, insertion-sort, specification, permutation]
difficulty: intermediate
duration: "60 mins"
---

# Lab: Insertion Sort, and What It Must Do: Ordered and a Permutation

**Goal:** repair a colleague's insertion, prove two facts about every list, and judge what the lab's contract asks of a
sort and what it does not. It goes with the concept page,
[Insertion Sort, and What It Must Do: Ordered and a Permutation](l13_concept_insertion_sort.qmd).

This is the first part of Lab 6. Lesson 14's part completes the first half, and lesson 15's ends the lab.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l13_lab_insertion_sort`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: a colleague's `ins`, an `isort` that uses it, two tests, and two facts still to prove |
| `Contract.lean` | states `ins`, `isort` and four facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Impostors.lean` | `sort2`, `sort3` and `sort5`, the module of the concept page |
| `lakefile.toml` | lists the three modules, `Impostors`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and `Impostors.lean` stay as they are.

**The task.** `ins x ys` puts `x` into the list `ys`, and `isort xs` is insertion sort. The contract gives the types of
the two functions and leaves both as holes:

```{.lean .norun}
def ins (x : Nat) : List Nat → List Nat := sorry

def isort : List Nat → List Nat := sorry
```

It also asks for four facts:

| Fact | About | What it says |
|---|---|-------|
| `in_order` | the list `[4, 2, 4]` | what `isort` returns is ordered |
| `keeps` | the list `[4, 2, 4]` | what `isort` returns is a permutation of it |
| `ins_length` | every `x` and every list | an insertion returns a list with one element more |
| `isort_length` | every list | `isort` returns a list of the same length |

The first two are the two statements of [section 5 of the concept page](l13_concept_insertion_sort.qmd#c5-both), for one
list, lesson 01's. Each is a test: it speaks of one input. The other two speak of every list.

In `Work.lean`, `ins` is a colleague's and `isort` is written. The two tests are proved with `by decide`, and each of the
two facts about lengths has `sorry` as a placeholder.

Work first from your own notes and from these pages, and open a closed box after an attempt.

In the lab's folder, build:

```bash
lake build
```

The build prints 6 warnings about `sorry` in `Contract.lean`, one for each hole and each fact. Then it fails in
`Work.lean`, as planned.

When nothing is left to prove, you run `lake comparator`, which checks your file against the contract. It needs what it
needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

These are the two tests, in `Work.lean`:

```{.lean .norun}
theorem in_order : (isort [4, 2, 4]).Pairwise (· ≤ ·) := by decide

theorem keeps : (isort [4, 2, 4]).Perm [4, 2, 4] := by decide
```

Find the error in what the build printed:

~~~text
error: Work.lean:20:55: Tactic `decide` proved that the proposition
  (isort [4, 2, 4]).Perm [4, 2, 4]
is false
~~~

Read it in three parts:

- **Where.** Line 20 of `Work.lean` is `keeps`, and the numbers `20:55` point at its `decide`.
- **What `decide` did.** It did not stop half way: it computed, and the proposition is false. What this `isort` returns
  for `[4, 2, 4]` is not a permutation of it.
- **What has no error.** The line before, `in_order`, has no error: the result is ordered.

For this list, one statement holds and the other does not.

The build also warns 2 times about `sorry` in `Work.lean`, once for each placeholder. Leave them for Exercise 2.
Exercise 1 finds the result.

## Your Turn

### Exercise 1: What does it return?

This is `ins` as the colleague left it, in `Work.lean`:

```{.lean .norun}
/-- Put `x` before the first element that is not smaller than it. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else ins x ys
```

The two cases of `isort`, below it, are those of
[section 1 of the concept page](l13_concept_insertion_sort.qmd#c1-define).

**(a)** Trace `isort [4, 2, 4]` with this `ins`, on paper. The calls go down to `[]`, and three insertions come back:
write each insertion with its result.

**(b)** Which element is missing from the result, and at which insertion is it lost?

**(c)** Repair `ins`: fill in the blank.

```{.lean .norun}
  | y :: ys => if x ≤ y then x :: y :: ys else ____
```

Then run `lake build`. What is left?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The calls go down: `isort [4, 2, 4]` is `ins 4 (ins 2 (ins 4 []))`. The insertions come back from the innermost
one:

| Insertion | Result | Which case |
|---|---|-------|
| `ins 4 []` | `[4]` | the first one, for `[]` |
| `ins 2 [4]` | `[2, 4]` | 2 is at most 4: the `then` |
| `ins 4 [2, 4]` | `[4, 4]` | 4 is not at most 2: the colleague's line goes on with `ins 4 [4]` |

So this `isort [4, 2, 4]` is `[4, 4]`.

**(b)** The 2, at the third insertion, `ins 4 [2, 4]`: it is the element that the insertion went past. So the result is
ordered, and it is not a permutation of `[4, 2, 4]`. That is what the message of Step 1 said.

**(c)** The element that the insertion goes past stays in front:

```{.lean .norun}
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys
```

The build passes. The 6 warnings in `Contract.lean` stay, since its holes are still there, and it gives 2 warnings in
`Work.lean`, at `ins_length` and at `isort_length`.
::::::

### Exercise 2: One element more

**(a)** Bring the proof of `ins_length` from [section 4 of the concept page](l13_concept_insertion_sort.qmd#c4-split)
into `Work.lean`, in the place of its `sorry`: type it, do not paste it. Which step gives a goal for each branch of the
`if`?

**(b)** Do the same for `isort_length`, which
[section 4 of the concept page](l13_concept_insertion_sort.qmd#c4-length) proves next. Which step uses (a)?

**(c)** Put the colleague's line back in `ins`, for a moment, and build. Besides `keeps`, which proof fails? Which goal
is left, and in which branch? Then put your line back.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `split`, after `unfold ins`:

```{.lean .norun}
theorem ins_length (x : Nat) (xs : List Nat) :
    (ins x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold ins
    split
    · rfl
    · simp [ih]
```

**(b)** `rw [ins_length, ih]`: its first fact is (a), for the insertion of `x` into `isort xs`.

```{.lean .norun}
theorem isort_length (xs : List Nat) : (isort xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold isort
    rw [ins_length, ih]
    rfl
```

**(c)** The proof of `ins_length` fails. The build shows the goal that is left:

~~~text
case cons.isFalse
x y : Nat
ys : List Nat
ih : (ins x ys).length = ys.length + 1
h✝ : ¬x ≤ y
⊢ False
~~~

It is the second branch, with `h✝ : ¬x ≤ y` at hand. The mark `✝` says that nobody named the hypothesis, as in
[Step 1 of the lab of lesson 12](l12_lab_termination_measure.md#step-1-read-the-failure). In this branch the colleague's
list is `ins x ys`, without `y`, so the goal says that a number is itself plus 1, and `simp [ih]` turns it into `False`.

`isort_length` shows no error: it uses `ins_length` as stated, and Lean keeps a statement whose proof failed.

No test list was needed: the fact speaks of every list.
::::::

### Exercise 3: The verdict, and a rule for a test

**(a)** Run `lake build`. When no warning is left in `Work.lean`, run:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(b)** Replace `by decide` in `keeps` by one rule of `Perm`, from
[section 3 of the concept page](l13_concept_insertion_sort.qmd#c3-rules). Which list does `isort [4, 2, 4]` stand for?
Build, and run comparator again. Does comparator ask how a fact was proved?

**(c)** A classmate keeps the colleague's `ins` and changes the three statements that do not hold for it: `keeps` ends
in `.Perm [4, 4]`, and the two facts about lengths have `≤` in the place of `=`. The file builds, with no warning in
`Work.lean`. Do not make the file: predict what comparator says.

**(d)** At the end of Exercise 1 the build passed, with its warnings. Would comparator have accepted the file as it was
then?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The build gives no warning in `Work.lean`, and comparator accepts the file.

**(b)** Lean computes `isort [4, 2, 4]` to `[2, 4, 4]`, and the rule `List.Perm.swap` proves
`[2, 4, 4].Perm [4, 2, 4]`:

```{.lean .norun}
theorem keeps : (isort [4, 2, 4]).Perm [4, 2, 4] := List.Perm.swap 4 2 [4]
```

With the two values the other way around, `List.Perm.swap 2 4 [4]`, Lean refuses the line.

No: comparator's last line is the same.

**(c)** Comparator turns the file away:

~~~text
error: Challenge and solution theorem statement do not match: 'keeps'
~~~

The facts proved are not the contract's.

**(d)** No:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

A build that passes with a warning about `sorry` is not a finished file
([lesson 10](../u01_programs_proofs/l10_concept_audit_repair.qmd)).
::::::

### Exercise 4: A sort that inserts once

Keep a copy of your finished `Work.lean`, with the name `Work.mine.txt`, in the lab's folder: the build takes no file of
that name for a module.

A classmate writes `ins x xs` in the second line of `isort`:

```{.lean .norun}
  | x :: xs => ins x xs
```

The classmate also takes `ih` out of the brackets in `isort_length`, which leaves `rw [ins_length]`, and says: "One
insertion is enough: the tests pass, and comparator accepts it."

**(a)** Do both in your `Work.lean`, and build. Is the classmate right about comparator?

**(b)** Make a file `Try.lean` in the lab's folder, with first line `import Work`. Find a list of three elements for
which this `isort` and yours give different results. Ask Lean for both, with `#eval` in `Try.lean` and:

```bash
lake lean Try.lean
```

For yours, copy `Work.mine.txt` back into `Work.lean` and run the same command.

**(c)** Write, for `isort` and every list `xs`, the two statements that the contract tests on one list. Which one does
the classmate's `isort` break, and on which list?

**(d)** Does it break the other one on a list that you try? Why?

**(e)** Write a report of at most four sentences: what is proved about your `isort`, what the two tests say, and what
the contract does not ask.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Yes. The build passes, with no warning in `Work.lean`, and comparator's last line is:

~~~text
Your solution is okay!
~~~

**(b)** For example `[3, 2, 1]`:

```{.lean .norun}
import Work

#eval isort [3, 2, 1]
```

With the classmate's `isort`:

~~~text
[2, 1, 3]
~~~

With yours:

~~~text
[1, 2, 3]
~~~

Any list whose rest is not ordered will do.

**(c)** For every list `xs`:

```{.lean .norun}
(isort xs).Pairwise (· ≤ ·)
(isort xs).Perm xs
```

The classmate's `isort` breaks the first, on the list of (b): in `[3, 2, 1]`, one insertion puts 3 after the elements in
front that are smaller, and leaves the rest as it came.

**(d)** No: an insertion keeps the values, which lesson 14 proves.

**(e)** For every list, `ins` adds one element and `isort` keeps the length. For `[4, 2, 4]`, the result is ordered and
a permutation of it. The contract does not ask that of any other list.
::::::

## Summary

The colleague's `ins` lost the element that an insertion went past. For `[4, 2, 4]` the result was ordered and was not a
permutation of it, and `decide` said so of the test `keeps`. The repaired `ins` keeps that element in front.

The contract's four facts, and what each says:

| Fact | What it says | Kind |
|---|-------|---|
| `in_order` | for `[4, 2, 4]`, what `isort` returns is ordered | a test |
| `keeps` | for `[4, 2, 4]`, what `isort` returns is a permutation of it | a test |
| `ins_length` | for every `x` and every list, an insertion returns one element more | for every list |
| `isort_length` | for every list, `isort` returns a list of the same length | for every list |

Comparator answers for the contract. It turns away a file with a changed statement and a file with a `sorry`, as
Exercise 3 predicted, and it accepted the `isort` of Exercise 4, which inserts once and leaves `[3, 2, 1]` as
`[2, 1, 3]`. The two statements are tested on one list, and the two facts about every list speak of lengths.

Lesson 14 goes on with Lab 6: the proof that `isort` gives a permutation of every list.
