---
title: "Lab: Insertion Sort Is Correct: A Supplied Lemma, the Order, and One Theorem"
unit: "II"
lesson: 15
type: lab
tags: [lean, insertion-sort, order, correctness, lemma]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Insertion Sort Is Correct: A Supplied Lemma, the Order, and One Theorem

**Goal:** finish a colleague's proof that insertion sort gives an ordered list, prove the correctness theorem, and
judge a theorem that has one hypothesis more. It goes with the concept page,
[Insertion Sort Is Correct: A Supplied Lemma, the Order, and One Theorem](l15_concept_sort_correctness.qmd).

This is the last part of Lab 6. With it the lab is complete.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l15_lab_sort_correctness`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: `isort`, the proof of `isort_perm`, a colleague's proof of `isort_ordered`, and a placeholder, `isort_correct` |
| `Lemmas.lean` | supplies `ins`, lesson 14's lemma `ins_perm` and the supplied lemma `ins_ordered`, all proved |
| `Contract.lean` | states `isort` and three facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `lakefile.toml` | lists the three modules, `Lemmas`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and `Lemmas.lean` stay as they are. `Work.lean` imports
`Lemmas.lean`, so you can use both lemmas in it.

**The task.** The contract gives the type of `isort` and leaves the function as a hole:

```{.lean .norun}
def isort : List Nat → List Nat := sorry
```

It also asks for three facts, each about every list `xs`:

| Fact | What it says |
|---|-------|
| `isort_perm` | `isort xs` is a permutation of `xs`: lesson 14's theorem |
| `isort_ordered` | `isort xs` is ordered |
| `isort_correct` | both: `isort xs` is ordered, and it is a permutation of `xs` |

In `Work.lean`, `isort` and the proof of `isort_perm` are those of
[section 3 of lesson 14](l14_concept_permutation_proof.qmd#c3-proof). The proof of `isort_ordered` is a colleague's.
The last fact, `isort_correct`, has `sorry` as a placeholder.

Work first from your own notes and from these pages, and open a closed box after an attempt.

In the lab's folder, build:

```bash
lake build
```

The build prints 4 warnings about `sorry` in `Contract.lean`, one for the hole and one for each fact. Then it fails in
`Work.lean`, as planned.

When nothing is left to prove, you run `lake comparator`, which checks your file against the contract. It needs what it
needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

This is the colleague's proof of the order, in `Work.lean`:

```{.lean .norun}
theorem isort_ordered (xs : List Nat) : (isort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    unfold isort
    apply ins_ordered
```

Find the error in what the build printed:

~~~text
error: Work.lean:26:17: unsolved goals
case cons
x : Nat
xs : List Nat
ih : List.Pairwise (fun x1 x2 => x1 ≤ x2) (isort xs)
⊢ List.Pairwise (fun x1 x2 => x1 ≤ x2) (isort xs)
~~~

Read it in three parts:

- **Where.** Line 26 of `Work.lean` is the line of the case `cons`. No step of the case is wrong: the case ends with a
  goal still open.
- **What the last step did.** Before `apply ins_ordered`, the goal was that `ins x (isort xs)` is ordered. The
  supplied lemma gives that, and it asks for a proof of its hypothesis. So `apply` turned the goal into what the lemma
  asks for, as in [section 2 of the concept page](l15_concept_sort_correctness.qmd#c2-proof).
- **What is left.** The line of `⊢` is that goal: `isort xs` is ordered. The colleague stopped there.

The build also gives 1 warning about `sorry` in `Work.lean`, at the placeholder, `isort_correct`. Exercise 1 closes the
open goal.

## Your Turn

### Exercise 1: Who gives the proof?

**(a)** On paper: `isort [2, 5, 4]` ends with one insertion. Which element is inserted, and into which list? The lemma
is used at that list: is it ordered? Is `[5, 4]`?

**(b)** Close the open goal with one more line, after `apply ins_ordered`. Then run `lake build`. What is left?

**(c)** Write the two lines as one: fill in the blank, and build again.

```{.lean .norun}
    exact ins_ordered x (isort xs) ____
```

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The element is 2, and it is inserted into `isort [5, 4]`, which is `[4, 5]`. That list is ordered. `[5, 4]` is
not: at `[5, 4]` nobody can give the proof that the lemma asks for, so the colleague could not use the lemma at `xs`.

**(b)** The induction hypothesis is a proof of that goal:

```{.lean .norun}
    apply ins_ordered
    exact ih
```

The build passes. What is left is `isort_correct`: its placeholder gives the one warning in `Work.lean`. The 4 warnings
in `Contract.lean` stay, since its holes are still there.

**(c)** The blank is `ih`:

```{.lean .norun}
    exact ins_ordered x (isort xs) ih
```

The third argument is the proof that the lemma asks for: that `isort xs` is ordered. The build passes again, with the
same warnings.
::::::

### Exercise 2: The correctness theorem, and the verdict

This is the placeholder of `Work.lean`:

```{.lean .norun}
theorem isort_correct (xs : List Nat) :
    (isort xs).Pairwise (· ≤ ·) ∧ (isort xs).Perm xs := sorry
```

**(a)** Prove `isort_correct` as a term: a pair. Which theorem goes first, and why?

**(b)** Prove it again in steps, starting with `refine ⟨?_, ?_⟩`. How many goals does that line leave, and which is the
first? Keep the proof that you prefer.

**(c)** Make a file `Try.lean` in the lab's folder, with these two lines:

```{.lean .norun}
import Work
#print axioms isort_correct
```

Run it:

```bash
lake lean Try.lean
```

Is the theorem finished? Audit `isort_perm` and `ins_ordered` too: where do the names come from?

**(d)** Run `lake build`, and then:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(e)** At the end of Exercise 1 the build passed, with one warning in `Work.lean`. Would comparator have accepted the
file as it was then?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The order goes first, as in the statement: the first part of a pair proves the left side of the `∧`.

```{.lean .norun}
theorem isort_correct (xs : List Nat) :
    (isort xs).Pairwise (· ≤ ·) ∧ (isort xs).Perm xs :=
  ⟨isort_ordered xs, isort_perm xs⟩
```

**(b)** It leaves two goals, one for each `?_`. The first is the order:

```{.lean .norun}
theorem isort_correct (xs : List Nat) :
    (isort xs).Pairwise (· ≤ ·) ∧ (isort xs).Perm xs := by
  refine ⟨?_, ?_⟩
  · exact isort_ordered xs
  · exact isort_perm xs
```

[Section 3 of the concept page](l15_concept_sort_correctness.qmd#c3-pair) builds the same pair.

**(c)** The three audits:

~~~text
'isort_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'isort_perm' does not depend on any axioms
'ins_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The theorem is finished: the three names are the standard axioms, those of
[section 1 of lesson 10](../u01_programs_proofs/l10_concept_audit_repair.qmd#c1-standard). They come with the supplied
lemma, `ins_ordered`, through `isort_ordered`. The permutation, `isort_perm`, rests on none.

**(e)** No. Comparator's last line for that file is:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

To see it, put `sorry` back as the proof of `isort_correct` and run `lake comparator`. Then restore your proof.
::::::

### Exercise 3: One hypothesis more

Work on paper and in your `Try.lean`. Your `Work.lean` stays as it is.

Luis changes one line of `isort`:

```{.lean .norun}
  | x :: xs => ins x xs
```

It is lesson 14's sort that inserts once, of
[the lab of L14](l14_lab_permutation_proof.md#exercise-4-two-classmates-files). His build fails at two proofs. He
replaces the proof of `isort_perm`; its statement stays. His proof of `isort_ordered` still stops. He gets his build to
pass, with no warning in his `Work.lean`, by adding a hypothesis, `(h : xs.Pairwise (· ≤ ·))`, to the statements of
`isort_ordered` and `isort_correct`, and proving them anew.

**(a)** Predict what his `isort` returns for `[5, 4, 2]`. Check it: in `Try.lean`, define his function with the name
`once`, and use `#eval`.

**(b)** Is `(once xs).Pairwise (· ≤ ·)` true for every `xs`? Prove your answer in `Try.lean`. In his first proof of
the order, after `unfold isort` and `apply ins_ordered`, which goal was left, and why did `ih` not close it?

**(c)** Is his new `isort_ordered` true? What does it say about `[5, 4, 2]`? Name a function of
[lesson 13](l13_concept_insertion_sort.qmd#c5-each) that does not sort and meets both of his new statements.

**(d)** Predict comparator's verdict on his file.

**(e)** Write a report, at most three sentences: what is proved of your `isort`, what Luis's theorem says, and what the
contract leaves open.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It returns `[4, 2, 5]`: the 5 goes into `[4, 2]`, which nobody sorted. In `Try.lean`:

```{.lean .norun}
def once : List Nat → List Nat
  | [] => []
  | x :: xs => ins x xs

#eval once [5, 4, 2]
```

**(b)** No. The list of (a) shows it:

```{.lean .norun}
theorem once_fails : ¬ (once [5, 4, 2]).Pairwise (· ≤ ·) := by decide
```

The goal left was that `xs` is ordered. His function inserts into `xs`, so the lemma is used at `xs`, and that is what
it asks for. His `ih` says that `isort xs` is ordered, which is about another list.

**(c)** It is true. If `x :: xs` is ordered, then `xs` is ordered, and from that the lemma gives that `ins x xs` is
ordered. About `[5, 4, 2]` it says nothing: that list is not ordered, so nobody can give the proof that the theorem
asks for.

`sort5`, which returns its list as it came, meets both of his new statements: an ordered list stays ordered, and every
list is a permutation of itself. `sort2` and `sort3` meet his `isort_ordered` only.

**(d)** Comparator refuses it:

~~~text
error: Challenge and solution theorem statement do not match: 'isort_ordered'
~~~

The fact that he proved is not the contract's. This is what comparator prints for such a file; you do not run it here,
since your `Work.lean` stays as it is.

**(e)** For example:

- Your `isort` returns an ordered permutation of every list.
- Luis's theorem speaks only of lists that are ordered already.
- The contract leaves open how the function works, and not what it returns: a function that meets both statements
  returns what your `isort` returns.

That such a function returns what your `isort` returns is proved in
[To read later, on the concept page](l15_concept_sort_correctness.qmd#to-read-later).
::::::

## Summary

The contract's three facts, and what each one says:

| Fact | What it says |
|---|-------|
| `isort_perm` | `isort xs` is a permutation of `xs`, for every list: no value is lost and none is added |
| `isort_ordered` | `isort xs` is ordered, for every list |
| `isort_correct` | the two together, for every list: `isort` is a sort |

- **The failure was a proof that nobody gave.** `apply ins_ordered` left what the lemma asks for as an open goal, and
  the induction hypothesis closed it.
- **A hypothesis more is another theorem.** Luis's `isort_ordered` is true, and it says nothing about a list that is
  not ordered. Comparator compares the statements, and refuses his file.
- **What the three facts let through:** no function that returns another list than your `isort` does. A function that
  works in another way can still meet them.

Lab 6 is complete: insertion sort gives an ordered permutation of every list.
