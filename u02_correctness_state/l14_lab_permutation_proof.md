---
title: "Lab: Insertion Sort Gives a Permutation: A Lemma, Then an Induction"
unit: "II"
lesson: 14
type: lab
tags: [lean, insertion-sort, permutation, induction, lemma]
difficulty: intermediate
duration: "60 mins"
---

# Lab: Insertion Sort Gives a Permutation: A Lemma, Then an Induction

**Goal:** repair a colleague's proof that insertion sort gives a permutation, prove the lemma on which it rests, and
judge what the lab's contract still lets through. It goes with the concept page,
[Insertion Sort Gives a Permutation: A Lemma, Then an Induction](l14_concept_permutation_proof.qmd).

This is the second part of Lab 6. With it the first half of the lab, the permutation proof, is complete. Lesson 15's
part ends the lab.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l14_lab_permutation_proof`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: `ins` and `isort`, a test, a colleague's proof of `isort_perm`, and two facts still to prove |
| `Contract.lean` | states `ins`, `isort` and four facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Insertion.lean` | the module of the concept page: `ins`, `isort` and `insDrop` |
| `lakefile.toml` | lists the three modules, `Insertion`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and `Insertion.lean` stay as they are. `Work.lean` does
not import `Insertion.lean`: it has its own `ins` and `isort`, written with the same cases.

**The task.** `ins x ys` puts `x` into the list `ys`, and `isort xs` is insertion sort. The contract gives the types of
the two functions and leaves both as holes:

```{.lean .norun}
def ins (x : Nat) : List Nat → List Nat := sorry

def isort : List Nat → List Nat := sorry
```

It also asks for four facts:

| Fact | About | What it says |
|---|---|-------|
| `in_order` | the list `[4, 2, 4]` | what `isort` returns is ordered: lesson 13's test |
| `ins_perm` | every `x` and every list | an insertion keeps the values: the lemma of the concept page |
| `isort_perm` | every list | `isort` returns a permutation of it: the theorem of the concept page |
| `ins_twice` | every `a`, every `b` and every list | two insertions keep the values |

In `Work.lean`, `ins` and `isort` are those of
[section 1 of lesson 13](l13_concept_insertion_sort.qmd#c1-define), and `in_order` is proved with `by decide`. The
theorem, `isort_perm`, has a colleague's proof. The other two facts, `ins_perm` and `ins_twice`, each have `sorry` as a
placeholder.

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

This is the colleague's proof of the theorem, in `Work.lean`:

```{.lean .norun}
theorem isort_perm (xs : List Nat) : (isort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    unfold isort
    have h1 : (ins x (isort xs)).Perm (x :: isort xs) := ins_perm x xs
    have h2 : (x :: isort xs).Perm (x :: xs) := List.Perm.cons x ih
    exact List.Perm.trans h1 h2
```

Find the error in what the build printed:

~~~text
error: Work.lean:27:57: Type mismatch
  ins_perm x xs
has type
  (ins x xs).Perm (x :: xs)
but is expected to have type
  (ins x (isort xs)).Perm (x :: isort xs)
~~~

Read it in three parts:

- **Where.** Line 27 of `Work.lean` is the line of `h1`, and the numbers `27:57` point at `ins_perm x xs`, the proof
  that the colleague gave for it.
- **What the proof is.** The colleague used the lemma, `ins_perm`, which is still a placeholder. Lean does not
  complain about that: it takes the lemma's statement, as in
  [section 1 of lesson 10](../u01_programs_proofs/l10_concept_audit_repair.qmd#c1-sorry). The lemma speaks of the
  list that it is given. Given `xs`, it speaks of `ins x xs`: that is the type that the proof has.
- **What was expected.** `h1` claims a fact about `ins x (isort xs)`: that is the type that Lean expected.

The two types differ in one place, the list: `xs` in one, `isort xs` in the other.

The build also warns 2 times about `sorry` in `Work.lean`, once for each placeholder. Exercise 1 repairs the line of
`h1`.

## Your Turn

### Exercise 1: Into which list?

**(a)** On paper: `isort [1, 3, 2]` ends with one insertion. Which element is inserted, and into which list? Is that
list `[3, 2]`?

**(b)** Repair the line of `h1`: fill in the blank.

```{.lean .norun}
    have h1 : (ins x (isort xs)).Perm (x :: isort xs) := ins_perm x ____
```

Then run `lake build`. What is left?

**(c)** Look at what the build reported. Is `isort_perm` finished? Make a file `Try.lean` in the lab's folder, with
these two lines:

```{.lean .norun}
import Work
#print axioms isort_perm
```

Run it:

```bash
lake lean Try.lean
```

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The element is 1, and it is inserted into `isort [3, 2]`, which is `[2, 3]`, not `[3, 2]`: `isort` runs on the
rest first, and the insertion goes into its result.

**(b)** The lemma is used at the list into which `isort` inserts, `isort xs`:

```{.lean .norun}
    have h1 : (ins x (isort xs)).Perm (x :: isort xs) := ins_perm x (isort xs)
```

The build passes. The 6 warnings in `Contract.lean` stay, since its holes are still there, and it gives 2 warnings in
`Work.lean`, at `ins_perm` and at `ins_twice`.

**(c)** No, though no warning names `isort_perm`. The last line that `lake lean Try.lean` prints is the audit:

~~~text
'isort_perm' depends on axioms: [sorryAx]
~~~

The proof of `isort_perm` has no `sorry` of its own. It uses `ins_perm`, and the placeholder of `ins_perm` reaches the
theorem that uses it, as in [section 2 of lesson 10](../u01_programs_proofs/l10_concept_audit_repair.qmd#c2-follow).
::::::

### Exercise 2: The lemma

**(a)** Bring the proof of `ins_perm` from
[section 2 of the concept page](l14_concept_permutation_proof.qmd#c2-proof) into `Work.lean`, in the place of its
`sorry`: type it, do not paste it. Then run `lake build`.

**(b)** Which step of the proof uses `ih`, the induction hypothesis, and in which branch? Why does the other branch
not use it?

**(c)** Run your `Try.lean` again. What has changed in the audit of `isort_perm`, whose proof you did not touch?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The proof of the concept page:

```{.lean .norun}
theorem ins_perm (x : Nat) (xs : List Nat) : (ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    unfold ins
    split
    · exact List.Perm.refl (x :: y :: ys)
    · have h1 : (y :: ins x ys).Perm (y :: x :: ys) := List.Perm.cons y ih
      have h2 : (y :: x :: ys).Perm (x :: y :: ys) := List.Perm.swap x y ys
      exact List.Perm.trans h1 h2
```

The build passes, and the warning at `ins_perm` is gone.

**(b)** The step `h1`, which is `List.Perm.cons y ih`, in the second branch, where `ins` calls itself on `ys`: the
goal of that branch has `ins x ys` in it, the list of which `ih` speaks. In the first branch `ins` makes no recursive
call, and both lists of the goal are the same: the rule `refl` closes it.

**(c)** `sorryAx` is gone. The audit lists no axiom, as in
[section 4 of the concept page](l14_concept_permutation_proof.qmd#c4-uses):

~~~text
'isort_perm' does not depend on any axioms
~~~

The theorem rested on the lemma. Its own proof was complete, and the audit changed when the lemma got its proof.
::::::

### Exercise 3: Two insertions, and the verdict

This is the last placeholder of `Work.lean`:

```{.lean .norun}
theorem ins_twice (a b : Nat) (xs : List Nat) :
    (ins a (ins b xs)).Perm (a :: b :: xs) := sorry
```

**(a)** Prove `ins_twice`, with two `have` and `trans`, and no induction. At which lists do you use the lemma? At
which list do your two permutations meet?

**(b)** Run `lake build`, and then:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(c)** At the end of Exercise 1 the build passed, with its warnings. Would comparator have accepted the file as it
was then?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Two permutations, joined by `trans`:

```{.lean .norun}
theorem ins_twice (a b : Nat) (xs : List Nat) :
    (ins a (ins b xs)).Perm (a :: b :: xs) := by
  have h1 : (ins a (ins b xs)).Perm (a :: ins b xs) := ins_perm a (ins b xs)
  have h2 : (a :: ins b xs).Perm (a :: b :: xs) :=
    List.Perm.cons a (ins_perm b xs)
  exact List.Perm.trans h1 h2
```

`h1` is the lemma at `a` and `ins b xs`. `h2` is `List.Perm.cons a` of the lemma at `b` and `xs`. The two permutations
meet at `a :: ins b xs`.

**(b)** The build gives no warning in `Work.lean`, and comparator accepts the file.

**(c)** No. Comparator's last line for that file is:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

To see it, put `sorry` back as the proof of `ins_twice` and run comparator; then bring your proof back. A build that
passes with a warning about `sorry` is not a finished file (lesson 10).
::::::

### Exercise 4: Two classmates' files

Keep a copy of your finished `Work.lean`, with the name `Work.mine.txt`, in the lab's folder. Two classmates each
change one function of the finished file.

**Ana** writes `ins` in one case:

```{.lean .norun}
def ins (x : Nat) : List Nat → List Nat
  | ys => x :: ys
```

She proves `ins_perm` with one rule, and says: "the lemma asks only for the values".

**Luis** writes this second case in `isort`:

```{.lean .norun}
  | x :: xs => ins x xs
```

It is lesson 13's sort that inserts once, of
[the lab of L13](l13_lab_insertion_sort.md#exercise-4-a-sort-that-inserts-once). He says: "now the contract speaks of
every list, and will turn it away".

**(a)** Predict what each `isort` returns for `[3, 2, 1]`.

**(b)** On paper, Ana's file. (To see it run, make it after (d), and restore yours again.) Which rule proves her
`ins_perm`? Which fact fails in her build, and why? She changes the statement of that fact so that her build passes:
what does comparator say?

**(c)** Make Luis's file and build: one proof fails. Is the fact false for this `isort`, or does the proof have to
change? Decide, with values or with a proof. If you write a proof, does it need `ih`?

**(d)** If your file builds, run `lake comparator`. Is Luis right? Check (a) for his `isort` in your `Try.lean`, with
`#eval`. Then copy `Work.mine.txt` back into `Work.lean`.

**(e)** Write a report, of at most four sentences: what is proved of your `isort`, why Luis's file gets its verdict,
and which statement would change it.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Ana's `isort` returns `[3, 2, 1]`, the list as it came. Luis's returns `[2, 1, 3]`.

**(b)** The rule `refl`, as `List.Perm.refl (x :: xs)`: her `ins x xs` is `x :: xs`, the same list.

The fact that fails is `in_order`: her `isort` leaves `[4, 2, 4]` as it came, which is not ordered.

With `[2, 4, 4]` as the list of `in_order`, her build passes, and comparator's last line is:

~~~text
error: Challenge and solution theorem statement do not match: 'in_order'
~~~

The fact that she proved is not the contract's.

**(c)** The proof has to change. The proof that fails is that of `isort_perm`. The build's error is an
"Application type mismatch" at `h1`: `h1` starts at `ins x (isort xs)`, and the goal does not. Lean prints the list
that the goal starts at as a `match` on `x :: xs`, whose second case is `ins x xs`. The old proof does not fit the new
function; the fact is not false. It is true of this `isort`: its second case returns `ins x xs`, which the lemma says
is a permutation of `x :: xs`.

```{.lean .norun}
theorem isort_perm (xs : List Nat) : (isort xs).Perm xs := by
  cases xs with
  | nil => exact List.Perm.refl []
  | cons x xs => exact ins_perm x xs
```

It needs no `ih`: this `isort` does not call itself, so its proof needs no claim for the rest.

**(d)** No, Luis is not right. The build passes, and comparator's last line is:

~~~text
Your solution is okay!
~~~

In `Try.lean`, `#eval isort [3, 2, 1]` prints `[2, 1, 3]`, which is not ordered.

**(e)** Your `isort` returns a permutation of every list. Luis's `isort` meets the four facts: it gives a permutation
too, and `[4, 2, 4]` comes out ordered. The statement `(isort xs).Pairwise (· ≤ ·)`, for every list, would turn it
away. That is lesson 15's.
::::::

## Summary

The contract's four facts, and what each one says:

| Fact | What it says |
|---|-------|
| `in_order` | `isort [4, 2, 4]` is ordered: a test, about one list |
| `ins_perm` | `ins x xs` is a permutation of `x :: xs`, for every `x` and every list: an insertion keeps the values |
| `isort_perm` | `isort xs` is a permutation of `xs`, for every list |
| `ins_twice` | `ins a (ins b xs)` is a permutation of `a :: b :: xs`, for every `a`, every `b` and every list |

- **The failure was a list.** The colleague used the lemma at `xs`, and the insertion goes into `isort xs`. The
  message showed both types, and the repair was to use the lemma at the list that the goal names.
- **A placeholder reaches the theorem.** While `ins_perm` was a `sorry`, the audit of `isort_perm` listed `sorryAx`,
  and comparator refused the file, although the build passed.
- **What the four facts let through:** a sort that inserts once. Luis's `isort` gives a permutation of every list, and
  the one list of the test comes out ordered. Of the four facts, only the test says that a result is ordered.

The first half of Lab 6, the permutation proof, is complete. Lesson 15 goes on with Lab 6: the result is ordered, for
every list.
