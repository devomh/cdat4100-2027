---
title: "Lab: A Search Loop in Dafny: Its Invariant and Its Measure"
unit: "III"
lesson: 22
type: lab
tags: [dafny, loop, loop-invariant, decreases, linear-search]
difficulty: intermediate
duration: "45 mins"
---

# Lab: A Search Loop in Dafny: Its Invariant and Its Measure

**Goal:** write the invariants and the measures with which Dafny proves two search loops; and judge what the two halves
of Lab 8, in Lean and in Dafny, prove. It goes with the concept page,
[A Search Loop in Dafny: Its Invariant and Its Measure](l22_concept_loop_invariant.qmd).

## Setup

### Get the lab and verify it

This is the second half of Lab 8: the search of [lesson 20's lab](l20_lab_first_occurrence.md), now in Dafny.

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l22_lab_loop_invariant`, in `u03_automated_verification`. Today's work is in that folder, and not in your `dafny22`.
This lab does not use `lake`.

Open the folder in your editor. As in [lesson 21's lab](l21_lab_dafny_conditions.md), it has two files:

- `Contract.dfy` says what your work must supply. You do not edit it.
- `Work.dfy` is yours. It arrives with a colleague's draft.

**The contract** names two methods, `FirstIdx` and `LastIdx`. This is the first one:

```{.dafny .norun}
  // The first position of the list s that holds t, or -1.
  method FirstIdx(t: nat, s: seq<nat>) returns (r: int)
    ensures -1 <= r < |s|
    ensures r >= 0 ==> s[r] == t
    ensures r >= 0 ==> forall j :: 0 <= j < r ==> s[j] != t
    ensures r == -1 ==> forall j :: 0 <= j < |s| ==> s[j] != t
```

These are the four clauses of
[section 3 of lesson 21](l21_concept_dafny_conditions.qmd#c3-clauses): the range clause, `hit`, `earliest` and
`missing`. There, a precondition asked for a list of two elements. Here there is no precondition: the list can have any
length.

`LastIdx` answers the last position that holds the target, or -1. Its clauses are the same but for the third one, which
speaks of the positions after `r`: none of them holds the target.

**The draft** has a loop for `FirstIdx`. For `LastIdx` it has only `return -1;`, and you write that method in
[Exercise 3](#exercise-3-from-the-other-end). In a terminal in the lab's folder, run:

```bash
dafny verify Work.dfy
```

It ends with three errors. Two are about the loop of `FirstIdx`, and they are the planned failure. The other one is
about `LastIdx`.

When the file verifies, `dafny audit Work.dfy` lists what it assumes without a proof.

## Step 1: Read the failure

This is the colleague's `FirstIdx`:

```{.dafny .norun}
  method FirstIdx(t: nat, s: seq<nat>) returns (r: int) {
    var i := 0;
    while i < |s|
      invariant 0 <= i <= |s|
    {
      if s[i] == t { return i; }
      i := i + 1;
    }
    return -1;
  }
```

**Run it first.** Make a file `Try.dfy` in the lab's folder, with three searches. `Work.FirstIdx` is the method `FirstIdx`
of the module `Work`:

```{.dafny .norun filename="Try.dfy"}
include "Work.dfy"

method Main()
{
  var a := Work.FirstIdx(4, [4, 2, 4]);
  var b := Work.FirstIdx(8, [5, 0, 8]);
  var c := Work.FirstIdx(7, []);
  print a, " ", b, " ", c, "\n";
}
```

```bash
dafny run --target py Try.dfy
```

~~~text
Dafny program verifier finished with 1 verified, 0 errors
0 2 -1
~~~

The three answers are right. The program runs although `Work.dfy` has errors: the "0 errors" of this output is about
`Try.dfy` only. The command leaves a folder, `Try-py`, which is not part of the lab.

**Now read the errors.** These are lines of what `dafny verify Work.dfy` printed, with `...` in the place of the lines
left out:

~~~text
Work.dfy(9,21): Error: a postcondition could not be proved on this return path
...
Work.dfy(12,4): Error: a postcondition could not be proved on this return path
~~~

The numbers are those of `Work.dfy`, not of the fragment above. Take the first error:

- **The place:** `return i;`, inside the loop.
- **The clause:** it is in the lines left out, in your terminal. It is `earliest`: no position before `r` holds the
  target.
- **At hand:** the range invariant, `0 <= i <= |s|`; the condition of the loop, `i < |s|`; the condition of the `if`,
  `s[i] == t`; and `r == i`, from the `return`.
- **A state that breaks it:** the list `[4, 2, 4]`, target 4, with `i` 2. It meets all that is at hand, and position 0
  holds a 4 too.
- **Does a run reach that state?** No. The run for 4 in `[4, 2, 4]` answers 0 in its first turn.

So nothing here speaks against the loop. What is said of it is too little: the range invariant tells where `i` can be,
and nothing about the positions that the loop has already looked at.

The second error, at `return -1;`, is part of Exercise 1.

## Your Turn

Do Exercises 1 and 2 in the class. Exercises 3 and 4 can wait until after it, but do them before lesson 23.

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: The part already looked at

**(a)** Trace the loop of `FirstIdx` for 8 in `[5, 0, 8]`. Give `i` each time the condition is asked, and what is known
then of the positions before `i`.

**(b)** Write that as a second loop invariant, under the first one. Take its form from `missing`, the clause about the
answer -1. Then verify. How many errors are left, and of which method?

**(c)** For each error that went away, write the condition: what is at hand, and what must follow. Why does it follow
now?

**(d)** Explain your invariant to somebody who has not seen Dafny, in three sentences: why it holds on entry, why a turn
keeps it, and what it gives in the end. Keep the three sentences: they are handed in.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The condition is asked three times:

| `i` | What is known of the positions before `i` |
|-----|-------------------------------------------|
| 0 | nothing: there are none |
| 1 | position 0 does not hold 8 |
| 2 | positions 0 and 1 do not hold 8 |

In the turn that starts with `i` 2, the loop answers 2.

**(b)** This is the prefix invariant:

```{.dafny .norun}
      invariant forall j :: 0 <= j < i ==> s[j] != t
```

One error is left, and it is of `LastIdx`.

**(c)** At `return i;`:

- At hand: the prefix invariant, and `r == i`.
- Must follow: no position before `r` holds `t`.
- It is the invariant, with `r` in the place of `i`.

At `return -1;`:

- At hand: the two invariants, and `i >= |s|`, because the loop has ended.
- Must follow: no position of the list holds `t`.
- The range invariant gives `i <= |s|`, so `i == |s|`. With `|s|` in the place of `i`, the prefix invariant is the
  clause.

**(d)** For example: "Before the first turn nothing has been looked at, so there is nothing to check. A turn that does
not answer has seen that position `i` does not hold the target, and it adds that position to the part looked at. If the
loop ends, that part is the whole list; if the loop answers, that part is all that comes before the answer."
::::::

### Exercise 2: The search ends

**(a)** Write the measure of the loop, with `decreases`, under the invariants, and verify. What are its values at the
start of each turn, for 8 in `[5, 0, 8]`? And for 7, which is absent? What is it, for 7, after the last turn?

**(b)** In [Exercise 2 of lesson 12's lab](../u02_correctness_state/l12_lab_termination_measure.md#exercise-2-state-the-measure),
the measure of `find` was `remaining xs i`, and you proved `remaining_next`: with `i < xs.length` at hand, the measure is
less for `i + 1`. Who proves that here? And where does it find `i < |s|`?

**(c)** A classmate writes `decreases 3 - i`, "since our shelves have three products". Dafny says that the measure "must
be bounded below by 0 at end of loop iteration". Give a list, a target and a state that show the problem. Does a run
reach that state? What has to change?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The measure is the number of positions that are left:

```{.dafny .norun}
      decreases |s| - i
```

For 8, its values are 3, 2 and 1. For 7 they are 3, 2 and 1 too, and after the last turn it is 0.

**(b)** The solver proves it. `i < |s|` is the condition of the loop, which is at hand in each turn.

**(c)** For example, 7 in `[1, 1, 1, 1, 1]`, in the turn that starts with `i` 4. Dafny checks at the end of the turn, but
the value that must not be negative is the one from the turn's start. With `i` 4, `3 - i` is -1. With `i` 3 it is 0,
which is accepted.

A run reaches `i` 4: the one for this list and this target does. The loop does what it should, and it ends. It is the
measure that changes: it has to speak of the length of this list, as `|s| - i` does.
::::::

### Exercise 3: From the other end

`LastIdx` answers the last position that holds the target. Search from the right: the first one that you find is the
answer. `i` starts at `|s|`, and each turn first takes 1 from it.

**(a)** On paper: each time the condition is asked, which part of the list has been looked at? What is known of that
part?

**(b)** Write the loop, its two loop invariants and its measure, until `dafny verify Work.dfy` has 0 errors. Then run:

```bash
dafny audit Work.dfy
```

What is its first line? Add a search with `LastIdx` to the `Main` of `Try.dfy`, for 4 in `[4, 2, 4]`, and run it.

**(c)** A classmate starts the loop with `var i := |s| - 1;`, "since the last position is `|s| - 1`". The rest is as yours.
Make that change in your file, and verify. Two conditions fail. For each one: which condition is it? Give a state that
breaks it. Does a run reach that state?

Then: what does the classmate's method answer for 4 in `[4]`? What is at fault? Put `|s|` back when you finish.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The positions from `i` on have been looked at, and none of them holds the target.

**(b)** The method:

```{.dafny .norun}
  method LastIdx(t: nat, s: seq<nat>) returns (r: int) {
    var i := |s|;
    while i > 0
      invariant 0 <= i <= |s|
      invariant forall j :: i <= j < |s| ==> s[j] != t
      decreases i
    {
      i := i - 1;
      if s[i] == t { return i; }
    }
    return -1;
  }
```

The measure is `i` itself. `dafny audit Work.dfy` prints this, and its first line says 0 findings:

~~~text
Dafny auditor completed with 0 findings

Dafny program verifier did not attempt verification
~~~

`Try.dfy` prints 2 for the new search.

**(c)** Both conditions are "on entry":

- **The range invariant.** With the empty list, `i` starts at -1.
- **The other invariant.** For 4 in `[4]`, `i` starts at 0. Position 0 holds 4, and nobody has looked at it.

Runs reach both states, because they are first states. The run for 4 in `[4]` makes no turn, and it answers -1, which is
wrong. The loop is at fault: the place where it starts.
::::::

### Exercise 4: Two halves of a lab

This exercise is the second part of the goal: to judge what the two halves of Lab 8 prove. It needs your finished
`Work.dfy`.

**(a)** Add this method to `Try.dfy`, after `Main`, and run `dafny verify Try.dfy`:

```{.dafny .norun}
method Caller()
{
  var s := [4, 2, 4];
  var r := Work.FirstIdx(4, s);
  assert r == 0;
}
```

Dafny could not prove the `assert`. Is it true, by the clauses alone? What would you add or change, so that Dafny proves
it?

**(b)** A classmate's `FirstIdx` goes through the whole list and keeps, in `r`, the last position that holds the target.
Her invariants are true, and Dafny proved them. Which clause of the contract fails? Give a list and a target that show
it. What is at fault? And in
[section 4 of lesson 20](l20_concept_first_occurrence.qmd#c4-stops), at which clause did the proof about `lastIdx` stop?

**(c)** Another classmate found no invariant for `FirstIdx`. He wrote this as the first line of its body, and the rest of
the file is finished:

```{.dafny .norun}
    assume {:axiom} false;
```

What does each of the two commands, `dafny verify Work.dfy` and `dafny audit Work.dfy`, say of his file? Why?

**(d)** "Comparator accepted my Lean file, so the Dafny half was only practice: its loop was already proved." Judge that
sentence.

Then suppose that both halves are accepted: your Lean file, by comparator, and your `Work.dfy`, by the two commands. What
do you know of the two answers for 6 in a list that you have not seen? What did no tool check?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It is true. Position 0 holds 4, so -1 breaks `missing` and 2 breaks `earliest`. Position 1 holds 2, so 1 breaks
`hit`. By the range clause, only 0 is left. What is missing is a hint, as in
[section 4 of lesson 21](l21_concept_dafny_conditions.qmd#c4-hint). Write it on the line before the `assert`:

```{.dafny .norun}
  assert s[0] == 4;
```

**(b)** `earliest` fails. For 4 in `[4, 2, 4]` she answers 2, and position 0 holds 4 too. The loop is at fault: what its
invariants say is true, and it is not what was asked. In lesson 20 the proof stopped at `earliest` too.

**(c)** `dafny verify` says 0 errors. With `false` at hand everything follows, as in
[section 2 of lesson 18](../u02_correctness_state/l18_concept_vacuous_hypotheses.qmd#c2-nobody). `dafny audit` gives one
finding, the `assume`: it is there without a proof.

**(d)** It does not follow. The Lean proof is about `firstIdx`, which is another program. `FirstIdx` could have been
wrong, as the one in (b) is.

With both halves accepted, the two answers are the same one: `some i` in Lean and `i` in Dafny, or `none` and -1. The
clauses leave room for one answer only, as you saw in
[section 2 of lesson 20](l20_concept_first_occurrence.qmd#c2-one).

No tool checked that the Dafny clauses are a right translation of the Lean ones. And no tool checked that the clauses say
what was asked.
::::::

## Summary

You took a loop that was right, and that Dafny could not prove, and you wrote what was missing: what the loop has found
so far. Then you wrote the whole of a second search, which goes from the other end of the list: its loop, its invariants
and its measure.

Lab 8 is complete. This is what you hand in:

- the folder of [lesson 20's lab](l20_lab_first_occurrence.md), `l20_lab_first_occurrence`, with the verdict of
  comparator;
- the folder of this lab, `l22_lab_loop_invariant`, with what `dafny verify Work.dfy` and `dafny audit Work.dfy` say;
- your three sentences of [Exercise 1](#exercise-1-the-part-already-looked-at), part (d): the invariant, explained in
  words.
