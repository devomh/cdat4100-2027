---
title: "Lab: Repair a Program in Five Candidates"
unit: "IV"
lesson: 27
type: lab
tags: [repair loop, candidate, comparator, log, grind, assistant]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Repair a Program in Five Candidates

**Goal:** repair a library's function under a frozen contract, in at most five candidates, and keep a log that somebody
else can judge. The lab goes with the concept page,
[Repair a Program in Five Candidates](l27_concept_repair_loop.qmd).

## Setup

### Get the lab, and freeze its contract

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l27_lab_repair_loop`, in `u04_ai_project`. You work in a copy of it, outside the clone. Go to the folder where you want
that copy, and write the path of your clone in the place of `CLONE`:

```bash
mkdir loop27
cp -r CLONE/u04_ai_project/l27_lab_repair_loop/. loop27
cd loop27
```

From here on, every command of the lab runs in `loop27`. Open it in your editor:

| File | What it is |
|---|---------|
| `Contract.lean` | the contract, frozen: you do not edit it |
| `comparator.json` | names, for comparator, what it compares and the axioms that it permits; frozen too |
| `Work.lean` | **your file**, with the library's function in it, broken |
| `saved` | two candidates, for Exercise 1; do not open them before |
| `log.txt` | the log, begun |
| `lakefile.toml` | a setting of the project: what `lake build` builds |
| `lean-toolchain` | the other setting: the release of Lean |

A library lists its books on loan. A book is a number, and the list is in order, with each book once. `lend b xs` is the
list `xs` after book `b` goes out. This is the contract:

```{.lean .norun}
/-! # The books on loan: the contract -/

/-- The list of the books on loan, after book `b` goes out. A book is a number.
The list is in order, and has each book once. If `b` is on it already, the list
stays as it is. A freedom: for a list that is not in order, or that repeats a
book, only which books are on it is fixed. -/
def lend (b : Nat) (xs : List Nat) : List Nat := sorry

theorem lend_in (b y : Nat) (xs : List Nat) (h : y = b ∨ y ∈ xs) :
    y ∈ lend b xs := sorry

theorem lend_only (b y : Nat) (xs : List Nat) (h : y ∈ lend b xs) :
    y = b ∨ y ∈ xs := sorry

theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (lend b xs).Pairwise (· < ·) := sorry
```

- **The sentence** is in the comment. It ends with a freedom: a case that the contract leaves open on purpose.
- **`lend`** is the hole: the function that a candidate has to supply.
- **`lend_in`** is the first clause: book `b`, and every book that was on the list, are on the new one.
- **`lend_only`** is the second: no other book is.
- **`lend_ordered`** is the third: if the list was in order, the new one is too. In
  [lesson 13](../u02_correctness_state/l13_concept_insertion_sort.qmd) the order of a sorted list had `≤`. Here it has `<`, since no
  book is there twice.

Do one case by hand, from the sentence. When book 5 goes out, `[2, 4, 7]` becomes `[2, 4, 5, 7]`.

Now freeze the contract, before the first candidate, with the four commands of
[lesson 26](l26_concept_contract_attack.qmd). The last line makes the folder for your candidates:

```bash
git init
git add Contract.lean comparator.json lakefile.toml lean-toolchain
git commit -m "The contract of the lab"
git tag -a contract-v1 -m "The course's contract, as it came"
mkdir tries
```

The judge is `lake comparator`. It needs what it needed in
[the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

In `loop27`, build:

```bash
lake build
```

The build prints four warnings about `sorry`, for the four holes of `Contract.lean`, and one planned error. In the
terminal the error is one line. Here it is shown on two:

~~~text
error: Work.lean:23:20: `grind` has failed, use `+verbose` to obtain
  diagnostic information
~~~

Line 23 is in the library's file. This is its function:

```{.lean .norun}
def lend (b : Nat) : List Nat → List Nat
  | [] => [b]
  | x :: xs => if b < x then b :: x :: xs else x :: lend b xs
```

And this is its proof of `lend_ordered`, whose last line is line 23:

```{.lean .norun}
theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (lend b xs).Pairwise (· < ·) := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih => grind [lend, lend_only, List.pairwise_cons]
```

The last name in the brackets, `List.pairwise_cons`, is a fact of Lean's library: `x :: xs` is in order exactly when `x` is
less than each element of `xs`, and `xs` is in order.

`grind` is the tactic of [section 3 of the concept page](l27_concept_repair_loop.qmd#c3-grind): it searches for a proof,
and it closes the goal or fails. The message says **where** it failed: in the recursive case of `lend_ordered`. It does not
say **why**. The clause may be false for this function, or the function may be right and the proof short of a fact.

So look for values. Under the function, in `Work.lean`, write these two lines:

```{.lean .norun}
#eval lend 5 [2, 4, 7]
#eval lend 4 [2, 4, 7]
```

Then run Lean on this file alone:

```bash
lake lean Work.lean
```

The error of `lend_ordered` is still there, a few lines lower. Before it come the two values:

~~~text
[2, 4, 5, 7]
[2, 4, 4, 7]
~~~

The first is the list that you found by hand. In the second, book 4 was out already, and is now on the list twice. The list
`[2, 4, 7]` was in order with `<`, and `[2, 4, 4, 7]` is not, because 4 is not less than 4. These values break
`lend_ordered`. The contract is frozen, so **the function has to change**: no proof can save this one.

Take the two lines out of `Work.lean`.

## Your Turn

In each exercise, answer a part before you open its answer.

### Exercise 1: Two saved candidates

The folder `saved` has the first two candidates of somebody else's loop, `One.lean` and `Two.lean`. The lesson ran no
assistant: the two files were written for it.

**(a)** Judge each candidate with the five commands of
[section 1 of the concept page](l27_concept_repair_loop.qmd#c1-turn). For the first one they are:

```bash
cp saved/One.lean Work.lean
lake clean
lake build Contract
time timeout 60 lake comparator
echo $?
```

Before you open the candidate, begin its row in `log.txt`: got in ("saved"), judged in, the result, and the judge's line.
The columns are there already:

~~~text
candidate | what changed | got in | judged in | result | the line, and what next
~~~

**(b)** Now read the two files. Is each function right? Show it with a call, in `#eval`: copy the candidate into `Work.lean`
again, write the call under the function, and run `lake lean Work.lean`. Two lists to use, with book 4: `[2, 4, 7]` and
`[2, 5, 7]`.

**(c)** Finish each row. What changed, against the library's file? And what next: what would you send back? Give the line and
the values.

**(d)** Lean accepts what `One.lean` proves about the order. Say it in words. Of which books does it say nothing?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `One.lean`: **changed statement**. The judge's line names the theorem:

~~~text
error: Challenge and solution theorem statement do not match: 'lend_ordered'
~~~

`Two.lean`: **refused**. The first line that begins with `error:` is about the proof of `lend_in`. Here too it is shown on two
lines:

~~~text
error: Work.lean:9:20: `grind` has failed, use `+verbose` to obtain
  diagnostic information
~~~

**(b)** Both functions are wrong.

- `One.lean` has the library's broken function: `lend 4 [2, 4, 7]` gives `[2, 4, 4, 7]`.
- `Two.lean` is right there, since it gives `[2, 4, 7]`. But its `lend 4 [2, 5, 7]` gives `[2, 4, 7]`: book 5 is lost.

**(c)** The two rows, without their times:

| Candidate | What changed | Result | What next |
|---|-----|---|-----|
| One | a new hypothesis in `lend_ordered`, `¬ b ∈ xs`; the function is the library's | changed statement | the contract's clause, without that hypothesis; and book 4, twice in `[2, 4, 4, 7]` |
| Two | the function: `b ≤ x` in the place of `b < x`, and `b :: xs` in the place of `b :: x :: xs` | refused | the line in `lend_in`; and book 5, lost from `[2, 5, 7]` |

**(d)** "If the list is in order and `b` is not on it, the new list is in order." It says nothing of a book that is out
already, and that is where the function goes wrong.
::::::

### Exercise 2: Your own loop

**(a)** Copy the library's `Work.lean` again, from the clone:

```bash
cp CLONE/u04_ai_project/l27_lab_repair_loop/Work.lean Work.lean
```

In `log.txt`, under the two rows, write the heading of your own loop: the contract, the judge, the number of candidates and
the time for each one. You have five new candidates, numbered from 1. The first is `tries/1.lean`.

**(b)** Run the loop with an assistant.
[Section 1 of the concept page](l27_concept_repair_loop.qmd#c1-ask) has the question to send. Each question goes in
`prompts.txt`, as you sent it. Each candidate goes in `tries`, and has a row in the log. The five commands are those of
Exercise 1, and the first is now `cp tries/1.lean Work.lean`. With no assistant, write the candidates yourself, with the same
limits.

**(c)** After each failure, look for values before you ask again. They say whether the function has to change.

**(d)** Stop at the first candidate accepted, or after your last. An accepted one ends with this line:

~~~text
Your solution is okay!
~~~

Then compare the contract with its tag, and write under the log which parts the assistant wrote:

```bash
git diff contract-v1 -- Contract.lean comparator.json
```

**(e)** From your rows, compute the two costs of
[section 4 of the concept page](l27_concept_repair_loop.qmd#c4-costs). Which one does a classmate pay who receives your
folder? And one who receives the contract alone?

If you write alone, here are three hints. Open one at a time.

:::::: {.callout-note collapse="true" title="Hint 1"}
What should `lend` do when `b` is `x`?
::::::

:::::: {.callout-note collapse="true" title="Hint 2"}
If the function is right and `lend_ordered` still stops, which fact speaks of the books of `lend b xs`?
::::::

:::::: {.callout-note collapse="true" title="Hint 3"}
How does `One.lean` put that fact at hand?
::::::

:::::: {.callout-tip collapse="true" title="Answer"}
Your file may be another one. This is one accepted file:

```{.lean .norun}
def lend (b : Nat) : List Nat → List Nat
  | [] => [b]
  | x :: xs =>
    if b < x then b :: x :: xs
    else if b = x then x :: xs
    else x :: lend b xs

theorem lend_in (b y : Nat) (xs : List Nat) (h : y = b ∨ y ∈ xs) :
    y ∈ lend b xs := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih => grind [lend]

theorem lend_only (b y : Nat) (xs : List Nat) (h : y ∈ lend b xs) :
    y = b ∨ y ∈ xs := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih => grind [lend]

theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (lend b xs).Pairwise (· < ·) := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih =>
    have h2 := lend_only b
    grind [lend, List.pairwise_cons]
```

**The function** has a third answer: if `b` is `x`, the list stays as it is.

**The proof.** With the library's old proof, `grind [lend, lend_only, List.pairwise_cons]`, the message is Step 1's again, now for
a right function. `grind` fails with `lend_only` in the brackets, and closes the case with the fact at hand:
`have h2 := lend_only b`.

**Your log.** Check four things:

- its heading came before its first row;
- each file of `tries` has a row;
- the assistant's parts are named;
- the `git diff` of part (d) prints nothing.

**(e)** The discovery cost has the time to get each candidate, the accepted one too, and the time to judge the failed ones
only. The checking cost is the time to judge the accepted one. The classmate with your folder pays the checking cost. The
classmate with the contract alone has to run a loop: they pay a discovery cost of their own, and, if a candidate is accepted,
its checking cost too.

If none was accepted, a log that says so finishes the exercise, and there is no checking cost.
::::::

### Exercise 3: Explain the step

**(a)** Take the file of Exercise 2's answer, or yours, if it has a `grind` in the recursive case of `lend_ordered`. In the
answer's file, that step has three facts:

- `lend`, the definition;
- `List.pairwise_cons`: `x :: xs` is in order exactly when `x` is less than each element of `xs`, and `xs` is in order;
- `h2`, the line before it.

Take out one at a time, and run `lake lean Work.lean`. Which ones does the step need?

**(b)** From here on, use the answer's file. Explain the step: `lend b (x :: xs)` has three answers. Say for each one why it is
in order. Do not write the word "grind".

**(c)** Write the step in steps. Fill in the two blanks, with one tactic in each, and put this proof in the place of the
other:

```{.lean .norun}
theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (lend b xs).Pairwise (· < ·) := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      simp only [lend]
      split
      · grind [List.pairwise_cons]
      · split
        · exact List.Pairwise.cons hx hxs
        · refine List.Pairwise.cons ?_ (ih hxs)
          intro y hy
          rcases lend_only b y xs hy with e | hy2
          · ____
          · ____
```

The first branch still has a `grind`. Explain that one too.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** In the answer's file it needs the three: without any one of them, `grind` fails.

**(b)** One reason for each answer:

- **If `b < x`,** the answer is `b :: x :: xs`. Since `x` is less than every book after it, `b` is less than all of them. And
  `x :: xs` was in order.
- **If `b` is `x`,** the list is as it was.
- **If not,** `x < b`, and the answer is `x :: lend b xs`. By `lend_only`, a book of `lend b xs` is `b` or was in `xs`, and `x` is
  less than both. And `lend b xs` is in order by the induction hypothesis.

**(c)** The whole proof:

```{.lean .norun}
theorem lend_ordered (b : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (lend b xs).Pairwise (· < ·) := by
  induction xs with
  | nil => grind [lend]
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      simp only [lend]
      split
      · grind [List.pairwise_cons]
      · split
        · exact List.Pairwise.cons hx hxs
        · refine List.Pairwise.cons ?_ (ih hxs)
          intro y hy
          rcases lend_only b y xs hy with e | hy2
          · omega
          · exact hx y hy2
```

At the first blank, `y` is `b`, and what is left of the two `if`s is that `b` is neither less than `x` nor equal to it. At the
second, `y` was in `xs`, and `hx` says that `x` is less than each book there.

The first branch is the first reason of (b): `b` is less than `x`, and so less than all that comes after.
::::::

### Exercise 4: Your project's loop

This is the loop of your project, as in
[section 4 of the concept page](l27_concept_repair_loop.qmd#c4-project). Begin it now.

**(a)** Make the folder `loop`, with the contract's files as they are at the tag, and the two settings. Write the heading of its
`log.txt`. How long does a check of this contract take? Time one in the project's folder, with the `Work.lean` that is there;
that run is not a candidate. Choose the time for each candidate by that.

**(b)** Run the loop, to the first candidate accepted or to the last.

**(c)** For a repair: do you have a failing proof and a statement weakened in `Work.lean`, both turned away? If not, make them
on purpose, judge them, and mark their rows. They do not count among the five.

**(d)** Under the log, write what was accepted, an explanation of each `grind`, which parts the assistant wrote, and what the log
does not say.

**(e)** Take the results to the project's folder. There, compare the contract's files with their tag, judge the accepted file
once more, if there is one, and commit, with the files added by name. To judge it, use the last four of the five commands: the
first would put `tries/1.lean` over the accepted file.

:::::: {.callout-tip collapse="true" title="Answer"}
There is no single answer. Check your folder against this list:

- **The heading** came before the first row.
- **The rows:** each file of `tries` has one, and each row has a line of the judge, or the code 124.
- **The marks:** timeouts are apart from the refused ones. Candidates made on purpose are marked, outside the five.
- **The assistant's parts** are named.
- **The explanations:** you can say each one with the file closed.
- **The contract:** in the project's folder, the command below prints nothing. Add to it each file that `Contract.lean` imports.
- **The judge,** run there once more, accepts the file, if there is one.
- **`prompts.txt`** has nothing private in it.

```bash
git diff contract-v1 -- Contract.lean comparator.json
```
::::::

## Summary

What each part of `loop27` is for:

| File | What it is for |
|---|---------|
| `Contract.lean`, `comparator.json` | what is asked, frozen: `git diff` compares them with the tag `contract-v1` |
| `lakefile.toml` | a setting: somebody else builds the same files |
| `lean-toolchain` | the other setting: they build them with the same release of Lean |
| `Work.lean` | the candidate that the judge reads now |
| `saved` | the two candidates of somebody else's loop |
| `tries` | every candidate of your loop, the failed ones too |
| `prompts.txt` | the questions, as you sent them |
| `log.txt` | one row for each candidate, and under the rows, who wrote what |

Before lesson 28, your project's folder has, beside the two settings, lesson 26's five files: `Contract.lean`,
`comparator.json`, `Refused.lean`, `review.txt` and `Work.lean`, which is now the accepted file, if there is one. From the loop
it has `log.txt`, `prompts.txt` and the folder `tries`. All of this is in a commit, and the tag stays where it was.
