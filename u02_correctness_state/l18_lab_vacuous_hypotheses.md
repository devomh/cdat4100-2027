---
title: "Lab: Hypotheses That Nobody Can Meet: Vacuous Theorems and Unreachable Branches"
unit: "II"
lesson: 18
type: lab
tags: [lean, hypotheses, vacuous-theorem, unreachable-branch, specification]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Hypotheses That Nobody Can Meet: Vacuous Theorems and Unreachable Branches

**Goal:** read a failed test beside a theorem that seems to contradict it, find out what that theorem says, and correct
the file. It goes with the concept page,
[Hypotheses That Nobody Can Meet: Vacuous Theorems and Unreachable Branches](l18_concept_vacuous_hypotheses.qmd).

Lab 7 ended in lesson 17. This lab is practice for the practical of lesson 19, on a small function, and you do not hand
it in.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l18_lab_vacuous_hypotheses`, in `u02_correctness_state`. Open it in your editor:

| File | What it is |
|---|---------|
| `Work.lean` | **your file**: a function, three theorems and a test, written by a colleague |
| `Contract.lean` | states the function, three facts about it and a test; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Counters.lean` | the counter of lesson 17, for the concept page and the exercise page; the lab does not use it |
| `lakefile.toml` | lists the three modules as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean` and `comparator.json` stay as they are.

**The rule.** A shop takes some dollars off an order:

- 15 from 100 dollars on;
- 5 from 50 dollars on, under 100;
- nothing under 50.

**The task.** The contract leaves the function, `discount`, as a hole. It asks for three facts, one for each sentence of
the rule, and for a test, `test_120`. A colleague wrote `Work.lean`: the function, the three theorems with their proofs,
and the test. Do not open `Contract.lean` yet: Exercise 2 says when.

In the lab's folder, build:

```bash
lake build
```

The build prints 5 warnings about `sorry` in `Contract.lean`, one for the hole, one for each fact and one for the test.
Then it fails in `Work.lean`, as planned, with one error.

When `Work.lean` has no message left, you run `lake comparator`, which checks your file against the contract. It needs
what it needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

Find the error in what the build printed:

~~~text
error: Work.lean:26:43: Tactic `decide` proved that the proposition
  discount 120 = 15
is false
~~~

Line 26 of `Work.lean` is the test. It asks for 15 at an order of 120 dollars, and Lean computed that this is false.

Four lines above, the same file has a theorem about large orders:

```{.lean .norun}
theorem large (t : Nat) (h1 : ¬ 50 ≤ t) (h2 : 100 ≤ t) :
    discount t = 15 := by
  simp [discount, h1, h2]
```

Its conclusion is `discount t = 15`, and it has a proof. Lean gives no message there.

These are two answers of Lean about one function. Exercise 1 starts from them.

## Your Turn

The exercises use sections 1 to 4 of the concept page. Exercise 3 can wait until after the class.

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: Two answers of Lean

**(a)** On paper: can both answers be right? What would you have to give Lean to use `large` at 120? Can you give all of
it?

**(b)** Can some other order meet the hypotheses of `large`? In `Work.lean`, under `large`, prove one of the two:

- `large_case`, that some order does;
- `large_nobody`, that none does.

Section 2 of the concept page has the form of each one:
[the proof that nobody can](l18_concept_vacuous_hypotheses.qmd#c2-nobody) and
[the witness that somebody can](l18_concept_vacuous_hypotheses.qmd#c2-witness).

**(c)** Compare the hypotheses of `large` with the conditions in the colleague's `discount`. Where does he have them
from? What does your answer to (b) say of that branch?

**(d)** Now the sentence: "15 from 100 dollars on". Write `large` again, in the place of the old one, with the hypothesis
that the sentence has and no other. Name it `h`, and give `simp [discount, h]` as the proof. Build, and read the goal
that is left. For which orders of 100 dollars or more is that goal true? What has to change: the statement, the proof,
the function or the test?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Yes, both can be right. `large 120` asks for two proofs:

- one of `100 ≤ 120`, which you can give;
- one of `¬ 50 ≤ 120`, which you cannot give, since it is false.

So `large` says nothing about an order of 120 dollars, and it does not contradict the test.

**(b)** No order meets them. Keep the hypotheses, and put `False` in the place of the conclusion:

```{.lean .norun}
theorem large_nobody (t : Nat) (h1 : ¬ 50 ≤ t) (h2 : 100 ≤ t) : False := by
  omega
```

`large` is vacuous.

**(c)** They are the conditions under which his function answers 15: the first `if` fails, and the second one holds. By
(b), no order gets there. The branch is unreachable.

**(d)** The statement has one hypothesis:

```{.lean .norun}
theorem large (t : Nat) (h : 100 ≤ t) : discount t = 15 := by
  simp [discount, h]
```

The build now has two errors in `Work.lean`: the test's, and this one, at `large`:

~~~text
unsolved goals
t : Nat
h : 100 ≤ t
⊢ t < 50
~~~

The goal is false for every order of 100 dollars or more, so no proof can close it.

The statement is the sentence of the rule. The test is right too: by the rule, an order of 120 dollars gets 15 off. The
function is wrong, and it has to change: it answers 5 for each of these orders. The vacuous theorem hid that.
::::::

### Exercise 2: The function, and the verdict

**(a)** Correct `discount`, so that each of its three answers is given to some order. Write down an order for each
answer.

**(b)** Build, and correct what the build shows, until `Work.lean` has no message. Which of the colleague's proofs had to
change, and why?

**(c)** Run comparator in the lab's folder:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

Now open `Contract.lean`, and compare its `large` with yours.

**(d)** Make a file `Try.lean` in the lab's folder, with the first line `import Work`. The theorem `medium` has two
hypotheses as well. In `Try.lean`, prove that it is not vacuous, as `medium_case`. Then run the file:

```bash
lake lean Try.lean
```

**(e)** On paper: suppose that the colleague had written the contract too, with his `large` and without the test. Predict
comparator's verdict on his file, without the test. What would that verdict say about an order of 120 dollars?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Ask for the larger amount first:

```{.lean .norun}
def discount (t : Nat) : Nat :=
  if 100 ≤ t then 15
  else if 50 ≤ t then 5
  else 0
```

For example, an order of 120 dollars gets 15, one of 70 gets 5, and one of 20 gets 0.

**(b)** With this function, only `medium`:

```{.lean .norun}
theorem medium (t : Nat) (h1 : 50 ≤ t) (h2 : t < 100) : discount t = 5 := by
  simp only [discount]
  split
  · omega
  · rfl
```

Its two goals change places. The first one is now the branch of 100 dollars or more, which `h2` excludes, and `omega`
closes it. The second one is the branch of 5, for `rfl`. The steps of `small` still serve, and the `large` of Exercise 1
now has a complete proof.

Another right function can ask for other changes, or for none.

**(c)** The two statements of `large` are the same: one hypothesis, `100 ≤ t`, and the conclusion `discount t = 15`. If
yours still has the colleague's two hypotheses, comparator does not accept it:

~~~text
error: Challenge and solution theorem statement do not match: 'large'
~~~

**(d)** Any order from 50 to 99 dollars is a witness:

```{.lean .norun}
theorem medium_case : ∃ t : Nat, 50 ≤ t ∧ t < 100 := by
  exists 70
```

`lake lean Try.lean` prints nothing: Lean accepts the file.

**(e)** Comparator accepts it. The statements are those of the contract, and the proofs are complete.

About an order of 120 dollars the verdict says nothing. That contract accepts a function that takes off 5 there, where
the rule says 15.
::::::

### Exercise 3: Three theorems about your function

Three classmates state a theorem about your `discount`. Lean accepts each one with its proof. Here `sorry` stands in the
place of the proof:

```{.lean .norun}
theorem eva (t : Nat) (h1 : t < 50) (h2 : discount t = 5) : t = 7 := sorry

theorem ivan (t : Nat) (h1 : 100 ≤ t) (h2 : t ≤ 100) : discount t = 15 := sorry

theorem rosa (h : ∀ t, discount t = 15) : discount 3 = 15 := sorry
```

**(a)** For each one, in your `Try.lean`: prove that its hypotheses can be met, or prove `False` from them. Name each
proof after the author: `eva_case` or `eva_nobody`, and so on.

**(b)** For each one whose hypotheses can be met: which orders meet them?

**(c)** Each classmate wanted to say one of the three sentences of the rule. Say which one each statement comes nearest
to, and what you would tell its author, in one sentence.

**(d)** Your three theorems are `small`, `medium` and `large`. Is there an order that none of them speaks of?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Nobody can meet Eva's hypotheses, nor Rosa's. Ivan's can be met:

```{.lean .norun}
theorem eva_nobody (t : Nat) (h1 : t < 50) (h2 : discount t = 5) : False := by
  rw [small t h1] at h2
  contradiction

theorem ivan_case : ∃ t : Nat, 100 ≤ t ∧ t ≤ 100 := by
  exists 100

theorem rosa_nobody (h : ∀ t, discount t = 15) : False := by
  have h2 := h 3
  rw [small 3 (by omega)] at h2
  contradiction
```

In `eva_nobody`, your `small` says that the discount is 0, so `h2` becomes `0 = 5`. In `rosa_nobody`, the hypothesis
speaks of an order of 3 dollars too, where the function gives 0, so `h2` becomes `0 = 15`.

`omega` alone refuses both: it does not know how `discount` is computed, and it does not try Rosa's `h` at 3 for you.
That refusal does not say that the hypotheses can be met.

**(b)** Ivan's: an order of 100 dollars, and no other.

**(c)** One reading:

- **Eva:** nothing under 50. Her `h2` contradicts that very rule, and the conclusion should be about `discount t`, not
  about `t`.
- **Ivan:** 15 from 100 dollars on. His theorem is true, and it is about one order: remove `h2`.
- **Rosa:** 15 from 100 dollars on. Her hypothesis says that every order gets 15. It should be `100 ≤ t`, and the
  conclusion should be about that `t`.

Another reading, with its reason, is right too.

**(d)** No. Every order is under 50 dollars, from 50 to 99, or of 100 or more.
::::::

## Summary

Ask three questions of a theorem, in this order:

1. What is its sentence?
2. Can its hypotheses be met, in the case that the sentence is about?
3. Is each hypothesis in the sentence?

Comparator asks none of them. It compares your statements with those of the contract, and it checks the proofs and their
axioms. The questions are for whoever writes a contract, and for whoever reads one.
