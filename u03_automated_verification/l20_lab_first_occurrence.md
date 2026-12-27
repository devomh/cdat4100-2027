---
title: "Lab: The First Occurrence of a Value: A Specification, and Three Ways to Check It"
unit: "III"
lesson: 20
type: lab
tags: [lean, search, specification, symbolic-exploration, induction]
difficulty: intermediate
duration: "45 mins"
---

# Lab: The First Occurrence of a Value: A Specification, and Three Ways to Check It

**Goal:** write a search that gives the first position of a target in a list, and prove the three clauses of its
specification. It goes with the concept page,
[The First Occurrence of a Value: A Specification, and Three Ways to Check It](l20_concept_first_occurrence.qmd).

This is the first half of Lab 8: the search in Lean. The second half, the same search in Dafny, comes in lesson 22, and
you hand in the lab then.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l20_lab_first_occurrence`, in `u03_automated_verification`. Open it in your editor:

| File | What it is |
|---|---------|
| `Work.lean` | **your file**: a function, a test and three facts to prove, begun by a colleague |
| `Contract.lean` | states the function, the test and the three facts; each `sorry` in it is a hole |
| `Search.lean` | gives `lookup`, `hit`, `earliest` and `missing` to the other two |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `lakefile.toml` | lists the three modules that `lake build` builds |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean` and `comparator.json` stay as they are.

**The task.** The contract leaves the function, `firstIdx`, as a hole. It asks for a test, `test_dup`, and for one fact
for each clause:

```{.lean .norun}
theorem firstIdx_hit : hit firstIdx := sorry

theorem firstIdx_earliest : earliest firstIdx := sorry

theorem firstIdx_missing : missing firstIdx := sorry
```

A colleague began `Work.lean`. It has a function, the test, and the three facts with a `sorry` each.

In the lab's folder, build:

```bash
lake build
```

The build prints 5 warnings about `sorry` in `Contract.lean`, for its five holes. In `Work.lean` it prints three, for the
proofs that are still to write, and one error. The error is planned.

When `Work.lean` has no message left, you run `lake comparator`, which checks your file against the contract. It needs
what it needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

Find the error in what the build printed:

~~~text
error: Work.lean:12:55: Tactic `decide` proved that the proposition
  firstIdx 4 [4, 2, 4] = some 0
is false
~~~

Line 12 of `Work.lean` is the test. Its list has a repeated value: 4 is at position 0 and at position 2. The test asks
for the first of the two, and the colleague's function fails it:

```{.lean .norun}
def firstIdx (t : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match firstIdx t xs with
    | some i => some (i + 1)
    | none => if x = t then some 0 else none
```

The three proofs that are still to write are about this function. So look at the function before the proofs: Exercise 1
begins with it.

## Your Turn

Do Exercises 1 and 2 in the class. Exercises 3 and 4 can wait until after it, but do them before lesson 22.

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: Repair the search

**(a)** On paper: what does the colleague's function answer in the test, and which clause does that break? Which function
of [section 1 of the concept page](l20_concept_first_occurrence.qmd#c1-weak) is it?

**(b)** For a list `x :: xs`, what must your function ask, and in which order? In `Work.lean`, write `firstIdx` again, by
cases on the list.

**(c)** On paper, list the paths of your function on `[a, b]`, with the conditions and the answer of each one. For the
path that answers `none`, ask the question of
[section 3 of the concept page](l20_concept_first_occurrence.qmd#c3-question) about `missing`. What would have to hold at
once? Can it? Answer in words, without a proof.

**(d)** Build. Then make a file `Try.lean` in the lab's folder. Its first line is `import Work`. Under it, write three
calls of `firstIdx`, each with `#eval`: a repeated target, an absent one, and the empty list. Run the file:

```bash
lake lean Try.lean
```

It repeats the warnings of `Work.lean`, and then it gives the three answers. Why run these calls before you write any
proof?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It answers `some 2`. That breaks `earliest`: position 0 holds 4 too, and it comes before position 2. The function
is `lastIdx`, under another name.

**(b)** First ask whether `x` is the target. If it is, the answer is `some 0`. If not, take the answer for the rest: plus
1 if it is a position, `none` if it is `none`.

```{.lean .norun}
def firstIdx (t : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    if x = t then some 0
    else match firstIdx t xs with
      | some i => some (i + 1)
      | none => none
```

**(c)** This function has three paths on `[a, b]`:

| Conditions | Answer |
|------|---|
| `a = t` | `some 0` |
| `¬ a = t` and `b = t` | `some 1` |
| `¬ a = t` and `¬ b = t` | `none` |

`missing` is false on the last path if some position holds the target. So three things would have to hold at once:
`¬ a = t`, `¬ b = t`, and `a = t ∨ b = t`. Nobody can meet them: the last one says that one of the other two is false.

**(d)** The build has no error now. It still prints the warnings about `sorry`: three in `Work.lean`, and the contract's.

Three possible calls:

| Call | Answer |
|------|---|
| `firstIdx 4 [4, 2, 4]` | `some 0` |
| `firstIdx 7 [4, 2, 4]` | `none` |
| `firstIdx 7 []` | `none` |

A clause that the function breaks has no proof. A run can show the mistake in a moment, before you spend time on a proof
that does not exist.
::::::

### Exercise 2: It holds the target, and none is missed

**(a)** Prove `firstIdx_hit`. In `Work.lean`, put this proof in the place of the `sorry`, and fill in its two blanks:

```{.lean .norun}
theorem firstIdx_hit : hit firstIdx := by
  intro t xs
  induction xs with
  | nil =>
    intro i h
    contradiction
  | cons x xs ih =>
    intro i h
    by_cases hx : x = t
    · simp [firstIdx, hx] at h
      rw [← h]
      simp [lookup, ____]
    · cases e : firstIdx t xs with
      | none => simp [firstIdx, hx, e] at h
      | some k =>
        simp [firstIdx, hx, e] at h
        rw [← h]
        exact ____
```

This proof is for a function that asks about `x` first. If yours has another form, begin from the proof in
[section 4 of the concept page](l20_concept_first_occurrence.qmd#c4-hit).

**(b)** Put the cursor after `simp [firstIdx, hx, e] at h` in the case `some k`. What does `h` say? Why does the same step
close the goal in the case `none`?

**(c)** Prove `firstIdx_missing`, with the same cases in the same order. Here a position `j` is given. When `x` is not the
target and the answer for the rest is `none`, go by cases on `j`.

Build. In `Work.lean`, one warning is left, for `firstIdx_earliest`.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The first blank is `hx`: the value at position 0 is `x`, and `hx` says that it is the target. The second one is
`ih k e`: the hypothesis for the rest, with the answer `k` and the proof `e` that the function gives it.

**(b)** In the case `some k`, `h` says `k + 1 = i`: the answer for the whole list is one more than the answer for the
rest. In the case `none`, `h` says that `none` is `some i`. That is false, so the case cannot happen, and the goal is
closed.

**(c)** One proof:

```{.lean .norun}
theorem firstIdx_missing : missing firstIdx := by
  intro t xs
  induction xs with
  | nil =>
    intro h j
    simp [lookup]
  | cons x xs ih =>
    intro h j
    by_cases hx : x = t
    · simp [firstIdx, hx] at h
    · cases e : firstIdx t xs with
      | some k => simp [firstIdx, hx, e] at h
      | none =>
        cases j with
        | zero => simp [lookup, hx]
        | succ m => exact ih e m
```

If `x` is the target, or the answer for the rest is `some k`, the function answers a `some`, and `h` is false. In the
case that is left:

- position 0 holds `x`, which is not the target, by `hx`;
- position `m + 1` is position `m` of the rest, and `ih e m` says that it does not hold the target.
::::::

### Exercise 3: No earlier one, and the verdict

**(a)** In [section 4 of the concept page](l20_concept_first_occurrence.qmd#c4-stops), the proof of `earliest` for
`lastIdx` stopped at the goal `¬x = t`. In a proof for your function, which hypothesis closes that goal? From which line
of `firstIdx` does it come?

**(b)** Prove `firstIdx_earliest`.

**(c)** Run `lake build` until `Work.lean` has no message. The contract keeps its 5 warnings. Then run comparator:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(d)** A classmate has kept the colleague's function. His test asks for `some 2`. His `firstIdx_earliest` ends with
these words, and he has proved it:

```{.lean .norun}
∀ j, i < j → lookup xs j ≠ some t
```

His `Work.lean` has no message. What does his statement say, in words? What will comparator do with his file?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The hypothesis is `hx : ¬x = t`. It comes from the line `if x = t then some 0`: your function goes to the rest
only when `x` is not the target. The colleague's function goes to the rest first, so its proof has no such hypothesis
there.

**(b)** One proof:

```{.lean .norun}
theorem firstIdx_earliest : earliest firstIdx := by
  intro t xs
  induction xs with
  | nil =>
    intro i h
    contradiction
  | cons x xs ih =>
    intro i h j hj
    by_cases hx : x = t
    · simp [firstIdx, hx] at h
      omega
    · cases e : firstIdx t xs with
      | none => simp [firstIdx, hx, e] at h
      | some k =>
        simp [firstIdx, hx, e] at h
        cases j with
        | zero => simp [lookup, hx]
        | succ m => exact ih k e m (by omega)
```

If `x` is the target, the answer is 0 and no position comes before it: `omega` closes the goal. If not, go by cases on
`j`:

- at position 0, `hx` closes the goal;
- at position `m + 1`, `ih k e m` does, with a proof of `m < k`, which `omega` finds.

**(d)** It says that no later position holds the target. That is the last occurrence, and his proof of it is right.

Comparator turns the file away. Two of his statements are not the contract's, those of `test_dup` and
`firstIdx_earliest`. The message names `test_dup`:

~~~text
error: Challenge and solution theorem statement do not match: 'test_dup'
~~~
::::::

### Exercise 4: A shorter contract

Answer on paper.

**(a)** To save work, somebody proposes a contract with `firstIdx_hit` and `firstIdx_missing` only. Whose function can
comparator accept then: yours, the colleague's, or both?

**(b)** Somebody else proposes the three facts, without `test_dup`. Can a wrong search be accepted now?

**(c)** Your file is accepted. A friend has the same search in Python, and says: "so mine is proved". What is proved? What
would you still do with his?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Both. The colleague's function is `lastIdx`, which meets these two clauses. The proof of `hit` is in
[section 4 of the concept page](l20_concept_first_occurrence.qmd#c4-hit), and the proof of `missing` is in
[Exercise 4 of the exercise page](l20_exercises_first_occurrence.qmd#exercise-4-intermediate). The lesson's script ran
this: with that contract, comparator accepted both functions, each one in a file with its two proofs.

**(b)** No. The three clauses leave room for one answer, as
[section 2 of the concept page](l20_concept_first_occurrence.qmd#c2-one) shows. The test is there because it fails at
once: it stopped the colleague's file while the three proofs were still a `sorry`.

**(c)** It is proved that your Lean function meets the three clauses, for every target and every list of natural numbers.
His function is another program, on Python's numbers. Test it, and give it to CrossHair: lessons 23 and 24
show how.
::::::

## Summary

When comparator accepts your file, three things are proved about your search, for every target and every list:

- **`hit`:** when it answers a position, that position holds the target;
- **`earliest`:** when it answers a position, no earlier one holds the target;
- **`missing`:** when it answers `none`, no position holds the target.

The planned failure was a test with a repeated value. It cost one line, and it showed the mistake before any proof was
written.

Keep the folder. In lesson 22 you write the search in Dafny, and hand in the two halves together.
