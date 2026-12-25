---
title: "Lab: A Lean Project, and a Function Read Case by Case"
unit: "I"
lesson: 2
type: lab
tags: [lake, build, pattern matching, trace, failed test, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: A Lean Project, and a Function Read Case by Case

**Goal:** go from a failed fact to the case of a function that is wrong, repair the case, and read what fails next.
This lab goes with the concept page,
[A Lean Project, and a Function Read Case by Case](l02_concept_lean_project.qmd). This is part B of Lab 1; lesson 01
had part A.

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercise 3 is for afterwards.

## Setup

### Get the project and build it

The lab is the folder `l02_lab_lean_project`, which you got with `git pull` in
[section 2 of the concept page](l02_concept_lean_project.qmd#c2-check). Open it in your editor and read its files:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: two functions, then seven finished proofs |
| `Contract.lean` | states what is asked of you; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Sorts.lean` | the module that the concept page reads; the lab's functions do not use it |
| `lakefile.toml` | lists the three modules, `Sorts`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

As in lesson 01, you do not edit `Contract.lean` or `comparator.json`. Your work goes in `Work.lean`, in its two
functions. This is what they must do:

- `isOrdered xs` answers whether each element of `xs` is at most the next one.
- `totals t xs` gives the running totals of `xs`, starting from `t`: each element of the result is `t` plus all the
  elements of `xs` up to there.

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 9 warnings about `sorry` in `Contract.lean`, one for each hole. They are expected. The build also
fails, in `Work.lean`. That is planned, and Step 1 reads the message.

The second command, `lake comparator`, waits for Exercise 2, when the build passes. It needs what it needed in
[the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user (not root) and the
program `bubblewrap`.

## Step 1: Read the failure

These are the lines of the build that matter. Times, Lake's counters, such as `[4/13]`, and a line that starts with
`trace:` and holds your machine's own paths are left out.

~~~text
error: Work.lean:23:59: Tactic `decide` proved that the proposition
  isOrdered [1, 3, 2] = false
is false
Some required targets logged failures:
- Work
~~~

Start from the end. The list of failures has one module, `Work`. None of the three modules, `Sorts`,
`Contract` and `Work`, imports another, so `Work` held back neither of the other two: both were built. Then go to the
place that the first line gives, line 23 of `Work.lean`:

```{.lean .norun}
theorem unordered_back : isOrdered [1, 3, 2] = false := by decide
```

- **The fact** is `unordered_back`. It says that `isOrdered [1, 3, 2]` must be `false`.
- **What Lean found:** the fact is false. Lean computed `isOrdered [1, 3, 2]` and got `true`.
- **Which of the two is wrong?** The fact asks for the right thing: 3 is not at most 2, so the list is not ordered.
  The function is wrong.

The failed test also names the call that goes wrong: `isOrdered [1, 3, 2]`. That is the call to follow. The build
names no other fact: the other six hold today.

## Your Turn

### Exercise 1: Find the case and repair it

This is `isOrdered` as you got it:

```{.lean .norun}
def isOrdered : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: _ => x ≤ y
```

**(a)** On paper: which case answers for `[1, 3, 2]`, and what do `x`, `y` and `_` stand for in that call?

**(b)** The same case gives the right answer for `[2, 1, 3]` and for `[1, 2, 2, 5]`. Why?

**(c)** In `Work.lean`, change that case, and no fact, so that it also asks about the rest of the list. Run `lake build`
again and read the message: **which fact fails now?**

*Hint:* `lastOf`, in [section 4 of the concept page](l02_concept_lean_project.qmd#c4-missing), goes on with the rest
of its list.

A new case for `[1, 3, 2]` alone is no repair, though the build would pass. It is an impostor: right on the lists of
the tests, and still wrong on `[1, 4, 2]`.

::: {.callout-tip collapse="true" title="Answer"}
**(a)** The third case. `x` is 1, `y` is 3 and `_` is `[2]`: what comes after the first two elements, which
the answer does not use.

**(b)** The case looks at the first pair only. In `[2, 1, 3]` the first pair is the wrong one, so looking there is
enough. In `[1, 2, 2, 5]` the first pair is right, and the rest, which nobody looked at, is right too.

**(c)** Give the rest a name in the pattern, and ask a second question about it in the answer. This is one way to
write it, with `&&`:

```{.lean .norun}
  | x :: y :: rest => x ≤ y && isOrdered (y :: rest)
```

The build now names another fact, `totals_ordered`. Step 2 reads it.

If the build still names `isOrdered [1, 3, 2] = false`, see what the inner call gets. `isOrdered rest` loses `y`: for
`[1, 3, 2]` it asks about `[2]`, so 3 is never compared with 2.

When yours works, you may compare it with the `isOrdered` in `Candidates.lean`, in the lab of lesson 01.
:::

## Step 2: Another fact fails

After Exercise 1 the build prints this. The line number may differ in your file.

~~~text
error: Work.lean:25:69: Tactic `decide` proved that the proposition
  isOrdered (totals 0 [2, 3, 1]) = true
is false
~~~

This is the fact `totals_ordered`. It held before, and nobody touched `totals`. The fact calls two functions, one
inside the other, so either may be wrong.

First, does the fact ask for the right thing? It does. Each total adds a natural number to the one before, so running
totals never go down.

Next, look at the value in the middle. Add this as the last line of `Work.lean`, and build:

```{.lean .norun}
#eval totals 0 [2, 3, 1]
```

Lean prints the value even though the file fails. It is `[2, 3, 1]`, which is not ordered. So `isOrdered` answers
right, and `totals` is wrong.

`totals` was wrong all along. The old `isOrdered` looked at 2 and 3, the first pair, and answered `true`.
**A wrong check hid a wrong function.** Your repair did not break anything: it let the second mistake be seen.

## Your Turn Again

### Exercise 2: The function that was hidden

This is `totals` as you got it:

```{.lean .norun}
def totals (t : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (t + x) :: totals t xs
```

**(a)** Work out by hand the right value of `totals 0 [2, 3, 1]`, from what `totals` must do and not from the code.

**(b)** Now trace the same call with the code as it is, one call a line. Find the first call that is given something
wrong.

**(c)** In `Work.lean`, repair that case.

**(d)** In the place of the `#eval`, write a `#guard` that compares `totals 0 [2, 3, 1]` with your value of (a).

Then run `lake build`. When it passes, run the judge:

```bash
lake comparator
```

It prints many lines. When it accepts your work, the last one is this:

~~~text
Your solution is okay!
~~~

::: {.callout-tip collapse="true" title="Answer"}
**(a)** `[2, 5, 6]`: the totals are $0 + 2 = 2$, $2 + 3 = 5$ and $5 + 1 = 6$.

**(b)** The first call is right, and the second is not:

| Step | Expression | Why |
|--|-----|-----|
| 1 | `totals 0 [2, 3, 1]` | the call; `x` is 2 and `xs` is `[3, 1]` |
| 2 | `2 :: totals 0 [3, 1]` | the second case: $0 + 2$ goes in front, and the call goes on with `xs` |
| 3 | `2 :: 3 :: totals 0 [1]` | the second case: $0 + 3$ goes in front |
| 4 | `2 :: 3 :: 1 :: totals 0 []` | the second case: $0 + 1$ goes in front |
| 5 | `2 :: 3 :: 1 :: []` | the first case: the list is empty |

At step 2 the total so far is 2, and the call still says 0. From there on, what came before is forgotten. The last
expression is the `[2, 3, 1]` that the `#eval` printed.

**(c)** The call gets the new total:

```{.lean .norun}
  | x :: xs => (t + x) :: totals (t + x) xs
```

If the build names `totals 4 [0, 3] = [4, 7]`, look at what your call gets: `totals x xs` passes on the element, not
the total.

**(d)** The guard:

```{.lean .norun}
#guard totals 0 [2, 3, 1] == [2, 5, 6]
```

The guard matters. For this call the contract asks only that the result be ordered, and a wrong `totals` could give
another ordered list.
:::

### Exercise 3: Repeat the build and write down what failed

**(a)** Make everything again from nothing:

```bash
lake clean
lake build --no-ansi
lake comparator
```

With `--no-ansi`, Lake prints a line for each module that it builds. Which modules does the build name?

**(b)** At the top of `Work.lean`, write a comment, between `/-` and `-/`, for another person. First, what that person
needs to repeat this: the release of Lean, the commands and the last line to expect. Then, for each of the two
mistakes: the fact that failed, the case that was wrong, and why.

::: {.callout-tip collapse="true" title="Answer"}
**(a)** `Sorts`, `Contract` and `Work`, all three. After `lake clean` nothing is left of the earlier builds, so each
module is built again. In a terminal, plain `lake build` shows `Contract` only, because of its warnings.

**(b)** A model comment:

"Lean 4.37.1. `lake clean`, `lake build`, `lake comparator`; last line: 'Your solution is okay!'. First
`unordered_back` failed: the third case of `isOrdered` compared one pair and left out the rest. Then `totals_ordered`:
the second case of `totals` passed on the old total. The first mistake hid the second."
:::

## Summary

- **A failed fact names a call.** `isOrdered [1, 3, 2]` led to the third case of `isOrdered`, which looked at the
  first pair only.
- **A wrong check can hide a wrong function.** With `isOrdered` repaired, `totals_ordered` failed, and the mistake was
  in `totals`.
- **A trace finds the call.** `totals 0 [3, 1]` was given the old total.
- **A clean build** shows that the result does not rest on what an earlier build left.

**What the contract still lets through.** Its seven facts are seven tests. Comparator also accepts a file in which
`isOrdered` has a case written only for `[1, 3, 2]` and `totals` is left wrong. When it accepts your work, it has not
shown that your two functions are right on every list.
