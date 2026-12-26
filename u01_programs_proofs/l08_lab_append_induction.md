---
title: "Lab: Cases and Induction: A Claim About Every List"
unit: "I"
lesson: 8
type: lab
tags: [cases, induction, induction-hypothesis, append, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: Cases and Induction: A Claim About Every List

**Goal:** repair a colleague's proof about two orders joined, then write two more proofs about what orders cost.
This lab goes with the concept page,
[Cases and Induction: A Claim About Every List](l08_concept_append_induction.qmd).

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercises 3 and 4 are for
afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l08_lab_append_induction`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: three facts, the first with a colleague's proof |
| `Contract.lean` | states the same three facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Joined.lean` | the concept page's module; this lab uses its `total`, `total_empty` and `total_next` |
| `lakefile.toml` | lists the three modules, `Joined`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean`, `comparator.json` or `Joined.lean`. Your work goes in `Work.lean`.

**The task.** This is the second half of Lab 3. An order is a list of prices, `total xs` is what the order `xs` costs,
and `xs ++ ys` is two orders joined. There are three facts:

- `total_append` has a colleague's proof, which stops. You repair it.
- `total_swap` and `only_total` have `sorry`. You prove them.

Work first from your own notes and from these pages, and open a closed box after an attempt.

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 3 warnings about `sorry` in `Contract.lean`, one for each hole, and 2 in `Work.lean`, one for each
proof still to write. They are expected. The build also fails, in `Work.lean`. That is planned, and Step 1 reads the
message.

The second command, `lake comparator`, waits for Exercise 3, when no proof is missing. It needs what it needed in
[the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user (not root) and the
program `bubblewrap`.

## Step 1: Read the open goal

A shop joins two orders into one. Does the joined order cost what the two cost apart? The first fact of `Work.lean`,
`total_append`, says yes, for any two orders. A colleague tried to prove it by cases on the first order:

```{.lean .norun}
theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  cases xs with
  | nil =>
    rw [List.nil_append]
    rw [total_empty]
    rw [Nat.zero_add]
  | cons x xs =>
    rw [List.cons_append]
    rw [total_next]
    rw [total_next]
    rw [Nat.add_assoc]
```

`List.nil_append` and `List.cons_append` are in
[section 2 of the concept page](l08_concept_append_induction.qmd#c2-append), and `total_next` is lesson 04's fact. The
other three state this:

| Fact | What it states |
|---|---|
| `total_empty` | `total [] = 0` |
| `Nat.zero_add` | `0 + n = n` |
| `Nat.add_assoc` | `n + m + k = n + (m + k)` |

These are the lines of the build that matter:

~~~text
error: Work.lean:14:14: unsolved goals
case cons
ys : List Nat
x : Nat
xs : List Nat
⊢ x + total (xs ++ ys) = x + (total xs + total ys)
~~~

Read the message against the proof:

- **Where.** `case cons` is the name of the goal, and line 14 is where its branch begins. The branch `nil` has no
  error. In the branch `cons`, Lean refused none of the four steps: the proof is not finished.
- **What is at hand.** Three things: the order `ys`, the price `x`, and `xs`, which is now the rest of the first
  order. There is no hypothesis: nothing says anything about them.
- **What is left to prove.** The line after `⊢`.

What is missing? Exercise 1 asks you.

## Your Turn

### Exercise 1: Two orders joined

**(a)** Say the open goal in words. Which claim about `xs` would close it?

**(b)** Repair the proof in `Work.lean`, with the statement unchanged. Few words change, and one step is new. Run
`lake build` until it passes.

**(c)** Explain your proof. Write one sentence for each case: what it says, of which orders, and what it uses.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The price `x`, and the rest joined with `ys`, cost the same as `x`, and the rest and `ys` apart. The two sides
differ only after `x +`. The claim for `xs`, the rest, closes it: `total (xs ++ ys) = total xs + total ys`.

**(b)** `induction` takes the place of `cases`, the branch `cons` gets one more name, `ih`, and the new step is the
last one, `rw [ih]`:

```{.lean .norun}
theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    rw [total_empty]
    rw [Nat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append]
    rw [total_next]
    rw [total_next]
    rw [Nat.add_assoc]
    rw [ih]
```

The build now passes. `Work.lean` still has 2 warnings, for the two proofs still to write.

**(c)** *Base case:* an empty order joined with `ys` is `ys`, and the empty one costs 0, so the claim holds for `[]`;
this case uses no hypothesis. *Recursive case:* if the claim holds for the rest of the first order, it holds with one
more product in front; this case uses `ih`, the claim for `xs`.

The form is in [section 3 of the concept page](l08_concept_append_induction.qmd#c3-induction).
::::::

### Exercise 2: In the other order

`total_swap` says that two orders joined cost the same, whichever goes first:

```{.lean .norun}
theorem total_swap (xs ys : List Nat) :
    total (xs ++ ys) = total (ys ++ xs) := by
  sorry
```

**(a)** Is the claim true because `xs ++ ys` and `ys ++ xs` are the same list? Try two short lists with `#eval`. Do it
in a file `Scratch.lean`, in the lab's folder, with `import Joined` as its first line, and run it:

```bash
lake lean Scratch.lean
```

**(b)** Does `total_swap` need an induction? Which of your facts speaks of the total of two orders joined?

**(c)** Write the proof in the place of `sorry`. The library's `Nat.add_comm n m` says `n + m = m + n`. Run
`lake build`. One warning is left in `Work.lean`.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** No. `[1] ++ [2]` is `[1, 2]`, and `[2] ++ [1]` is `[2, 1]`. These two lists differ, and their totals do not.

**(b)** No. `total_append` speaks of that total, and it holds for any two lists: for `xs` and `ys`, and also for `ys`
and `xs`. The induction is already done, inside `total_append`. See
[section 3 of the concept page](l08_concept_append_induction.qmd#c3-fact).

**(c)** Two rewrites with `total_append`, one for each side, and one with `Nat.add_comm`:

```{.lean .norun}
theorem total_swap (xs ys : List Nat) :
    total (xs ++ ys) = total (ys ++ xs) := by
  rw [total_append]
  rw [total_append]
  rw [Nat.add_comm]
```

After the first two, the goal is `total xs + total ys = total ys + total xs`. The third exchanges the two numbers on
the left. Then both sides are the same, and `rw` closes the goal.
::::::

### Exercise 3: Only one function

In `only_total`, `f` is any function that meets two facts. `h0` says what `f` gives for the empty list, and `h` says
what it gives with one more number in front. The claim is that `f` is `total`, on every list:

```{.lean .norun}
theorem only_total (f : List Nat → Nat) (h0 : f [] = 0)
    (h : ∀ x xs, f (x :: xs) = x + f xs) :
    ∀ xs, f xs = total xs := by
  sorry
```

**(a)** On paper: what is `f [4, 7]`? Use only the two facts.

**(b)** Write the proof. This time no step is there. You can use `h` with `rw`. Run `lake build`, now with no warning
in `Work.lean`. Then:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

**(c)** A colleague thinks that `h` is enough. Read `f xs` as `total xs + 5`. Does this function meet `h`? Does it
meet `h0`? On which lists is it wrong?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** By `h`, it is `4 + f [7]`. By `h` again, it is `4 + (7 + f [])`. By `h0`, `f []` is 0, so `f [4, 7]` is 11.

**(b)** The claim is about every list, so take one in, and go by induction on it:

```{.lean .norun}
theorem only_total (f : List Nat → Nat) (h0 : f [] = 0)
    (h : ∀ x xs, f (x :: xs) = x + f xs) :
    ∀ xs, f xs = total xs := by
  intro xs
  induction xs with
  | nil =>
    exact h0
  | cons x xs ih =>
    rw [h]
    rw [ih]
    rfl
```

- **Base case.** The goal is `f [] = total []`, and `total []` computes to 0. So `h0` is the proof.
- **Recursive case.** On the left, `rw [h]` gives `x + f xs`, and `rw [ih]` gives `x + total xs`. That is what
  `total (x :: xs)` computes to, so `rfl` closes the goal.

**(c)** It meets `h`: both sides are 5 more than they are for `total`. It does not meet `h0`, because it gives 5 for
the empty list. It is wrong on every list, always by 5.

In lesson 01, a test suite always let some wrong function through. So does `h` alone. The two facts together let none
through: that is what you proved.
::::::

### Exercise 4: Only the small case is missing

Keep a copy of your finished `Work.lean`.

**(a)** In the base case of `total_append`, put one `sorry` in the place of its three steps. Predict what `lake build`
says, and what `lake comparator` says. Then run both.

**(b)** The colleague says: "Only `[]` is missing. For every other list it is proved." To judge this, look at another
claim, which adds a fee of 1 when two orders are joined. Put it in `Scratch.lean`, after `import Joined` and in the
place of what you had there:

```{.lean .norun}
theorem with_fee (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys + 1 := by
  induction xs with
  | nil =>
    sorry
  | cons x xs ih =>
    rw [List.cons_append]
    rw [total_next]
    rw [total_next]
    rw [ih]
    rw [← Nat.add_assoc]
    rw [← Nat.add_assoc]
```

Run `lake lean Scratch.lean`. What does Lean say of the recursive case? For which orders is the claim true? What do
you answer to the colleague?

**(c)** Put your finished file back, and run `lake comparator` again. Its last line must be `Your solution is okay!`.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The build passes, with a warning in `Work.lean`, for `total_append`. Comparator turns the file away, and its
last line is:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

Lean takes `sorry` as a proof, with a warning. Comparator does not permit it.

**(b)** Lean accepts the recursive case: its one message is the warning about `sorry`. Yet the claim is true for no two
orders. `total_append`, once finished, says that there is no 1 to add.

So a recursive case that uses `ih` whatever the rest is, as this one does, does not by itself establish the claim for
any list, `[]` or another. It only takes the claim from the rest to the whole. For an order of one product the rest is
`[]`, the case that is missing. The recursive case of `total_append` uses `ih` in the same way. This is the answer to
the colleague: without its base case, that proof establishes the claim for no list. See
[section 3 of the concept page](l08_concept_append_induction.qmd#c3-both).
::::::

## Summary

- The colleague's proof of a true fact stopped, because `cases` does not give the claim for the rest. `induction`
  leaves the same goal with one more thing at hand, `ih`, and `ih` closes it.
- `total_swap` needed no induction of its own. You used `total_append` twice, once for each side.
- Two facts, one for the empty list and one for one more number in front, leave only one function: `total`.
- With a `sorry` in the base case, the build passed with a warning, and comparator turned the file away.

**What comparator established:** `Work.lean` proves three facts, as `Contract.lean` states them. The third,
`only_total`, leaves one function, the sum, so a `total` that computes anything else could not meet the contract.
**What it does not say:** that the sum of the prices is what you mean by the cost of an order. That stays yours to
judge. Lab 3 ends here.
