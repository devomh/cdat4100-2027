---
title: "Lab: What a Proof Rests On: Audit and Repair"
unit: "I"
lesson: 10
type: lab
tags: [audit, axioms, sorry, repair, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: What a Proof Rests On: Audit and Repair

**Goal:** audit a file that a colleague left unfinished, find what each fact owes, and repair it until comparator
accepts it. This lab goes with the concept page,
[What a Proof Rests On: Audit and Repair](l10_concept_audit_repair.qmd).

The build of this lab passes from the start, and comparator still turns the file away. That is planned. In class you go
as far as Exercise 1; Exercises 2 to 4 are for afterwards.

## Setup

### Get the file and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l10_lab_audit_repair`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file** now: a colleague left it, with three facts and what their proofs use |
| `Contract.lean` | states the same three facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Payments.lean` | the definitions and facts of earlier lessons, and one new function, `restN` |
| `lakefile.toml` | lists the three modules, `Payments`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean`, `comparator.json` or `Payments.lean`. Your work goes in `Work.lean`.

**The task.** This is the second half of Lab 4. An order is a list of prices, and it is paid in two parts. Today the
customer pays the first `n` products, `firstN n xs`. Tomorrow come the others, `restN n xs`:

```{.lean .norun}
/-- The others: the list without its first `n` elements. -/
def restN : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => restN n xs
```

For the order `[3, 0, 5]` and 2, the first part is `[3, 0]` and the rest is `[5]`. The coupon `off` is the one of
[the lab of L09](l09_lab_simp_omega.md#get-the-project-and-build-it): one dollar off each price, and a free product
stays free. The contract asks for three facts:

| Fact | What it says |
|---|-------|
| `off_fits` | an order that fits a budget also fits it with the coupon |
| `rest_fits` | if an order fits a budget, what is left for tomorrow fits it too |
| `saves` | on the first `n` products, the coupon saves at most `n` dollars |

Work first from your own notes and from these pages, and open a closed box after an attempt.

In the lab's folder, build:

```bash
lake build
```

The build passes. It prints 3 warnings about `sorry` in `Contract.lean`, one for each hole, and 2 in `Work.lean`. Now
ask comparator:

```bash
lake comparator
```

It needs what it needed in [the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user
(not root) and the program `bubblewrap`. It turns the file away. Its last line is:

~~~text
error: Illegal axiom detected: 'off_most'
~~~

The build passed, so what is wrong with the file? Step 1 finds out.

## Step 1: Read the audit

`Work.lean` ends with three lines, one for each fact of the contract:

```{.lean .norun}
#print axioms off_fits
#print axioms rest_fits
#print axioms saves
```

So each build prints the audit of the three facts. Go back to what `lake build` printed, and find these lines:

~~~text
warning: Work.lean:13:8: declaration uses `sorry`
warning: Work.lean:40:8: declaration uses `sorry`
'off_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'rest_fits' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'saves' depends on axioms: [off_most, propext, sorryAx, Classical.choice, Quot.sound]
~~~

On your screen, each of the last three begins with `info: Work.lean:` and a place in the file. This page leaves that
out.

**The two warnings** name lines 13 and 40, where `two_parts` and `first_length` begin. Neither is a fact of the
contract. The warnings say which theorems hold a placeholder. They do not say which of the three facts it reaches.

**The three audits** say that. Read them name by name:

- `off_fits` is finished: its audit lists only the three standard axioms.
- `rest_fits` rests on a placeholder: `sorryAx` is in its list.
- `saves` owes two things. One is `sorryAx`. The other, `off_most`, is a name of this file.

Look for `off_most` in `Work.lean`:

```{.lean .norun}
/-- Proved in the first half of Lab 4. -/
axiom off_most (xs : List Nat) : total xs ≤ total (off xs) + xs.length
```

The line begins with `axiom`, so Lean took the statement without a proof, and no warning names it.
[Section 3 of the concept page](l10_concept_audit_repair.qmd#c3-axiom) shows why that matters.

Now comparator's error makes sense. `comparator.json` permits the three standard axioms and no other. Comparator stopped
at one name that it does not permit, `off_most`. The audit of `saves` lists every name that is not permitted: `off_most`
and `sorryAx`.

There are three debts: two placeholders and one `axiom`. Exercises 1 to 3 pay them, one each.

## Your Turn

### Exercise 1: One branch is missing

**(a)** Start from `rest_fits`. Which fact does its proof use? Add the audit of that fact at the end of `Work.lean`, and
build. Where is the `sorry`?

**(b)** What is at hand at that `sorry`, and what is the goal? Read them as in
[section 2 of the concept page](l10_concept_audit_repair.qmd#c2-goal). Before you prove the goal, try it for `x = 3`,
`xs = [0, 5]` and `n = 1`.

**(c)** Close the goal. One hint: `ih` holds for every number, and you need it for one.
[Lesson 09](l09_concept_simp_omega.qmd#to-read-later) has a proof that takes its `ih` for one number.

**(d)** Before you build, predict: which of the audits of the three facts will change, and how? Then build.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The proof of `rest_fits` uses `two_parts`. With `#print axioms two_parts` at the end of the file, the build also
prints this audit, again without its place:

~~~text
'two_parts' depends on axioms: [propext, sorryAx]
~~~

So the placeholder is there or further back. The `sorry` is in the last branch of `two_parts`, for a number `n + 1` and
an order `x :: xs`.

**(b)** At the `sorry`, Lean shows:

~~~text
case cons.succ
x : Nat
xs : List Nat
ih : ∀ (n : Nat), total (firstN n xs) + total (restN n xs) = total xs
n : Nat
⊢ total (firstN (n + 1) (x :: xs)) + total (restN (n + 1) (x :: xs)) = total (x :: xs)
~~~

`ih` says that, for every `n`, the two parts of `xs` add up to `total xs`. The goal says the same of `x :: xs` and
`n + 1`. With the values of the question, the order is `[3, 0, 5]` and the first part has 2 products. The two parts cost
3 and 5, which add up to 8, the cost of the whole order. One try is not a proof, but nothing here says that the goal is
false.

**(c)** The new branch, in the place of the `sorry`:

```{.lean .norun}
    | succ n =>
      have h := ih n
      simp only [firstN, restN, total]
      omega
```

The first line takes `ih` for the number `n`. The second takes one product off each call, and leaves this goal:

~~~text
⊢ x + total (firstN n xs) + total (restN n xs) = x + total xs
~~~

`h` has the same three calls, so `omega` closes the goal. Without the line `have h := ih n` it refuses: it does not
choose a number for `ih`.

**(d)** Only the audit of `rest_fits` changes. It loses `sorryAx`:

~~~text
'rest_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

`off_fits` was finished before. `saves` does not use `two_parts`, so it still owes its two names. One warning is left in
`Work.lean`, at `first_length`.
::::::

### Exercise 2: Before you prove it, try it

The other `sorry` is in `first_length`. The fact says "the first `n` products are `n` products", for every order and
every `n`:

```{.lean .norun}
/-- The first `n` products are `n` products. -/
theorem first_length (xs : List Nat) : ∀ n, (firstN n xs).length = n := by
  sorry
```

**(a)** Try it with `#eval`, on orders of your own. Use `Scratch.lean`, which starts with `import Payments`, in
the lab's folder, and run it with `lake lean Scratch.lean`. Can the statement be proved?

**(b)** If it cannot, correct it, so that the statement holds for every order and every `n`, and `saves` still passes
with the same steps.

**(c)** Prove your statement, by induction.

**(d)** Run `lake build`. How many warnings has `Work.lean` now? What does the audit of `saves` say?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** No. The order `[5]` has one product, and its first 2 are still `[5]`: one product, not two. Any order with fewer
than `n` products breaks the statement. An order with at least `n` products does not break it, so a few tries with long
orders show nothing wrong.

**(b)** The first `n` products are **at most** `n` products: `(firstN n xs).length ≤ n`. `saves` needs no more than
this. By `off_most`, the coupon saves at most a dollar for each product of the first part, and there are at most `n`
of them.

**(c)** The proof has the shape of `two_parts`. The statement is for every `n`, so `ih` is too, and the last branch takes
it for one number:

```{.lean .norun}
/-- The first `n` products are at most `n` products. -/
theorem first_length (xs : List Nat) : ∀ n, (firstN n xs).length ≤ n := by
  induction xs with
  | nil =>
    intro n
    cases n with
    | zero =>
      simp [firstN]
    | succ n =>
      simp [firstN]
  | cons x xs ih =>
    intro n
    cases n with
    | zero =>
      simp [firstN]
    | succ n =>
      have h := ih n
      simp only [firstN, List.length_cons]
      omega
```

**(d)** None: the warnings that are left are the 3 of `Contract.lean`. The audit of `saves` is now:

~~~text
'saves' depends on axioms: [off_most, propext, Classical.choice, Quot.sound]
~~~

`sorryAx` is gone, and `off_most` is still there.
::::::

### Exercise 3: The debt with no warning

No `sorry` is left in `Work.lean`, and the build gives no warning there.

**(a)** Is the file finished? Say it for each of the three facts, from its audit. What will comparator say? Run it.

**(b)** The colleague's note says that `off_most` was proved in the first half of Lab 4. It was: by you, in
[the lab of L09](l09_lab_simp_omega.md#exercise-2-a-dollar-for-each-product-at-most). Replace the `axiom` by the theorem,
with your proof. Why is the note not enough?

**(c)** Run `lake build`, and read the three audits. Then:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `off_fits` and `rest_fits` are finished: their audits list only standard axioms. `saves` is not, since it owes
`off_most`. So the file is not finished, and comparator's error is the one of the setup:

~~~text
error: Illegal axiom detected: 'off_most'
~~~

**(b)** In the place of the `axiom`:

```{.lean .norun}
theorem off_most (xs : List Nat) : total xs ≤ total (off xs) + xs.length := by
  induction xs with
  | nil =>
    simp [total]
  | cons x xs ih =>
    simp only [off, total, List.length_cons]
    omega
```

Your proof may have other steps. The note is not enough because Lean cannot check a note. The colleague could have
copied the statement wrong, and an `axiom` takes a false statement too. A theorem with its proof does not ask anybody to
trust the note.

**(c)** The three audits now have the same three names:

~~~text
'off_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'rest_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'saves' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Comparator accepts the file.
::::::

### Exercise 4: Another repair, and your report

Keep a copy of your finished `Work.lean`.

Another colleague made another repair. In it, `first_length` says `(firstN n xs).length ≤ xs.length`. The end of `saves`
is changed to match, with `+ xs.length` in the place of `+ n`:

```{.lean .norun}
theorem saves (xs : List Nat) (n : Nat) :
    total (firstN n xs) ≤ total (off (firstN n xs)) + xs.length := by
```

**(a)** Is that `first_length` true? Predict what the build, the audit and comparator say of that file. Then make both
changes in yours, with your proofs, and run the three.

**(b)** For the order `[3, 0, 5]` and 1, what does each version of `saves` promise?

**(c)** Put your finished file back, and run `lake comparator` again. Its last line must be the one of Exercise 3 (c).

**(d)** Write the report of Lab 4, in at most six sentences:

- what each of the three facts rests on now;
- what you replaced, and which statement you had to change, with the order that broke it;
- one thing that none of the three tools says.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It is true: the first `n` products are never more than the products of the order. The same steps prove it.

- **The build** passes, with no warning in `Work.lean`.
- **The audit** of `saves` is clean: it lists only the three standard axioms.
- **Comparator** turns the file away. Its error is:

~~~text
error: Challenge and solution theorem statement do not match: 'saves'
~~~

Nothing is owed in that file. Its `saves` is proved, but it is not the `saves` of the contract, and of the three tools
only comparator compares the two.

**(b)** The contract's version: on the first product, the coupon saves at most 1 dollar. The other version: at most 3
dollars, one for each product of the whole order. Both are true, and the contract asks for the first.

**(c)** Comparator accepts the file again.

**(d)** A possible report:

> `off_fits`, `rest_fits` and `saves` each rest on the three standard axioms, and nothing is owed. In `two_parts` I
> replaced a `sorry` by the proof of the missing branch. I had to change the statement of `first_length`: it said that
> the first `n` products are `n`, and the order `[5]`, with `n = 2`, breaks it. It now says "at most `n`", with a proof.
> I replaced the `axiom` `off_most` by the theorem that I proved in lesson 09. None of the three tools says that these
> are the three facts that the shop needs.
::::::

## Summary

What the audit says of each fact, before and after your repairs:

| Fact | At the start | At the end |
|---|----|----|
| `off_fits` | clean | clean |
| `rest_fits` | owes `sorryAx` | clean |
| `saves` | owes `off_most` and `sorryAx` | clean |

"Clean" here means that the audit lists `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms, and
nothing else.

- **The build passed from the start.** Its warnings pointed at two debts. The last debt, the `axiom`, gave no
  warning: only the audit and comparator named it.
- **The two placeholders needed different repairs.** The goal in `two_parts` could be proved, and you closed it. The
  statement of `first_length` was false, and you changed it first.
- **A clean audit is not the contract.** In Exercise 4, comparator turned away a file with no warning and a clean audit,
  because its `saves` was another statement.
- **Comparator asks for the contract's statements, with proofs that rest only on the permitted axioms, and for no
  more.** Whether those are the right facts, somebody has to judge by reading the contract.

Lab 4 ends here. Lesson 11 opens the next unit, on the correctness of algorithms.
