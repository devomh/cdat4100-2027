---
title: "Lab: Functions on Lists, and Values That May Be Missing"
unit: "I"
lesson: 3
type: lab
tags: [recursion, base case, Option, match, failed test, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: Functions on Lists, and Values That May Be Missing

**Goal:** write a function that looks up a value which may be missing, use its answers in a second function, and see
what a contract does not ask. This lab goes with the concept page,
[Functions on Lists, and Values That May Be Missing](l03_concept_lists_options.qmd). It is part A of Lab 2; lesson 04
has part B.

The lab begins with a build that fails, on purpose. In class you go as far as Exercise 2; Exercise 3 is for afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in [section 1 of lesson 01](l01_concept_wrong_sort.qmd#c1-eval). It brings
the folder `l03_lab_lists_options`. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: two functions that always answer `none`, then five finished proofs |
| `Contract.lean` | states what is asked of you; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Inputs.lean` | the module that the concept page uses; the lab's functions do not use it |
| `lakefile.toml` | lists the three modules, `Inputs`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You do not edit `Contract.lean` or `comparator.json`. Your work goes in `Work.lean`.

**The task.** A shelf is a list of units in stock. The shelf `[5, 0, 8]` says that product 0 has 5 units, product 1 has
0 and product 2 has 8. There is no product 3. You will write two functions:

- `lookup xs i` gives the units of product `i` on the shelf `xs`, if there is such a product.
- `addTwo xs i j` gives the units of products `i` and `j` together, if both exist.

So `some 0` means "0 units left", and `none` means "no such product".

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 7 warnings about `sorry` in `Contract.lean`, one for each hole. They are expected. The build also
fails, in `Work.lean`. That is planned, and Step 1 reads the message.

The second command, `lake comparator`, waits for Step 2, when the build passes. It needs what it needed in
[the lab of L01](l01_lab_wrong_sort.md#get-the-project-and-build-it): Linux, an ordinary user (not root) and the
program `bubblewrap`.

## Step 1: Read the failure

These are the lines of the build that matter:

~~~text
error: Work.lean:19:70: Tactic `decide` proved that the proposition
  List.map (lookup [5, 0, 8]) [0, 1, 2] = [some 5, some 0, some 8]
is false
~~~

The place, line 19 of `Work.lean`, is in the fact `lookup_each`:

```{.lean .norun}
theorem lookup_each :
    [0, 1, 2].map (lookup [5, 0, 8]) = [some 5, some 0, some 8] := by decide
```

Read its left side in two parts.

- **The function** is `lookup [5, 0, 8]`. `lookup` takes a shelf and a position, and here the position is not given
  yet. What is left is a function that waits for a position, as in
  [section 2 of lesson 02](l02_concept_lean_project.qmd#c2-function).
- **The map:** `[0, 1, 2].map f` is the list `[f 0, f 1, f 2]`. Lean's message writes the same thing as
  `List.map f [0, 1, 2]`.

So this fact holds three tests, one for each product: product 0 must give `some 5`, product 1 `some 0` and product 2
`some 8`. Today the left side is `[none, none, none]`.

The contract has two other facts about `lookup`, `lookup_empty` and `lookup_past`. **Both hold today, though nobody has
written `lookup`.** They ask for `none`, and the `lookup` you were given always answers `none`.

## Your Turn

### Exercise 1: Write lookup

**(a)** On paper, answer three questions:

- What is the answer for the shelf `[]`, at any position?
- What is the answer for `x :: xs`, at position `0`?
- The product at position `n + 1` of `x :: xs` is also in `xs`. At which position of `xs`?

**(b)** In `Work.lean`, take out the case `| _, _ => none` of `lookup`. Write its cases, with a pattern for each of the
two arguments. Leave the facts as they are. Run `lake build`, and go on until it passes.

**(c)** Trace `lookup [5, 0, 8] 2` and `lookup [5, 0, 8] 3` with your cases. Which case ends each trace, and is it a
base case?

*Hint:* `firstN`, in [section 1 of the concept page](l03_concept_lists_options.qmd#c1-two), goes down both arguments
too.

::: {.callout-tip collapse="true" title="Answer"}
**(a)** `none`; `some x`; at position `n`. The element `x` takes position 0, so each element of `xs` is one position
earlier in `xs` than in `x :: xs`.

**(b)** This is one way to write it:

```{.lean .norun}
def lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookup xs n
```

If `lookup_each` still fails, see the call in your last case. `lookup xs (n + 1)` asks the rest for the same position,
not for the one before. It gives `none` for products 1 and 2.

**(c)** The first trace:

| Call | Case |
|------|------|
| `lookup [5, 0, 8] 2` | the third |
| `lookup [0, 8] 1` | the third |
| `lookup [8] 0` | the second, for position `0` |
| `some 8` | |

The second trace:

| Call | Case |
|------|------|
| `lookup [5, 0, 8] 3` | the third |
| `lookup [0, 8] 2` | the third |
| `lookup [8] 1` | the third |
| `lookup [] 0` | the first, for `[]` |
| `none` | |

Both traces end at a base case: neither the first case nor the second calls `lookup`. The third is the recursive case.
:::

## Step 2: Accepted, and not finished

The build passes. Ask the judge:

```bash
lake comparator
```

It prints many lines. The last one is this:

~~~text
Your solution is okay!
~~~

Yet nobody has written `addTwo`. Add this as the last line of `Work.lean`, and run `lake build`:

```{.lean .norun}
#eval addTwo [5, 0, 8] 0 2
```

The build passes, and prints the value. The line number may differ in your file.

~~~text
info: Work.lean:25:0: none
~~~

The answer is `none`, "no such product", and the shelf has 5 units of product 0 and 8 of product 2.

**Comparator is not wrong.** It says that the facts of the contract hold for your functions, and they do. These are the
two facts about `addTwo`, as the contract states them:

```{.lean .norun}
theorem addTwo_first : addTwo [5, 0, 8] 3 0 = none := by sorry
theorem addTwo_second : addTwo [5, 0, 8] 0 3 = none := by sorry
```

In both, one of the products is product 3, which does not exist, and the fact asks for `none`. A function that always
answers `none` meets them both. It is an **impostor**: it passes every test in the contract, and it is not the function
that you were asked for.

The same impostor did not get past the facts about `lookup`. One of them, `lookup_each`, has values in it, and that is
the one that failed in Step 1.

## Your Turn Again

### Exercise 2: Test it, then write it

**(a)** Take out the `#eval`. In its place write two `#guard`s that a right `addTwo` must meet and that the present one
fails:

- one for products 0 and 2;
- one for a pair with product 1, which has 0 units.

Run `lake build`. It must fail at both.

**(b)** Now write `addTwo`, in place of the one you were given. Begin with this line, and go on with a `match` on
`lookup xs i` and `lookup xs j`:

```{.lean .norun}
def addTwo (xs : List Nat) (i j : Nat) : Option Nat :=
```

**(c)** Run `lake build` until it passes, then `lake comparator`. Which mistake does your second `#guard` catch, that
the first does not?

*Hint:* the end of [section 2 of the concept page](l03_concept_lists_options.qmd#c2-match) shows a `match` on two
values: each case has two patterns, with a comma between them, as the cases of `lookup` do.

::: {.callout-tip collapse="true" title="Answer"}
**(a)** For example:

```{.lean .norun}
#guard addTwo [5, 0, 8] 0 2 == some 13
#guard addTwo [5, 0, 8] 0 1 == some 5
```

In the second one, any pair of product 1 with a product of the shelf serves. The pair `1 1` does too: its answer is
`some 0`.

**(b)** One way to write it:

```{.lean .norun}
def addTwo (xs : List Nat) (i j : Nat) : Option Nat :=
  match lookup xs i, lookup xs j with
  | some a, some b => some (a + b)
  | _, _ => none
```

**(c)** It catches an `addTwo` that treats a product with 0 units as if it did not exist. The first `#guard` cannot
catch it: neither of its two products has 0 units.

Comparator accepts your file, as it did before. The contract is the same, and it still accepts the old `addTwo`. **The
two `#guard`s are your part of the contract.**
:::

### Exercise 3: A whole order

An order is a list of products: `[0, 2]` asks for products 0 and 2. `addAll xs ps` gives the units of all the products
of the order `ps` together, if every one of them exists on the shelf `xs`.

**(a)** What is the answer for the empty order, `none` or `some 0`?

**(b)** Write `addAll` in `Work.lean`, below `addTwo`. Begin with this line, and use a `match` on two values in the
recursive case:

```{.lean .norun}
def addAll (xs : List Nat) : List Nat → Option Nat
```

Test it on the orders `[0, 2]`, `[]` and `[0, 3]`, with the shelf `[5, 0, 8]`.

**(c)** What would the other answer to (a) do?

::: {.callout-tip collapse="true" title="Answer"}
**(a)** `some 0`. No product of the empty order is missing, and there is nothing to add.

**(b)** One way to write it:

```{.lean .norun}
def addAll (xs : List Nat) : List Nat → Option Nat
  | [] => some 0
  | p :: ps =>
    match lookup xs p, addAll xs ps with
    | some a, some b => some (a + b)
    | _, _ => none
```

The three values, in order, are `some 13`, `some 0` and `none`. In the last order, product 3 does not exist.

**(c)** With `none` for `[]`, every order would give `none`. The trace of any order goes down to `[]`. The `none` found
there goes into the answer of the call above it, and so on up to the first call.
:::

## Summary

- **Two arguments, one function.** `lookup` goes down the shelf and the position together. It has two base cases, `[]`
  and position `0`.
- **`some 0` and `none` say different things:** a product with 0 units, and a product that does not exist.
- **A function that always answers `none` meets every fact that asks for `none`.** `lookup_each`, a fact with values in
  it, turned away the unwritten `lookup`. No fact of the contract turned away the unwritten `addTwo`; your `#guard`s did.

**What comparator established:** five facts, each about one shelf and the positions written in it. One of them,
`lookup_empty`, says that the empty shelf has nothing at position 0. It says nothing about position 1, or any other.
Lesson 04 proves that fact for every position at once.
