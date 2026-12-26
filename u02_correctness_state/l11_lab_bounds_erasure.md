---
title: "Lab: A Position and Its Bound: Hypothesis, Fin and Erasure"
unit: "II"
lesson: 11
type: lab
tags: [bounds, fin, induction, contracts, comparator]
difficulty: intermediate
duration: "45 mins"
---

# Lab: A Position and Its Bound: Hypothesis, Fin and Erasure

**Goal:** repair a function that asks for a bound, prove four facts about positions on a shelf and off it, and find
what those facts leave out. This lab goes with the concept page,
[A Position and Its Bound: Hypothesis, Fin and Erasure](l11_concept_bounds_erasure.qmd).

The build of this lab fails at the start. That is planned, and Step 1 reads the failure. In class you go as far as
Exercise 1; Exercises 2 to 4 are for afterwards.

## Setup

### Get the project and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l11_lab_bounds_erasure`, in `u02_correctness_state`, the folder of the new unit. Open it in your editor:

| File | What it is |
|---|-------|
| `Work.lean` | **your file**: a colleague's `sell`, which Lean refuses, and four facts still to prove |
| `Contract.lean` | states `sell` and the four facts; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks and which axioms it permits |
| `Shelves.lean` | `lookup`, `pick`, `pickAt` and `doubles`, with two facts about lengths |
| `lakefile.toml` | lists the three modules, `Shelves`, `Contract` and `Work`, as default targets |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

You edit only `Work.lean`. `Contract.lean`, `comparator.json` and `Shelves.lean` stay as they are.

**The task.** This is the first half of Lab 5. A shelf is a list of units in stock, and a product is a position on it,
counted from 0. `sell xs i h` is the shelf `xs` after one unit of product `i` is sold. Like `pick`, it asks for the
bound: the caller gives `h`, a proof that the position is on the shelf. The contract states its type and leaves the
function itself as a hole:

```{.lean .norun}
def sell : (xs : List Nat) → (i : Nat) → i < xs.length → List Nat := sorry
```

It also asks for four facts:

| Fact | What it says |
|---|-------|
| `lookup_inside` | on the shelf, `lookup` answers with `some` of what `pick` gives |
| `lookup_outside` | off the shelf, `lookup` answers `none` |
| `lookup_at` | the first fact again, for a position that is a `Fin` |
| `sell_one` | after a sale, `lookup` gives for product `i` one unit less, or 0 if it had none |

Work first from your own notes and from these pages, and open a closed box after an attempt.

In the lab's folder, build:

```bash
lake build
```

The build prints 5 warnings about `sorry` in `Contract.lean`, one for each hole. Then it fails in `Work.lean`, as
planned.

When nothing is left to prove, you run `lake comparator`, which checks your file against the contract. It needs what it
needed in [the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it).

## Step 1: Read the failure

This is `sell` as the colleague left it, in `Work.lean`:

```{.lean .norun}
/-- The shelf after one unit of product `i` is sold. -/
def sell : (xs : List Nat) → (i : Nat) → i < xs.length → List Nat
  | x :: xs, 0, _ => (x - 1) :: xs
  | x :: xs, i + 1, h => x :: sell xs i h
```

Find these lines in what the build printed:

~~~text
error: Work.lean:13:40: Application type mismatch: The argument
  h
has type
  i + 1 < (x :: xs).length
but is expected to have type
  i < xs.length
in the application
  sell xs i h
~~~

Line 13 is the last line of `sell`, the one with the recursive call. Read the message in three parts:

- **What the call was given.** `h` is a proof, but of the bound of the whole shelf, `x :: xs`.
- **What the call asks for.** `sell xs i` is about the rest of the shelf, `xs`, and one position less. So it asks for
  the bound of the rest.
- **What is missing.** A proof. The two bounds are two propositions, and a proof of the first is not a proof of the
  second.

Take the shelf `[5, 0, 8]` and position 2. The bound at hand is $2 < 3$. The rest is `[0, 8]`, the position on it is 1,
and the bound that the call asks for is $1 < 2$.

The build also warns 4 times about `sorry` in `Work.lean`, once for each fact still to prove. Leave them for Exercises 2
and 3.

## Your Turn

### Exercise 1: Repair the call

**(a)** Which fact of `Shelves.lean` goes from the bound at hand to the one that the call asks for? Put it, with its
arguments, in the place of `h` in the recursive call, and run `lake build`. What is left?
([Section 1 of the concept page](l11_concept_bounds_erasure.qmd#c1-next) has a call of the same kind.)

**(b)** `sell` has no line for the empty shelf, `[]`. Why does Lean not ask for one?

**(c)** Use `Scratch.lean`, in the lab's folder, the file that you made for the concept page (if you have none, make
it). Keep its first line, `import Shelves`, take out the rest, and put a copy of your `sell` after it. Predict what
Lean says for each call below. Then add them, and run `lake lean Scratch.lean`.

```{.lean .norun}
#eval sell [5, 0, 8] 2 (by decide)
#eval sell [5, 0, 8] 3 (by decide)
#eval sell [5, 0, 8] 1 (by decide)
```

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The fact is `bound_next`. The last line of `sell` becomes:

```{.lean .norun}
  | x :: xs, i + 1, h => x :: sell xs i (bound_next x xs i h)
```

The build passes. In `Work.lean`, 4 warnings are left, the four facts.

**(b)** In a line for `[]`, `h` would say that `i` is less than 0. No number is, so the bound excludes that case, and
Lean sees it.

**(c)** The first call gives the shelf with one unit less of product 2:

~~~text
[5, 0, 7]
~~~

Lean refuses the second call. Position 3 is off the shelf, since $3 < 3$ is false, so there is no proof to give:

~~~text
Tactic `decide` proved that the proposition
  3 < [5, 0, 8].length
is false
~~~

The third call gives the same shelf as before:

~~~text
[5, 0, 8]
~~~

Product 1 is on the shelf, and it has no units. With natural numbers, `0 - 1` is 0. The bound says that the product has
a position on the shelf, not that there is a unit to sell.
::::::

### Exercise 2: On the shelf and off it

Prove the first two facts in `Work.lean`, each one by induction on the list. Before you start each proof, say what `h`
says in the base case, where the list is `[]`.

**(a)** `lookup_inside`. The proof in
[section 2 of the concept page](l11_concept_bounds_erasure.qmd#c2-prove) has the same form.

**(b)** `lookup_outside`. One hint for the recursive case: `omega` does not use the length of `x :: xs` until `h` is
rewritten with `simp only [List.length_cons] at h`.

**(c)** A classmate states (b) with `xs.length < i` in the place of `xs.length ≤ i`. Which position is left out? Would
Lean accept a proof of that statement? And, with the rest of the file finished, would comparator accept the file?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** In the base case, `h` says that `i` is less than 0. That is a contradiction, and it closes the goal.

```{.lean .norun}
theorem lookup_inside (xs : List Nat) :
    ∀ (i : Nat) (h : i < xs.length), lookup xs i = some (pick xs i h) := by
  induction xs with
  | nil =>
    intro i h
    contradiction
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ n => exact ih n (bound_next x xs n h)
```

In the last line, `ih` is about the rest of the list, so it asks for the bound of the rest. `bound_next` gives it, as in
`sell`.

**(b)** In the base case, `h` says that 0 is at most `i`. That is always true, and of no use here. The goal closes with
`rfl`, because `lookup` answers `none` for `[]`.

```{.lean .norun}
theorem lookup_outside (xs : List Nat) :
    ∀ i : Nat, xs.length ≤ i → lookup xs i = none := by
  induction xs with
  | nil =>
    intro i h
    rfl
  | cons x xs ih =>
    intro i h
    simp only [List.length_cons] at h
    cases i with
    | zero => contradiction
    | succ n =>
      exact ih n (by omega)
```

Now it is the case of position 0 that is a contradiction: a list with an element in front is not of length 0. In the
last line, `ih n` asks for a proof that the length of `xs` is at most `n`, and `omega` gets it from `h`.

**(c)** The position `xs.length` is left out. On `[5, 0, 8]` it is 3, the first position off the shelf. The classmate's
statement is true, so Lean accepts a proof of it, and the build passes. Comparator turns the file away, because it is
not the statement of the contract:

~~~text
error: Challenge and solution theorem statement do not match: 'lookup_outside'
~~~
::::::

### Exercise 3: A Fin, and a sale

**(a)** Prove `lookup_at` from `lookup_inside`, in one line and with no induction. Which two arguments of
`lookup_inside` does the `Fin` bring?

**(b)** Prove `sell_one`. Its statement uses `lookup` on the new shelf, `sell xs i h`, and not `pick`. Why?

**(c)** Run `lake build`. When no warning is left in `Work.lean`, run:

```bash
lake comparator
```

Its last line must be:

~~~text
Your solution is okay!
~~~

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The `Fin` brings the position, `i.1`, and the proof of its bound, `i.2`:

```{.lean .norun}
theorem lookup_at (xs : List Nat) (i : Fin xs.length) :
    lookup xs i.1 = some (pickAt xs i) := lookup_inside xs i.1 i.2
```

**(b)** The proof has the same steps as the one of `lookup_inside`:

```{.lean .norun}
theorem sell_one (xs : List Nat) :
    ∀ (i : Nat) (h : i < xs.length),
      lookup (sell xs i h) i = some (pick xs i h - 1) := by
  induction xs with
  | nil =>
    intro i h
    contradiction
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ n => exact ih n (bound_next x xs n h)
```

`pick` on the new shelf would ask for a bound about the new shelf. `h` is about the old one, so the statement would need
a second proof. `lookup` asks for none.

**(c)** The build gives no warning in `Work.lean`; the 5 warnings in `Contract.lean` stay, since the holes of the
contract are still there. Comparator accepts the file.
::::::

### Exercise 4: A classmate's sale

Keep a copy of your finished `Work.lean` before you start. A classmate's `sell` differs from yours in its first line:

```{.lean .norun}
  | x :: _, 0, _ => [x - 1]
```

**(a)** What does the classmate's `sell` give for the shelf `[5, 0, 8]` and product 0?

**(b)** In `Work.lean`, put that line in the place of yours. Run `lake build`, then `lake comparator`, with your proofs
as they are. What do you conclude about the contract?

**(c)** State the fact that the contract lacks. Call it `sell_others`: it is about every position `j` other than `i`, and
it uses `lookup`. Then find a shelf and two positions for which the classmate's `sell` breaks it.

**(d)** Put your own `sell` back. Optional: prove `sell_others` for it.

**(e)** Write a report of at most four sentences: what is proved, who gives the bound, and one thing that the contract
does not say.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It gives a shelf with one product. The other products are gone:

~~~text
[4]
~~~

**(b)** Both accept the file, with the proofs unchanged. Two things let this `sell` through:

- `sell_one` speaks of product `i` only. For product 0 the answer is right, one unit less.
- The bound says that the position is on the shelf. It does not say what the answer is.

So the contract accepts a `sell` that loses products.

**(c)** After the sale, `lookup` gives for every other position what it gave before:

```{.lean .norun}
theorem sell_others (xs : List Nat) :
    ∀ (i j : Nat) (h : i < xs.length), j ≠ i →
      lookup (sell xs i h) j = lookup xs j := sorry
```

The shelf `[5, 0, 8]` breaks it, with `i = 0` and `j = 1`. With the classmate's `sell` in `Scratch.lean`, in the place
of yours:

```{.lean .norun}
#eval lookup (sell [5, 0, 8] 0 (by decide)) 1
#eval lookup [5, 0, 8] 1
```

~~~text
none
some 0
~~~

On the old shelf, product 1 has no units. On the new one, there is no product 1.

**(d)** The proof goes by cases on both positions:

```{.lean .norun}
theorem sell_others (xs : List Nat) :
    ∀ (i j : Nat) (h : i < xs.length), j ≠ i →
      lookup (sell xs i h) j = lookup xs j := by
  induction xs with
  | nil =>
    intro i j h hj
    contradiction
  | cons x xs ih =>
    intro i j h hj
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m =>
        exact ih n m (bound_next x xs n h) (by omega)
```

When both positions are 0, `hj` says that 0 is not 0, a contradiction. When neither is, `ih` asks for two proofs: the
bound of the rest, and that `m` is not `n`. With this theorem at the end of your file, comparator
still accepts the file: it asks for the facts of the contract, and it finds them.

**(e)** One possible report:

> For every shelf and every position on it, `lookup` agrees with `pick`. A sale takes one unit from product `i`, if it
> has one. Whoever calls `sell` gives the proof that the position is on the shelf. The contract says nothing about the
> other products, and it accepts a `sell` that loses them.
::::::

## Summary

The four facts, and what each one says:

| Fact | For which positions | What it says |
|----|-------|--------|
| `lookup_inside` | every `i` on the shelf | `lookup` answers with `some` of what `pick` gives |
| `lookup_outside` | every `i` off the shelf | `lookup` answers `none` |
| `lookup_at` | every `i` of type `Fin xs.length` | the same as `lookup_inside` |
| `sell_one` | every `i` on the shelf | after the sale, product `i` has one unit less, or 0 if it had none |

- **The build failed because of a proof.** The recursive call had the bound of the whole shelf, and it asks for the bound
  of the rest.
- **The bound excludes a case, and no more.** `sell` needs no answer for a position off the shelf. The bound does not
  promise that there is a unit to sell, nor that the answer is right.
- **What the contract lets through.** Comparator accepted a `sell` that loses the other products, because none of the
  four facts speaks of them after a sale.

The second half of Lab 5 is in lesson 12: a search, and its measure.
