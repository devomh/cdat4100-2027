---
title: "Lab: Preconditions and Postconditions in Dafny, and a Condition That Could Not Be Proved"
unit: "III"
lesson: 21
type: lab
tags: [dafny, preconditions, postconditions, verification-condition, audit]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Preconditions and Postconditions in Dafny, and a Condition That Could Not Be Proved

**Goal:** write the specification of a sale in a shop, and then the method that makes the sale; and judge four files, by
Dafny's two commands and by the contract. It goes with the concept page,
[Preconditions and Postconditions in Dafny, and a Condition That Could Not Be Proved](l21_concept_dafny_conditions.qmd).

## Setup

### Get the lab and verify it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l21_lab_dafny_conditions`, in `u03_automated_verification`. Today's work is in that folder, and not in your `dafny21`.
You need Dafny, from [section 1 of the concept page](l21_concept_dafny_conditions.qmd#c1-install). This lab does not use
`lake`.

Open the folder in your editor. It has two files:

- `Contract.dfy` says what your work must supply. You do not edit it.
- `Work.dfy` is yours. It arrives with a colleague's draft.

**The task.** A shop sells `n` units of product `i` from a shelf. The shelf is a list of units: on `[5, 0, 8]` there are
5 units of product 0, none of product 1 and 8 of product 2. The contract names two predicates, a method and four lemmas,
with their clauses and no bodies. It begins with the two predicates and the method:

```{.dafny .norun}
  // Can n units of product i be sold from the shelf s?
  ghost predicate CanSell(s: seq<nat>, i: int, n: nat)

  // Is `after` what the shelf must be after that sale?
  ghost predicate Sold(s: seq<nat>, i: int, n: nat, after: seq<nat>)
    requires CanSell(s, i, n)

  method Sell(s: seq<nat>, i: int, n: nat) returns (after: seq<nat>)
    requires CanSell(s, i, n)
    ensures Sold(s, i, n, after)
```

You write these three bodies. The two predicates are the specification: `CanSell(s, i, n)` says that the sale can be
made, and `Sold(s, i, n, after)` says that `after` is what the shelf must be then.

**The new words:**

- A `ghost predicate` is a property, as in
  [section 1 of lesson 07](../u01_programs_proofs/l07_concept_witness_rewrite.qmd#c1-property). It is there for the
  clauses: no program runs it.
- A `lemma` is a method that only proves its `ensures`. The body `{}` has no step, and it is enough when Dafny needs no
  hint.
- `!` is "not".
- `include "Contract.dfy"` reads the other file.
- An `abstract module` may leave bodies out. The contract is one.
- `module Work refines Contract` says that your file supplies those bodies. The clauses are the contract's: you do not
  repeat them, and Dafny does not let you drop one.

**The four lemmas** compare the two predicates with what the shop wants:

| Lemma | What it says |
|---|---------|
| `GoodSales` | three sales from `[5, 0, 8]` that can be made |
| `BadSales` | three sales from `[5, 0, 8]` that cannot be made |
| `ASale` | one sale from `[5, 0, 8]`, and the shelf that is right after it |
| `OneShelf` | two shelves that are right after the same sale are equal |

`OneShelf` is lesson 20's [room for one answer](l20_concept_first_occurrence.qmd#c2-one). In the draft, the body of each
lemma is `{}`, and it can stay so.

In a terminal, in the lab's folder:

```bash
dafny verify Work.dfy
```

It ends with one error, and the error is planned. Later, when no error is left, a second command lists what the file
assumes without a proof:

```bash
dafny audit Work.dfy
```

## Step 1: Read the failure

These are the colleague's three bodies:

```{.dafny .norun}
  ghost predicate CanSell(s: seq<nat>, i: int, n: nat) {
    false
  }

  ghost predicate Sold(s: seq<nat>, i: int, n: nat, after: seq<nat>) {
    true
  }

  method Sell(s: seq<nat>, i: int, n: nat) returns (after: seq<nat>) {
    return [];
  }
```

And this is what `dafny verify Work.dfy` prints, with `...` in the place of the middle lines:

~~~text
Work.dfy(16,20): Error: a postcondition could not be proved on this return path
...
Work.dfy(5,4): Related location: this proposition could not be proved
  |
5 |     false
  |     ^^^^^

Dafny program verifier finished with 8 verified, 1 error
~~~

Read it from the top:

- **The place.** Line 16 of `Work.dfy` is `lemma GoodSales() {}`. The error is at its body, `{}`, where the path ends.
- **The clause.** The lines left out name it, in `Contract.dfy`. It is the first one of `GoodSales`: 5 units of product 0
  can be sold from `[5, 0, 8]`.
- **The proposition.** The colleague's `CanSell` is `false`, for now. It says that no sale can be made.

So this is the condition that Dafny could not prove. At hand: nothing. Must follow: `false`. The predicate is at fault.

Now look at `Sell`. It answers with an empty shelf, whatever the sale, and Dafny gave no error for it. Why?

Its precondition is `CanSell`, and no sale meets the colleague's `CanSell`. Nobody can call the method, so there is
nothing to prove of its body. It is like lesson 18's
[vacuous theorem](../u02_correctness_state/l18_concept_vacuous_hypotheses.qmd#c2-nobody), whose hypotheses nobody can
meet. `GoodSales` is in the contract to catch such a precondition: it names three sales that must be possible.

## Your Turn

Do Exercises 1 and 2 in the class. Exercises 3 and 4 can wait until after it, but do them before lesson 22.

Answer a part before you read the next one, and open a closed box after an attempt. One error is left at the end of
Exercise 1, another one at the end of Exercise 2, and none at the end of Exercise 3.

### Exercise 1: Which sales can be made

**(a)** In words: what must be true of `i`, and of `n`, for a sale of `n` units of product `i`?

**(b)** In `CanSell`, write only the part about `i`, in the place of `false`, and verify. One of the errors is in
`BadSales`. Which clause of the contract is it? Write the verification condition for that clause, as in
[section 4 of the concept page](l21_concept_dafny_conditions.qmd#c4-condition). What does your `CanSell` say of that
sale?

**(c)** Add the part about `n`, with `&&`, and verify.

**(d)** Exchange the two parts, verify, and read the message. Then put them back. Why does the order matter?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `i` is a position of the shelf, and the shelf has at least `n` units there.

**(b)** The part about `i` is `0 <= i < |s|`. The error is in the first clause of `BadSales`, about 6 units of product 0.
At hand: nothing. Must follow: `!CanSell([5, 0, 8], 0, 6)`, that this sale cannot be made. Your `CanSell` says that it
can, because 0 is a position of the shelf.

**(c)** The body of `CanSell`:

```{.dafny .norun}
    0 <= i < |s| && n <= s[i]
```

The error of `BadSales` is gone. The one that is left is in `OneShelf`, and it is the work of Exercise 2.

**(d)** Dafny says "index out of range", at `s[i]`. The part on the left of `&&` is at hand for the part on the right.
With `n <= s[i]` on the left, nothing is at hand about `i`. So the bound goes first.
::::::

### Exercise 2: What the shelf must be

The one error left is in `OneShelf`: `a == b` could not be proved.

**(a)** `Sold` is still `true`. Give two shelves that it takes after 2 units of product 0 are sold from `[5, 0, 8]`. Which
of the three is at fault: a program, a clause or a missing hint?

**(b)** Each of these shelves breaks one part of a right `Sold`, for that same sale: `[5, 0, 8]`, `[3, 0, 7]` and
`[3, 0, 8, 9]`. Say the three parts in words.

**(c)** Write `Sold`, its parts joined with `&&`, and verify. Put the length first, and the part with `forall` last: what
follows its `::` goes on to the end. Which error is left now?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `[3, 0, 8]` and `[]`, for example: `true` takes any shelf. The clause is at fault. It leaves room for more than
one answer, so `a == b` does not follow from it.

**(b)** In the order of the shelves:

- product `i` has `n` units less, and `[5, 0, 8]` still has 5;
- every other product has what it had, and `[3, 0, 7]` has lost a unit of product 2;
- the shelf is as long as before, and `[3, 0, 8, 9]` has one product more.

**(c)** The body of `Sold`:

```{.dafny .norun}
    |after| == |s| && after[i] == s[i] - n
    && forall j :: 0 <= j < |s| && j != i ==> after[j] == s[j]
```

The length goes first for the reason in Exercise 1 (d): with it at hand, `i` is a position of `after` too.

This body is right too, where `s[i := v]` is the list `s` with `v` at position `i`:

```{.dafny .norun}
    after == s[i := s[i] - n]
```

The error that is left is in `Sell`, which is still the colleague's. That is Exercise 3.
::::::

### Exercise 3: The method, and the two commands

**(a)** The error is at `return [];`. Write the verification condition for the part of `Sold` about the length: what is at
hand, and what must follow? Which of the sales that `CanSell` allows break it? What is at fault?

**(b)** Write the body of `Sell`. In Dafny, `s[i := v]` is the list `s` with `v` at position `i`.

**(c)** Run `dafny verify Work.dfy` until it has 0 errors. Then run `dafny audit Work.dfy`. What does its first line say?

**(d)** A classmate's `CanSell` has only the part about `i`. The rest of the file is as yours. What errors does Dafny
give, and where? For each one, give a sale from `[5, 0, 8]` that shows that the error is right. What would the subtraction
of that sale give in Lean, on `Nat`?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** At hand: `0 <= i < |s|`, `n <= s[i]` and `after == []`. Must follow: `|after| == |s|`, which is here `0 == |s|`.

All of them break it: a shelf with a position `i` has at least one element. The program is at fault.

**(b)** The body of `Sell`:

```{.dafny .norun}
    return s[i := s[i] - n];
```

**(c)** The first line says 0 findings. The audit prints:

~~~text
Dafny auditor completed with 0 findings

Dafny program verifier did not attempt verification
~~~

The last line says that `dafny audit` does not verify. You need the two commands.

**(d)** Two errors, and one sale shows both: 6 units of product 0.

- In the body of `Sell`, at `s[i] - n`: "value does not satisfy the subset constraints of 'nat'". In Dafny `5 - 6` is -1,
  and a shelf holds natural numbers.
- In `BadSales`, its first clause, as in Exercise 1 (b). The clause says that this same sale cannot be made, and the
  classmate's `CanSell` says that it can.

In Lean, on `Nat`, `5 - 6` is 0, and nothing complains. You met this in
[the lab of L11](../u02_correctness_state/l11_lab_bounds_erasure.md#exercise-1-repair-the-call), with `0 - 1`.

If your `Sold` is `after == s[i := s[i] - n]`, the same subtraction is there. Dafny gives the first error there too, and
the errors are three.
::::::

### Exercise 4: Four files to judge

Answer on paper. Then try each file in a copy of the lab's folder.

**(a)** A classmate's `CanSell` ends with `&& n <= 5`. The rest of the file is as yours. Give a sale from `[5, 0, 8]` that
yours takes and hers does not. Does a clause of the contract speak of that sale? Then what do the two commands say of her
file? If they accept it, which clause would stop it?

**(b)** Take `ASale` out of the contract. Write a `Sold` and a body of `Sell` that are wrong, and that pass.

**(c)** Another classmate left the part about the other products out of his `Sold`. As the body of `OneShelf` he wrote
`{ assume {:axiom} a == b; }`. What do the two commands say?

**(d)** Your own file has 0 errors and 0 findings. What is proved, and what is not?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** For example, 8 units of product 2. No clause names that sale: no good sale of the contract has more than 5 units.
So the two commands accept her file, with 0 errors and 0 findings.

One more clause in `GoodSales`, for that sale, stops it. But then a `CanSell` that ends with `&& n <= 8` passes. The
contract's sales are examples, and examples are a test suite
([section 3 of lesson 20](l20_concept_first_occurrence.qmd#c3-test)).

**(b)** `after == s` as the body of `Sold`, and `return s;` as the body of `Sell`. Nothing is sold, and the file passes.
`OneShelf` says that there is at most one right shelf, and not which one. `ASale` said which, for one sale.

**(c)** `dafny verify` gives 0 errors. `dafny audit` gives one finding, the `assume` in `OneShelf`: he assumed the
equality, and did not prove it.

**(d)** It is proved that `Sell` gives what your `Sold` says, for each sale that your `CanSell` takes. It is proved too
that your two predicates fit the contract's examples and `OneShelf`.

It is not proved that this is what the shop wants.
::::::

## Summary

You wrote a specification, `CanSell` and `Sold`, and then a method that meets it, `Sell`. This is what judged your work:

- `dafny verify` proved that the method meets its clauses, and it proved the contract's four lemmas about your
  predicates;
- `dafny audit` looked for what the file assumes without a proof.

The planned failure was a precondition that nobody can meet. The method under it gave no error. The first good sale of
the contract showed the mistake.

The contract's sales are examples. What they let through is the subject of
[Exercise 4](#exercise-4-four-files-to-judge).
