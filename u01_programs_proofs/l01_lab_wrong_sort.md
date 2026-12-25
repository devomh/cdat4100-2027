---
title: "Lab: A Sort That Is Not One: What a Test Shows"
unit: "I"
lesson: 1
type: lab
tags: [sorting, test, test suite, permutation, contract, comparator]
difficulty: introductory
duration: "45 mins"
---

# Lab: A Sort That Is Not One: What a Test Shows

**Goal:** write a test suite that keeps the sort and turns the three wrong candidates away, and then a wrong function
that your own suite accepts. This lab goes with the concept page,
[A Sort That Is Not One: What a Test Shows](l01_concept_wrong_sort.qmd). This is part A of Lab 1; lesson 02 has part B.

The lab begins with a build that fails, on purpose: you read its message, repair the suite, and see what fails next.
In class you go as far as Exercise 2; Exercise 3 is for afterwards.

## Setup

### Get the project and build it

The lab is the folder `l01_lab_wrong_sort` that you cloned in
[section 1 of the concept page](l01_concept_wrong_sort.qmd#c1-eval). If you do not have it, the `git clone` of that
section gets it. Open the folder in your editor. These are its files:

| File | What it is |
|---|-------|
| `Candidates.lean` | gives the four candidates and the checks |
| `Contract.lean` | states what is asked of you; each `sorry` in it is a hole |
| `comparator.json` | lists, for comparator, what the contract asks |
| `Work.lean` | **your file**: three definitions to change, then six finished proofs |
| `lakefile.toml` | names the three modules that `lake build` builds |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

All your work goes in `Work.lean`, in the definitions `accepts`, `impostor` and `witness`. You do not edit
`Contract.lean` or `comparator.json`. Your `Scratch.lean`, from the concept page, is no part of the lab: use it to try
a call before you put it in a test.

The lab uses two commands, both in that folder. The first one, now:

```bash
lake build
```

The build prints 9 warnings about `sorry` in `Contract.lean`, one for each hole. They are expected, and they stay
until the end: the holes are in the contract, not in your file. The build also fails, in `Work.lean`. That is planned,
and Step 1 reads the message.

The second command, `lake comparator`, waits for Exercise 2, when the build passes. It needs Linux, an ordinary user
(not root) and the program `bubblewrap`. See now whether `bubblewrap` can run on your machine:

```bash
bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc true
```

It prints nothing when it can. If the answer is that there is no such command, this gets it on Debian or Ubuntu:

```bash
sudo apt install bubblewrap
```

With any other error, your system does not let it run, and comparator will not
work until it does.

## Step 1: Read the first failure

These are the lines of the build that matter. Just before them the build prints a line that starts with `trace:` and
is full of your machine's own paths; it is left out here.

~~~text
error: Work.lean:23:52: Tactic `decide` proved that the proposition
  accepts sort4 = false
is false
~~~

Read it against `Work.lean`, part by part. This is the line that it points at:

```{.lean .norun}
theorem rejects_sort4 : accepts sort4 = false := by decide
```

- **Where:** line 23 of `Work.lean`, column 52. The columns are counted from 0, and at that column the word `decide`
  begins.
- **What was claimed:** `accepts sort4 = false`. The suite turns `sort4` away.
- **What Lean found:** the claim is false. Lean computed `accepts sort4` and got `true`.

So the suite lets `sort4` through. Look at the suite that you were given:

```{.lean .norun}
def accepts (sort : List Nat → List Nat) : Bool :=
  sort [3, 1, 2] == [1, 2, 3]
```

It has one test, and `sort4` gives the right result for `[3, 1, 2]`. The fact `rejects_sort4` asks for the right
thing: `sort4` is not a sort, and a good suite says so. The fact is false because the suite is too weak. The change
therefore goes in `accepts`, never in a fact.

The build names no other fact, because the other five hold. Two of them may surprise you: `accepts_impostor` and
`impostor_is_wrong`. In the file as you got it, `impostor` is `sort4` itself, a wrong function that this suite accepts.

## Your Turn

### Exercise 1: A stronger suite

In `Work.lean`, change the definition `accepts`. Keep its test, and join to it with `&&` one more test that `sort1`
passes and `sort4` does not. You may write the test in either of two forms: compare the result with the one you
expect, or use `meetsSpec`, which asks for a result that is ordered and a permutation of the input. It takes the
function first and the list second, as in the contract's last fact.

*Hint:* [section 3 of the concept page](l01_concept_wrong_sort.qmd#c3-members) found what `sort4` does wrong, and on
what kind of list.

Then run `lake build` again. It still fails, and that is expected. Answer from its message: **which fact fails now?**
If the build names `accepts sort1 = true`, your new test turns the sort away too: look again at the result you
expected.

::: {.callout-tip collapse="true" title="Which tests work"}
Any test that asks for a permutation, on a list with a repeated value: the expected result written in full, or
`meetsSpec` on that list.

A test of the length of the result, on such a list, is accepted too: `sort1` passes it and `sort4` does not. It is
weaker than asking for a permutation, since `sort3` also passes it.

A test of the members, or of the order, is not enough on that list. What `sort4` returns there is ordered and has the
same members as the input, so `sort4` passes both, and the build names `accepts sort4 = false` again.
:::

## Step 2: The failure moved

After Exercise 1 the build prints this, again without the `trace:` line. The line number may differ in your file.

~~~text
error: Work.lean:24:57: Tactic `decide` proved that the proposition
  accepts impostor = true
is false
~~~

The build still fails, but this is progress. The message is about another fact, `accepts_impostor`, and
`rejects_sort4` is not named any more: it holds now.

The two are connected. In your file `impostor` is still `sort4`, and your suite has just learned to turn `sort4` away.
So it turns `impostor` away too, and the claim `accepts impostor = true` became false.

The contract asks for more than a suite. It also asks for a wrong function that your suite accepts, and for a list,
`witness`, on which that function is wrong. The suite got stronger, so the old impostor no longer serves. You need a
new one.

## Your Turn Again

### Exercise 2: An impostor for your own suite

In `Work.lean`, change the definitions `impostor` and `witness`:

- `impostor` is a function that passes each test of **your** suite and is not a sort;
- `witness` is a list on which your `impostor` is wrong.

*Hint:* what do the lists in your suite have in common that other lists do not?

*A second hint, on the code:* another `if ... then ... else ...` may follow an `else`.

Run `lake build`. If it fails, the statement that it names says what is missing:

- `accepts impostor = true` is false: your impostor fails one of your own tests;
- `meetsSpec impostor witness = false` is false: on that `witness`, your impostor gives the right result.

When the build passes, run the judge:

```bash
lake comparator
```

It prints many lines, the contract's 9 warnings among them. When it accepts your work, its last line is this:

~~~text
Your solution is okay!
~~~

There is no answer to compare with here, because there are many. Comparator accepts any impostor and any list that
meet the facts.

### Exercise 3: Write down what failed

At the top of `Work.lean`, write a comment of three or four sentences. A comment goes between `/-` and `-/`, and Lean
does not read it as code. Say:

1. which fact failed first, and what its message meant;
2. which list fixed it, and why;
3. what comparator checked that the build had not
   ([section 6 of the concept page](l01_concept_wrong_sort.qmd#c6-contract) says it).

Then build everything again from nothing, to see that your file does not depend on what an earlier build left:

```bash
lake clean
lake build
lake comparator
```

::: {.callout-tip collapse="true" title="A model comment"}
"The first fact to fail was `rejects_sort4`: my suite accepted `sort4`. A test on `[4, 2, 4]` fixed it, because `sort4`
keeps each value only once. Comparator checked what the build had not: that the statements are the contract's, and
that nothing rests on `sorry`."

Your list may be another one with a repeated value.
:::

## Summary

- **A failed build names a fact.** The first message said that `accepts sort4 = false` is false: the suite was too
  weak, and the change went in the suite, not in the fact.
- **One more test turned `sort4` away,** on a list with a repeated value. The failure then moved to the impostor,
  because the old impostor was `sort4`.
- **Your suite accepts a wrong function,** and you wrote it.

**What the contract still lets through.** Two of its facts, `accepts_impostor` and `impostor_is_wrong`, say together
that your suite accepts a wrong function. So a lab that comparator accepts does not mean a suite that catches every
wrong sort. No suite of finitely many tests does, as
[section 4 of the concept page](l01_concept_wrong_sort.qmd#c4-impostor) shows.
