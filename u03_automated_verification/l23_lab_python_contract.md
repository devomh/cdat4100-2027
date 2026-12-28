---
title: "Lab: The Search Contract in Python: Positions, Signs and None"
unit: "III"
lesson: 23
type: lab
tags: [python, contract, check, linear-search, none]
difficulty: intermediate
duration: "45 mins"
---

# Lab: The Search Contract in Python: Positions, Signs and None

**Goal:** write the contract of lesson 20's search as a check in Python, translate Dafny's form of an answer into
Python's, and judge what "accepted" says. It goes with the concept page,
[The Search Contract in Python: Positions, Signs and None](l23_concept_python_contract.qmd).

## Setup

### Get the lab and run the judge

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l23_lab_python_contract`, in `u03_automated_verification`. Today's work is in that folder, and not in your `python23`.
This lab uses neither `lake` nor `dafny`.

Open the folder in your editor. It has three files:

- `work.py` is yours. It arrives with a colleague's draft of two functions: `meets(xs, t, r)`, the contract, and
  `from_signed(r)`, which is for [Exercise 3](#exercise-3-from-dafnys-form-to-pythons).
- `programs.py` has six searches to try the contract with. You do not edit it.
- `judge.py` tries your work. You do not edit it.

**The contract** is that of [lesson 20's search](l20_concept_first_occurrence.qmd#c1-clauses): the first occurrence of a
target `t` in a list `xs`. Its three clauses, in words:

- `hit`: the position answered holds the target;
- `earliest`: no earlier position does;
- `missing`: the answer is `None` only when the target is absent.

In a terminal in the lab's folder, run:

```bash
python judge.py
```

The judge calls `meets` with small lists, targets and answers, and it stops at the first result that is not the right
one. Then it does the same with `from_signed`, and in the end it tries your contract on the six searches. When it finds
nothing wrong, its last line is:

~~~text
judge: accepted
~~~

The judge finds the right answers by itself, from the positions that hold the target. It does not have the clauses:
those you write.

## Step 1: Read the failure

This is the colleague's `meets`:

```{.python .norun}
def meets(xs: list[int], t: int, r: int | None) -> bool:
    """Is r the position of the first t in xs, or None when t is absent?"""
    if not r:
        return t not in xs
    return xs[r] == t
```

In words: `t not in xs` is `True` when no position of `xs` holds `t`, and `if not r:` takes its branch when `r` counts
as false. On this draft, `python judge.py` prints:

~~~text
meets([], 0, 0) gives True; it should give False
judge: not accepted
~~~

Read the first line in three parts:

- **The call:** the empty list, the target 0, and the answer 0.
- **What the draft said:** `True`, that is, "0 is a right answer".
- **What is right:** `False`. The empty list has no position 0.

Why `True`? The line `if not r:` asks whether `r` counts as false, and 0 does, as you saw in
[section 2 of the concept page](l23_concept_python_contract.qmd#c2-zero). So the draft took position 0 for a missing
answer, and it asked whether the target 0 is absent from `[]`. It is.

The same line does the opposite harm too. For 0 in `[0]` the right answer is position 0, and the draft would refuse it,
for the same reason: it would ask whether 0 is absent from `[0]`. The judge did not get that far.

This is a mistake of the contract. No search was run yet.

## Your Turn

Do Exercises 1 and 2 in the class. Exercises 3 and 4 can wait until after it, but do them before lesson 24.

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: Which answers are positions

**(a)** Change the `if` line of the draft's `meets`, so that it asks for `None` and for nothing else. Before you run the
judge: which call stops it now, and why?

**(b)** Add the range clause to the last line, before the test that reads `xs[r]`. Run the judge. Which answer does it
show now, and which clause of the search does that answer break?

**(c)** A classmate writes this in the place of the range clause, and calls it "the positions that Python can read":

```{.python .norun}
-len(xs) <= r < len(xs)
```

She is right about Python. For 0 in `[0]`, which wrong answer does her check accept? What did Python do? Which search of
`programs.py` answers so? (In that file, `A if question else B` gives `A` when the question holds, and `B` when it does
not.)

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The line is `if r is None:`. The judge stops at the same call as before:

~~~text
meets([], 0, 0) stops with IndexError: list index out of range
judge: not accepted
~~~

The answer 0 is not `None`, so now the draft goes on to its last line. There it reads `xs[0]` of an empty list.

**(b)** The last line is now:

```{.python .norun}
    return 0 <= r < len(xs) and xs[r] == t
```

The judge shows the answer 1, for 0 in `[0, 0]`:

~~~text
meets([0, 0], 0, 1) gives True; it should give False
judge: not accepted
~~~

Position 1 holds the target, and so does position 0. The answer 1 breaks `earliest`, which nobody has written yet.

**(c)** Her check accepts -1. Python read `xs[-1]` as the last element of the list, which is 0, the target. The search
is `back_idx`: it counts from the end.
::::::

### Exercise 2: No earlier position

**(a)** Write the clause that is missing, until the judge has nothing more to say of `meets`: its next message is about
`from_signed`. In Python, `!=` is "different from".

**(b)** For 0 in `[1, 0, 0]`, write by hand what your new test asks when `r` is 1, when `r` is 2, and when `r` is 0.
Which clause refuses 0?

**(c)** A classmate has `range(r + 1)` in that test. For which answers does her check give `True`? What is the first
call that the judge shows her?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** This is the whole function:

```{.python .norun}
def meets(xs: list[int], t: int, r: int | None) -> bool:
    """Is r the position of the first t in xs, or None when t is absent?"""
    if r is None:
        return t not in xs
    return (
        0 <= r < len(xs)
        and xs[r] == t
        and all(xs[j] != t for j in range(r))
    )
```

The judge goes on to the other function:

~~~text
from_signed(-1) gives -1; it should give None
judge: not accepted
~~~

**(b)** The new test asks about the positions before `r`:

- `r` is 1: is `xs[0]`, which is 1, different from 0? Yes. The answer 1 is accepted.
- `r` is 2: are `xs[0]` and `xs[1]` different from 0? No, `xs[1]` is 0. The answer 2 is refused.
- `r` is 0: there is no earlier position, so there is nothing to ask, and this test is `True`.

The clause that refuses 0 is `hit`: `xs[0]` is 1, and not the target.

**(c)** For `None` only, when the target is absent. At a position `r`, `hit` asks that `xs[r]` is the target, and her
test, which goes as far as `r`, asks that it is not. The judge shows her a right answer that is refused:

~~~text
meets([0], 0, 0) gives False; it should give True
judge: not accepted
~~~
::::::

### Exercise 3: From Dafny's form to Python's

`signed_idx`, in `programs.py`, answers as `FirstIdx` does in [lesson 22's lab](l22_lab_loop_invariant.md): -1 for an
absent target.

**(a)** What are the right answers to these three calls in Lean, in Dafny and in Python?

- 0 in `[5, 0, 8]`
- 5 in `[5, 0, 8]`
- 7 in `[5, 0, 8]`

**(b)** Write `from_signed(r)`. It takes an answer in Dafny's form and gives the same answer in Python's form. A number
that is not an answer in Dafny's form stays as it is. Run the judge until it accepts.

Its last lines try your contract on the six searches. The two that are right have to be accepted on every call. The four
wrong ones have to be refused on some call, and the judge shows it.

**(c)** A classmate writes this:

```{.python .norun}
    return None if r < 0 else r
```

It gives `None` when `r` is negative, and `r` when it is not. Think of a search in Dafny's form that answers -2 for an
absent target. Which of [lesson 21's clauses](l21_concept_dafny_conditions.qmd#c3-clauses) does it break? What do your
two functions say of that answer, and what do hers?

**(d)** Another classmate writes this, which gives `r` when it is positive, and `None` when it is not:

```{.python .norun}
    return r if r > 0 else None
```

Which right answer does he lose?

**(e)** Somebody searches for 5 in `[-5, 5]`. What does `first_idx` answer? Can the same call be made in Lean and in
Dafny?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** One answer in each row, in three forms:

| Call | Lean | Dafny | Python |
|------|------|-------|--------|
| 0 in `[5, 0, 8]` | `some 1` | 1 | 1 |
| 5 in `[5, 0, 8]` | `some 0` | 0 | 0 |
| 7 in `[5, 0, 8]` | `none` | -1 | `None` |

**(b)** The body has one line:

```{.python .norun}
    return None if r == -1 else r
```

The judge ends with:

~~~text
first_idx: accepted on every call
last_idx: refused, for 0 in [0, 0] it answers 1
back_idx: refused, for 0 in [0] it answers -1
next_idx: refused, for 0 in [0] it answers 1
zero_idx: refused, for 0 in [0] it answers None
signed_idx: accepted on every call
judge: accepted
~~~

`zero_idx` loses position 0. In `first_idx(xs, t) or None`, Python gives what is on the left of `or`, unless that counts
as false: then it gives `None`. The answer 0 counts as false
([section 2 of the concept page](l23_concept_python_contract.qmd#c2-zero)).

**(c)** It breaks the range clause, `-1 <= r < |s|`.

- With yours, -2 stays -2, and `meets` refuses it.
- With hers, -2 becomes `None`, and `meets` accepts it, since the target is absent. The mistake of the search is hidden.

**(d)** Position 0. It becomes `None`.

**(e)** `first_idx` answers 1. The call cannot be made in the other two:

- in Lean, -5 is not a `Nat`;
- in Dafny, the list is a `seq<nat>`, and Dafny could not prove, at the call, that -5 is a `nat`.
::::::

### Exercise 4: What did the judge run?

**(a)** Read `judge.py`, without writing. Which lists, which targets and which answers does it try with `meets`? How many
answers does it say that it tried?

**(b)** Describe a `meets` that is wrong and that this judge accepts.

**(c)** Describe a search that is wrong and that your `meets` accepts on every call that the judge makes. Is your
contract at fault?

**(d)** A classmate's `meets` has one line, below an `import programs` at the top of the file:

```{.python .norun}
    return r == programs.first_idx(xs, t)
```

The judge accepts it. Would you hand it in as a contract?

**(e)** Judge this: "Comparator accepted my Lean search, Dafny verified my loop, and the judge accepted this. So the
search is proved in three languages."

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** It tries these:

- **Lists:** every list of at most 3 values out of 0, 1 and 2.
- **Targets:** 0, 1, 2 and 3.
- **Answers,** for a list of $n$ values: `None`; the numbers from 0 to $n$, where the last one is past the end; and the
  negative ones from -1 to $-(n + 1)$.

It says that it tried 1296 answers to 160 calls.

**(b)** For example, one that is right for the lists of at most 3 elements, and gives `True` for every answer when the
list has more.

**(c)** For example, a search that is right for every other target, and answers `None` when the target is 48611, as
`code_idx` did in [section 3 of lesson 20](l20_concept_first_occurrence.qmd#c3-test). The contract is not at fault: for
48611 in `[48611]`, it refuses that answer. Nobody made the call.

**(d)** No. It is right only if `first_idx` is, and it does not say what is asked. A mistake in that search would be a
mistake in the contract too, and no answer of `first_idx` would ever be refused. The judge cannot tell, since on its
cases `first_idx` gives the right answers.

**(e)** It is proved in two. The Lean proof speaks of `firstIdx`, and Dafny's speaks of `FirstIdx`: those are two
programs, and the Python search is another one. In Python you wrote a contract, and it was tried on small cases. Of the
search in Python nothing is proved, and nothing is known from this run about the lists that nobody ran.
::::::

## Summary

You wrote the contract of lesson 20's search as a check that Python runs: which answers are positions, what the position
answered holds, and what the earlier ones do not hold. Then you translated an answer in Dafny's form into Python's, and
the judge tried your contract on six searches.

For `meets`, the judge prints two counts: 1296 answers, to 160 calls. "Accepted" is about those cases. It is no proof,
neither of the contract nor of a search.

Keep the folder `l23_lab_python_contract` with your `work.py`: lesson 24 uses this contract.
