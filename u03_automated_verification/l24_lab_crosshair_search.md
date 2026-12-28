---
title: "Lab: CrossHair on a Search: Counterexamples, Limits and a Log"
unit: "III"
lesson: 24
type: lab
tags: [python, crosshair, counterexample, regression-test, log]
difficulty: intermediate
duration: "45 mins"
---

# Lab: CrossHair on a Search: Counterexamples, Limits and a Log

**Goal:** give CrossHair a contract that a wrong search can break, keep the counterexample as a regression test, write a
log of runs that somebody else can repeat, and judge what the log says. This is Lab 10. It goes with the concept page,
[CrossHair on a Search: Counterexamples, Limits and a Log](l24_concept_crosshair_search.qmd).

## Setup

### Get the lab and run the judge

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l24_lab_crosshair_search`, in `u03_automated_verification`. Today's work is in that folder. The environment is the one
of your `python24`, which you made in [section 1 of the concept page](l24_concept_crosshair_search.qmd#c1-install):
activate it in a terminal, and in the same terminal go to the lab's folder. Then run:

```bash
python judge.py
```

It takes a few seconds. Open the folder in your editor while you wait. It has four files:

- `contract.py` has `meets(xs, t, r)`, the contract of [lesson 23's lab](l23_lab_python_contract.md), finished. Compare
  it with yours. You do not edit it.
- `searches.py` has three searches with their contract. You do not edit it.
- `work.py` is yours. It arrives with `last_idx`, a wrong search with a colleague's clause; `test_first`, a test; and
  `TOOL` and `LOG`, the log, which has no row yet.
- `judge.py` tries your work. You do not edit it.

The search is that of [lesson 20](l20_concept_first_occurrence.qmd#c1-clauses): the first occurrence of a target `t` in a
list `xs`. Lesson 20 gave its contract three clauses, `hit`, `earliest` and `missing`. In Python,
[lesson 23](l23_concept_python_contract.qmd#c4-out) added a fourth, the range clause.

The judge works in this order, and it stops at the first thing that is not right:

1. It runs CrossHair on `last_idx`, and tries your clause on small lists.
2. It tries your test on a right search and on `last_idx`.
3. It repeats each run of your log.

When all is well, its last line is:

~~~text
judge: accepted
~~~

You will also run CrossHair yourself, on one function at a time. In the lab's folder:

```bash
crosshair check --report_all --max_uninteresting_iterations 20 work.last_idx
```

The last word is the file's name without `.py`, a point, and the function's name. The number is the limit. From here on,
this page says "with limit 20" for this command, and "with limit 5" for the same command with 5 in the place of 20.

## Step 1: Read the failure

This is the colleague's `last_idx`:

```{.python .norun}
def last_idx(xs: list[int], t: int) -> int | None:
    """
    post: __return__ is None or xs[__return__] == t
    """
    found = None
    for i in range(len(xs)):
        if xs[i] == t:
            found = i
    return found
```

The clause says, in words: the answer is `None`, or the position answered holds the target. On this file, `python judge.py`
prints:

~~~text
work.last_idx, limit 20: not confirmed; it should be: counterexample
judge: not accepted
~~~

Read the first line in three parts:

- **The run:** CrossHair on `last_idx`, with limit 20.
- **What it said:** `Not confirmed.` It found no counterexample, and it did not finish every path.
- **What is right:** a counterexample, because the search is wrong. For 4 in `[4, 2, 4]` it answers 2, and position 0
  holds 4 too.

Is the limit too low? Run CrossHair on `work.last_idx` with limit 100. It says `Not confirmed.` again.

Now ask the clause about the call that you know. The answer is 2, and position 2 of `[4, 2, 4]` holds 4, so the clause
says `True`. It accepts the wrong answer. On that call the tool has nothing to find, whatever its limit is.

The fault is in the contract, not in the limit.

## Your Turn

Do Exercises 1 and 2 in the class. Exercises 3 and 4 can wait until after it, but do them before lesson 25.

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: A clause that can be broken

**(a)** Which two of lesson 20's clauses are missing from the colleague's line? Leave the search as it is, wrong, and
write the `post:` line of `last_idx` with `meets`, which `work.py` already imports. Run the judge. When your clause is
right, its first line begins with `post: right`, and what it says next is about `test_first`.

**(b)** With the new clause, does a run with limit 5 have to find something? Answer first. Then run CrossHair on
`work.last_idx` with limit 5, and with limit 20. Write down the command and the line of each run: you need them in
Exercises 2 and 3.

**(c)** Step 1 and your run with limit 5 both said `Not confirmed.` Is the reason the same? How can you tell?

**(d)** A classmate writes `post: False`. CrossHair finds a counterexample at once. What does it show about `last_idx`?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `earliest` and `missing`. The colleague's line is `hit` alone. It lacks lesson 23's range clause too: for 4
in `[4, 2, 4]` it accepts -1, since Python reads `xs[-1]` as the last 4. `meets` has all four. The new line is the one
that `first_idx` has in `searches.py`:

```{.python .norun}
    post: meets(xs, t, __return__)
```

**(b)** No. The search is wrong, but the run may stop before it tries a call that shows it. With limit 5, CrossHair
prints:

~~~text
work.py:6: info: Not confirmed.
~~~

With limit 20:

~~~text
work.py:6: error: false when calling last_idx([2, 2, 2], 2) (which returns 2)
~~~

As on the concept page, the folder before `work.py` is left out.

**(c)** No. To tell, ask each clause about an answer that you know to be wrong: 2, for 4 in `[4, 2, 4]`.

- The old clause accepts it, and no limit repairs that. In Step 1 the reason was the clause.
- The new clause refuses it, so there is something to find. With limit 5 the reason was the limit: limit 20 found it.

**(d)** Nothing. That clause refuses every answer, the right ones too, so a right search would get a counterexample as
well. The judge says it with the empty list, where `None` is the right answer:

~~~text
post: for 0 in [], the answer None gives False; it should give True
judge: not accepted
~~~
::::::

### Exercise 2: Keep the counterexample

**(a)** Replay the call that CrossHair printed in Exercise 1. In the lab's folder, write a file of your own, `replay.py`.
It imports `meets`, `first_idx` of `searches.py` and `last_idx` of `work.py`. For that call, print the answer of
`last_idx` and what `meets` says of it, and then the same for `first_idx`.

**(b)** The draft of `test_first` in `work.py` has one call, 4 in `[4, 2, 5]`. Does it fail on `last_idx`? Why?

**(c)** Write `test_first(search)` with two calls: the one that CrossHair printed, and lesson 20's, 4 in `[4, 2, 4]`. Run
the judge, and repair the test until its next message is about `TOOL`.

**(d)** A classmate copies the tool's answer into her test, as well as its call. What does her test say of `last_idx`, and
of `first_idx`?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** One way to write it:

```{.python .norun}
from contract import meets
from searches import first_idx
from work import last_idx

xs, t = [2, 2, 2], 2
print(last_idx(xs, t), meets(xs, t, last_idx(xs, t)))
print(first_idx(xs, t), meets(xs, t, first_idx(xs, t)))
```

It prints:

~~~text
2 False
0 True
~~~

**(b)** No. The target is in that list once, so its first position and its last one are the same. The judge says so when
it gets to the draft:

~~~text
test_first passes on last_idx, which is wrong
judge: not accepted
~~~

**(c)** Both answers are 0, the first position:

```{.python .norun}
def test_first(search):
    assert search([2, 2, 2], 2) == 0
    assert search([4, 2, 4], 4) == 0
```

**(d)** This is her line:

```{.python .norun}
    assert search([2, 2, 2], 2) == 2
```

It passes on `last_idx`, the wrong search, and fails on `first_idx`, the right one. The 2 in CrossHair's line is what the
wrong search returned. The call comes from the tool, and the answer that a test asks for comes from the contract.
::::::

### Exercise 3: The log

A row of `LOG` has the form of the comment in `work.py`: the function, the limit and the result. The function is written
as in the command, `"work.last_idx"`. The result is one of these four:

- `"counterexample"`;
- `"not confirmed"`;
- `"confirmed"`;
- `"blocked"`.

**(a)** Before any run, read `searches.py` and predict the result of each of its three searches, with limit 20.

**(b)** Run CrossHair on each of the three, with limit 20. Write a row for each, and one for each of your two runs of
Exercise 1. In `TOOL` put the version of CrossHair, between quotation marks: `python -m pip list` shows it, beside
`crosshair-tool`. Run the judge until it accepts.

**(c)** For each of the three searches: what in the function explains its result?

**(d)** `noted_idx` is right. Does its row say so? What would you run in its place?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Compare your prediction with the last three rows below.

**(b)** This is the log. The order of the rows does not matter:

```{.python .norun}
TOOL = "0.0.118"
LOG = [
    ("work.last_idx", 5, "not confirmed"),
    ("work.last_idx", 20, "counterexample"),
    ("searches.first_idx", 20, "not confirmed"),
    ("searches.noted_idx", 20, "blocked"),
    ("searches.pair_idx", 20, "confirmed"),
]
```

The line for `noted_idx` has the word `error:`, and it is not a counterexample: after that word it says
`SideEffectDetected`. With this log the judge prints:

~~~text
post: right on small lists, and CrossHair finds a counterexample
test_first: fails on last_idx, passes on first_idx
log: 5 runs repeated, each as noted
judge: accepted
~~~

**(c)** What explains each result:

- `first_idx`, not confirmed: it has a loop over a list of any length, so there are always longer lists to try.
- `noted_idx`, blocked: it writes to a file, and CrossHair refuses that.
- `pair_idx`, confirmed: it has no loop, it writes to no file, and nothing in it hides, as `sha256` did in
  [section 3 of the concept page](l24_concept_crosshair_search.qmd#c3-hidden). CrossHair came to the end of its paths.

**(d)** No. The tool stopped at `open`, before the function gave its answer, so the row says nothing about the answer.
Run `first_idx`: `noted_idx` takes its answer from there, and `first_idx` writes nothing.
::::::

### Exercise 4: What does the log establish?

This exercise is the last part of the goal: to judge what a log says. Your log has five rows, and the judge accepted it.
Does the log support each of these sentences? If not, what does it support?

**(a)** "`last_idx` does not meet its contract."

**(b)** "`first_idx` is right: CrossHair found nothing with limit 20."

**(c)** "`pair_idx` meets its contract for every two numbers and every target."

**(d)** "`first_idx` is right on lists of two, since `pair_idx` is confirmed."

**(e)** "The judge accepted the log, so anybody will get these results."

**(f)** Write one sentence about `first_idx` for a report. Where in the course is there a stronger one?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Yes. The log has a counterexample, and in Exercise 2 you replayed it without CrossHair. The contract asks for what
we want, the first position, so the fault is in the search.

**(b)** No. It supports this: that run found no counterexample. With limit 5, `last_idx` got the same result, and it is
wrong.

**(c)** Yes, as CrossHair's word: it says that it finished every path.

**(d)** No. They are two programs, and that row is about `pair_idx`. The row of `first_idx` says `"not confirmed"`.

**(e)** No. The judge repeated the runs on this computer, with this version of CrossHair. The log says what to run, so
somebody else can repeat them. To know what they get, they have to do it.

**(f)** For example: "CrossHair 0.0.118, limit 20, contract `meets`: not confirmed, no counterexample; it passes the
regression test." It names the tool, the limit and the contract, and it does not say "right".

The stronger sentences are in
[lesson 20's lab](l20_lab_first_occurrence.md#exercise-3-no-earlier-one-and-the-verdict) and
[lesson 22](l22_concept_loop_invariant.qmd#c5-both). They prove the clauses for every list: of a search in Lean, and of a
method in Dafny. Those are other programs, and not this `first_idx`.
::::::

## Summary

You gave CrossHair a contract that a wrong search can break, and you kept the call that it found as a regression test.
Then you wrote a log of runs, each with its function, its limit and its result, under the version of the tool.

**Hand in** your `work.py`, and the four lines that the judge prints for it.

"Accepted" says that the runs of your log were repeated here, with the same results. The judge also tried your clause, on
lists of at most three numbers, each 0 or 1, and your test, on two searches. It is no proof of any search.
