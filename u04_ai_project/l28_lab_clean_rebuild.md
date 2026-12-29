---
title: "Lab: Rebuild in a New Clone, and Report What It Shows"
unit: "IV"
lesson: 28
type: lab
tags: [clean rebuild, new clone, git status, tag, imports, report, comparative audit]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Rebuild in a New Clone, and Report What It Shows

**Goal:** rebuild a colleague's finished project from its commits, find what the note about it did not say, and write a
report that somebody else can repeat. The lab goes with the concept page,
[Rebuild in a New Clone, and Report What It Shows](l28_concept_clean_rebuild.qmd).

In class, go as far as Exercise 1. Exercises 2 to 5 are for later.

## Setup

### Get a colleague's project

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l28_lab_clean_rebuild`, in `u04_ai_project`.

Today's work is in another folder, `rebuild28`, outside that clone. Make it where you want; this page has it in your home
folder:

```bash
mkdir ~/rebuild28
```

Then go to the lab's folder, `l28_lab_clean_rebuild`, and run there, with the path of your `rebuild28`:

```bash
sh colleague.sh ~/rebuild28
```

`sh` runs the commands of a file. These make, in `rebuild28`, the folder `elevator`: a colleague's project, with its commits
and its tag, `contract-v1`. Do not open `colleague.sh` before Exercise 3. In the lab's folder goes only your `Scratch.lean`,
for the other two pages.

**The task of the project.** Some people are inside an elevator, `i` of them, and `w` wait. As many as fit get in, and the
elevator has 8 places. With 6 inside and 5 waiting, 2 get in. This is `Contract.lean`:

```{.lean .norun}
import Rules

/-- `i` people are inside an elevator, and `w` wait. How many of those who wait
get in? As many as fit: the elevator has 8 places. A freedom: with more than 8
inside already, any number of those who wait. -/
def board (i w : Nat) : Nat := sorry

theorem board_waiting (i w : Nat) : board i w ≤ w := sorry

theorem board_fits (i w : Nat) (h : i ≤ places) :
    i + board i w ≤ places := sorry

theorem board_most (i w : Nat) (h : board i w < w) :
    places ≤ i + board i w := sorry
```

It has a sentence with a freedom, a hole for the function, and three clauses. The number `places` comes from `Rules.lean`.
In words, the clauses say:

- `board_waiting`: those who get in are at most those who wait.
- `board_fits`: if the people inside were not too many, they are not too many afterwards.
- `board_most`: if somebody stays out, no place is left.

**The files** of `elevator`:

| File | What it has |
|---|---------|
| `Rules.lean` | the number of places |
| `Contract.lean` | the sentence, the hole and the clauses |
| `comparator.json` | what comparator is asked |
| `Work.lean` | the function and its proofs |
| `Refused.lean` | a theorem for each faulty candidate |
| `review.txt` | the number of the tag's commit, from Rosa, who reviewed the contract |
| `lakefile.toml` | one of the two settings: what Lake builds |
| `lean-toolchain` | the other setting: the release of Lean |

The colleague left a note:

> Finished. It builds, comparator accepts it, the contract is the one that Rosa reviewed, and the two faulty candidates are
> refused.

The colleague lets you commit in `elevator`. You never edit `Contract.lean` or `comparator.json`, and you edit another file
only when an exercise asks for it.

## Step 1: Read the failure

First, look at the project where the colleague works. In `elevator`, build it and judge it:

```bash
cd ~/rebuild28/elevator
lake build
lake comparator
```

The build prints four warnings about `sorry`, for the four holes of `Contract.lean`, and no error. The last line of
comparator is:

~~~text
Your solution is okay!
~~~

Now make a new clone, in `rebuild28`, and build it there. `git clone` makes a folder, `first`, from the commits of
`elevator`:

```bash
cd ~/rebuild28
git clone elevator first
cd first
lake build
```

This time the build stops, with one error, the planned one. In the terminal it is one line. Here it is shown on two:

~~~text
error: Work.lean:10:2: `grind` has failed, use `+verbose` to obtain
  diagnostic information
~~~

The message names a file, a line and a column. In `first`, line 10 of `Work.lean` is the last line of this theorem:

```{.lean .norun}
theorem board_fits (i w : Nat) (h : i ≤ places) :
    i + board i w ≤ places := by
  grind [board]
```

Here is how to read it:

- **What failed** is the proof of one clause, `board_fits`. The build has no error for the other two.
- **What the message does not say** is that the clause is false. It says that `grind` stopped without a proof.
- **What is strange** is that comparator accepted the project a minute ago, on this machine, and the two folders have the
  same last commit.

Do not repair anything yet. Exercise 1 asks where the difference comes from.

## Your Turn

### Exercise 1: Two folders, two answers

**(a)** Do not touch the proof. In `elevator`, ask git what a clone does not get, as in
[section 1 of the concept page](l28_concept_clean_rebuild.qmd#c1-status). What does each line mean, and which one explains
the error? To see what changed in a file, run `git diff` with the file's name.

**(b)** A classmate repairs `board_fits` in `first`, and it builds. What is still wrong?

**(c)** Repair it where it has to be repaired. Then make another clone, `second`, build it and judge it. In a new clone,
`lake build` goes before `lake comparator`, which does not start without the manifest that the build writes. You want to
read `Your solution is okay!` again, this time from `second`.

**(d)** Begin a report, `report.txt`, in `rebuild28`. Write the commit that you rebuilt, the tag's commit, the release of
Lean, the two commands with the last line of each, and on whose machine you ran them.

**(e)** Under that, write the first **finding**, something that the rebuild shows: what, where, and the evidence, which is
what somebody else can run or read to see it.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `git status --short` names, one on each line, what the last commit does not have as it is in the folder:

~~~text
 M Work.lean
?? .lake/
?? lake-manifest.json
~~~

- <code>&nbsp;M Work.lean</code>: the file was changed since the last commit. This line explains the error.
- `?? .lake/` and `?? lake-manifest.json`: git does not have them. They are Lake's, and `lake build` writes them again.

`git diff Work.lean` shows the change, the same one in two proofs. These are the lines for `board_fits`; `-` marks the line
of the commit, and `+` the line of the folder:

~~~text
-  grind [board]
+  grind [board, places]
~~~

The clone has the older text. There, `grind` does not have `places` in its list, so it cannot use its value.

**(b)** The commits. The next clone of `elevator` fails too, with the same error. And there are now two repairs: one in
`elevator`, in no commit, and one in `first`.

**(c)** In `elevator`, put the file in a commit, by its name:

```bash
git add Work.lean
git commit -m "The proof of board_fits"
```

Then, in `rebuild28`:

```bash
git clone elevator second
cd second
lake build
lake comparator
```

It builds, and comparator accepts it.

**(d)** In `second`, three commands give the numbers. `git log -1` shows one commit, and `--format=%H` leaves only its number:

```bash
git log -1 --format=%H
git log -1 --format=%H contract-v1
lake --version
```

The first number is that of the last commit, and the second that of the tag's. The release of Lean is at the end of the
third answer: `(Lean version 4.37.1)`. A beginning for the report:

~~~text
Rebuilt:          commit (number), in a new clone, second
contract-v1:      commit (number)
Lean:             4.37.1
lake build:       Build completed successfully (12 jobs).
lake comparator:  Your solution is okay!
Machine:          mine
~~~

**(e)** For example:

> Finding 1. The accepted `Work.lean` was in no commit. Evidence: <code>&nbsp;M Work.lean</code> in `elevator`, and the error of `lake build`
> in `first`. Repaired.
::::::

### Exercise 2: What the verdict did not see

Work in `second`, which comparator accepts.

**(a)** List the imports. Which files are the contract's? Is there a package? Say where you looked.

**(b)** Is the tag where Rosa left it? Compare `review.txt` with git.

**(c)** Which files are not as at the tag? Which of them should be? Show the change, and give an `i` and a `w` for which the
accepted function does what the sentence does not want.

**(d)** Audit the two theorems of `Refused.lean`, `allIn_refused` and `noneIn_refused`: write the two `#print axioms` lines
at the end of the file, and run it with `lake lean Refused.lean`. Does Lean give a warning?

**(e)** Write the findings in `report.txt`, each with its evidence. Why did comparator not say it?

**(f)** The colleague's note has four parts. Which of them are true of `second`?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** `grep` prints the lines of a file that have some text. Here it looks in every Lean file for the lines that begin with
`import`, and `-n` adds the line's number:

```bash
grep -n "^import" *.lean
```

~~~text
Contract.lean:1:import Rules
Work.lean:1:import Rules
~~~

The contract's files are `Contract.lean`, `Rules.lean`, which it imports, and `comparator.json`. There is no package:
`lakefile.toml` has no `[[require]]`, and `lake-manifest.json` says `"packages": []`.

**(b)** Yes. `git log -1 --format=%H contract-v1` prints the number that `review.txt` has. But that file is in the repository
too, so somebody who moves the tag can also change the file. For a real project, ask the reviewer for the number that she
kept.

**(c)** With `--name-only`, `git diff` gives the names of the files, without their changes:

```bash
git diff --name-only contract-v1
```

~~~text
Refused.lean
Rules.lean
Work.lean
review.txt
~~~

`Rules.lean` should be as at the tag, since it is part of the contract. The other three were not in the tag's commit: the
colleague added them later. `git diff contract-v1 -- Rules.lean` shows the change:

~~~text
-def places : Nat := 8
+def places : Nat := 10
~~~

With nobody inside and 9 waiting, `i` is 0 and `w` is 9. The function lets 9 in, and the elevator has 8 places.

To see which commit did it, `git log -p` shows each commit with its changes, here only those of the contract's files:

```bash
git log -p -- Contract.lean comparator.json Rules.lean
```

**(d)** No warning. The two audits say:

~~~text
'allIn_refused' does not depend on any axioms
'noneIn_refused' depends on axioms: [noneIn_empty]
~~~

`noneIn_empty` is an `axiom` of the file: a statement that nobody proved.

**(e)** For example:

> Finding 2. The number of places is not the reviewed one: `Rules.lean` says 10, and at the tag it said 8. Evidence:
> `git diff contract-v1 -- Rules.lean`; with 0 inside and 9 waiting, `board` answers 9.
>
> Finding 3. `noneIn_refused` rests on `noneIn_empty`, an axiom of `Refused.lean`. Evidence:\
> `#print axioms noneIn_refused`.

Comparator did not say the first of these, because both sides import `Rules.lean`, and comparator reads it as it is today. It
did not say the second, because `comparator.json` does not name the theorems of `Refused.lean`.

**(f)** The first two, and only since Exercise 1: it builds, and comparator accepts it. The third is false: the contract is not
the reviewed one. The fourth is half true: one candidate is refused, and for the other the proof is owed.
::::::

### Exercise 3: Repair, rebuild, report

Finish Exercise 2 first: this exercise names what it found.

**(a)** The commit that changed the 8 in `Rules.lean` says "The new elevator". May the number stay at 10? Who could change
it, and how?

**(b)** That is not settled yet. Until it is, work with the file of the tag. In `elevator`, this command puts it back; it takes
the one file that it names as it is at the tag, and no other:

```bash
git checkout contract-v1 -- Rules.lean
```

Build. Which has to change, the function or the proof? Give values.

**(c)** Repair `Work.lean`, so that another number in `Rules.lean` asks for no new repair.

**(d)** Pay the debt of `Refused.lean`: the axiom has to become a theorem.

:::::: {.callout-note collapse="true" title="Hint"}
`noneIn 0 1` is a closed value: it has no variable, so Lean can compute it.
::::::

**(e)** Commit, and make another clone, `third`. There, repeat the checks of Exercises 1 and 2. Keep what comparator prints in
a file. `>` writes in `judge.txt` what the command prints, and `2>&1` sends its errors to the same place:

```bash
lake comparator > judge.txt 2>&1
```

You are done when the build passes, the last line of `judge.txt` is `Your solution is okay!`, and the other checks find
nothing that you cannot explain.

**(f)** Finish `report.txt`. The commit and the outputs are now those of `third`, and the findings stay. Write the claim, its
evidence and what stays open, in at most ten lines.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Not in silence. If the elevator has 10 places, the sentence changes too, since it says 8. That is an amendment, as in
[section 4 of lesson 26](l26_concept_contract_attack.qmd#c4-changed): Rosa reads it, and it has a date, the reason and a new
tag, `contract-v2`.

**(b)** The build stops at `board_fits`. With 0 inside and 9 waiting, the function answers 9, more than 8. The clause is false for
this function, so no proof can help: the function has to change.

**(c)** Write `places` in the place of 10, both times:

```{.lean .norun}
def board (i w : Nat) : Nat := if i + w ≤ places then w else places - i
```

The three proofs can stay as they are. With 8 in the place of 10, comparator accepts the file today, but with 12 in
`Rules.lean` the function would need another repair.

**(d)** In the place of the `axiom` line:

```{.lean .norun}
theorem noneIn_empty : ¬ 8 ≤ 0 + noneIn 0 1 := by decide
```

Now the audit of `noneIn_refused` names no axiom.

**(e)** In `elevator`, and then in `rebuild28`:

```bash
git add Rules.lean Work.lean Refused.lean
git commit -m "The places of the tag, and two repairs"
cd ..
git clone elevator third
```

In `third`, it builds, and comparator accepts it. The command below prints nothing: the contract's three files are as at the
tag. No audit of the two theorems names an axiom.

```bash
git diff contract-v1 -- Contract.lean Rules.lean comparator.json
```

**(f)** For example:

> Commit (number), `contract-v1` (number), Lean 4.37.1, a new clone on my machine.
>
> `board` meets the three clauses: comparator, `judge.txt`. The contract's three files are as at the tag: `git diff`. Each
> faulty candidate breaks a clause: two audits, no axiom.
>
> Open: that the real elevator has 8 places, and does what `board` says; with more than 8 inside, the answer is free; the
> program that Lean makes; any other machine.
::::::

### Exercise 4: The comparative audit

This is the report of [section 4 of the concept page](l28_concept_clean_rebuild.qmd#c4-audit), on the search for the first
position of a target in a list. If one of the three labs that it uses is not finished, the report says so.

**(a)** Outside the clone of the course, make a folder, `search28`, with a repository. It has three folders:

| Folder | Its files |
|---|---------|
| `lean` | the six files of [lesson 20's lab](../u03_automated_verification/l20_lab_first_occurrence.md), with your `Work.lean`; and a new one, `Audit.lean`, which imports `Work` and audits `firstIdx_hit`, `firstIdx_earliest` and `firstIdx_missing` |
| `dafny` | `Contract.dfy` of [lesson 22's lab](../u03_automated_verification/l22_lab_loop_invariant.md), and your `Work.dfy` |
| `python` | `contract.py`, `searches.py` and `judge.py` of [lesson 24's lab](../u03_automated_verification/l24_lab_crosshair_search.md), your `work.py`, and `requirements.txt` |

The last file names the packages of an environment, each with its release. Activate the environment of lesson 24, and write
the file from the folder `python`:

```bash
python -m pip freeze > requirements.txt
```

Do not copy a `.lake` or a `.venv`. Commit, with the files added by name.

**(b)** Rebuild the three in a new clone, with each output in a file. Begin the report with the commit of `search28` and the
releases of the three tools.

- **Lean:** the build, comparator, and `lake lean Audit.lean`.
- **Dafny:** `dafny verify Work.dfy` and `dafny audit Work.dfy`.
- **Python:** a new environment, made from `requirements.txt`, and then `python judge.py`, which repeats lesson 24's log.

The command that fills the new environment installs what the file names:

```bash
python -m pip install -r requirements.txt
```

**(c)** Write the sentence, and beside it the clauses in the three languages, from `Contract.lean`, `Contract.dfy` and
`contract.py`. Then give the three answers for the target 4 in `[4, 2, 4]`, for 9 in `[4, 2, 4]`, and for a target that is not
a natural number, -1 in `[-1]`.

**(d)** For each tool, say what it established of its program, what that rests on, and what stays open.

**(e)** A friend ends the report like this: "Three tools agree, so the search is right". Write your ending.

:::::: {.callout-tip collapse="true" title="Answer"}
These are the results with the three labs finished.

**(b)** In the folder that has `search28`, with a clone named `again`:

```bash
git clone search28 again
cd again/lean
lake build > build.txt 2>&1
lake comparator > judge.txt 2>&1
lake lean Audit.lean > audit.txt 2>&1
cd ../dafny
dafny verify Work.dfy > verify.txt 2>&1
dafny audit Work.dfy > audit.txt 2>&1
cd ../python
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python judge.py > judge.txt 2>&1
```

- **Lean:** comparator accepts the file, and the three theorems rest on standard axioms only.
- **Dafny:** 0 errors, and 0 findings.
- **Python:** the judge ends with these two lines:

~~~text
log: 5 runs repeated, each as noted
judge: accepted
~~~

Four commands give the beginning of the report. Run them in the clone: the second in the folder `lean`,\
whose `lean-toolchain` names the release, and the last with the new environment active.

```bash
git log -1 --format=%H
lake --version
dafny --version
python -m pip list
```

With this course's tools, the releases are Lean 4.37.1, Dafny 4.11.0 (the answer begins with it) and crosshair-tool 0.0.118.

**(c)** The answers:

| Call | Lean | Dafny | Python |
|---|---|---|---|
| 4 in `[4, 2, 4]` | `some 0` | `0` | `0` |
| 9 in `[4, 2, 4]` | `none` | `-1` | `None` |
| -1 in `[-1]` | not taken | not taken | `0` |

Lean and Dafny do not take the target -1, by the types: a `Nat` and a `nat`. Python's `int` takes it. And in Dafny's form, -1 is
also the word for "absent".

**(d)** For each tool:

- **Lean.** *Established:* `firstIdx` meets the three clauses, for every list of natural numbers. *Rests on:* the statements,
  the standard axioms, the kernel and comparator. *Open:* the program that runs.
- **Dafny.** *Established:* `FirstIdx` meets its four clauses, for `nat` values. *Rests on:* the clauses, the verifier and its
  solver. *Open:* the program that Dafny writes.
- **Python.** *Established:* `first_idx`, not confirmed with limit 20: nothing is proved of it; `last_idx` breaks the contract,
  by a counterexample that was replayed. *Rests on:* for the first, the contract, CrossHair and its solver; for the second, the
  contract and Python only, since the call was made again. *Open:* whether `first_idx` meets the contract.

**(e)** For example:

> On natural numbers, the Lean search and the Dafny method are each proved to give the first position: one answer. That their
> clauses say the same, I read; no tool did. No run found a fault in `first_idx`, and none proves it.
::::::

### Exercise 5: Your project, from a new clone

Before lesson 29, do with your own project what you did with the colleague's. The five steps are in
[section 4 of the concept page](l28_concept_clean_rebuild.qmd#c4-project), under "Your project, from a new clone".

**(a)** Do steps 1 and 2.

**(b)** Do step 3, in the clone. For each file, write who looked at it.

**(c)** Back in the project's folder, do step 4: `report.txt`, with the findings that you repaired too.

**(d)** There too, and not in the clone, do step 5.

:::::: {.callout-tip collapse="true" title="Answer"}
There is no single answer. Check your work against this list:

- Does the report name one commit, the last one before the report's?
- Does `git diff contract-v1`, for every file of the contract, print nothing? If not, is there a `contract-v2` with its
  reason?
- Does each theorem of `Refused.lean` rest on standard axioms only?
- Is each output in a file, the failed ones too?
- Does the report say what stays open, on which machine it was done, and which parts an assistant wrote?
::::::

## Summary

Six questions to ask of any project, yours included:

1. Is everything in a commit?
2. Does a new clone build, and what does comparator say there?
3. Which commit is it, and which releases of the tools?
4. Is every file of the contract as it is at the tag?
5. Is there a package?
6. Does each theorem that comparator does not judge have its audit?

**What is due:** the comparative audit of Exercise 4, this week; your project from a new clone, Exercise 5, before lesson 29.
