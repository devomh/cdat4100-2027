---
title: "Lab: Review a Project, File a Finding, and Answer One"
unit: "IV"
lesson: 29
type: lab
tags: [review, reproduce a result, claim, evidence, finding, answer, tag]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Review a Project, File a Finding, and Answer One

**Goal:** repeat the result of a colleague's project, compare each claim of its report with its evidence, write findings
that somebody else can check, and answer a review. The lab goes with the concept page,
[Review a Project, File a Finding, and Answer One](l29_concept_review_finding.qmd).

In class, go as far as Exercise 2. Exercises 3 to 5 are for later.

## Setup

### Get a project and its review

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l29_lab_review_finding`, in `u04_ai_project`.

The project that you review goes in another folder, `review29`, outside that clone. Make it where you want; this page has
it in your home folder:

```bash
mkdir ~/review29
```

Then go to the lab's folder, `l29_lab_review_finding`, and run there, with the path of your `review29`:

```bash
sh colleague.sh ~/review29
```

The script makes the folder `share` in `review29`: a colleague's project, with its commits, its tags `contract-v1` and
`review-1`, and its outputs. It builds the project and runs comparator, so it takes a moment. The last line that it prints
begins with `Made:`.

**The task of the project.** There are `n` cookies for `k` children. Each child gets the same number, and as many as there
are cookies for. By hand: with 11 cookies and 4 children, each child gets 2, and 3 cookies are left. This is the
`Contract.lean` of `share`:

```{.lean .norun}
/-- `n` cookies for `k` children. How many does each child get? The same
number for all, and as many as there are cookies for. -/
def each (n k : Nat) : Nat := sorry

theorem each_fits (n k : Nat) : k * each n k ≤ n := sorry

theorem each_most (n k : Nat) (h : 0 < k) : n - k * each n k < k := sorry
```

**The report.** The colleague handed over the tag `review-1`, with `report.txt`. In your copy, two long numbers stand in the
place of `NUMBER`, the commit that the report judges, and of `TAGGED`, the commit of `contract-v1`:

```text
Project share. Commit: NUMBER
contract-v1: TAGGED
Lean 4.37.1, my machine. The outputs: build.txt and judge.txt.
Claim 1. `each` meets the two clauses of the contract.
  lake comparator: Your solution is okay!
Claim 2. When the cookies are given out, fewer cookies than children are
  left, for every number of cookies and of children.
  each_most, in Work.lean; its audit has the three standard axioms only
Claim 3. The contract refuses the two faulty candidates.
  lake lean Refused.lean: no error; the audits name no axiom
Claim 4. The contract is the one that Rosa reviewed.
  git diff contract-v1 -- Contract.lean comparator.json: nothing
Open: the program that Lean makes.
```

**The review.** The lab's folder has `findings.txt`, a review of `share` as an assistant could write it. It was written for
this lab, and no assistant was run:

```text
Finding 1. Claim 2 falls. With 8 cookies and 3 children, each child gets 2,
  and 3 are left. 3 is not fewer than 3.
Finding 2. Claim 1 falls. The audit of each_fits answers [propext], so
  each_fits rests on something that nobody proved.
Finding 3. The first line of the report falls. It names one commit, and
  review-1 is another one, so the report does not speak of the project that
  was handed over.
Finding 4. The name `each` says little. I suggest `cookiesForEach`.
```

**Two folders, two projects.** Each one has its own `Contract.lean`, `comparator.json` and `Work.lean`:

- **`share`, in `review29`,** is the colleague's project. The colleague lets you commit there, and Exercise 4 asks you to.
- **The lab's folder** is about one finding, stated in Lean. Your work goes in its `Work.lean`. You do not edit its
  `Contract.lean` or its `comparator.json`. `lake build` builds it, and when the build passes, `lake comparator` judges
  it. It also has a folder `share`, with the files that the script starts from: leave that one alone.

## Step 1: Read the failure

The assistant wrote its first finding in Lean too. This is the `Contract.lean` of the lab's folder:

```{.lean .norun}
/-- The function of the project `share`, as its `Work.lean` has it. -/
def each (n k : Nat) : Nat := n / k

/-- The case of the finding: so many cookies, for so many children. -/
def cookies : Nat := sorry
def children : Nat := sorry

/-- In this case the cookies that are left are not fewer than the children:
claim 2 of the report is false. -/
theorem finding : ¬ cookies - children * each cookies children < children :=
  sorry
```

It has the colleague's function, two holes for the case, and the theorem `finding`: claim 2 is false in this case. The
`Work.lean` that you got fills the holes with the assistant's case:

```{.lean .norun}
def each (n k : Nat) : Nat := n / k

/-- The case of the assistant's Finding 1. -/
def cookies : Nat := 8
def children : Nat := 3

theorem finding :
    ¬ cookies - children * each cookies children < children := by
  decide
```

In the lab's folder, run:

```bash
lake build
```

The build stops, with one error in `Work.lean`:

~~~text
error: Work.lean:9:2: Tactic `decide` proved that the proposition
  ¬cookies - children * each cookies children < children
is false
~~~

Read two words of it: `decide` **proved** that the statement is **false**. Lean computed the case, and you can do it by
hand. With 8 cookies and 3 children, each child gets 2. So 6 cookies are given out, and 2 are left, not 3 as the finding
says. And 2 is fewer than 3, which is what claim 2 says. This case does not break the claim.

**What the message does not say:** that claim 2 is true. Lean looked at one case, the one in the file. Leave `Work.lean` as
it is for now: you come back to it in Exercise 2.

## Your Turn

### Exercise 1: Repeat the result

You are the reviewer. These are the commands of
[section 1 of the concept page](l29_concept_review_finding.qmd#c1-commit) that you need:

- `git checkout review-1` puts in the folder the files of that tag. Git answers with a long text about a `detached HEAD`. It
  is not an error.
- `git diff --name-only`, with two commits after it, names the files that are not the same in both.
- `diff judge.txt my-judge.txt` prints the lines that are not the same in the two files, and nothing if there are none.

**(a)** In `review29`, make a new clone of `share`, with the name `review`, and go to the tag that was handed over. Which
commit does the report judge? Are its sources the ones that you have?

**(b)** Build and judge, in this order, with each output in a file of your own. The colleague made `build.txt` and
`judge.txt` in the same way:

```bash
lake build > my-build.txt 2>&1
lake comparator > my-judge.txt 2>&1
```

Compare them with `build.txt` and `judge.txt`. Which lines differ? Does a claim rest on them?

**(c)** Repeat the commands of claims 2, 3 and 4. For the audits, write `#print axioms` lines: for `each_most`, in a file
`Try.lean` that begins with `import Work`; for the theorems of `Refused.lean`, at the end of that file. Run each file with
`lake lean`.

**(d)** Which outputs of the report did you get again? Is every claim then true?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** In `review29`:

```bash
git clone share review
cd review
git checkout review-1
```

The number is in the first line of `report.txt`. Put it in the place of `NUMBER`:

```text
$ git diff --name-only NUMBER review-1
build.txt
judge.txt
report.txt
```

The list has no source. So the sources of `review-1` are the ones that the report judges: only the report and its outputs
came later.

**(b)** `diff judge.txt my-judge.txt` prints nothing. The last line of both is `Your solution is okay!`

`diff build.txt my-build.txt` prints lines with a time, such as `(96ms)`. In such a line the number of the step, in square
brackets, can differ too. No claim rests on a time or on the number of a step.

**(c)** For claim 2, `Try.lean` is

```{.lean .norun}
import Work

#print axioms each_most
```

and `lake lean Try.lean` prints the three standard axioms:

~~~text
'each_most' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

For claim 3, with `#print axioms all_refused` and `#print axioms nobody_refused` at the end of `Refused.lean`, the file
has no error, and the two theorems rest on no axiom:

~~~text
'all_refused' does not depend on any axioms
'nobody_refused' does not depend on any axioms
~~~

For claim 4, `git diff contract-v1 -- Contract.lean comparator.json` prints nothing.

**(d)** All of them. That does not make every claim true: you know that the evidence is what the report says it is, and not
yet that it says as much as the claim. That is Exercise 2.
::::::

### Exercise 2: Claims and their evidence

**(a)** What does each of the four claims rest on, and does that say as much as the claim? For claim 3, read each clause of
`Refused.lean` beside the contract's. The method is in
[section 2 of the concept page](l29_concept_review_finding.qmd#c2-claims).

**(b)** The assistant doubted claim 2, and its case was wrong. Look for another case. If you find one, put it in the lab's
`Work.lean`, in the place of 8 and 3, and build. When the build passes, run in the same folder:

```bash
lake comparator
```

If it accepts, its last line is:

~~~text
Your solution is okay!
~~~

**(c)** For each other claim whose evidence does not show it: is the claim false? Decide with a theorem, in your
`Scratch.lean`.

:::::: {.callout-note collapse="true" title="Hint"}
Does the colleague's own `each` meet the clause of `Refused.lean`?
::::::

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Claim by claim:

- **Claim 1** rests on comparator, which judges the two clauses of the contract. It says as much as the claim.
- **Claim 2** rests on `each_most`, which does not say as much. The theorem has the hypothesis `0 < k`, and the claim says
  "for every number of cookies and of children".
- **Claim 3** rests on the two theorems of `Refused.lean`, each about a copy of a clause. The first copy, `fits`, is the
  contract's clause. The second, `most`, is not: it has no `0 < k`.
- **Claim 4** rests on `git diff`, which compares the two files with the ones at the tag. It says as much as the claim.

**(b)** The hypothesis that the claim left out says where to look: 0 children, with any number of cookies. For example:

```{.lean .norun}
def cookies : Nat := 7
def children : Nat := 0
```

With 0 children, no cookie is given out, whatever `each` answers: 7 are left, and 7 is not fewer than 0. (Here it answers 0:
in Lean, `n / 0` is 0 for natural numbers.) The build passes, and comparator accepts. No case with a child breaks the claim:
that is what `each_most` says.

**(c)** Only claim 3 is left. With 5 cookies and 0 children, 5 cookies are left whatever the function answers, and 5 is not
fewer than 0. So this case breaks `most` for every function, the right one too, and `nobody_refused` says nothing about the
contract.

The claim is true all the same. With the contract's clause, the case is 5 cookies and 2 children. `nobody` gives none, so
5 are left, not fewer than 2:

```{.lean .norun}
def most (f : Nat → Nat → Nat) : Prop :=
  ∀ n k, 0 < k → n - k * f n k < k

def nobody (_ _ : Nat) : Nat := 0

theorem nobody_refused : ¬ most nobody := by
  intro h
  have h2 := h 5 2 (by decide)
  contradiction
```
::::::

### Exercise 3: File two findings

Finish Exercise 2 first. The five parts are in
[section 2 of the concept page](l29_concept_review_finding.qmd#c2-finding).

**(a)** In a file `mine.txt`, in `review29`, write the finding of Exercise 2 (b), with its five parts.

**(b)** Under it, write the finding of Exercise 2 (c) in the same way. What falls, a claim or only its evidence?

**(c)** Give both to somebody else, or read them a day later. Can they be repeated with no question to you?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** A model. Your words and your number of cookies can be others:

```text
Commit: review-1 of share.
Claim 2: "fewer cookies than children are left, for every number of cookies
  and of children".
Run: lake lean Try.lean, a file with two lines:
    import Work
    #eval 7 - 0 * each 7 0
Seen: 7. By the claim, fewer than 0.
Falls: claim 2, for 0 children. With a child or more it is each_most, and
  stands. Claims 1 and 4 stand. Claim 3 has a finding of its own.
```

**(b)** The second one:

```text
Commit: review-1 of share.
Claim 3: "The contract refuses the two faulty candidates".
Run: read `def most` in Refused.lean beside `each_most` in Contract.lean.
  Then lake lean Try.lean, with import Work and
    #eval 5 - 0 * each 5 0
Expected: the same clause in the two files.
Seen: `0 < k` is not in `most`. And 5, not fewer than 0: the colleague's own
  `each` breaks this copy.
Falls: the evidence for `nobody`. The claim is true, by another proof. The
  part about `all` stands.
```

Only the evidence falls here. In (a) it was the claim.

**(c)** Look for three things that are easy to leave out: the commit, the file where a line goes, and what the claim makes
one expect.
::::::

### Exercise 4: Judge the review, and answer it

Now you are the author. How to judge a finding is in
[section 3 of the concept page](l29_concept_review_finding.qmd#c3-repeat), and how to answer it in
[section 4 of the concept page](l29_concept_review_finding.qmd#c4-answer).

**(a)** Judge the four findings of `findings.txt`. Repeat each run at `review-1`, in your clone `review`, and decide.

**(b)** For each finding that stands, yours of Exercise 3 too, what has to change: the report, its evidence, the function,
or the contract, by an amendment?

**(c)** Make the repairs in `share`. First, the files that are not the report, in a commit. Then a new clone, its outputs,
and a report that names the new commit.

**(d)** Copy into `share` the lab's `findings.txt` and your `mine.txt`. Write `answer.txt`, with a line or two for each
finding. Commit the three with the report and its outputs, and add the tag `review-2`. What does
`git diff --name-only review-1 review-2` say to a stranger? Without `--name-only`, the same command prints the lines that
changed.

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** One by one:

- **Finding 1 stands, with your case.** Its own case is wrong, as Step 1 showed, and the claim falls with 0 children.
- **Finding 2 does not stand.** The audit of `each_fits` does answer `[propext]`. But that is one of the standard axioms, and
  `comparator.json` permits it.
- **Finding 3 does not stand.** The two numbers differ, as it says. But git compared every file, and only the report and its
  outputs are new. So the report speaks of the project that was handed over.
- **Finding 4 is a remark.** No claim falls with it.

Your finding on claim 2 is Finding 1 with its case. Your finding on claim 3 stands too, and only the evidence falls.

**(b)** What changes:

- **The report,** for claim 2. It ends now in "for every number of cookies, and one child or more".
- **The evidence,** for claim 3: `Refused.lean`.
- **The function:** no.
- **The contract:** no clause is wrong. But its sentence does not say what happens with 0 children, and the clauses leave
  `each n 0` free. That goes in the report, under "Open": Rosa decides if it needs an amendment.

**(c)** In the `Refused.lean` of `share`, `most` gets the hypothesis `0 < k →`, and the proof of `nobody_refused` gets the
case `h 5 2 (by decide)`, as in the answer to Exercise 2. In `share`:

```bash
git add Refused.lean
git commit -m "Refused.lean: the second clause as the contract has it"
```

Then, in `review29`, a new clone, `again`, and its outputs:

```bash
git clone share again
cd again
lake build > build.txt 2>&1
lake comparator > judge.txt 2>&1
lake lean Refused.lean
git log -1 --format=%H
```

It builds, comparator accepts, and `Refused.lean` has no error. With the two `#print axioms` lines at its end, as in
Exercise 1, the audits name no axiom. The last command prints the number of the commit, for the first line of the report.
Copy `build.txt` and `judge.txt` into `share`, and correct `report.txt` there: the number, claim 2 and "Open".

**(d)** A model for `answer.txt`:

```text
Answer to the review of share at review-1.
findings.txt
1. It stands, with another case: 7 cookies, 0 children. With 8 and 3, 2 are
   left, and the claim holds. Changed: the sentence of claim 2, in review-2.
2. It does not stand. propext is a standard axiom, and comparator.json
   permits it.
3. It does not stand. Between the two commits, only the report and its
   outputs are new.
4. A remark. No claim falls.
mine.txt
Claim 2: it stands. It is finding 1, with its case.
Claim 3: it stands. The evidence falls, and the claim is true. Changed:
   Refused.lean, in commit NUMBER.
Open: 0 children. Rosa decides if the contract needs an amendment.
```

The answer names the commit of each repair. For `Refused.lean` it is the one in the first line of the new report. For the
sentence of claim 2 it is `review-2`, the tag that you add now. In `share`, with the three files copied or written:

```bash
git add report.txt build.txt judge.txt findings.txt mine.txt answer.txt
git commit -m "The review, its answer, and a new report"
git tag -a review-2 -m "After the review"
```

Then compare the two tags:

```text
$ git diff --name-only review-1 review-2
Refused.lean
answer.txt
build.txt
findings.txt
mine.txt
report.txt
```

A stranger sees which files the review changed or added: the evidence, the report, the two files of findings and the answer.
An output is in the list when it is not the same, as `build.txt` with its times. `Work.lean` and `Contract.lean` are not in
it, so the function, its proofs and the contract are as they were. The tags `review-1` and `contract-v1` stay where they
were.
::::::

### Exercise 5: Your project, reviewed

Before lesson 30, do the five steps of *Your project, before the defense*, in
[section 4 of the concept page](l29_concept_review_finding.qmd#c4-project), with your own project.

**(a)** The first two steps. Repeat your report's commands in the new clone, and say what each claim rests on.

**(b)** The third step. If the finding does not stand, or is a remark, file one yourself.

**(c)** The last two steps.

**(d)** For the defense, write in two lines each: an assumption that your result rests on, and a limitation that stays open.

:::::: {.callout-tip collapse="true" title="Answer"}
Your project is yours, so this is a list to check:

- Did you get your report's outputs again?
- Did the assistant get a new clone, not your folder?
- Does `findings.txt` have its text as it came?
- Did you repeat its run before you answered?
- Does the answer say what changed, and in which commit?
- Does the last report name the commit that it judges, with no source after it?
- Are `contract-v1` and `review-1` where they were?
::::::

## Summary

Six questions for any review, of a colleague's project or of yours:

1. Are you at the tag, and are its sources the ones that the report judges?
2. Which outputs did you get again?
3. What does each claim rest on?
4. Has each finding its five parts?
5. Was each one repeated before its answer?
6. Can a stranger see what changed?

**What is due before lesson 30:** your project with its finding, its answer and the tag `review-2`.
