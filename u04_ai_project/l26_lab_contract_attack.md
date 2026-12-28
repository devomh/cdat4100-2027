---
title: "Lab: Attack a Contract, Then Freeze It"
unit: "IV"
lesson: 26
type: lab
tags: [contract, impostor, review, comparator, git, project]
difficulty: intermediate
duration: "45 mins"
---

# Lab: Attack a Contract, Then Freeze It

**Goal:** find the faults of a colleague's contract with functions that meet it and are wrong, repair it, and freeze it.
Then do the same with the contract of your project. The lab goes with the concept page,
[Attack a Contract, Then Freeze It](l26_concept_contract_attack.qmd).

## Setup

### Get the lab and build it

Run `git pull` in the clone that you made in
[section 1 of lesson 01](../u01_programs_proofs/l01_concept_wrong_sort.qmd#c1-eval). It brings the folder
`l26_lab_contract_attack`, in `u04_ai_project`. Open it in your editor:

| File | What it is |
|---|---------|
| `Contract.lean` | a colleague's draft of a contract; you edit it from Exercise 2 on |
| `comparator.json` | names, for comparator, the theorems that it judges and the axioms that it permits; part of the draft too |
| `Work.lean` | **your file**, with the colleague's own try in it |
| `Second.lean` | for Exercise 3; do not open it before |
| `lakefile.toml` | lists what `lake build` builds |
| `lean-toolchain` | names the release of Lean, `leanprover/lean4:v4.37.1` |

In most of the earlier labs the contract was given, and you worked to meet it. Here the contract is what you examine.

A clinic has a waiting line. A person is a number, the first number of the list is the next person to go in, and somebody
may have two places. `cancel p q` is the line `q` after person `p` gives up a place. This is the draft:

```{.lean .norun}
/-! # A waiting line: the contract, a draft -/

/-- The line `q` after person `p` gives up a place. The first place of `p` is
taken out, and everybody else stays, in the same order. If `p` is not in the
line, the line stays as it is. -/
def cancel (p : Nat) (q : List Nat) : List Nat := sorry

theorem cancel_absent (p : Nat) (q : List Nat) (h : ¬ p ∈ q) :
    cancel p q = q := sorry

theorem cancel_length (p : Nat) (q : List Nat) (h : p ∈ q) :
    (cancel p q).length + 1 = q.length := sorry
```

- **The sentence** is in the comment. It says what the clinic wants.
- **`cancel`** is the hole: a function that somebody else will write.
- **`cancel_absent`** is the first clause: if `p` is not in the line, the line stays as it is.
- **`cancel_length`** is the second: if `p` is in the line, the new line is one place shorter.

Do one case by hand, from the sentence. When 7 cancels in `[3, 7, 9]`, the line that is left is `[3, 9]`.

In the lab's folder, build:

```bash
lake build
```

The build prints three warnings about `sorry`, for the three holes of `Contract.lean`, and one error in `Work.lean`. The
error is planned.

When `Work.lean` has no error left, you run `lake comparator`. It needs what it needed in
[the lab of L01](../u01_programs_proofs/l01_lab_wrong_sort.md#get-the-project-and-build-it). In Exercise 1 you want
something new from it: that it accepts a **wrong** function.

## Step 1: Read the failure

The colleague tried a function that does nothing: the line as it came. This is `Work.lean`:

```{.lean .norun}
/-! # A waiting line: your file, with a colleague's try -/

def cancel (_ : Nat) (q : List Nat) : List Nat := q

theorem cancel_absent (p : Nat) (q : List Nat) (_ : ¬ p ∈ q) :
    cancel p q = q := by
  rfl

theorem cancel_length (p : Nat) (q : List Nat) (_ : p ∈ q) :
    (cancel p q).length + 1 = q.length := by
  simp only [cancel]
  omega
```

Find the error in what the build printed:

~~~text
error: Work.lean:12:2: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  a ≥ 0
where
 a := ↑q.length
~~~

- **`cancel_absent`** is accepted. A line without `p` has to stay as it is, and this function gives every line back as it
  came.
- **`cancel_length`** is where the build stops. After `simp only [cancel]`, the goal says that the length of `q` plus 1 is
  the length of `q`. That is false for every line. In the message, `omega` calls the length `a`, and excludes no value of
  it: `a` may be 0 or more.

So the draft refuses this function. One input shows it: when 7 cancels in `[7]`, the function gives `[7]`, and the clause
wants a line one place shorter.

Your attack has to take somebody out.

## Your Turn

Do Exercises 1 and 2 in the class. Exercises 3, 4 and 5 can wait until after it, but do them before lesson 27.

Answer a part before you read the next one, and open a closed box after an attempt.

### Exercise 1: Your attack

**(a)** On paper: for a line with `p` in it, what does the draft ask? What does the sentence want that no clause says? Write
down the attack that you expect to work.

**(b)** In `Work.lean`, write a wrong `cancel` that meets both clauses, and prove them.

A hint. The expression `if p ∈ x :: q then ... else ...` asks whether `p` is in the line `x :: q`. Lean can compute whether a
number is on a list, so the question can stand after `if`. For the proofs, go by cases on the line, and try
`simp [cancel, h]`.

**(c)** Build. When there is no error left, run comparator:

```bash
lake build
lake comparator
```

What does its last line say of the draft?

**(d)** Give an input on which your function is wrong, your function's answer, and what the sentence wants there.

:::::: {.callout-tip collapse="true" title="Answer"}
Your attack may be another one. What matters is that both proofs pass, and that an input shows the function wrong.

**(a)** The draft asks only that the line gets one place shorter. It does not say whose place goes, and it says nothing of
the order of the others. This is not a missing case: a clause does speak of a line with `p` in it, and asks too little.

**(b)** Here the first person of the line goes out, whoever it is:

```{.lean .norun}
def cancel (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: q => if p ∈ x :: q then q else x :: q

theorem cancel_absent (p : Nat) (q : List Nat) (h : ¬ p ∈ q) :
    cancel p q = q := by
  cases q with
  | nil => rfl
  | cons x q => simp [cancel, h]

theorem cancel_length (p : Nat) (q : List Nat) (h : p ∈ q) :
    (cancel p q).length + 1 = q.length := by
  cases q with
  | nil => contradiction
  | cons x q => simp [cancel, h]
```

**(c)** The last line is:

~~~text
Your solution is okay!
~~~

The function is wrong and comparator accepts it, so the draft has a fault.

**(d)** `cancel 7 [3, 7]` gives `[7]`, and the sentence wants `[3]`. Person 7 gave up a place, and person 3 lost one.
::::::

### Exercise 2: A clause that refuses it

**(a)** Here is a clause, in words: when the first person of the line is not `p`, that person stays first, and behind goes
the rest of the line after `p` cancels in it.

Write it at the end of `Contract.lean`, as a theorem `cancel_later`, with `p`, `x`, `q` and a hypothesis, and with `sorry` in
the place of the proof.

**(b)** The first test of a repair: the attack breaks the new clause. Make a file `Try.lean` in the lab's folder. Its first
line is `import Work`. Under it, prove that your function breaks the clause:

```{.lean .norun}
theorem refused : ¬ ∀ (p x : Nat) (q : List Nat), ...
```

The statement says that the clause is not true of every `p`, `x` and `q`. In the place of the dots goes your clause, with its
hypothesis in front of an arrow. Run the file:

```bash
lake lean Try.lean
```

If your function keeps the clause, put the one of the Answer of Exercise 1 in `Work.lean`, with its proofs, and use that.

**(c)** Change nothing else. What will `lake comparator` say of your `Work.lean` now? Write your prediction down, and then run
it. Explain what you see.

**(d)** Repair what you found, and run comparator again. The message is long: look for the line that begins with `PANIC`.
Then add `cancel_later` to `Work.lean`, with `sorry` as its proof, and run comparator once more. Which of today's messages says
that the contract refuses your function?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The clause, at the end of `Contract.lean`:

```{.lean .norun}
theorem cancel_later (p x : Nat) (q : List Nat) (h : ¬ x = p) :
    cancel p (x :: q) = x :: cancel p q := sorry
```

**(b)** For the function of Exercise 1's Answer, one input is enough, 7 in `[3, 7]`:

```{.lean .norun}
theorem refused : ¬ ∀ (p x : Nat) (q : List Nat), ¬ x = p →
    cancel p (x :: q) = x :: cancel p q := by
  intro h
  have h2 := h 7 3 [7] (by decide)
  contradiction
```

Here `h2` says that `cancel 7 [3, 7]` is `3 :: cancel 7 [7]`. The left side is `[7]`, and the right side is `[3]`. Lean
accepts the file, and prints nothing.

**(c)** It still says `Your solution is okay!`. The clause is in the contract, and `comparator.json` does not name it, so
nobody judges it.

**(d)** Add the name to `theorem_names`, in `comparator.json`:

```json
"theorem_names": ["cancel_absent", "cancel_length", "cancel_later"],
```

Now comparator stops with an error. The line that begins with `PANIC` ends with "Constant cancel_later not found in
environment": `Work.lean` has no theorem of that name. With the theorem and its `sorry`, the last line is another:

~~~text
error: Illegal axiom detected: 'sorryAx'
~~~

None of comparator's messages says that the contract refuses your function. They speak of the file: a theorem is not there,
or its proof is owed. A file with the right `cancel` and the same `sorry` gets the same message. What says it is `refused`,
your theorem in `Try.lean`.
::::::

### Exercise 3: A function that somebody hands you

`Second.lean` is a function that somebody hands you, with proofs of the draft's two clauses. That person says: "your contract
still accepts a wrong one". This file comes with the course, so you may open it now. A stranger's file goes through comparator
first, as [section 4 of the concept page](l26_concept_contract_attack.qmd#c4-review) says.

**(a)** Judge it.

1. Save your attack: copy `Work.lean` to `First.lean`.
2. Take `refused` out of `Try.lean`. It speaks of your old function, and with the new one Lean stops at it.
3. Copy `Second.lean` over `Work.lean`, and add at its end a proof of `cancel_later`. One line does it, `simp [cancel, h]`.
4. Run `lake comparator`.
5. In `Try.lean`, `#eval` the function on an ordinary line, and on a line in which somebody has two places.

Is it an attack, or a freedom? Quote the words of the sentence that decide it.

**(b)** If you judged it an attack, which clause is missing? Say it in words. Then write it in the two files, `Contract.lean`
and `comparator.json`.

::::: {.callout-note collapse="true" title="A hint, for after you have looked"}
The clause speaks of a line whose first person is `p`. Call it `cancel_here`.
:::::

Do the first test before you replace `Work.lean`: in `Try.lean`, prove that this function breaks your new clause, as in
Exercise 2.

**(c)** The second test: the right function meets every clause. Write the right `cancel` in `Work.lean`, and prove the four
clauses. This is a proof of `cancel_length` for it, with two blanks to fill:

```{.lean .norun}
theorem cancel_length (p : Nat) (q : List Nat) (h : p ∈ q) :
    (cancel p q).length + 1 = q.length := by
  induction q with
  | nil => contradiction
  | cons x q ih =>
    by_cases hx : x = p
    · ____
    · simp at h
      have hq : p ∈ q := by
        cases h with
        | inl h => omega
        | inr h => exact h
      simp [cancel, hx, ____]
```

In it, `simp at h` works on the hypothesis `h` and not on the goal. It turns `p ∈ x :: q` into "`p` is `x`, or is in `q`",
and `cases h` takes the two apart.

**(d)** Can a wrong function still get in? Go by the shape of the line: nobody in it, `p` first, somebody else first. Is
`cancel_length` still needed?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** Comparator accepts it. On an ordinary line it looks right: `cancel 7 [3, 7, 9]` gives `[3, 9]`. With two places it is
not: `cancel 5 [5, 3, 5]` gives `[5, 3]`. The last place of 5 was taken out.

It is an attack. The sentence says "the first place of `p`", which wants `[3, 5]`. When nobody has two places the function is
right, and so an ordinary line does not show the fault.

**(b)** When the first person of the line is `p`, what is left is the rest of the line:

```{.lean .norun}
theorem cancel_here (p : Nat) (q : List Nat) :
    cancel p (p :: q) = q := sorry
```

Its name goes in `theorem_names` too. For the test, the input is 5, in front of `[3, 5]`: the function gives `[5, 3]`, and the
clause wants `[3, 5]`.

**(c)** The right function stops at the first place of `p`:

```{.lean .norun}
def cancel (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: q => if x = p then q else x :: cancel p q
```

- **`cancel_absent`:** the proof in `Second.lean` passes for this function too, as it stands.
- **`cancel_length`:** the first blank is `simp [cancel, hx]`, and the second is `ih hq`.
- **`cancel_later`:** `simp [cancel, h]`.
- **`cancel_here`:** `simp [cancel]`.

With the four names in `theorem_names`, comparator's last line is `Your solution is okay!`.

**(d)** No. There are three shapes:

| The line | The clause | What it fixes |
|---|---|---|
| `[]` | `cancel_absent` | nobody is in it, so it stays `[]` |
| `p :: q` | `cancel_here` | the answer is `q` |
| `x :: q`, with `x` not `p` | `cancel_later` | `x`, and then the answer for `q`, a shorter line |

The third row sends the question to a shorter line, until one of the other two answers it. So the clauses leave one answer
for each line, and it is the one that the sentence wants.

`cancel_length` is not needed: it follows from the other three. It does no harm.
::::::

### Exercise 4: Freeze it, and catch a change

**(a)** Make a folder `frozen26` outside the clone of the course. Copy into it `Contract.lean`, `comparator.json`,
`Work.lean`, `lakefile.toml` and `lean-toolchain`. There:

1. make a repository;
2. commit the two files of the contract, with the project's two settings, `lakefile.toml` and `lean-toolchain`;
3. give the commit the tag `contract-v1`, with a message that says who reviewed the contract and when;
4. note the commit's number somewhere else.

**(b)** Now play the one in a hurry. In `cancel_here`, in both `Contract.lean` and `Work.lean`, add a hypothesis,
`(_ : ¬ p ∈ q)`. Before you run anything, write down what each of these will say:

```bash
lake build
lake comparator
git diff contract-v1 -- Contract.lean comparator.json
```

Then run them.

**(c)** What does the weaker clause no longer say? Which function gets in again?

**(d)** Undo the change. How do you know that it is undone?

**(e)** The clinic decides that whoever cancels gives up every place in the line. What has to change, in which order, and what
does the new tag say?

:::::: {.callout-tip collapse="true" title="Answer"}
**(a)** The commands of [section 4 of the concept page](l26_concept_contract_attack.qmd#c4-freeze), with your reviewer's name and
your date in the last message:

```bash
git init
git add Contract.lean comparator.json lakefile.toml lean-toolchain
git commit -m "The reviewed contract"
git tag -a contract-v1 -m "Reviewed by Rosa, 2027-04-20"
```

The number to note is what this prints:

```bash
git log -1 --format=%H contract-v1
```

**(b)** The build has no error, and comparator says `Your solution is okay!`. Only `git diff` shows the change. It prints the
line of `cancel_here` twice, with `-` as it was and with `+` as it is:

~~~text
-theorem cancel_here (p : Nat) (q : List Nat) :
+theorem cancel_here (p : Nat) (q : List Nat) (_ : ¬ p ∈ q) :
~~~

Comparator reads the contract as it is today, and today the two files agree.

**(c)** It says nothing of a person who is first and has another place behind. The function of `Second.lean` gets in again.

**(d)** Two answers together: `git diff` prints nothing, so the contract is the frozen one, and comparator accepts `Work.lean`,
so your file agrees with it. If you undo the change in `Contract.lean` only, `git diff` prints nothing too, but comparator
turns `Work.lean` away.

**(e)** This is an amendment, and it goes in this order:

1. The sentence, in the comment: every place of `p` is taken out.
2. The clauses. `cancel_here` and `cancel_length` are false now: when 5 cancels in `[5, 3, 5]`, the line that is left is `[3]`.
3. The two tests of a repair.
4. A reviewer.
5. A commit, and the tag `contract-v2`, whose message has the date, the reason and the reviewer's name.

The tag `contract-v1` stays where it is.
::::::

### Exercise 5: Your project's contract

This is the work due before lesson 27.
[Section 4 of the concept page](l26_concept_contract_attack.qmd#c4-project) says what a project is and what its folder must have.
Work in the project's own folder, outside the clone, and begin from a copy of this lab's `lakefile.toml`, `lean-toolchain` and
`comparator.json`.

**(a)** Write `Contract.lean`. In `comparator.json`, put your own names: those of your clauses in `theorem_names`, and that of
your hole in `definition_names`. Count the clauses, and count the names in `theorem_names`. Put the definitions that the
clauses use in `Contract.lean` itself: this `lakefile.toml` names only the modules `Contract` and `Work`, and the import of
another file of the folder, such as `Base.lean`, stops the build.

**(b)** Ask the four questions of [section 2 of the concept page](l26_concept_contract_attack.qmd#c2-where). Write in `review.txt`
the attack that you expect.

**(c)** Hand over the contract, as [section 4 of the concept page](l26_concept_contract_attack.qmd#c4-review) says. If you have
nobody to ask, attack it yourself a day later. Judge what comes back, and write it down in `review.txt`, the failed attacks too.

**(d)** Write `Refused.lean`: two faulty candidates, each with a theorem that says which clause it breaks.

**(e)** The second test: write your own function in `Work.lean`, and prove that it meets the clauses. If the clauses use
definitions of yours, copy those from `Contract.lean` into `Work.lean` too, unchanged: comparator compares them. If a proof is
long, compute the clauses on a few inputs, the limits among them, and write in `review.txt` which inputs.

**(f)** Freeze the contract, with the tag. Then make a later commit, with `Work.lean`, `Refused.lean` and `review.txt`.

:::::: {.callout-tip collapse="true" title="Answer"}
There is no single answer. Check your folder with this list:

- **The comment:** does it say the sentence, and the freedoms?
- **`comparator.json`:** does it name every clause?
- **`review.txt`:** for each attack, does it have comparator's last line, the input, or those that you tried, and the clause or
  the freedom that came of it?
- **`Refused.lean`:** does Lean accept it, with no `sorry`?
- **`Work.lean`:** does a right function meet the clauses? If not every proof is there, does `review.txt` say on which inputs
  you computed them?
- **The tag:** does the command below print nothing? Add to it each file that `Contract.lean` imports.

```bash
git diff contract-v1 -- Contract.lean comparator.json
```
::::::

## Summary

You attacked a contract, repaired it, and froze it. This is what each file of `frozen26` is for:

| File | What it is for |
|---|---------|
| `Contract.lean` | the sentence, the hole and the clauses |
| `comparator.json` | names the clauses that are judged, and the axioms that are permitted |
| `lakefile.toml` | a setting of the project: what is built |
| `lean-toolchain` | the other setting: with which release of Lean |
| `Work.lean` | the function and its proofs; it is not in the commit with the tag |

Before lesson 27, your project's folder has five files, beside the two settings, `lean-toolchain` and `lakefile.toml`, and the
tag `contract-v1`:

1. `Contract.lean`
2. `comparator.json`
3. `Refused.lean`
4. `review.txt`
5. `Work.lean`
