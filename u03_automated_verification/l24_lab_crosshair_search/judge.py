"""Tries work.py and repeats its log: python judge.py. You do not edit it."""
import subprocess
import sys
from importlib.metadata import version
from itertools import product

import searches
import work

RESULTS = {"SideEffectDetected": "blocked", "error:": "counterexample",
           "Not confirmed": "not confirmed", "Confirmed over all": "confirmed"}
ASKED = [("work.last_idx", 5), ("work.last_idx", 20), ("searches.first_idx", 20),
         ("searches.noted_idx", 20), ("searches.pair_idx", 20)]


def stop(message):
    print(message)
    print("judge: not accepted")
    raise SystemExit(1)


def run(target, limit):
    options = ["--report_all", "--max_uninteresting_iterations", str(limit)]
    command = [sys.executable, "-m", "crosshair", "check", *options, target]
    said = subprocess.run(command, capture_output=True, text=True).stdout
    return next((RESULTS[w] for w in RESULTS if w in said), "nothing"), said


def fails(search):
    try:
        work.test_first(search)
    except AssertionError:
        return True
    return False


# 1. The clause of last_idx.
result, said = run("work.last_idx", 20)
if result != "counterexample":
    stop(f"work.last_idx, limit 20: {result}; it should be: counterexample")
lines = work.last_idx.__doc__.splitlines()
clauses = [line.split("post:")[1] for line in lines if "post:" in line]
lists = [list(xs) for n in range(4) for xs in product([0, 1], repeat=n)]
for xs, t in product(lists, (0, 1)):
    for r in [None, *range(len(xs))]:
        names = {**vars(work), "xs": xs, "t": t, "__return__": r}
        holds = all(eval(clause, names) for clause in clauses)
        right = r == searches.first_idx(xs, t)
        if holds != right:
            told = f"post: for {t} in {xs}, the answer {r} gives {holds}"
            stop(f"{told}; it should give {right}")
print("post: right on small lists, and CrossHair finds a counterexample")

# 2. The regression test.
calls = []
if fails(lambda xs, t: calls.append(f"({xs}, {t})") or searches.first_idx(xs, t)):
    stop("test_first fails on a search that is right")
if not fails(work.last_idx):
    stop("test_first passes on last_idx, which is wrong")
printed = any("last_idx" + call in said for call in calls)
if not printed or "([4, 2, 4], 4)" not in calls:
    stop(f"test_first asks {', '.join(calls)}: one of the two calls is missing")
print("test_first: fails on last_idx, passes on first_idx")

# 3. The log, run again.
if work.TOOL != version("crosshair-tool"):
    stop(f"TOOL is {work.TOOL!r}, and another version is running")
for target, limit, noted in work.LOG:
    if limit > 100:
        stop(f"{target}, limit {limit}: the judge goes up to 100")
    if (said := run(target, limit)[0]) != noted:
        told = f"{target}, limit {limit}: the log says {noted!r}"
        stop(f"{told}; the run says {said!r}")
for target, limit in ASKED:
    if (target, limit) not in [row[:2] for row in work.LOG]:
        stop(f"the log has no run of {target} with limit {limit}")
print(f"log: {len(work.LOG)} runs repeated, each as noted")
print("judge: accepted")
