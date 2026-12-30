#!/usr/bin/env python3
"""Run the archived checks in separate interpreters. No writes or network."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import sys
from flint import arb, ctx, __version__, __FLINT_VERSION__

HERE = Path(__file__).resolve().parent
JOBS = (("modes", 42, "centres.json"), ("fixed", 76, "fixed_centres.json"),
        ("boundary", 12, "boundary_centres.json"), ("concentrated", 12, "concentrated_centres.json"),
        ("windows", 28, None),
        ("clocks", 14, None), ("signs", 14, None), ("growth", 8, None),
        ("examples", 22, None), ("analytic", 13, None), ("nonperiodic", 78, None),
        ("recovery", 41, None))


def run(name, *args):
    return subprocess.check_output(
        [sys.executable, "-B", str(HERE / f"verify_{name}.py"), *args], cwd=HERE)


def table(raw):
    return list(csv.DictReader(raw.decode("utf8").splitlines(), delimiter="\t"))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--regenerate", action="store_true",
                    help="also compare all regenerated Newton candidate files")
    ap.add_argument("--check-only", action="store_true",
                    help="run all numerical assertions but allow different output formatting")
    options = ap.parse_args()
    print("Python", sys.version.split()[0], "python-flint", __version__,
          "FLINT", __FLINT_VERSION__, flush=True)
    ctx.prec = 288
    mu = arb("5e-13", "5e-13")
    if not (mu.contains(0) and mu.contains(arb("1e-12"))):
        raise ArithmeticError("closed interval for fast-family parameter")
    for name, length, centre in JOBS:
        if options.regenerate and centre:
            if json.loads(run(name, "--generate")) != json.loads((HERE / centre).read_bytes()):
                raise ArithmeticError(f"{centre}: Newton candidates differ")
            print("Newton candidates reproduced:", centre, flush=True)
        report = run(name)
        rows = table(report)
        if len(rows) != length:
            raise ArithmeticError(f"incorrect number of rows for {name}")
        if not options.check_only and report != (HERE / (name+".tsv")).read_bytes():
            raise ArithmeticError(f"results differ for {name}.tsv")
        if name == "signs":
            print("sign words with parity:", sum(int(v["words"]) for v in rows),
                  "interpolations:", sum(int(v["interpolations"]) for v in rows))
        if name == "recovery":
            print("composition witnesses:", sum(int(v["clock pairs"]) for v in rows),
                  "row equations:", sum(int(v["row equations"]) for v in rows))
        if name == "clocks":
            print("intervals:", sum(int(v["intervals"]) for v in rows),
                  "events:", sum(int(v["zero events"]) for v in rows))
        print(f"{name} passed ({len(rows)} rows)", flush=True)
    print("All tests passed" + ("" if options.check_only else " and all TSV files reproduced"))


if __name__ == "__main__":
    main()
