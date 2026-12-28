"""Run all proof checks, including negative controls. Standard library only."""
import json
from pathlib import Path
import subprocess
import sys

import four
import hankel
import independent
import verify


HERE = Path(__file__).resolve().parent


def reject(test, data):
    try:
        test(data)
    except (ValueError, ArithmeticError, StopIteration):
        print(test.__module__, "rejected mutation", flush=True)
        return
    raise AssertionError("mutation accepted")


def replay():
    for name in ("four", "hankel", "verify", "independent", "attain", "block", "separation", "masks"):
        print(name, flush=True)
        subprocess.run([sys.executable, "-B", str(HERE/(name+".py"))], check=True)

    # Keep every gap parameter and cone except for the marginal.
    hi = json.loads((HERE/"four.json").read_text())
    hi["parameters"][0] = 37*hi["scale"]//100
    reject(four.test, hi)
    reject(hankel.audit, hi)
    case = json.loads((HERE/"certificates.json").read_text())[-1]
    case["parameters"][0] = 37*case["scale"]//100
    reject(verify.verify, case)
    reject(independent.replay, case)
    # A missing plane and a wrong shift support must also fail.
    bad = json.loads((HERE/"four.json").read_text())
    bad["faces"].pop()
    reject(hankel.audit, bad)
    wrong = json.loads((HERE/"certificates.json").read_text())[-1]
    wrong["support"] = list(range(7))
    reject(verify.verify, wrong)
    reject(independent.replay, wrong)


if __name__ == "__main__":
    replay()
