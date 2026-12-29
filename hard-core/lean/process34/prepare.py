# SPDX-License-Identifier: Apache-2.0
"""Generate the inputs for the second 34-site certificate in a fresh directory."""

import json
import re
import runpy
import sys
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
WINDOW = HERE.parent / "window34"
DENSITY = HERE.parents[1] / "programs" / "density"
VERIFIER = runpy.run_path(str(DENSITY / "verify.py"))


def write(path, text):
    path.write_text(text, encoding="utf-8", newline="\n")


def certificate(out):
    data = json.loads((DENSITY / "square.json").read_bytes())
    weights = json.loads((HERE / "weights.json").read_bytes())
    if (data["n"], data["p"], weights["n"], weights["p"]) != (
        34, "723/2000", 34, "305026/843779"
    ):
        raise ValueError("unexpected certificate parameters")
    old_mass = sum(data["words"].values())
    data["p"] = weights["p"]
    # Preserve the JSON order while assigning weights by lexicographic index.
    for bits, w in zip(sorted(data["words"]), weights["word_weights"], strict=True):
        data["words"][bits] = w
    for square, w in zip(data["sq"], weights["square_weights"], strict=True):
        square["weight"] = w
    path = out / "lower.json"
    write(path, json.dumps(data, indent=1) + "\n")
    bound = VERIFIER["verify"](path, show=False)
    if bound >= Fraction(-7, 10**20):
        raise ValueError("insufficient margin")
    print("Normalized upper bound", bound)
    return data, old_mass, bound


def data_module(words, squares):
    lines = ["import Kernel", "namespace Finite28"]
    for i, (word, weight) in enumerate(words):
        bits = ",".join("true" if b == "1" else "false" for b in word)
        lines.append(f"def w{i} : List Bool × Nat := ([{bits}],{weight})")
    for i, square in enumerate(squares):
        terms = ",".join(f"({t},{c})" for t, c in square["terms"])
        lines.append(f'def s{i} : Poly × Nat := ([{terms}],{square["weight"]})')
    ws = ",".join(f"w{i}" for i in range(len(words)))
    ss = ",".join(f"s{i}" for i in range(len(squares)))
    lines.extend([f"def data34 : Cert := ⟨34,[{ws}],[{ss}]⟩", "end Finite28"])
    return "\n".join(lines) + "\n"


def chunks(words, squares, h, d):
    # Reuse the partition into groups and all proof text from the first certificate.
    source = (WINDOW / "Chunks.lean").read_text(encoding="utf-8")
    groups = re.findall(r"^def g\d+ := \[(.*)\]$", source, re.M)

    def replace_group(match):
        i = int(match[1])
        pos, neg = Counter(), Counter()
        for name in groups[i].split(","):
            bits, weight = words[int(name[1:])]
            # terms clears d^17. The Lean scan clears d^35 and stores descending
            # shapes, keeping the positive and negative contributions separate.
            for shape, c in VERIFIER["terms"](34, int(bits, 2), h, d):
                side = pos if c > 0 else neg
                side[shape[::-1]] += abs(c) * weight * d**18
        rows = (f"⟨{list(t)},{pos[t]},{neg[t]}⟩" for t in sorted(pos.keys() | neg.keys()))
        return f"def v{i} : P := [\n  " + ",\n  ".join(rows) + "]"

    def replace_square(match):
        i = int(match[1])
        terms = ",".join(f"⟨{t},{max(c, 0)},{max(-c, 0)}⟩" for t, c in squares[i]["terms"])
        return f'def b{i} : P × Nat := ([{terms}],{squares[i]["weight"]})'

    source = re.sub(r"^def v(\d+) : P := .*?(?=\ntheorem c)", replace_group, source, flags=re.M | re.S)
    return re.sub(r"^def b(\d+) : P × Nat := .*$", replace_square, source, flags=re.M)


def prepare(out):
    out.mkdir()
    data, old_mass, bound = certificate(out)
    words = sorted(data["words"].items())
    mass = sum(data["words"].values())
    h, d = Fraction(data["p"]).as_integer_ratio()
    scaled = bound * 10**32 * d**35 * mass
    if scaled.denominator != 1:
        raise ValueError("nonintegral scaled bound")
    write(out / "Data34.lean", data_module(words, data["sq"]))
    write(out / "Chunks.lean", chunks(words, data["sq"], h, d))

    # Specialize the arithmetic in the existing modules, leaving window34 intact.
    literals = {"723": str(h), "2000": str(d)}
    for name in ("Kernel", "Fast", "Scan", "Sound34", "Certificate34"):
        source = (WINDOW / f"{name}.lean").read_text(encoding="utf-8")
        source = re.sub(r"\b(723|2000)\b", lambda m: literals[m[0]], source)
        if name == "Certificate34":
            source = re.sub(r"(?<=def scaledBound : Rat :=\n  )-\d+", str(scaled), source)
            source = source.replace(str(old_mass), str(mass)).replace("-3 / 10^15", "-7 / 10^20")
            source = source.replace("in the 34-site row of the hard-core manuscript",
                                    "for the reweighted 34-site certificate")
        write(out / f"{name}.lean", source)

    for name in ("Dimensions", "Value", "Controls"):
        copyfile(WINDOW / f"{name}.lean", out / f"{name}.lean")
    (out / "Renewal").mkdir()
    for name in ("Process", "Moments", "Necessity"):
        rel = Path("Renewal") / f"{name}.lean"
        copyfile(HERE.parent / "renewal" / rel, out / rel)
    for path in HERE.glob("*.lean"):
        copyfile(path, out / path.name)

    expected = (HERE / "inputs.sha256").read_text(encoding="ascii").splitlines()
    for line in expected:
        digest, name = line.split()
        if sha256((out / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"input mismatch in {name}")
    print(f"Matched {len(expected)} input hashes in {out}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 prepare.py NEW_DIRECTORY")
    prepare(Path(sys.argv[1]))
