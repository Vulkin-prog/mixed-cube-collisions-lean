#!/usr/bin/env python3
"""Check Lean source texts, the list of theorems and links to statements and proofs."""

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())
CHALLENGE = "CollisionsChallenge"
SOLUTION = "CollisionsSolution"
LIB = "MixedCube"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def blocks(text):
    """Match the direct proof applications and the explicit tactic blocks."""
    names = []
    here = []
    pattern = re.compile(
        r"(?ms)^theorem (\S+) (?:(?!^(?:theorem |/--|def |structure |namespace )).)*?"
        r" :=(?= by(?: sorry)?\n|\n  Collisions\.)"
    )
    for n, line in enumerate(text.splitlines(), 1):
        if line.startswith("namespace "):
            here.append(line.split()[1])
        elif line.startswith("end "):
            require(here and here.pop() == line.split()[1], f"Namespace mismatch on line {n}")
        elif line.startswith("theorem "):
            names.append((".".join([*here, line.split()[1]]), n))
    require(not here, f"Unclosed namespaces {here}")
    matches = list(pattern.finditer(text))
    require(len(matches) == len(names), "Unrecognized theorem declaration")
    for (name, n), m in zip(names, matches):
        require(n == text[:m.start()].count("\n") + 1 and name.endswith("." + m[1]),
                f"Check proof block for {name} on line {n}")
        yield name, m[0], n


def check_sources():
    paths = [ROOT / f"{LIB}.lean", ROOT / f"{SOLUTION}.lean", *(ROOT / LIB).rglob("*.lean")]
    expected = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".") for p in paths}
    seen = set()
    queue = [SOLUTION]
    forbidden = re.compile(r"(?m)^(?:axiom|unsafe|opaque|noncomputable axiom) |"
                           r"\b(?:sorry|sorryAx|admit|native_decide|ofReduceBool)\b")
    while queue:
        module = queue.pop()
        if module in seen:
            continue
        seen.add(module)
        path = ROOT / (module.replace(".", "/") + ".lean")
        require(path.is_file() and path.resolve() == path, f"Unexpected path {path}")
        data = path.read_text()
        require(data.startswith("module\n"), f"Missing module header in {path}")
        require(len(data.splitlines()) <= 10000, f"Source file too long {path}")
        require(not forbidden.search(data), f"Review declaration in {path}")
        for name in re.findall(r"(?m)^(?:public )?import (\S+)", data):
            require(name != CHALLENGE, f"Challenge imported by {path}")
            if name.split(".")[0] == LIB:
                queue.append(name)
    require(expected == seen, f"Review unreachable or missing modules {expected ^ seen}")
    return len(seen)


def main():
    statement = (ROOT / f"{CHALLENGE}.lean").read_text()
    proof = (ROOT / f"{SOLUTION}.lean").read_text()
    require(len(statement.encode()) <= 100 * 1024 and len(statement.splitlines()) <= 1000,
            "Excessive specification size")
    header = statement.split("/-!", 1)[0].splitlines()
    require(header[0] == "module" and all(not row or row.startswith("public import Mathlib.")
                                          for row in header[1:]), "Unexpected Challenge import")
    require("public import MixedCube\n" in proof, "Missing proof library")
    left, right = list(blocks(statement)), list(blocks(proof))
    names = CONFIG["theorem_names"]
    require(CONFIG["challenge_module"] == CHALLENGE and CONFIG["solution_module"] == SOLUTION,
            "Unexpected modules")
    require(names and len(set(names)) == len(names) == len(left) == len(right),
            "Inconsistent lists of statements")
    require(len(names) == statement.count("sorry") == statement.count(":= by sorry"),
            "Unexpected placeholder count")
    require(sorted(CONFIG["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected axiom policy")
    audit = (ROOT / "scripts/Audit.lean").read_text().splitlines()
    require([line.split()[-1] for line in audit if line.startswith("#print axioms ")] == names,
            "Incomplete axiom audit")
    doc = (ROOT / "docs/statements.md").read_text()
    for name, a, b in zip(names, left, right):
        require(a[0] == name and a[:2] == b[:2], "Statement text differs for " + name)
        for tag, module, line in [(name, CHALLENGE, a[2]), ("proof", SOLUTION, b[2])]:
            link = f"[{tag}](../{module}.lean#L{line})"
            require(link in doc, "Update the proof map for " + name)
    for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        for link in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", path.read_text()):
            if "://" not in link:
                require((path.parent / link).exists(), "Broken local link " + link)
    print(f"{len(names)} matching statement texts, {check_sources()} solution and library modules")


if __name__ == "__main__":
    main()
