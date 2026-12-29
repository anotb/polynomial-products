"""Validate the detached question, proof sources, pins and replay receipts."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


here = Path(__file__).resolve().parent
root = here.parent
target = "ErdosTurk.Expanded.problem_one"
original = "ErdosTurk.problem_one"
axioms = ["propext", "Classical.choice", "Quot.sound"]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sources", action="store_true", help="check inputs only")
parser.add_argument("--record", action="store_true", help="refresh the source manifest")
parser.add_argument("--targets", action="store_true", help="print the export roots for this toolchain")
parser.add_argument("--receipts", type=Path, default=here, help="directory of fresh replay output")
args = parser.parse_args()


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


config = {
    "challenge_module": "Challenge", "solution_module": "Solution",
    "theorem_names": [target], "definition_names": [], "permitted_axioms": axioms,
}
require(json.loads(read(root / "comparator.json")) == config, "unexpected theorem or axioms")
require(json.loads(read(here / "comparator.json")) == {
    **config, "external_kernels": {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]},
}, "unexpected kernel configuration")
require(read(root / "lean-toolchain").strip() == "leanprover/lean4:v4.35.0-rc2", "toolchain")
if args.targets:
    # Lean 4.35.0-rc2, Lake/CLI/Check.lean, with Quot.sound allowed.
    primitive = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam
""".split()
    print("Quot", "Quot.mk", "Quot.lift", "Quot.ind", target, *axioms, *primitive, sep="\n")
    sys.exit(0)

deps = json.loads(read(root / "lake-manifest.json"))["packages"]
require([p["name"] for p in deps if not p["inherited"]] == ["mathlib"], "direct dependencies")
lib = next(p for p in deps if p["name"] == "mathlib")
require(lib["url"] == "https://github.com/leanprover-community/mathlib4.git", "Mathlib source")
require(lib["rev"] == "065356127b1dc0016f66b7283ce0ce2c4055aa55", "Mathlib version")
require(all(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in deps), "pins")

proofs = {p.stem: p for p in (root / "proofs").glob("*.lean")}
require(len(proofs) == 8 and "EtProof" in proofs, "proof module count")
lean = set(proofs.values()) | {root / f"{n}.lean" for n in ("Audit", "Challenge", "Solution")}
found = {p for p in root.rglob("*.lean") if not set(p.relative_to(root).parts) & {".git", ".lake"}}
require(found == lean, "unexpected Lean source files")
graph = {}
for path in lean:
    require(path.is_file() and not path.is_symlink(), path)
    text = read(path)
    require(text.startswith("module\n") and len(text.splitlines()) <= 10000, path)
    if path == root / "Challenge.lean":
        require(text.count("by sorry") == 1, path)
    else:
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool)\b", text), path)
    graph[path.stem] = re.findall(r"(?m)^(?:public )?import (\S+)", text)

require(graph["Challenge"] and all(n.startswith("Mathlib.") for n in graph["Challenge"]), "question imports")
require(graph["Solution"] == ["EtProof"], "solution imports")
used = set()
todo = ["EtProof"]
while todo:
    name = todo.pop()
    if name in used:
        continue
    require(name in proofs, f"unexpected dependency {name}")
    used.add(name)
    todo.extend(n for n in graph[name] if n != "Mathlib")
require(used == set(proofs), "unused proof module")

marker = "namespace ErdosTurk.Expanded\n"
question = read(root / "Challenge.lean").split(marker, 1)[1]
solution = read(root / "Solution.lean").split(marker, 1)[1]
require(question.replace(":= by sorry", ":= @" + original) == solution, "statement or proof reference")
inputs = sorted([p.relative_to(root).as_posix() for p in lean] + [
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
    "verification/check.py", "verification/comparator.json", "verification/replay.sh",
])
records = "".join(f"{digest(root / key)}  {key}\n" for key in inputs)
if args.record:
    (here / "inputs.sha256").write_text(records, encoding="utf-8", newline="\n")
require(read(here / "inputs.sha256") == records, "source digest changed")
print("Verified one matching theorem, eight proof modules and the pinned Mathlib dependency.")
if args.sources:
    sys.exit(0)

out = args.receipts
require(read(out / "audit.txt").splitlines() == [
    f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in [original, target]
], "axiom audit")
log = read(out / "comparator.txt").splitlines()
for kernel in ("con-ron", "nanoda", "Lean default"):
    require(kernel + " kernel accepts the solution" in log, kernel)
require(log[-1] == "Your solution is okay!", "kernel comparison")
require(read(out / "negative.txt").splitlines() == [
    "Rejected an unproved solution.",
    "Rejected the proof with irreducibility removed.",
    "Rejected the question with degree zero allowed.",
], "negative controls")
lines = read(out / "exports.sha256").splitlines()
require(len(lines) == 2, "export count")
for line, mod in zip(lines, ("Challenge", "Solution")):
    require(re.fullmatch(r"[a-f0-9]{64}  " + mod + r"\.ndjson", line), mod)
print("Verified the recorded axiom lists, three kernel results and three rejection tests.")
