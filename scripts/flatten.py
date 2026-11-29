#!/usr/bin/env python3
"""Flatten the BvasReach development into the single file lefttosolve.com accepts as a proof.

Usage: python3 scripts/flatten.py [OUT]   (default: build/submission/BranchingVAS.reachability_decidable.lean)

The site checks one file, proofs/BranchingVAS.reachability_decidable.lean: its first line must be
`import FormalConjectures.Paper.BranchingVAS`, only Mathlib imports may follow, and it must contain
`theorem OMA.solution : type_of% @BranchingVAS.reachability_decidable := ...` (rules: lefttosolve.com/join.txt,
checker: tools/lint.py and tools/check.sh in lefttosolve2/open-math-agents). This script:
  - orders the BvasReach modules by their imports, starting from BvasReach.lean;
  - collects the external imports (the statement first, then Mathlib);
  - strips comments and docstrings (the cap is on raw bytes, and comments may hold double quotes);
  - closes every scope a module leaves open and wraps each module in its own `section`, so `open`,
    `variable` and `noncomputable section` stay local to the module they came from;
  - appends OMA.solution from reachability_decidable_of_theorem33 and M4.theorem33.
Prints a one-line summary (modules, lines, KiB) to stderr.
"""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
STATEMENT = "FormalConjectures.Paper.BranchingVAS"
SOLUTION = """theorem OMA.solution : type_of% @BranchingVAS.reachability_decidable :=
  BvasReach.reachability_decidable_of_theorem33 BvasReach.M4.theorem33
"""


def strip_comments(s):
    """The same scan as the site's tools/lint.py: `--` to end of line, nested `/- -/` blocks."""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            res.append(s[i])
        i += 1
    if depth:
        raise SystemExit("unterminated block comment")
    return "".join(res)


def path_of(mod):
    return ROOT / (mod.replace(".", "/") + ".lean")


def imports_of(text):
    return re.findall(r"^import\s+(\S+)", text, re.M)


def order(root_mod):
    seen, out, ext = set(), [], []

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        text = path_of(m).read_text(encoding="utf-8")
        for imp in imports_of(text):
            if imp.startswith("BvasReach"):
                visit(imp)
            elif imp not in ext:
                ext.append(imp)
        out.append(m)

    for imp in imports_of(path_of(root_mod).read_text(encoding="utf-8")):
        visit(imp)
    return out, ext


SCOPE = re.compile(r"^\s*(?:(noncomputable)\s+)?(namespace|section|end)\b[ \t]*([^\s]*)", re.M)


def close_scopes(body, mod):
    """Append the `end`s for scopes the module leaves open (Lean closes them at end of file)."""
    stack = []
    for m in SCOPE.finditer(body):
        kind, name = m.group(2), m.group(3)
        if kind == "end":
            if not stack:
                raise SystemExit(f"{mod}: `end {name}` closes nothing")
            stack.pop()
        else:
            # `namespace A.B` opens two scopes, closed by one `end A.B`; one entry is enough here
            stack.append(name)
    tail = "".join(f"\nend{(' ' + n) if n else ''}" for n in reversed(stack))
    return body + tail


def main():
    out_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/submission/BranchingVAS.reachability_decidable.lean"
    mods, ext = order("BvasReach")
    if STATEMENT not in ext:
        raise SystemExit(f"no module imports {STATEMENT}")
    others = [e for e in ext if e != STATEMENT]
    bad = [e for e in others if not re.fullmatch(r"Mathlib(\.[A-Za-z0-9_]+)*", e)]
    if bad:
        raise SystemExit(f"non-Mathlib imports cannot go in a submission: {bad}")
    parts = [f"import {STATEMENT}"] + [f"import {e}" for e in others] + [""]
    for m in mods:
        text = strip_comments(path_of(m).read_text(encoding="utf-8"))
        body = re.sub(r"^import\s+\S+[ \t]*$", "", text, flags=re.M)
        body = re.sub(r"[ \t]+$", "", body, flags=re.M)
        body = re.sub(r"\n{3,}", "\n\n", body).strip("\n")
        body = close_scopes(body, m)
        parts.append(f"section\n{body}\nend\n")
    parts.append(SOLUTION)
    out = "\n".join(parts)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(out, encoding="utf-8")
    print(f"{len(mods)} modules, {out.count(chr(10))} lines, {len(out.encode()) / 1024:.0f} KiB -> {out_path}", file=sys.stderr)


main()
