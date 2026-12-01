#!/usr/bin/env python3
"""Delete the declarations of a flattened submission that OMA.solution does not use.

Usage: python3 scripts/prune.py IN ANALYSIS OUT
IN is the file from flatten.py; ANALYSIS is the compile log of IN with scripts/Unused.lean appended, whose lines
`USED|UNUSED l0 c0 l1 c1 name` give each declaration's range and whether OMA.solution reaches it (transitively,
through types and values). A range is deleted only if it covers whole lines and overlaps no used declaration; a
`... in` line just before it (`open X in`, `set_option ... in`) goes with it. @[simp] declarations are kept,
since dsimp can use rfl lemmas without leaving a trace in the term; for the same reason a declaration is kept if
its name appears in a simp-like call (simp, dsimp, simpa, norm_num, aesop ...) of a used declaration.
"""
import re, sys

src, log, dst = sys.argv[1:4]
lines = open(src, encoding="utf-8").read().split("\n")
used, unused = [], []
for m in re.finditer(r"^(USED|UNUSED) (\d+) (\d+) (\d+) (\d+) (\S+)", open(log, encoding="utf-8").read(), re.M):
    r = (int(m[2]), int(m[3]), int(m[4]), int(m[5]), m[6])
    (used if m[1] == "USED" else unused).append(r)
if not used:
    raise SystemExit("no USED lines: did the analysis compile run?")
usedlines = set()
for l0, _, l1, _, _ in used:
    usedlines.update(range(l0, l1 + 1))
simpy = re.compile(r"simp|norm_num|aesop|field_simp|decide|positivity")
mentioned = set()
for i in usedlines:
    if i <= len(lines) and simpy.search(lines[i - 1]):
        mentioned.update(re.findall(r"[\w'!?₀-₉]+", lines[i - 1]))
keep, cand = [], []
for l0, c0, l1, c1, name in unused:
    text = lines[l0 - 1]
    whole = c0 == 0 and lines[l1 - 1][c1:].strip() == ""
    if not whole or usedlines & set(range(l0, l1 + 1)) or "@[simp" in text or "@[local simp" in text \
            or name.split(".")[-1] in mentioned:
        keep.append((l0, l1))
    else:
        cand.append((l0, l1, name))
# a kept declaration may name a candidate: keep that too, until nothing changes
changed = True
while changed:
    changed = False
    toks = set()
    for l0, l1 in keep:
        for i in range(l0, l1 + 1):
            toks.update(re.findall(r"[\w'!?₀-₉]+", lines[i - 1]))
    for c in list(cand):
        if c[2].split(".")[-1] in toks:
            cand.remove(c)
            keep.append(c[:2])
            changed = True
drop = set()
for l0, l1, _ in cand:
    rng = set(range(l0, l1 + 1))
    k = l0 - 1
    while k >= 1 and re.search(r"\bin$", lines[k - 1].strip()) and lines[k - 1].startswith(("open ", "set_option ")):
        rng.add(k)
        k -= 1
    drop |= rng
kept = len(unused) - len(cand)
out = [l for i, l in enumerate(lines, 1) if i not in drop]
text = re.sub(r"\n{3,}", "\n\n", "\n".join(out))
open(dst, "w", encoding="utf-8").write(text)
print(f"pruned {len(unused) - kept} of {len(unused)} unused declarations ({len(drop)} lines), "
      f"kept {kept}; {len(text.encode()) / 1024:.0f} KiB -> {dst}", file=sys.stderr)
