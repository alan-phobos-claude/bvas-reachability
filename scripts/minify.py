#!/usr/bin/env python3
"""Shrink a flattened (comment-free) submission without changing its meaning.

Usage: python3 scripts/minify.py IN OUT
  - Indentation is halved (Lean only compares columns, and halving even columns keeps every order); a line-leading
    `· tac` becomes `·tac`, so the tactic's column stays one more than the bullet's, like the lines under it.
    A top-level command that has an odd indentation anywhere is left as it is.
  - Spaces around common operators and after commas are dropped where both neighbours are identifier characters or
    brackets, so no new token can form (nothing touches `-`, `/`, `.`, `|` or `<;>`).
"""
import re, sys

L = r"[\w'₀-₉)\]⟩}]"
R = r"[\w(\[⟨{↑¬∀∃⇑]"
RQ = r"[\w(\[⟨{↑¬∀∃⇑?←]"
OPS = [":=", ":", "=", "≠", "+", "*", "→", "↔", "∈", "∉", "≤", "≥", "<", ">", "∧", "∨", "•", "∣", "⊆", "∘", "×",
       "^", "↦", "∩", "∪", "=>"]
OPRE = re.compile(rf"(?<={L}) ({'|'.join(map(re.escape, sorted(OPS, key=len, reverse=True)))}) (?={R})")
QRE = re.compile(rf"(?<={L}) (:=|=>) (?=\?)")
COMMA = re.compile(rf", (?={RQ})")


def squeeze(text):
    text = re.sub(rf"(?<={L}) (:=|:)$", r"\1", text)
    text = OPRE.sub(r"\1", text)
    text = QRE.sub(r"\1", text)
    return COMMA.sub(",", text)


def chunks(lines):
    cur = []
    for l in lines:
        if l and not l[0].isspace() and cur:
            yield cur
            cur = []
        cur.append(l)
    if cur:
        yield cur


def main():
    src, dst = sys.argv[1:3]
    lines = open(src, encoding="utf-8").read().split("\n")
    out = []
    for ch in chunks(lines):
        halve = all((len(l) - len(l.lstrip(" "))) % 2 == 0 for l in ch if l.strip())
        for l in ch:
            body = l.lstrip(" ")
            n = len(l) - len(body)
            if halve:
                n //= 2
                if body.startswith("· "):
                    body = "·" + body[2:]
            if body:
                out.append(" " * n + squeeze(body))
    text = "\n".join(out)
    open(dst, "w", encoding="utf-8").write(text)
    print(f"minified {len(open(src, encoding='utf-8').read().encode()) / 1024:.0f} -> {len(text.encode()) / 1024:.0f} KiB",
          file=sys.stderr)


main()
