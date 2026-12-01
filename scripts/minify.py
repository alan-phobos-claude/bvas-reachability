#!/usr/bin/env python3
"""Shrink a flattened (comment-free) submission without changing its meaning.

Usage: python3 scripts/minify.py IN OUT
  - Indentation is halved (Lean only compares columns, and halving even columns keeps every order); a line-leading
    `· tac` becomes `·tac`, so the tactic's column stays one more than the bullet's, like the lines under it.
    The same goes for `{ `. A top-level command keeps its indentation if it has an odd one anywhere, or a
    line aligned with an inline token of its parent line (e.g. fields under `:= { a := ...`).
  - Spaces around common operators and after commas are dropped where no new token can form: the left neighbour is an
    identifier character or a closing bracket, and the right one must not extend the operator into a Mathlib token
    (see BOTH/LEFT). Nothing touches `-`, `/`, `.`, `|` or `<;>`.
"""
import re, sys

L = r"[\w'₀-₉)\]⟩}]"
R = r"[\w(\[⟨{↑¬∀∃⇑]"
RQ = r"[\w(\[⟨{↑¬∀∃⇑?←]"
# Mathlib has tokens made of an operator and letters (`→o`, `→Co`, `→L`, `→+*`, `×ˢ`, `•ℕ`, `→[M]` ...), so for most
# operators the space after them goes only before a digit or `(`, `⟨`, `↑`, `¬`; these five never start such a token:
BOTH = [":=", ":", "=", "=>", "↦"]
LEFT = ["≠", "+", "*", "→", "↔", "∈", "∉", "≤", "≥", "<", ">", "∧", "∨", "•", "∣", "⊆", "∘", "×", "^", "∩", "∪"]
alt = lambda ops: "|".join(map(re.escape, sorted(ops, key=len, reverse=True)))
OPRE = re.compile(rf"(?<={L}) ({alt(BOTH)}) (?={R})")
LEFTRE = re.compile(rf"(?<={L}) ({alt(LEFT)}) ")
TIGHT = re.compile(rf"(?<=[^ ])({alt(LEFT)}) (?=[0-9(⟨↑¬])")
QRE = re.compile(rf"(?<={L}) (:=|=>) (?=\?)")
COMMA = re.compile(rf", (?={RQ})")


def squeeze(text):
    text = re.sub(rf"(?<={L}) (:=|:)$", r"\1", text)
    text = OPRE.sub(r"\1", text)
    text = LEFTRE.sub(r"\1 ", text)
    text = TIGHT.sub(r"\1", text)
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


OPENERS = ("· ", "{ ")  # not `| `: `|0` would start the |x| notation


def ind(l):
    return len(l) - len(l.lstrip(" "))


def aligned_inline(ch):
    """True if some line starts at the column of an inline token of its parent line (the last line above it with a
    smaller indentation), other than the token after a line-leading opener: halving would break that alignment."""
    for i, l in enumerate(ch):
        if not l.strip():
            continue
        n = ind(l)
        for p in reversed(ch[:i]):
            if p.strip() and ind(p) < n:
                k = ind(p)
                start = k + 2 if p[k:k + 2] in OPENERS else k
                if n > start and n < len(p) and p[n] != " " and p[n - 1] == " ":
                    return True
                break
    return False


def main():
    src, dst = sys.argv[1:3]
    lines = open(src, encoding="utf-8").read().split("\n")
    out, kept = [], 0
    for ch in chunks(lines):
        halve = all(ind(l) % 2 == 0 for l in ch if l.strip()) and not aligned_inline(ch)
        kept += not halve
        for l in ch:
            body = l.lstrip(" ")
            n = len(l) - len(body)
            if halve:
                n //= 2
                if body[:2] in OPENERS:
                    body = body[0] + body[2:]
            if body:
                out.append(" " * n + squeeze(body))
    text = "\n".join(out)
    open(dst, "w", encoding="utf-8").write(text)
    print(f"minified {len(open(src, encoding='utf-8').read().encode()) / 1024:.0f} -> {len(text.encode()) / 1024:.0f} KiB"
          f" ({kept} commands keep their indentation)", file=sys.stderr)


main()
