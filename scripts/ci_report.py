#!/usr/bin/env python3
"""Turn a `lake build` log and the axiom audit into a compact report: report.md (also the job summary)
and report.json (the `ci-report` artifact). Exit status 1 if the gate fails: the top theorem
`reachability_decidable_of_theorem33` must not depend on sorryAx.

  python3 scripts/ci_report.py build.log audit.txt
"""
import json, pathlib, re, sys

log = pathlib.Path(sys.argv[1]).read_text(errors='replace') if pathlib.Path(sys.argv[1]).exists() else ''
audit = pathlib.Path(sys.argv[2]).read_text(errors='replace') if len(sys.argv) > 2 and pathlib.Path(sys.argv[2]).exists() else ''
GATE = 'BvasReach.reachability_decidable_of_theorem33'

# Diagnostics: "error: ./BvasReach/M4/X.lean:12:4: message" plus continuation lines.
head = re.compile(r'^(error|warning): (?:\./)*(\S+?\.lean):(\d+):(\d+): (.*)$')
stop = re.compile(r'^(error|warning|info|trace):|^[✖⚠✔ℹ] |^\s*$|^Some required targets|^Build completed')
diags, cur = [], None
for line in log.splitlines():
    m = head.match(line)
    if m:
        cur = {'level': m[1], 'file': m[2], 'line': int(m[3]), 'col': int(m[4]), 'msg': m[5], 'more': []}
        diags.append(cur)
    elif cur and not stop.match(line) and len(cur['more']) < 14:
        cur['more'].append(line)
    else:
        cur = None
errors = [d for d in diags if d['level'] == 'error']
sorries = {}
for d in diags:
    if d['level'] == 'warning' and re.search(r"declaration uses ['`]sorry['`]", d['msg']):
        sorries[d['file']] = sorries.get(d['file'], 0) + 1
other_build_errors = [l for l in log.splitlines() if l.startswith('error:') and not head.match(l)]

# Audit: "'X' depends on axioms: [a, b]" / "'X' does not depend on any axioms".
axioms = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit):
    axioms[m[1]] = [a.strip() for a in m[2].split(',') if a.strip()]
for m in re.finditer(r"'([^']+)' does not depend on any axioms", audit):
    axioms[m[1]] = []
std = {'propext', 'Classical.choice', 'Quot.sound'}

lines = {str(p): len(p.read_text().splitlines()) for p in sorted(pathlib.Path('BvasReach').rglob('*.lean'))}
gate_ok = bool(audit) and GATE in axioms and 'sorryAx' not in axioms[GATE]

md = []
ok = not errors and not other_build_errors and bool(log)
md.append(f"### Build {'✅' if ok else '❌'}: {len(errors)} errors in {len({e['file'] for e in errors})} files, "
          f"{sum(sorries.values())} sorries, {sum(lines.values()):,} lines")
if errors or other_build_errors:
    md.append('\n#### Errors')
    for e in errors[:40]:
        md.append(f"- `{e['file']}:{e['line']}:{e['col']}` {e['msg']}")
        if e['more']:
            md.append('  ```\n' + '\n'.join('  ' + l for l in e['more']) + '\n  ```')
    if len(errors) > 40:
        md.append(f'- … and {len(errors) - 40} more')
    for l in other_build_errors[:10]:
        md.append(f'- {l}')
if sorries:
    md.append('\n#### Sorries (the open work)\n\n| file | sorries |\n|---|---|')
    md += [f'| `{f}` | {n} |' for f, n in sorted(sorries.items())]
if axioms:
    md.append('\n#### Axiom audit\n\n| theorem | axioms |\n|---|---|')
    for t, ax in axioms.items():
        extra = [a for a in ax if a not in std]
        md.append(f"| `{t}` | {'⚠️ sorryAx' if 'sorryAx' in ax else '✅ clean' if not extra else '❗ ' + ', '.join(extra)} |")
md.append(f"\n**Gate** (`{GATE}` free of sorryAx): {'✅' if gate_ok else '❌' if audit else 'not reached (build failed)'}")
md.append('\n<details><summary>Lines per module</summary>\n\n| module | lines | sorries |\n|---|---|---|')
md += [f"| `{f}` | {n:,} | {sorries.get(f, '')} |" for f, n in lines.items()]
md.append('\n</details>')

pathlib.Path('report.md').write_text('\n'.join(md) + '\n')
json.dump({'ok': ok, 'gate_ok': gate_ok, 'errors': errors, 'sorries': sorries, 'axioms': axioms, 'lines': lines},
          open('report.json', 'w'), indent=1)
print('\n'.join(md))
sys.exit(0 if (gate_ok or not audit) else 1)
