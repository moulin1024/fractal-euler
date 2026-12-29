"""Cross-check the source inventory only. All mathematical checks run in Lean."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
paper = Path(sys.argv[1]) if len(sys.argv) > 1 else root.parent / 'latex'
if not (paper / 'main.tex').is_file():
    raise SystemExit('Missing paper sources. Supply the directory containing main.tex.')
status = (root / 'README.md').read_text()
labels = []
queue, seen = ['main'], set()
while queue:  # only the files that main.tex really includes
    name = queue.pop()
    if name in seen:
        continue
    seen.add(name)
    src = re.sub(r'(?<!\\)%.*', '', (paper / f'{name}.tex').read_text())
    labels.extend(re.findall(r'\\label\{((?:lem|prop|thm|cor):[^}]+)\}', src))
    queue.extend(m.removesuffix('.tex') for m in re.findall(r'\\(?:input|include)\{([^}]+)\}', src))
entries = re.findall(r'^\| `([^\x60]+)` \| (proved|partial|open) \|', status, re.M)
if not labels or sorted(labels) != sorted(name for name, _ in entries):
    known = {name for name, _ in entries}
    raise SystemExit('Manuscript labels and lean/README.md disagree, check new or duplicate claims. '
        f'Only in the paper: {sorted(set(labels) - known)}. Only in lean/README.md: {sorted(known - set(labels))}.')
for link in re.findall(r'\]\(([^)]+\.lean)\)', status):
    if not (root / link).is_file():
        raise SystemExit(f'Broken Lean link: {link}')
for lib in ['FractalPaper']:
    paths = sorted((root / lib).rglob('*.lean'))
    expected = sorted('.'.join(p.relative_to(root).with_suffix('').parts) for p in paths)
    entry = root / (lib + '.lean')
    actual = sorted(re.findall(r'^import (\S+)', entry.read_text(), re.M))
    if not paths or actual != expected:
        raise SystemExit(f'Check {entry.name} imports: {set(expected) ^ set(actual)}')
    for path in [entry, *paths]:
        match = re.search(r'\b(sorry|admit|sorryAx|native_decide)\b', path.read_text())
        if match:
            raise SystemExit(f'Review {match.group(0)!r} in {path.name}')
    print(f'{lib}: {len(paths)} modules imported')
print(f'Inventory matches {len(labels)} labeled claims. Status is a manual assessment.')
