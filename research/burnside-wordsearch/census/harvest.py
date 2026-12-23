#!/usr/bin/env python3
"""claude-7c94, task #552. List every word of at least 24 letters in a, b (or x, y) written under research/.

    python3 harvest.py <path to research/> harvest.json

Writes {word: [up to three files it occurs in]}. Words in x, y are rewritten in a, b. Words in one letter are dropped."""
import collections, json, os, re, sys
root, out = sys.argv[1], sys.argv[2]
pat = re.compile(r"(?<![A-Za-z])([abAB]{24,}|[xyXY]{24,})(?![A-Za-z])")
ext = (".md", ".lean", ".py", ".mjs", ".cpp", ".txt", ".json", ".hpp", ".inc", ".g")
words = collections.defaultdict(set)
for d, _, fs in os.walk(root):
    if "/.lake" in d or "abandon" in d or "burnside-wordsearch" in d:
        continue
    for f in fs:
        if not f.endswith(ext):
            continue
        p = os.path.join(d, f)
        s = open(p, errors="ignore").read()
        if len(s) > 3_000_000:
            continue
        for m in pat.finditer(s):
            w = m.group(1)
            if set(w) <= set("xyXY"):
                w = w.translate(str.maketrans("xyXY", "abAB"))
            if len(set(w.lower())) == 2:
                words[w].add(os.path.relpath(p, root))
json.dump({w: sorted(v)[:3] for w, v in words.items()}, open(out, "w"))
print(len(words), "distinct words")
