#!/usr/bin/env python3
"""Fails if Lean sources use a word that could bypass the kernel or add an assumption.
Nested comments and strings are removed first, so prose such as "zero sorry" is ignored.
This is a text check; AxiomAudit.lean is the check on the compiled proof."""
import pathlib, re, sys

def strip(s):
    out, i, d = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i): d += 1; i += 2; continue
        if d and s.startswith("-/", i): d -= 1; i += 2; continue
        if d:
            if s[i] == "\n": out.append("\n")
            i += 1; continue
        if s.startswith("--", i):
            while i < len(s) and s[i] != "\n": i += 1
            continue
        if s[i] == '"':
            i += 1
            while i < len(s) and s[i] != '"': i += 2 if s[i] == "\\" else 1
            i += 1; out.append("STR"); continue
        out.append(s[i]); i += 1
    return "".join(out)

WORDS = """sorry admit native_decide axiom sorryAx ofReduceBool ofReduceNat trustCompiler unsafe
partial opaque extern implemented_by csimp run_cmd run_tac run_elab run_meta initialize
builtin_initialize elab elab_rules macro macro_rules syntax notation addDecl addDeclCore
skipKernelTC set_option bv_decide unsafeCast lcProof""".split()
R = re.compile(r"(?<![\w.])(" + "|".join(WORDS) + r")(?!\w)")

def hits(text):
    return [(n, w) for n, line in enumerate(strip(text).split("\n"), 1) for w in R.findall(line)]

planted = "/- sorry -/ theorem a : 1 = 2 := by sorry -- admit\naxiom b : 1 = 2\nexample : True := by native_decide"
assert hits(planted) == [(1, "sorry"), (2, "axiom"), (3, "native_decide")], "self-test"
files = [f for a in sys.argv[1:] for f in sorted(pathlib.Path(a).rglob("*.lean")) if f.name != "ModelTests.lean"]
bad = [(str(f), *h) for f in files for h in hits(f.read_text(encoding="utf-8"))]
for b in bad: print("%s:%d: %s" % b)
print(f"{len(files)} files scanned, {len(bad)} forbidden words")
sys.exit(1 if bad or not files else 0)
