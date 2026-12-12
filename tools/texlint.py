"""Static sanity checks of a LaTeX file (no TeX engine available): braces, environments, math delimiters, labels, citations, macros."""
import io, re, sys, os
path = sys.argv[1]
base = os.path.dirname(path)
src = io.open(path, encoding="utf-8").read()
assert all(ord(ch) < 128 for ch in src), "non-ASCII character"
def strip_comments(t):
    return "\n".join(re.sub(r"(?<!\\)%.*", "", ln) for ln in t.split("\n"))
body = strip_comments(src)
for m in re.finditer(r"\\input\{([^}]+)\}", body):
    f = os.path.join(base, m.group(1))
    assert os.path.exists(f), "missing input " + f
    sub = strip_comments(io.open(f, encoding="utf-8").read())
    assert all(ord(ch) < 128 for ch in sub), "non-ASCII in " + f
    body = body.replace(m.group(0), sub)
errs = []
# braces
depth = 0; line = 1
for i, ch in enumerate(body):
    if ch == "\n": line += 1
    if ch in "{}" and (i == 0 or body[i - 1] != "\\"):
        depth += 1 if ch == "{" else -1
        if depth < 0: errs.append("unbalanced } at line %d" % line); depth = 0
if depth: errs.append("unbalanced { (depth %d at EOF)" % depth)
# environments
stack = []
for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", body):
    ln = body.count("\n", 0, m.start()) + 1
    if m.group(1) == "begin": stack.append((m.group(2), ln))
    else:
        if not stack or stack[-1][0] != m.group(2): errs.append("\\end{%s} at line %d does not match %s" % (m.group(2), ln, stack[-1] if stack else None))
        else: stack.pop()
if stack: errs.append("unclosed environments: %s" % stack)
# \[ \], \left \right, $ parity per paragraph
b2 = re.sub(r"\\\\\[\d+pt\]", "", body)
if len(re.findall(r"\\\[", b2)) != len(re.findall(r"\\\]", b2)): errs.append("\\[ \\] mismatch")
for k, para in enumerate(re.split(r"\n\s*\n", body)):
    t = para.replace("\\$", "")
    if t.count("$") % 2: errs.append("odd number of $ in paragraph starting: " + para.strip()[:70])
    if len(re.findall(r"\\left\b", t)) != len(re.findall(r"\\right\b", t)): errs.append("\\left/\\right mismatch: " + para.strip()[:70])
    if len(re.findall(r"\\bigl\b|\\Bigl\b", t)) != len(re.findall(r"\\bigr\b|\\Bigr\b", t)): errs.append("\\bigl/\\bigr mismatch: " + para.strip()[:70])
# labels / refs / cites
labels = re.findall(r"\\label\{([^}]+)\}", body)
dup = {l for l in labels if labels.count(l) > 1}
if dup: errs.append("duplicate labels %s" % dup)
for m in re.finditer(r"\\(?:eq)?ref\{([^}]+)\}", body):
    if m.group(1) not in labels: errs.append("undefined ref " + m.group(1))
unused = [l for l in labels if not re.search(r"\\(?:eq)?ref\{%s\}" % re.escape(l), body)]
bib = re.findall(r"\\bibitem\{([^}]+)\}", body)
cited = set()
for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body):
    for k in m.group(1).split(","):
        cited.add(k.strip())
        if k.strip() not in bib: errs.append("undefined cite " + k)
# alignment tabs: & count per tabular row
for m in re.finditer(r"\\begin\{tabular\}\{([^\n]*)\}\n(.*?)\\end\{tabular\}", body, re.S):
    grp = r"\{(?:[^{}]|\{[^{}]*\})*\}"
    spec = re.sub(r"[@!><]" + grp, "", m.group(1))      # @{...}, >{...}, <{...} are not columns
    spec = re.sub(r"[pmb]" + grp, "P", spec)             # p{width} is one column
    ncol = len(re.findall(r"[lcrP]", spec))
    for row in m.group(2).split("\\\\"):
        r = re.sub(r"\\(toprule|midrule|bottomrule)", "", row).strip()
        r = re.sub(r"\[\d+pt\]", "", r).strip()
        if not r: continue
        cols = r.count("&") + 1
        for mc in re.finditer(r"\\multicolumn\{(\d+)\}", r): cols += int(mc.group(1)) - 1
        if cols != ncol: errs.append("tabular row has %d columns, expected %d: %s" % (cols, ncol, r[:60]))
# macros
known = set("""documentclass usepackage newtheorem theoremstyle newcommand DeclareMathOperator tikzset title author date subjclass keywords begin end maketitle
section subsection label ref eqref cite emph textbf textup texttt input item caption centering toprule midrule bottomrule multicolumn phantom frac tfrac sum int prod
ge le ne neq approx to longrightarrow mapsto in notin setminus varnothing sim dots cdots ldots cdot times quad qquad bigl bigr Bigl Bigr mathbb mathbf mathcal mathrm
lambda kappa eta delta rho sigma beta psi Psi Phi Gamma nu infty lim limsup liminf min max displaystyle text small node draw foreach scope evaluate
bibitem url LaTeX qed qedhere medskip unskip notag tag roman S E et co cC Vb Vl KC i j a n x k c d e f v p q r u w y z N
mathtools enumitem booktabs geometry hyperref tikz amsmath amssymb amsthm amsart alpha backslash par noindent left right big Big
dfrac binom emptyset ell pm mp iff implies Rightarrow rightarrow leftarrow colon mid nmid cup cap bigcup subset subseteq forall exists
langle rangle lfloor rfloor lceil rceil overline underline hat tilde bar vec dot prime star circ bullet oplus otimes
maxn totaltrees totalmillions textit textsc footnote thanks address email arabic thetheorem numberwithin""".split())
used = set(re.findall(r"\\([A-Za-z]+)", body))
unknown = sorted(u for u in used if u not in known)
print("lines: %d   labels: %d (unused: %s)   bibitems: %d (uncited: %s)" % (src.count("\n") + 1, len(labels), unused, len(bib), sorted(set(bib) - cited)))
print("control sequences not in the whitelist (inspect):", unknown)
print("ERRORS:" if errs else "no structural errors found")
for e_ in errs: print("  -", e_)
