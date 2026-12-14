"""Check that lean/build_log.txt agrees with the Lean files, the README and Table 5 of the paper.

    python tools/check_build_log.py [repository root] [log file]

It does not run Lean. It reads the stored output of `lake build` and checks that

* the log has exactly one answer for each `#print axioms` and `#eval` command of the files in
  `lean/`, at the line where the command stands;
* each `#print axioms` answers with the name that was asked and with the three standard axioms
  only (`propext`, `Classical.choice`, `Quot.sound`);
* every name in Table 5 of the paper is declared in the file the table gives, and every name of
  Table 5 and every theorem named in the Lean section of the README has such an answer;
* every module of `lean/` was built, the build ended without errors, and the sources contain no
  `sorry`, `admit` or `axiom`.

So a log that was not regenerated after a change of the Lean files, or a statement listed in the
paper without its `#print axioms`, makes it fail. Standard library only; exit status 0 if every
check passes.
"""
import glob, io, os, re, sys

root = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
log_path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(root, "lean", "build_log.txt")


def read(*parts):
    # the same text whether git checked the files out with LF or with CRLF line ends
    return io.open(os.path.join(*parts), encoding="utf-8", newline="").read().replace("\r\n", "\n")


log = read(log_path)
tex = read(root, "paper", "leaf_stability_theorem.tex")
readme = read(root, "README.md")
src = {"Leaf.lean": read(root, "lean", "Leaf.lean")}          # path inside lean/ -> text
for f in sorted(glob.glob(os.path.join(root, "lean", "Leaf", "*.lean"))):
    src["Leaf/" + os.path.basename(f)] = read(f)

STANDARD = "[propext, Classical.choice, Quot.sound]"
DECL = r"^\s*(private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)"
all_ok = True


def check(name, cond, detail=""):
    global all_ok
    all_ok = all_ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + ("" if cond or not detail else "\n        " + detail))


def last(name):
    return name.split(".")[-1]


# ---- the commands of the sources and the declarations ------------------------------------
commands = {}                    # (file, line) -> name asked by `#print axioms`, or None for `#eval`
declared_in, private = {}, set()
for f, text in src.items():
    for i, line in enumerate(text.split("\n"), 1):
        m = re.match(r"#print axioms\s+(\S+)\s*$", line)
        if m:
            commands[(f, i)] = m.group(1)
        elif line.startswith("#eval"):
            commands[(f, i)] = None
    for m in re.finditer(DECL, text, re.M):
        declared_in.setdefault(last(m.group(2)), []).append(f)       # by the last part of the name
        if m.group(1) and m.group(1).startswith("private"):
            private.add((f, last(m.group(2))))
asked = [n for n in commands.values() if n is not None]

# ---- the answers of the log --------------------------------------------------------------
answers, twice = {}, []
for line in log.split("\n"):
    m = re.match(r"info: (Leaf[/\\][A-Za-z0-9_]+\.lean|Leaf\.lean):(\d+):\d+: (.*)$", line)
    if m:
        key = (m.group(1).replace("\\", "/"), int(m.group(2)))
        if key in answers:
            twice.append(key)
        answers[key] = m.group(3)
n_info = len(re.findall(r"^info: ", log, re.M))
check("every 'info:' line of the log is an answer at a position file:line (%d lines)" % n_info,
      n_info == len(answers) and not twice, "repeated or unreadable: %s" % twice)
only_log = sorted(set(answers) - set(commands))
only_src = sorted(set(commands) - set(answers))
check("the log answers exactly the #print axioms and #eval commands of the files, at their lines "
      "(%d + %d commands)" % (len(asked), len(commands) - len(asked)),
      not only_log and not only_src,
      "answers without a command: %s; commands without an answer: %s" % (only_log, only_src))

answered, wrong = set(), []
for key, name in commands.items():
    text = answers.get(key)
    if name is None or text is None:
        continue
    m = re.match(r"'(.+)' depends on axioms: (\[.*\])$", text)
    got = m.group(1) if m else None
    module = key[0][:-5].replace("/", ".")
    if got and (key[0], last(name)) in private:              # private names carry an internal prefix
        prefix = "_private." + module + ".0."
        got = got[len(prefix):] if got.startswith(prefix) else got
    if m and got == name and m.group(2) == STANDARD:
        answered.add(name)
    else:
        wrong.append("%s:%d %s -> %s" % (key[0], key[1], name, text))
check("each #print axioms answers with the name asked and with %s only" % STANDARD,
      not wrong, "; ".join(wrong[:5]))
check("no statement is asked twice", len(set(asked)) == len(asked))
answered_last = {last(n) for n in answered}

# ---- Table 5 of the paper ----------------------------------------------------------------
end = tex.index("\\label{tab:lean}")
table = tex[tex.rindex("\\begin{table}", 0, end):end]
unescape = lambda s: s.replace("\\_", "_")
groups = re.findall(r"((?:\\texttt\{[^}]*\}(?:,\s*)?)+)\s*\(\\texttt\{([A-Za-z0-9_]+\.lean)\}\)", table)
table_names = [(unescape(n), fname) for names, fname in groups for n in re.findall(r"\\texttt\{([^}]*)\}", names)]
every = [unescape(n) for n in re.findall(r"\\texttt\{([^}]*)\}", table)]
every = [n for n in every if not n.endswith(".lean") and "/" not in n]
check("Table 5 of the paper: every name is followed by its file (%d names)" % len(every),
      sorted(every) == sorted(n for n, _ in table_names) and len(every) > 0)
misplaced = ["%s (%s, declared in %s)" % (n, f, declared_in.get(last(n))) for n, f in table_names
             if declared_in.get(last(n)) != ["Leaf/" + f]]
check("Table 5 of the paper: each name is declared in the file the table gives", not misplaced,
      "; ".join(misplaced))
missing = [n for n, _ in table_names if last(n) not in answered_last]
check("Table 5 of the paper: each name has its #print axioms answer in the log", not missing,
      "missing: %s" % missing)

# ---- the README --------------------------------------------------------------------------
start = readme.index("## Lean formalisation")
section = readme[start:readme.index("\n## ", start + 1)]
named = sorted({n for n in re.findall(r"`([^`\s]+)`", section) if last(n) in declared_in})
missing = [n for n in named if last(n) not in answered_last]
check("README: each theorem named in its Lean section has its #print axioms answer in the log "
      "(%d names)" % len(named), not missing and len(named) > 0, "missing: %s" % missing)

# ---- modules, outcome --------------------------------------------------------------------
modules = sorted(["Leaf"] + ["Leaf." + f[5:-5] for f in src if f != "Leaf.lean"])
built = sorted(re.findall(r"^\S+ \[\d+/\d+\] Built (Leaf(?:\.[A-Za-z0-9_]+)?) \(", log, re.M))
check("the log reports the build of every module of lean/ (%d)" % len(modules), built == modules,
      "difference: %s" % sorted(set(built) ^ set(modules)))
reached, todo = set(), ["Leaf"]
while todo:
    mod = todo.pop()
    if mod not in reached:
        reached.add(mod)
        f = "Leaf.lean" if mod == "Leaf" else "Leaf/" + mod[5:] + ".lean"
        todo += re.findall(r"^import (Leaf\.[A-Za-z0-9_]+)", src.get(f, ""), re.M)
check("Leaf.lean reaches every module through its imports", sorted(reached) == modules)
check("the build completed and its exit status is recorded as 0",
      re.search(r"^Build completed successfully \(\d+ jobs\)\.$", log, re.M) is not None
      and "[lake build: exit 0]" in log)
other = [w for w in re.findall(r"^warning: .*$", log, re.M) if "designed for use with the module system" not in w]
check("no error and no warning other than lake's notice about the module system",
      not other and re.search(r"^error", log, re.M) is None and "sorry" not in log, "; ".join(other[:3]))
n_sorry = sum(len(re.findall(r"\b(?:sorry|admit)\b", t)) for t in src.values())
n_axiom = sum(len(re.findall(r"^\s*axiom\b", t, re.M)) for t in src.values())
check("no 'sorry', 'admit' or 'axiom' in the Lean files", n_sorry == 0 and n_axiom == 0)
local = re.findall(r"^trace:.*$|[A-Za-z]:[\\/]\S*|/(?:home|Users)/\S*", log, re.M)
check("the log holds no trace line and no path of the machine that ran the build",
      not local, "; ".join(local[:3]))

print()
print("ALL CHECKS PASSED" if all_ok else "SOME CHECK FAILED")
sys.exit(0 if all_ok else 1)
