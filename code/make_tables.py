"""Generate the LaTeX fragments (numbers and tables) of the paper from the JSON outputs."""
import json, os, re, sys
from fractions import Fraction

out_dir = sys.argv[1] if len(sys.argv) > 1 else "../paper"
census = []
for f in ("census_2_17.json", "census_18_22.json", "census_23_24.json"):
    if os.path.exists(f):
        census += json.load(open(f))
census.sort(key=lambda r: r["n"])
assert [r["n"] for r in census] == list(range(2, census[-1]["n"] + 1))
assert all(r["violations_main"] == 0 and r["violations_one_step"] == 0 for r in census)
for r in census:
    want = ["spider(2,2,2)"] if r["n"] == 7 else []
    assert r["equality_main"] == want and r["equality_one_step"] == want, r["n"]
maxn = census[-1]["n"]
total = sum(r["trees"] for r in census)


def commas(x):
    return "{:,}".format(x).replace(",", "{,}")


def label(desc):
    m = re.fullmatch(r"spider\(([\d,]+)\)", desc)
    if m:
        legs = [int(x) for x in m.group(1).split(",")]
        if len(legs) == 3 and legs[0] == 2 and legs[1] == 2:
            return "$F_{%d}$" % legs[2]
        if len(legs) == 3 and sorted(legs)[1:] == [2, 2]:
            return "$F_{%d}$" % sorted(legs)[0]
        return "$S(%s)$" % ",".join(map(str, legs))
    m = re.fullmatch(r"deg3\[legs \[2, 2\]; links \[(\d+)\]\] \+ deg3\[legs \[2, 2\]; links \[(\d+)\]\]", desc)
    if m and m.group(1) == m.group(2):
        return "$\\mathrm{DF}_{%s}$" % m.group(1)
    raise ValueError(desc)


def frac(s):
    fr = Fraction(s)
    return "$\\frac{%d}{%d}$" % (fr.numerator, fr.denominator) if fr.denominator < 10 ** 7 else ""


with open(os.path.join(out_dir, "numbers.tex"), "w") as f:
    f.write("\\newcommand{\\maxn}{%d}\n" % maxn)
    f.write("\\newcommand{\\totaltrees}{%s}\n" % commas(total))
    f.write("\\newcommand{\\totalmillions}{%d}\n" % (total // 10 ** 6))

rows = []
for r in census:
    if r["n"] < 4:
        continue
    # sanity: the runner-up is the forked path for n >= 6, uniquely
    if r["n"] >= 6:
        assert r["g_n_tree"] == "spider(2,2,%d)" % (r["n"] - 5) or sorted(map(int, re.findall(r"\d+", r["g_n_tree"]))) == sorted([2, 2, r["n"] - 5]), r
        assert r["g_n_ties"] == 1
    assert r["r_n_ties"] == 1
    rows.append("%d & %s & %s & %.10f & %s & %.10f \\\\" % (
        r["n"], commas(r["trees"]), frac(r["r_n"]), r["r_n_float"], label(r["r_n_tree"]), r["g_n_float"]))
with open(os.path.join(out_dir, "census_table.tex"), "w") as f:
    f.write("\\begin{tabular}{@{}rrlllc@{}}\n\\toprule\n")
    f.write("$n$ & trees & \\multicolumn{2}{c}{$r_n$} & attained by & $g_n$\\\\\n\\midrule\n")
    f.write("\n".join(rows))
    f.write("\n\\bottomrule\n\\end{tabular}\n")

kc = json.load(open("kc.json"))
with open(os.path.join(out_dir, "kc_table.tex"), "w") as f:
    f.write("\\begin{tabular}{@{}rrrrll@{}}\n\\toprule\n")
    f.write("$n$ & proper transformations & decreasing $X$ & unchanged & \\multicolumn{2}{c}{smallest change of $X$}\\\\\n\\midrule\n")
    for r in kc:
        fr = Fraction(r["min_increase"])
        sign = "-" if fr < 0 else "\\phantom{-}"
        f.write("%d & %s & %s & %d & $%s\\frac{%d}{%d}$ & $%s%.6f$ \\\\\n" % (
            r["n"], commas(r["proper_moves"]), commas(r["decreasing"]), r["unchanged"], sign, abs(fr.numerator), fr.denominator,
            sign, abs(float(fr))))
    f.write("\\bottomrule\n\\end{tabular}\n")
print("max n =", maxn, " total trees (n>=2) =", total)
print(open(os.path.join(out_dir, "census_table.tex")).read())
print(open(os.path.join(out_dir, "kc_table.tex")).read())
