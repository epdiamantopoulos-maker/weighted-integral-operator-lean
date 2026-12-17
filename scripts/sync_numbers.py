#!/usr/bin/env python3
"""Keep the Lean companion in step with the numbering of the compiled paper.

Usage:  python3 scripts/sync_numbers.py path/to/paper.aux [--check]

The script reads the numbers of the LaTeX labels from the .aux file of the paper and
  1. updates the numbers in the Lean docstrings, wherever a reference is written as
     `<Kind> <number>[(item)] (`label`)` (Kind = Lemma, Theorem, ..., Section, Table)
     or `(<number>) (`eq:label`)`;
  2. regenerates the table in README.md, between the BEGIN/END markers, from
     scripts/paper_map.txt;
  3. checks that every Lean theorem appears in the table and lists the numbered
     results of the paper that have no Lean counterpart.
With --check nothing is written, and the exit code is 1 if a file would change.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = sorted((ROOT / "Semigroup").glob("*.lean"))
MAP = ROOT / "scripts" / "paper_map.txt"
README = ROOT / "README.md"
BEGIN, END = "<!-- BEGIN TABLE -->", "<!-- END TABLE -->"
KIND = {"lem": "Lemma", "thm": "Theorem", "prop": "Proposition", "cor": "Corollary",
        "rem": "Remark", "def": "Definition", "sec": "Section", "tab": "Table"}
RESULTS = ("lem", "thm", "prop", "cor", "rem", "def")


def groups_after(text, i, n):
    """The first n balanced {...} groups starting at text[i]."""
    out = []
    while len(out) < n and i < len(text) and text[i] == "{":
        depth, j = 0, i
        while j < len(text):
            depth += {"{": 1, "}": -1}.get(text[j], 0)
            if depth == 0:
                break
            j += 1
        out.append(text[i + 1:j])
        i = j + 1
    return out


def clean_number(s):
    s = re.sub(r"\\[A-Za-z]+\s*", "", s)
    return s.replace("{", "").replace("}", "").strip()


def clean_title(s):
    s = re.sub(r"(\\[A-Za-z]+) (?=[_^{}])", r"\1", s)
    s = re.sub(r"\\texorpdfstring\s*\{([^}]*)\}\{[^}]*\}", r"\1", s)
    return s.strip()


def read_aux(path):
    text = pathlib.Path(path).read_text(encoding="utf-8", errors="replace")
    labels = {}
    for m in re.finditer(r"\\newlabel\{([^}]*)\}\{", text):
        label = m.group(1)
        if label.endswith("@cref"):
            continue
        g = groups_after(text, m.end(), 3)
        if g:
            labels[label] = (clean_number(g[0]), clean_title(g[2]) if len(g) > 2 else "")
    return labels


def prefix(label):
    return label.split(":", 1)[0] if ":" in label else ""


def fmt(label, labels):
    num = labels[label][0]
    p = prefix(label)
    if p == "eq":
        return f"Eq. ({num})"
    if p in KIND:
        return f"{KIND[p]} {num}"
    return num


REF = re.compile(r"\b(Lemma|Theorem|Proposition|Corollary|Remark|Definition|Section|Table)"
                 r"(\s+)(\d+(?:\.\d+)*)((?:\([ivx]+\))*)(\*\*)?(\s+\(`)([a-z]+:[^`]+)(`\))")
EQREF = re.compile(r"\((\d+)\)(\*\*)?(\s+\(`)(eq:[^`]+)(`\))")


UNLABELED = re.compile(r"\b(?:Lemma|Theorem|Proposition|Corollary|Remark|Definition|Section|Table)"
                       r"\s+\d+(?:\.\d+)*(?:\([ivx]+\))*(?!\d|\.\d|\(|\*?\*?\s+\(`)")


def sync_lean(text, labels, problems, where):
    for m in UNLABELED.finditer(text):
        line = text.count("\n", 0, m.start()) + 1
        problems.append(f"{where}:{line}: `{m.group(0)}` has no label")
    def ref(m):
        kind, label = m.group(1), m.group(7)
        if label not in labels:
            problems.append(f"{where}: unknown label `{label}`")
            return m.group(0)
        p = prefix(label)
        if p in KIND and KIND[p] != kind:
            problems.append(f"{where}: `{label}` is a {KIND[p]}, written as {kind}")
        return (m.group(1) + m.group(2) + labels[label][0] + m.group(4) + (m.group(5) or "")
                + m.group(6) + label + m.group(8))

    def eqref(m):
        label = m.group(4)
        if label not in labels:
            problems.append(f"{where}: unknown label `{label}`")
            return m.group(0)
        return "(" + labels[label][0] + ")" + (m.group(2) or "") + m.group(3) + label + m.group(5)

    return EQREF.sub(eqref, REF.sub(ref, text))


def lean_theorems():
    names = {}
    for f in LEAN:
        for m in re.finditer(r"^theorem\s+(\S+)", f.read_text(encoding="utf-8"), re.M):
            names[m.group(1)] = f.name
    return names


def build_table(labels, problems):
    theorems = lean_theorems()
    used_labels, used_names, out = set(), set(), []
    for raw in MAP.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") and not line.startswith("## "):
            continue
        if line.startswith("## "):
            out += ["", "### " + line[3:], "", "| Paper | What is checked | Lean |", "|---|---|---|"]
            continue
        label, item, what, names = [c.strip() for c in line.split("|")]
        if label not in labels:
            problems.append(f"paper_map.txt: unknown label `{label}`")
            continue
        used_labels.add(label)
        what = re.sub(r"\{([^{}]+)\}",
                      lambda m: fmt(m.group(1), labels) if m.group(1) in labels else m.group(0),
                      what)
        lean = [n.strip() for n in names.split(",") if n.strip()]
        for n in lean:
            if n not in theorems:
                problems.append(f"paper_map.txt: no Lean theorem `{n}`")
            used_names.add(n)
        out.append(f"| {fmt(label, labels)}{item} | {what} | "
                   + ", ".join(f"`{n}`" for n in lean) + " |")
    for n in sorted(set(theorems) - used_names):
        problems.append(f"{theorems[n]}: theorem `{n}` is not in the table")
    missing = [lab for lab in labels if prefix(lab) in RESULTS and lab not in used_labels]
    missing.sort(key=lambda lab: [int(x) if x.isdigit() else 0 for x in labels[lab][0].split(".")])
    out += ["", "### Numbered results with no Lean counterpart", "",
            "These are analytic or geometric statements (integral formulas, convergence,",
            "boundedness, which maps send the disc into itself), or definitions and remarks",
            "whose algebra reduces to results checked above.", ""]
    out += [f"- {fmt(lab, labels)}" + (f" ({labels[lab][1]})" if labels[lab][1] else "")
            for lab in missing]
    return "\n".join(out).strip("\n")


def main():
    args = [a for a in sys.argv[1:] if a != "--check"]
    check = "--check" in sys.argv[1:]
    if len(args) != 1:
        sys.exit(__doc__)
    labels = read_aux(args[0])
    problems, changed = [], []
    for f in LEAN:
        old = f.read_text(encoding="utf-8")
        new = sync_lean(old, labels, problems, f.name)
        if new != old:
            changed.append(f.name)
            if not check:
                f.write_text(new, encoding="utf-8")
    readme = README.read_text(encoding="utf-8")
    i, j = readme.index(BEGIN) + len(BEGIN), readme.index(END)
    new_readme = readme[:i] + "\n" + build_table(labels, problems) + "\n" + readme[j:]
    if new_readme != readme:
        changed.append(README.name)
        if not check:
            README.write_text(new_readme, encoding="utf-8")
    for p in problems:
        print("warning:", p)
    print(("would change: " if check else "updated: ") + (", ".join(changed) or "nothing"))
    sys.exit(1 if check and changed else 0)


if __name__ == "__main__":
    main()
