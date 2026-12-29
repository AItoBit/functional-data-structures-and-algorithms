"""Editorial data shared by the study guide and the offline reader."""
from html import escape
import json
from pathlib import Path
import re
import tomllib

from lxml import html
from markdown_it import MarkdownIt

import library

ROOT = Path(__file__).resolve().parent / "study"
DATE = "29 December 2026"
CHECKS = library.REPOSITORY + "/blob/main/book/Verification.md"
FIELDS = set("prerequisites representation specification pseudocode trace invariant proof cost limits hint".split())
# Include the variables which matter at the use site. In particular the
# theorem in chapter 2 omits the section's order on the record type.
CONTEXT = [
    "α is a linearly ordered type. Both lists contain elements of α.",
    "Records have arbitrary type α. Only the keys in κ need a linear order.",
    "f and g map natural numbers to real numbers. The filter atTop takes n to infinity.",
    "R is a linearly ordered commutative ring with compatible strict order. The natural endpoints l and h delimit [l,h).",
    "Ranks n enumerates permutations of n distinct ranks. The average takes values in the reals.",
    "α is linearly ordered. Arr α assigns a value to each natural index.",
    "α is linearly ordered. Both the tape index and its entries are natural numbers.",
    "α is the record type and k the number of buckets. Fin k indexes the buckets from zero.",
    "α is a linearly ordered type. The comparison counter is a natural number.",
    "α is the element type and n the number of cells. The next tail must differ from the head.",
    "m is the table size. Keys of type α have decidable equality.",
    "α is a linearly ordered key type. The replacement policy chooses a side.",
    "Labels of type α need no comparison here. Depths and the balance index n are natural numbers.",
    "The tree stores values of arbitrary type α. Optional indexing starts at zero.",
    "Prices map natural lengths to integers. A row stores a value and a witness.",
    "Start and finish times, including the initial availability t, are natural numbers.",
    "An operation changes the table state. The second projection of run counts the accumulated charge.",
    "Shape records occupancy and branching. The root flag is true and h counts edges.",
    "The initial child index in Valid is 2. Size counts nodes, degree counts children.",
    "w is a bit width. The tree and the query use natural-number keys.",
    "Both component sizes are positive naturals. Nat.log 2 rounds down.",
    "n is the number of vertices. An adjacency list assigns a list of neighbors to each vertex in Fin n.",
    "E and V are edge and vertex types. Edges have decidable equality. Weights are integers.",
    "n counts vertices. Each arc and the initial labels use this same vertex set.",
    "Vertices of type α have decidable equality. An optional integer weight uses none for infinity.",
    "V is finite with decidable equality. R is a partially ordered additive commutative group with order preserved by addition.",
    "V is partially ordered with decidable equality. The finite task set inherits that order.",
    "m and n are finite index types. K is a linearly ordered field. Transpose swaps the row and column indices.",
    "m and n are finite index types for constraints and variables. Coefficients lie in a linearly ordered field K.",
    "R is a commutative ring. The transform has length 2^d. The root condition applies when d is positive.",
    "The input and both entries of the answer are natural numbers. Nat.fib starts with 0 and 1.",
    "Letters in α have decidable equality. Prefix lengths and the entries of the failure table are natural numbers.",
    "Coordinates lie in a linearly ordered field K, with exact equality and comparisons.",
    "The vertex type V is finite and has decidable equality. The upper bound on k prevents truncated subtraction.",
    "V is the vertex type. Edges are ordered pairs, while membership in the finite cover uses decidable equality.",
]
RUNS = {1, 2, 8, 16, 31, 35}
MD = MarkdownIt("commonmark", {"html": False}).enable("table")


def data(name):
    return json.loads(library.read(ROOT / (name + ".json")))


def markdown(text):
    # Local paths in the original README are relative to 35 distinct
    # directories. Keep the text in both editions, with local navigation
    # to the source modules in the portable edition.
    doc = html.fragment_fromstring(MD.render(text), create_parent="div")
    for a in doc.xpath(".//a"):
        a.drop_tag()
    return doc


def foundations():
    return fragment(markdown(library.read(ROOT / "Foundations.md")))


def fragment(doc):
    return "".join(html.tostring(node, encoding="unicode") for node in doc)


def coverage(folder, modules):
    doc = markdown(library.read(folder / "README.md"))
    for el in doc.xpath("./h1"):
        doc.remove(el)
    # Preserve the project authors' scope notes, including conditional
    # results and omissions. Only fold away the lengthy cache commands.
    for el in doc.xpath("./pre/code"):
        el.text = re.sub(r"(?m)^lake exe cache get .+$", "lake exe cache get", el.text)
    for el in doc.xpath(".//td|.//th"):
        if el.xpath(".//pre"):
            raise ValueError(f"Unexpected code block in a table in {folder}")
    paths = tomllib.loads(library.read(folder / "lakefile.toml")).get("require", [])
    deps = [Path(x["path"]).name[:2] for x in paths if "path" in x]
    siblings = ", ".join(deps) if deps else "none"
    audits = any(m["path"] == "Audit.lean" for m in modules)
    return (f'<p><strong>Direct sibling projects</strong> · {siblings}. '
            f'<strong>Files</strong> · {len(modules)}. '
            f'<strong>Audit script</strong> · {"included" if audits else "absent"}.</p>'
            + fragment(doc))


def excerpt(m, first, last):
    lines = m["source"].splitlines()
    if not 1 <= first <= last <= len(lines):
        raise ValueError(f'Invalid excerpt in {m["path"]}')
    return "\n".join(lines[first-1:last])


def featured(ch, modules):
    """Take the whole declaration from the pinned file, including termination proofs."""
    url, line = ch["tlink"].split("#L")
    m = next(x for x in modules if x["url"] == url)
    first = int(line)
    lines = m["source"].splitlines()
    if (first, "theorem", ch["theorem"]) not in m["symbols"]:
        raise ValueError(f"Broken featured theorem link {ch['tlink']}")
    # All featured proofs in this snapshot indent their bodies. The only
    # following commands that belong to them at column zero are these two.
    end = first
    while end < len(lines):
        s = lines[end]
        if s and not s[0].isspace() and not s.startswith(("termination_by ", "decreasing_by")):
            break
        end += 1
    code = excerpt(m, first, end).rstrip()
    if ":=" not in code:
        raise ValueError(f'Missing proof for {ch["theorem"]}')
    return m, code


def annotations(chapters, modules):
    """Line anchors refer to the original source, never to reflowed snippets."""
    notes = {}
    for ch in chapters:
        ms = modules[ch["n"]]
        m, _ = featured(ch, ms)
        line = ch["tlink"].split("#L")[1]
        notes[m["id"]] = {line: {"statement": ch["statement"], "proof": ch["note"]["proof"]}}
        path = ROOT.parent / "annotations" / f'{ch["n"]:02}.json'
        if not path.exists():
            continue
        file = json.loads(library.read(path))
        target = next(item for item in ms if item["path"] == file["path"])
        expected = {str(i): kind for i,kind,_ in target["symbols"]
                    if kind in ("def","abbrev","theorem","lemma")}
        if not expected or set(file["notes"]) != set(expected):
            raise ValueError(f"Stale declaration notes in {path}")
        for i,kind in expected.items():
            note = file["notes"][i]
            fields = {"specification"} if kind in ("def","abbrev") else {"statement","proof"}
            if set(note) != fields or not all(v.strip() for v in note.values()):
                raise ValueError(f"Missing explanation in {path} at line {i}")
        notes[target["id"]] = file["notes"]
    return notes


def attach(chapters, modules):
    tables, practice, examples, statements = map(data, ("tables", "practice", "examples", "statements"))
    if not set(tables) == set(practice) == set(examples) == set(statements) == {f"{n:02}" for n in range(1,36)}:
        raise ValueError("Incomplete study materials")
    catalogue = json.loads(library.read(library.CATALOGUE))
    for ch in chapters:
        n = ch["n"]
        key = f"{n:02}"
        note, table, problems, ex = data(key), tables[key], practice[key], examples[key]
        if set(note) != FIELDS or not all(isinstance(v, str) and v.strip() for v in note.values()):
            raise ValueError(f"Invalid walkthrough in chapter {key}")
        rows = table["rows"]
        if len(rows) < 3 or len({len(r) for r in rows}) != 1 or len(problems) != 2:
            raise ValueError(f"Invalid table or exercises in chapter {key}")
        ms = modules[n]
        target, proof = featured(ch, ms)
        folder = library.PROJECTS / catalogue[n-1]["directory"]
        ch.update(note=note, table=table, context=CONTEXT[n-1], featured=target["path"], statement=statements[key],
                  fullProof=proof, practice=problems, project=None,
                  coverage=coverage(folder, ms), checked="Algorithm model" if n in RUNS else "Local check")
        if ex:
            m = next(x for x in ms if x["path"] == ex["path"])
            code = excerpt(m, ex["first"], ex["last"])
            ch["project"] = dict(ex, code=code, url=m["url"] + f'#L{ex["first"]}', anchor=m["id"])


def trace_table(ch):
    t = ch["table"]
    def row(cols, tag):
        return "<tr>" + "".join(f"<{tag}>{escape(s)}</{tag}>" for s in cols) + "</tr>"
    return (f'<p><strong>{escape(t["caption"])}</strong></p>'
            f'<table><thead>{row(t["rows"][0], "th")}</thead><tbody>'
            + "".join(row(r, "td") for r in t["rows"][1:]) + "</tbody></table>")


def walkthrough(ch):
    t = {k: escape(v) for k,v in ch["note"].items()}
    return f'''<h3>Problem and representation</h3>
<p>{t["representation"]}</p>
<p><strong>Specification.</strong> {t["specification"]}</p>
<figure><figcaption>Pseudocode</figcaption><pre><code>{t["pseudocode"]}</code></pre></figure>
<h3>Trace by hand</h3><p>{t["trace"]}</p>{trace_table(ch)}
<p><strong>Invariant.</strong> {t["invariant"]}</p>'''


def argument(ch):
    return f'''<h3>{escape(ch["proofTitle"])}</h3>
<p><strong>Context.</strong> {escape(ch["context"])}</p>
<p><strong>Theorem {ch["n"]}.1.</strong> {escape(ch["statement"])}</p>
<p><strong>Proof.</strong> {escape(ch["note"]["proof"])}</p>'''


def limits(ch):
    n = ch["note"]
    return f'''<h3>What the result covers</h3>
<table><thead><tr><th>Question</th><th>Reading the guarantee</th></tr></thead><tbody>
<tr><td>Conclusion</td><td>{escape(ch["statement"])}</td></tr>
<tr><td>Cost model</td><td>{escape(n["cost"])}</td></tr>
<tr><td>Boundary</td><td>{escape(n["limits"])}</td></tr>
</tbody></table><p class="scope"><strong>Scope.</strong> {ch["limit"]}</p>'''
