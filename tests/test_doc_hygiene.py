"""The documents state the current rule or fact once: no notes of who edited a page and when, and no principle
restated outside docs/PRINCIPLES.md.

A review found three principles of docs/PRINCIPLES.md each opening with a line that said who added it and on
which day, and three principles stated again, in full, in docs/ROADMAP.md, two of the copies having drifted
from the originals (a fourth, stated only there, is now PRINCIPLES.md §8). docs/MAINTAINING.md (A routine update) says where such notes go instead: the commit
message, and CHANGELOG.md when a figure or a claim changes. Two checks, each a function run on the
repository and, with a mistake planted, on a copy of the text:

- `provenance_findings`: a line of a Markdown page, or of a comment or docstring of a Python or shell file,
  that records an edit with a calendar date (an edit verb up to 50 characters before the date, in the same
  sentence, or an edit verb right after it), names the maintainer in parentheses as the one who edited it
  (beside an edit verb, so that "contact the maintainer" is not read as a note), says that an edit was made
  at someone's request, or says when the page was edited for the last time. A
  line is read joined to the next, so that a phrase broken across two lines is found. CHANGELOG.md,
  docs/EXPORT_LOG.md, the generated docs/HISTORY.md, the decisions log (docs/TYPES_DESIGN.md §5), fenced
  code, generated regions and the docstrings of the tests (which describe their fixtures, dates included)
  are not read: they are dated on purpose. A line whose date is itself a fact about its subject, and that
  would be read as such a note, carries the marker `dated-fact` (in Markdown `<!-- dated-fact -->`).
- `restated_findings`: a paragraph of a Markdown page other than docs/PRINCIPLES.md that shares
  RESTATED_SHINGLES or more runs of six words with one principle's section of docs/PRINCIPLES.md, unless it
  links docs/PRINCIPLES.md (a Markdown link that resolves to it from the page) and fewer than half of its own
  runs are shared: a linked summary passes, a copied paragraph fails, also with a source link appended. Only PRINCIPLES.md's sections are compared with: text repeated between other
  pages (quotations of PM, licence text, generated regions) is not this check's concern.
"""
import io
import os
import posixpath
import re
import subprocess
import sys
import tokenize
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

MARKER = "dated-fact"
DATE = r"\b20\d\d-\d\d-\d\d\b"
EDIT_VERBS = (r"added|updated|revised|edited|moved|amended|corrected|rewritten|changed|renamed|introduced|"
              r"removed|split|folded|merged|fixed|created|dropped|deleted|replaced|reworked|retired|modified")
PROVENANCE = re.compile(
    r"\b(?:%s)\b(?:(?!\. )[^\n]){0,50}?%s" % (EDIT_VERBS, DATE)  # an edit verb, then a date in the sentence
    + r"|%s\)?,?\s{0,3}(?:%s)\b" % (DATE, EDIT_VERBS)                # a date, then an edit verb
    + r"|\b(?:%s)\b(?:(?!\. )[^\n]){0,50}?(?:\(maintainer\)|\bat (?:Will's|the maintainer's) request\b)" % EDIT_VERBS
    + r"|\bat (?:Will's|the maintainer's) request\b(?:(?!\. )[^\n]){0,50}?\b(?:%s)\b" % EDIT_VERBS
    + r"|\(maintainer\)\s+(?:%s)\b" % EDIT_VERBS               # the maintainer named as the editor
    + r"|\blast (?:revised|updated|edited|changed)\b",
    re.I)

# Dated on purpose: release notes, the public log of exports, the generated history.
NOT_READ = {"CHANGELOG.md", "docs/EXPORT_LOG.md", "docs/HISTORY.md"}
# The decisions log records each decision with its date (docs/PRINCIPLES.md §3).
DATED_SECTIONS = {"docs/TYPES_DESIGN.md": "## 5. Decisions log"}

PRINCIPLES = "docs/PRINCIPLES.md"
SHINGLE = 6
RESTATED_SHINGLES = 8


def tracked(suffixes):
    """The repository's files with one of the suffixes, tracked or not ignored, relative to the root."""
    out = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout.split("\0")
    return sorted(f for f in out if f and os.path.splitext(f)[1] in suffixes and (ROOT / f).is_file())


def markdown_lines(text, rel):
    """The lines of a Markdown page that are prose to read, as (line number, text); others are blank."""
    lines = text.split("\n")
    keep, fence, generated, dated = [], False, None, False
    section = DATED_SECTIONS.get(rel)
    for line in lines:
        start = re.match(r"\s*<!-- generated:([a-z0-9_]+):start -->", line)
        if line.lstrip().startswith("```"):
            fence = not fence
            keep.append("")
            continue
        if generated:
            if f"<!-- generated:{generated}:end -->" in line:
                generated = None
            keep.append("")
            continue
        if start and f"<!-- generated:{start[1]}:end -->" not in line:
            generated = start[1]
            keep.append("")
            continue
        if section and line.startswith("## "):
            dated = line.startswith(section)
        keep.append("" if fence or dated else line)
    return keep


def code_comment_lines(text, suffix, docstrings=True):
    """The comment and docstring lines of a Python or shell file (docstrings only if asked); every other line
    is blank."""
    lines = text.split("\n")
    keep = [""] * len(lines)
    if suffix == ".sh":
        for i, line in enumerate(lines):
            if "#" in line:
                keep[i] = line[line.index("#"):]
        return keep
    toks = list(tokenize.generate_tokens(io.StringIO(text).readline))
    prev = None
    for tok in toks:
        if tok.type == tokenize.COMMENT:
            keep[tok.start[0] - 1] = tok.string
        elif docstrings and tok.type == tokenize.STRING and (prev is None or prev in (tokenize.INDENT, tokenize.NEWLINE,
                                                                       tokenize.NL, tokenize.DEDENT)):
            # a string standing alone as a statement: a docstring (or a bare string used as one)
            for n in range(tok.start[0], tok.end[0] + 1):
                keep[n - 1] = lines[n - 1]
        if tok.type not in (tokenize.COMMENT, tokenize.NL):
            prev = tok.type
    return keep


def provenance_findings(lines, rel):
    """(file:line, text) for each line that reads as a note of who edited the file and when."""
    out = []
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        nxt = lines[i + 1] if i + 1 < len(lines) else ""
        joined = line.rstrip() + " " + nxt.strip()
        for m in PROVENANCE.finditer(joined):
            if m.start() >= len(line.rstrip()):
                break                      # starts on the next line: reported there
            if MARKER in line or (m.end() > len(line.rstrip()) and MARKER in nxt):
                break
            out.append((f"{rel}:{i + 1}", line.strip()))
            break
    return out


def repository_provenance():
    out = []
    for rel in tracked({".md"}):
        if rel not in NOT_READ:
            out += provenance_findings(markdown_lines((ROOT / rel).read_text(encoding="utf-8"), rel), rel)
    for rel in tracked({".py", ".sh"}):
        text = (ROOT / rel).read_text(encoding="utf-8")
        lines = code_comment_lines(text, os.path.splitext(rel)[1], docstrings=not rel.startswith("tests/"))
        out += provenance_findings(lines, rel)
    return out


def words(text):
    text = re.sub(r"\]\([^)]*\)", "]", text)            # a link's target is not prose
    return re.findall(r"[\w✱·']+", text.lower())


def shingles(text):
    w = words(text)
    return {tuple(w[k:k + SHINGLE]) for k in range(len(w) - SHINGLE + 1)}


def principle_sections(text):
    """{heading: shingles} for each numbered section of docs/PRINCIPLES.md."""
    parts = re.split(r"(?m)^(## \d+\..*)$", text)
    return {parts[k].strip(): shingles(parts[k + 1]) for k in range(1, len(parts) - 1, 2)}


def paragraphs(lines):
    """(first line number, text) of each block of non-blank lines."""
    out, cur, first = [], [], 0
    for i, line in enumerate(lines + [""]):
        if line.strip():
            if not cur:
                first = i + 1
            cur.append(line)
        elif cur:
            out.append((first, "\n".join(cur)))
            cur = []
    return out


def restated_findings(lines, rel, sections):
    """(file:line, principle, shared runs of six words) for each paragraph that restates a principle."""
    out = []
    for first, para in paragraphs(lines):
        targets = re.findall(
            r'''\]\(\s*<?([^#()<>\s]+)(?:#[^()<>\s]*)?>?(?:\s+(?:"[^"]*"|'[^']*'|\([^()]*\)))?\s*\)''',
            para,
        )
        linked = any(posixpath.normpath(posixpath.join(posixpath.dirname(rel), target)) == PRINCIPLES
                     for target in targets)
        mine = shingles(para)
        for heading, theirs in sections.items():
            shared = len(mine & theirs)
            if shared >= RESTATED_SHINGLES and (not linked or 2 * shared >= len(mine)):
                out.append((f"{rel}:{first}", heading, shared))
    return out


def repository_restated():
    sections = principle_sections((ROOT / PRINCIPLES).read_text(encoding="utf-8"))
    out = []
    for rel in tracked({".md"}):
        if rel not in NOT_READ and rel != PRINCIPLES:
            out += restated_findings(markdown_lines((ROOT / rel).read_text(encoding="utf-8"), rel), rel, sections)
    return out


class DocHygiene(unittest.TestCase):
    def test_the_scope_is_read(self):
        """The files are found, and PRINCIPLES.md has its numbered sections."""
        self.assertGreater(len(tracked({".md"})), 30)
        self.assertGreater(len(tracked({".py"})), 30)
        self.assertGreaterEqual(len(principle_sections((ROOT / PRINCIPLES).read_text(encoding="utf-8"))), 8)

    def test_no_provenance_lines(self):
        self.assertEqual(repository_provenance(), [])

    def test_a_planted_provenance_line_fails(self):
        """Each kind of note is found, also when broken across two lines, in Markdown and in a docstring or
        a comment; and the decisions log, a generated region, fenced code and the marker are not read."""
        page = "# A page\n\nSome text.\n\n%s\n\nMore text.\n"
        for planted in ["Added 2026-10-12 (maintainer).",
                        "Added by maintainer on 2026-11-30.",
                        "This rule (updated\n2026-11-29) holds.",
                        "### 3. A decision (revised 2026-10-11, the decision on Q1)",
                        "It moved here on 2026-10-12 from the README of another repository.",
                        "This page was last revised with the statuses of its commit.",
                        "A column (column added at Will's request).",
                        "A rule of the page (2026-10-12) added for the roadmap.",
                        "Last modified by Will on 2026-12-02.",
                        "A paragraph (maintainer) revised to say so.",
                        "At the maintainer's request, we added this column.",
                        "Edited docs/PRINCIPLES.md at the maintainer's request."]:
            with self.subTest(planted):
                text = page % planted
                self.assertTrue(provenance_findings(markdown_lines(text, "x.md"), "x.md"))
        for code in ['"""A tool.\n\nAdded 2026-10-04 after review.\n"""\nx = 1\n',
                     'x = 1  # fixed 2026-10-04 after the second review\n']:
            with self.subTest(code):
                self.assertTrue(provenance_findings(code_comment_lines(code, ".py"), "x.py"))
        self.assertTrue(provenance_findings(code_comment_lines("echo hi  # added 2026-10-04\n", ".sh"), "x.sh"))

    def test_dated_facts_pass(self):
        """A date that is a fact about the subject is not read as an edit note; neither is a string literal
        in code, nor what the decisions log, a generated region, fenced code or the marker holds."""
        for fact in ["The report was sent on 2026-11-28.",
                     "Measured 2026-10-02 on 21 pages.",
                     "As of 2026-10-02 (MEASURED): 654 items.",
                     "Project Gutenberg replied on 2026-12-02.",
                     "The added rule is stated once.",
                     "It was corrected in the 1925 edition.",
                     "Contact Will McGinnis (maintainer) with questions about this rule.",
                     "Fixed in the print of 2026-10-04. <!-- dated-fact -->",
                     "<!-- generated:x:start -->\nAdded 2026-10-12 (maintainer).\n<!-- generated:x:end -->",
                     "```\nAdded 2026-10-12 (maintainer).\n```"]:
            with self.subTest(fact):
                text = "# A page\n\n%s\n" % fact
                self.assertEqual(provenance_findings(markdown_lines(text, "x.md"), "x.md"), [])
        log = "# Design\n\n## 5. Decisions log\n\n1. DECIDED (2026-10-11), revised 2026-10-15.\n\n## 6. Next\n"
        self.assertEqual(provenance_findings(markdown_lines(log, "docs/TYPES_DESIGN.md"), "docs/TYPES_DESIGN.md"), [])
        self.assertTrue(provenance_findings(markdown_lines(log, "docs/OTHER.md"), "docs/OTHER.md"))
        code = 'x = "Added 2026-10-12 (maintainer)."\n'
        self.assertEqual(provenance_findings(code_comment_lines(code, ".py"), "x.py"), [])

    def test_no_principle_restated(self):
        self.assertEqual(repository_restated(), [])

    def test_a_planted_duplicate_fails(self):
        """A principle's own text (the longest paragraph of its section), pasted into another page's
        paragraph, is found, also with a link to PRINCIPLES.md appended (with or without a title) or with the
        file's name in plain text; a linked summary that quotes part of it passes, also when the link has a
        title or its destination is on the next line, and so does one sentence of a principle. The same holds
        for a planted principle written as a table, whose pipes are not words."""
        real = (ROOT / PRINCIPLES).read_text(encoding="utf-8")
        table = ("# Principles\n\n## 1. A planted principle\n\n"
                 "| Case | What is done | Where it is recorded |\n|---|---|---|\n"
                 "| A task that is small, or independent of the rest | It is done early rather than in its place "
                 "in the plan | The plan |\n"
                 "| A task placed later than its dependencies require | It is marked by choice, with the reason | "
                 "The roadmap |\n")
        links = ("[PRINCIPLES.md](PRINCIPLES.md)", '[PRINCIPLES.md](PRINCIPLES.md "Design principles")',
                 "[PRINCIPLES.md](\nPRINCIPLES.md)")
        for text in (real, table):
            sections = principle_sections(text)
            for heading in sections:
                body = re.split(r"(?m)^## ", text.split(heading, 1)[1], maxsplit=1)[0].strip()
                first = max(body.split("\n\n"), key=len)
                with self.subTest(heading):
                    page = "# A page\n\nIntro.\n\n%s\n" % first
                    found = restated_findings(markdown_lines(page, "x.md"), "x.md", sections)
                    self.assertTrue(any(h == heading for _, h, _ in found), found)
                    for tail in (" See [PRINCIPLES.md](PRINCIPLES.md).", " See [§8](PRINCIPLES.md#8-x).",
                                 ' See [PRINCIPLES.md](PRINCIPLES.md "Design principles").', " (PRINCIPLES.md)"):
                        copied = "# A page\n\n%s%s\n" % (first, tail)
                        self.assertTrue(restated_findings(markdown_lines(copied, "docs/x.md"), "docs/x.md",
                                                          sections))
                    # a summary that links the section and quotes a little of it: shared runs, but under half
                    quoted = " ".join(words(first)[:SHINGLE + RESTATED_SHINGLES - 1])
                    for link in links:
                        summary = ("# A page\n\nAs %s puts it, %s; this page applies that to its own tables, "
                                   "which list each row with its status, its source and the task that owns it, "
                                   "and a row moves between tables only when its status changes, never when the "
                                   "order of the work changes or a new source is found for it.\n" % (link, quoted))
                        found = restated_findings(markdown_lines(summary, "docs/x.md"), "docs/x.md", sections)
                        self.assertEqual(found, [], link)
                        self.assertGreaterEqual(len(shingles(summary) & sections[heading]), RESTATED_SHINGLES)
        sections = principle_sections(real)
        one = "# A page\n\nWork moves when it fits better elsewhere or costs little.\n"
        self.assertEqual(restated_findings(markdown_lines(one, "x.md"), "x.md", sections), [])


if __name__ == "__main__":
    unittest.main()
