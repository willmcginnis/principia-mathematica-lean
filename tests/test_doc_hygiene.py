"""The documents state the current rule or fact once: no notes of who edited a page and when, no date in running
text or a heading, and no principle restated outside docs/PRINCIPLES.md.

A review found three principles of docs/PRINCIPLES.md each opening with a line that said who added it and on
which day, and three principles stated again, in full, in docs/ROADMAP.md, two of the copies having drifted
from the originals (a fourth, stated only there, is now PRINCIPLES.md §8). docs/MAINTAINING.md (A routine update) says where such notes go instead: the commit
message, and CHANGELOG.md when a figure or a claim changes. A later review found dates in the running text and
headings of the pages and in the docstrings of Lean files (the day of a measurement beside its commit, the day
of a ruling, "since" a day), and a table of where tasks had been in the roadmap: history, which the git log
keeps. Three checks, each a function run on the repository and, with a mistake planted, on a copy of the text:

- `provenance_findings`: a line of a Markdown page, or of a comment or docstring of a Python or shell file,
  that records an edit with a calendar date (an edit verb up to 50 characters before the date, in the same
  sentence, or an edit verb right after it), names the maintainer in parentheses as the one who edited it
  (beside an edit verb, so that "contact the maintainer" is not read as a note), says that an edit was made
  at someone's request, or says when the page was edited for the last time. A
  line is read joined to the next, so that a phrase broken across two lines is found. CHANGELOG.md,
  docs/EXPORT_LOG.md, the generated docs/HISTORY.md, the decisions log (docs/TYPES_DESIGN.md §5), fenced
  code, generated regions and the docstrings of the tests (which describe their fixtures, dates included)
  are not read: they are dated on purpose. A line whose date identifies a source carries the marker
  `source-date` (in Markdown `<!-- source-date -->`).
- `dated_prose_findings`: a date (2026-10-15, 15 October 2026, October 15, 2026, Oct 15, 2026, 15 Oct 2026, a
  month with a year such as October 2026, a year and a month such as 2026-10) in a heading or in running
  text of a Markdown page, list items included; in a comment or docstring of a Python or shell file outside
  tests/ (whose fixtures are dated on purpose), or of the workflow; or anywhere in a Lean file. A day may
  carry an ordinal suffix (October 15th, 2026). A Markdown paragraph is read as one text, so that a date
  broken across a line break is found; it is reported on the line where it starts. A line of any other file
  is read alone, so a date broken across two of its lines is not found. Emphasis marks are not read, and a
  time after the day (2026-10-15T14:00) does not hide it. A quotation is read without its `>` prefixes. A
  date may stand in a table row (a header row followed by a delimiter row with as many cells, with or without
  outer pipes, and the rows after them up to a blank line, a heading, a list item, a thematic break or a
  change of quotation), in fenced code (backticks or tildes), in a link's destination (also in a reference
  definition, `[1]: runs/2026-10-15.md`) or a URL, and in
  inline code that is a worked example: a code span that holds more than a date (`## 2026-01-03`,
  `"2026-01-03": "2026-01-04"`), also when it is broken across a line break. A code span that holds a date
  and nothing else is read as text. In Markdown only the literal comment `<!-- source-date -->`, outside
  code, marks a line, and a marked line may carry one date, not two. Generated regions are read too (the
  rule holds for prose generated from data/), except the frozen copy of the tasks tracked on another
  repository's board, which keeps the wording recorded when they moved (FROZEN). The files and sections the
  first check does not read are not read either, nor docs/VERSIONING.md, whose regime is the maintainer's
  open question. Years, year ranges of the printings (1910-13), proposition numbers (✱24·41), page ranges
  (pp. 1910-12) and versions (2026.1) are not dates.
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

MARKER = "source-date"
DATE = r"\b20\d\d-\d\d-\d\d\b"
MONTHS = r"(?:January|February|March|April|May|June|July|August|September|October|November|December)"
MONTH = r"(?:%s|(?:Jan|Feb|Mar|Apr|Jun|Jul|Aug|Sept?|Oct|Nov|Dec)\.?)" % MONTHS   # a month's name or its abbreviation
YEAR = r"(?:19|20)\d\d"
# A date: ISO (2026-10-15); a day (15 or 15th) and a month with a year, in either order (15 Oct 2026,
# October 15th, 2026); a month with a year (October 2026); or a year and a month (2026-10), not inside a
# longer number or range and not after "p." or "pp." (a page range such as pp. 1910-12), and only from 2000
# on, so that a year range of the printings (1910-13) is not read as one. An ISO date may be followed by a
# time (2026-10-15T14:00), the parts by more than one space, and a month's name may be in any case.
ANY_DATE = re.compile(
    r"\b%s-\d\d-\d\d(?:\b|(?=T\d\d))" % YEAR
    + r"|\b\d{1,2}(?:st|nd|rd|th)?\s+%s\s*,?\s+%s\b" % (MONTH, YEAR)
    + r"|\b%s\s+\d{1,2}(?:st|nd|rd|th)?\s*,?\s+%s\b" % (MONTH, YEAR)
    + r"|\b%s\s*,?\s+%s\b" % (MONTH, YEAR)
    + r"|(?<![\w.\-–])(?<!pp\. )(?<!p\. )20\d\d-(?:0[1-9]|1[0-2])(?![\w\-–])", re.I)
# Emphasis marks, which do not show on the page: asterisks, and underscores at the edge of a word.
EMPHASIS = re.compile(r"\*|(?<!\w)_+|_+(?!\w)")
# A line that opens a fenced block, without its quotation prefixes: three or more backticks (with no backtick
# after them) or tildes, at most three spaces in. Further in it is taken for indented code, so a fence nested
# that deep in a list is not read as one; no page has one.
FENCE_OPEN = re.compile(r" {0,3}(`{3,}(?=[^`]*$)|~{3,})")
# A link's reference definition, up to its destination, with nothing after it but a title. A footnote
# ([^1]: ...) is not one: its text shows on the page.
REFERENCE_LABEL = re.compile(r"\[(?!\^)[^\]]+\]:")
REFERENCE = re.compile(REFERENCE_LABEL.pattern + r"\s*(?:<[^<>]*>|\S+)(?=\s*$|\s+[\"'(])")
# Not read for dates, beyond NOT_READ: the versioning regime is the maintainer's open question.
DATES_NOT_READ = {"docs/VERSIONING.md"}
# The frozen copy of the tasks tracked on another repository's board: within the generated region named, the
# section under the heading keeps the wording recorded when the work moved (docs/MAINTAINING.md), and is not
# read for dates. It ends at the next heading of its level or above, or at the region's end.
FROZEN = {"docs/ROADMAP.md": ("plan", "### Tracked elsewhere")}
MD_MARKER = "<!-- %s -->" % MARKER
# A table's delimiter row (|---|:--:|, or --- | --- without outer pipes); the row before it is the header.
DELIMITER_ROW = re.compile(r"\s*\|?(?:\s*:?-+:?\s*\|)+\s*(?::?-+:?\s*)?\|?\s*")
# A Markdown line that starts a block of its own: a heading or a list item.
BLOCK_START = re.compile(r"\s{0,3}#{1,6}\s|\s*(?:[-*+]|\d{1,3}[.)])\s")
# A thematic break (---, * * *), which also ends a table.
THEMATIC_BREAK = re.compile(r"\s{0,3}([-*_])(?:\s*\1){2,}\s*")
# One level of a quotation's prefix.
QUOTE = re.compile(r"\s{0,3}>\s?")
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


def markdown_lines(text, rel, generated_read=False):
    """The lines of a Markdown page that are prose to read, one to each line of the page; others are blank.
    Generated regions are blank unless generated_read, and then only the frozen section of FROZEN is."""
    lines = text.split("\n")
    keep, fence, generated, dated, frozen = [], None, None, False, False
    section = DATED_SECTIONS.get(rel)
    region, frozen_heading = FROZEN.get(rel, (None, None))
    for line in lines:
        start = re.match(r"\s*<!-- generated:([a-z0-9_]+):start -->", line)
        if fence:      # closed by a line of the same character, at least as many, and nothing else
            depth, mark = fence
            (level,), (body,) = unquoted([line], depth)
            if level == depth:
                if re.fullmatch(r" {0,3}%s{%d,}\s*" % (re.escape(mark[0]), len(mark)), body):
                    fence = None
                keep.append("")
                continue
            fence = None                # the quotation the block stands in has ended, and the block with it
        (depth,), (body,) = unquoted([line])
        if m := FENCE_OPEN.match(body):
            fence = depth, m[1]
            keep.append("")
            continue
        if generated:
            if f"<!-- generated:{generated}:end -->" in line:
                generated, frozen = None, False
                keep.append("")
                continue
            if not generated_read:
                keep.append("")
                continue
            heading = re.match(r"(#{1,6})\s", line)
            if generated == region and heading:
                if line.rstrip() == frozen_heading:
                    frozen = True
                elif len(heading[1]) <= len(frozen_heading.split()[0]):
                    frozen = False
            keep.append("" if frozen else line)
            continue
        if start and f"<!-- generated:{start[1]}:end -->" not in line:
            generated = start[1]
            keep.append("")
            continue
        if section and line.startswith("## "):
            dated = line.startswith(section)
        keep.append("" if dated else line)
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


def cells(row):
    """The number of cells in a table row: its text, without one outer pipe on each side, split at the pipes
    that are not escaped (a pipe in a code span splits it too, as on GitHub)."""
    row = row.strip()
    if row.startswith("|"):
        row = row[1:]
    if row.endswith("|") and not row.endswith("\\|"):
        row = row[:-1]
    return len(re.split(r"(?<!\\)\|", row))


def table_lines(lines, depths=None):
    """The indices of the lines that belong to a Markdown table: a header row with a pipe, the delimiter row
    under it with as many cells, and the rows that follow (a row may have fewer cells, and need not hold a
    pipe) up to a blank line, a heading, a list item, a thematic break or a change of quotation level
    (depths, one to a line; none if not given). A header row and delimiter row whose cells differ in number
    are not a table, as on GitHub."""
    depths = depths or [0] * len(lines)
    out = set()
    i = 1
    while i < len(lines):
        if "|" in lines[i] and DELIMITER_ROW.fullmatch(lines[i]) and "|" in lines[i - 1] \
                and not DELIMITER_ROW.fullmatch(lines[i - 1]) and not BLOCK_START.match(lines[i - 1]) \
                and depths[i] == depths[i - 1] and cells(lines[i - 1]) == cells(lines[i]):
            out |= {i - 1, i}
            k = i + 1
            while k < len(lines) and depths[k] == depths[i] and lines[k].strip() \
                    and not BLOCK_START.match(lines[k]) and not THEMATIC_BREAK.fullmatch(lines[k]):
                out.add(k)
                k += 1
            i = k
        else:
            i += 1
    return out


def blank_code_and_links(text):
    """The text with what is not read for dates replaced by spaces of the same length, so that offsets keep:
    inline code that is a worked example (a code span holding more than a date; one holding a date and
    nothing else is kept, without its backticks), a link's destination and a URL."""
    def span(m):
        inner = m.group(2)
        if ANY_DATE.fullmatch(inner.strip()):
            return " " * len(m.group(1)) + inner + " " * len(m.group(3))
        return " " * len(m.group(0))
    text = re.sub(r"(`+)(.*?[^`])(\1)(?!`)", span, text)
    return re.sub(r"\]\([^)]*\)|<?https?://\S+", lambda m: " " * len(m.group(0)), text)


def blank(pattern, text):
    """The text with each match of the pattern replaced by spaces of the same length."""
    return pattern.sub(lambda m: " " * len(m.group(0)), text)


def without_reference_destinations(pieces):
    """A paragraph's lines, with the reference definitions it opens with blanked (one further down is text, not
    a definition). A definition's destination may stand on the line after its label."""
    out, k = list(pieces), 0
    while k < len(pieces):
        size = 2 if REFERENCE_LABEL.fullmatch(pieces[k]) else 1
        text = "\n".join(pieces[k:k + size])
        if not REFERENCE.match(text):
            break
        blanked = blank(REFERENCE, text)    # as long as the text, its line break blanked too
        out[k:k + size] = [blanked[:len(pieces[k])], blanked[len(pieces[k]) + 1:]][:size]
        k += size
    return out


def unquoted(lines, most=None):
    """(depths, lines): each line's quotation level, and the line without its `>` prefixes; or, given `most`,
    without its first `most` prefixes, and how many of those it has."""
    depths, out = [], []
    for line in lines:
        depth, m = 0, QUOTE.match(line)
        while m and depth != most:
            depth, line = depth + 1, line[m.end():]
            m = QUOTE.match(line)
        depths.append(depth)
        out.append(line)
    return depths, out


def markdown_blocks(lines, depths=None):
    """The paragraphs of a Markdown page's readable lines (without their quotation prefixes, whose levels
    are depths), as lists of line indices: a blank line, a table row, a heading, a list item's first line
    and the start of a deeper quotation end a paragraph, and a heading is a paragraph of its own. A line
    of a shallower level continues the paragraph, as a lazy continuation line does."""
    depths = depths or [0] * len(lines)
    tables = table_lines(lines, depths)
    blocks, cur = [], []
    for i, line in enumerate(lines):
        if not line.strip() or i in tables:
            if cur:
                blocks.append(cur)
            cur = []
            continue
        if cur and (BLOCK_START.match(line) or depths[i] > depths[cur[-1]]):
            blocks.append(cur)
            cur = []
        cur.append(i)
        if re.match(r"\s{0,3}#{1,6}\s", line):
            blocks.append(cur)
            cur = []
    if cur:
        blocks.append(cur)
    return blocks


def prose_dates(lines, rel, markdown=True):
    """(file:line, text) for each line on which a date starts outside what is not read (in Markdown: a table
    row, fenced code, inline code that is a worked example, a link's destination or a URL). In Markdown a
    quotation is read without its prefixes, and a paragraph is read as one text, its lines joined by a
    space before code and links are blanked, so that a code span broken across a line break is found. A
    line marked as identifying a source (in Markdown by the comment MD_MARKER outside code, on that line,
    elsewhere by MARKER) may carry one date, and is reported if it carries a second."""
    out = []
    if not markdown:
        for i, line in enumerate(lines):
            text = blank(EMPHASIS, re.sub(r"\]\([^)]*\)|<?https?://\S+", "", line))
            if len(ANY_DATE.findall(text)) > (1 if MARKER in line else 0):
                out.append((f"{rel}:{i + 1}", line.strip()))
        return out
    depths, body = unquoted(lines)
    for block in markdown_blocks(body, depths):
        pieces = without_reference_destinations([body[i].strip() for i in block])
        text = blank(EMPHASIS, blank_code_and_links(" ".join(pieces)))
        starts, pos = [], 0
        for piece in pieces:
            starts.append(pos)
            pos += len(piece) + 1
        counts = [0] * len(block)
        for m in ANY_DATE.finditer(text):
            k = max(j for j in range(len(block)) if starts[j] <= m.start())
            counts[k] += 1
        for k, i in enumerate(block):
            if counts[k] > int(MD_MARKER in text[starts[k]:starts[k] + len(pieces[k])]):
                out.append((f"{rel}:{i + 1}", lines[i].strip()))
    return out


def file_dated_prose(rel, text):
    """dated_prose_findings for one file of the repository, given its path and text."""
    suffix = os.path.splitext(rel)[1]
    if rel in NOT_READ or rel in DATES_NOT_READ:
        return []
    if suffix == ".md":
        return prose_dates(markdown_lines(text, rel, generated_read=True), rel)
    if suffix in (".py", ".sh", ".yml"):
        if rel.startswith("tests/"):
            return []
        return prose_dates(code_comment_lines(text, ".sh" if suffix == ".yml" else suffix), rel, markdown=False)
    if suffix == ".lean":
        return prose_dates(text.split("\n"), rel, markdown=False)
    return []


def dated_prose_findings():
    out = []
    for rel in tracked({".md", ".py", ".sh", ".yml", ".lean"}):
        out += file_dated_prose(rel, (ROOT / rel).read_text(encoding="utf-8"))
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
                     "Fixed in the print of 2026-10-04. <!-- source-date -->",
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

    def test_no_dated_prose(self):
        self.assertEqual(dated_prose_findings(), [])

    def test_a_planted_date_fails(self):
        """A date in a heading, a sentence, a list item, a range or a month-name form is found in Markdown, and
        in a Python comment or docstring, a shell or workflow comment and a Lean docstring; so are a month with
        a year, an abbreviated month and a year with a month, a day with an ordinal suffix, a date broken across
        a line break within a paragraph, a date in a generated region outside the frozen copy, a code span that
        holds only a date (in a heading or a sentence), a second date on a line marked `source-date`, a date
        on a line that names the marker without the comment or holds it inside a code span broken across a
        line break, a date in a quotation broken across its lines, and dated rows that are not a table's (the
        header and delimiter rows differing in their number of cells; a heading or a list item after a
        table); the retired marker `dated-fact` exempts nothing."""
        page = "# A page\n\nSome text.\n\n%s\n\nMore text.\n"
        for planted in ["## Results (2026-10-15)",
                        "The run was measured on 2026-10-15 on the code of `608ba9d`.",
                        "**Since 2026-10-16** the eight are explicit terms.",
                        "- ✱23·81 (p. 228), checked against the scan (2026-10-14).",
                        "Judged by both models (2026-10-08/10).",
                        "The check was done on 15 October 2026.",
                        "The check was done on October 15, 2026.",
                        "Measured in October 2026.",
                        "## Results of September, 2026",
                        "Read Oct 15, 2026.",
                        "Read 15 Oct 2026.",
                        "Read Sept. 3, 2026, on the code of `608ba9d`.",
                        "- The pins as they stood in Nov 2026.",
                        "The run of 2026-10 on the code of `608ba9d`.",
                        "## Results (2026-10)",
                        "The report was sent on 2026-11-28. <!-- dated-fact -->",
                        "Gutenberg #78050, release date February 26, 2026, read on 2026-12-02. <!-- source-date -->",
                        "Released 2026-02-26 and checked in October 2026. <!-- source-date -->",
                        "A note with `code` and then 2026-10-15 after it.",
                        "<!-- generated:x:start -->\nMeasured 2026-10-15.\n<!-- generated:x:end -->",
                        "Measured in October\n2026.",
                        "Measured on October 15th, 2026.",
                        "Measured on the 15th October 2026, on the code of `608ba9d`.",
                        "- A list item measured on\n  2026-10-15.",
                        "## Results on `2026-10-15`",
                        "The run of `October 15, 2026` on the code of `608ba9d`.",
                        "The `source-date` marker was introduced on 2026-10-15.",
                        "The marker source-date was introduced on 2026-10-15.",
                        "The marker `<!-- source-date -->` was introduced on 2026-10-15.",
                        "Results from **October 15**, 2026, on the code of `608ba9d`.",
                        "Results from _15 October 2026_.",
                        "Read 15 Oct.  2026.",
                        "Measured in december 2026.",
                        "## Runs on 2026-12-15T14:00:00Z",
                        "````\n```\n````\n## Results (2026-10-15)",
                        "```\n    ```\n```\n## Results (2026-10-15)",
                        "~~~\n```\n~~~\n## Results (2026-10-15)",
                        "```code``` opens no block.\n\nMeasured 2026-10-15.",
                        "[Measured 2026-10-15][1]\n\n[1]: runs/a.md",
                        "[1]: runs/a.md\nMeasured 2026-10-15.",
                        "[Note]: 2026-10-15 was the day of the run.",
                        "[Note]:\n2026-10-15 was the day of the run.",
                        "    ```\n\n## Results (2026-10-15)",
                        "> ```\n> code\n\nMeasured 2026-10-15.",
                        "> ```\n> code\n> ```\n> Measured 2026-10-15.",
                        "[^1]: 2026-10-15"]:
            with self.subTest(planted):
                self.assertTrue(file_dated_prose("x.md", page % planted))
        for planted, where in [("Tool | Build | Date\n--- | ---\nLean | ok | 2026-10-15", "x.md:3"),
                               ("Tool | Result\n--- | ---\nLean | ok\n## Results | 2026-10-15", "x.md:4"),
                               ("Tool | Result\n--- | ---\nLean | ok\n- Measured | 2026-10-15", "x.md:4"),
                               ("The example `insert the\ncomment <!-- source-date --> here` appeared on "
                                "2026-10-15.", "x.md:2"),
                               ("> Measured in October\n> 2026.", "x.md:1")]:
            with self.subTest(planted):  # reported on the line GitHub shows the date on, as prose
                self.assertEqual([w for w, _ in file_dated_prose("x.md", planted)], [where])
        frozen = ("# Roadmap\n\n<!-- generated:plan:start -->\n### Tracked elsewhere\n\nThe tasks as they stood "
                  "when they moved.\n\n%s\n<!-- generated:plan:end -->\n")
        for planted in ["### Done here\n\nMeasured 2026-10-15.", "## Next\n\nMeasured 2026-10-15."]:
            with self.subTest(planted):  # the frozen copy ends at the next heading of its level or above
                self.assertTrue(file_dated_prose("docs/ROADMAP.md", frozen % planted))
        self.assertTrue(file_dated_prose("docs/OTHER.md", frozen % "Moved on 2026-11-29."))
        self.assertTrue(file_dated_prose("docs/ROADMAP.md", (frozen % "Moved on 2026-11-29.").replace("plan", "now")))
        for code, suffix in [('"""A tool.\n\nMeasured 2026-10-15 on 608ba9d.\n"""\nx = 1\n', ".py"),
                             ("x = 1  # read on 2026-11-29 with git ls-remote\n", ".py"),
                             ("x = 1  # read in November 2026 with git ls-remote\n", ".py"),
                             ("echo hi  # measured 2026-10-15\n", ".sh"),
                             ("echo hi  # measured Oct 15, 2026\n", ".sh"),
                             ("      # where its tag v4 pointed on 2026-11-29\n", ".sh"),
                             ("      # where its tag v4 pointed in 2026-11\n", ".sh")]:
            with self.subTest(code):
                self.assertTrue(prose_dates(code_comment_lines(code, suffix), "x" + suffix, markdown=False))
        for lean in ["/-- ✱23·45 (checked against the scan, 2026-10-14). -/\ntheorem x : True := trivial\n",
                     "/-! ✱23·45, checked against the scan in October 2026. -/\n"]:
            with self.subTest(lean):
                self.assertTrue(prose_dates(lean.split("\n"), "x.lean", markdown=False))

    def test_allowed_dates_pass(self):
        """A date in a table row, fenced or inline code, the frozen generated section, the decisions log, a
        link's destination, a URL or on a marked line passes (one date on a marked line, in any form); so do
        years, year ranges of the printings, proposition numbers, page ranges, versions, times and words that
        begin like a month's abbreviation; so does a date in a Python string literal, which is code, not a
        comment; so do a table without outer pipes, a table's row with fewer cells and no pipe, a table in a
        quotation, worked examples in inline code (a code span holding more than a date, also when broken
        across a line break), a date beside a heading level below the frozen copy's, and the frozen copy
        itself. The files the check does not read pass although a dated text in their place would fail
        elsewhere."""
        for fine in ["| Project | Measured |\n|---|---|\n| ours | 2026-10-12, `27b4f85` |",
                     "| Project | Measured |\n|---|---|\n| ours | October 2026, Oct 15, 2026, 2026-10 |",
                     "```\nAdded 2026-10-12.\n```",
                     "```\nMeasured in October 2026.\n```",
                     "~~~\nMeasured 2026-10-15.\n~~~",
                     "````\n```\nMeasured 2026-10-15.\n```\n````",
                     "```\n~~~\nMeasured 2026-10-15.\n```",
                     "> ~~~\n> Measured 2026-10-15.\n> ~~~",
                     "```\n> a quotation in code\nMeasured 2026-10-15.\n```",
                     "  ~~~\n    ~~~\nMeasured 2026-10-15.\n  ~~~",
                     "See [1].\n\n[1]:\n  ../runs/2026-10-15.md\n[2]: ../runs/2026-10-16.md",
                     "[Source][1] and [another][2].\n\n[1]: ../runs/2026-10-15.md\n[2]: <../runs/2026-10-15 b.md> \"B\"",
                     "The file run_2026-10_a and *22.45*, __2026__ and *1910* are not dates.",
                     "Correcting `## 2026-01-03` to `## 2026-01-04` takes two commits.",
                     "The heading `## 2026-10` is not of that form.",
                     "See [the run](https://example.org/runs/2026-10-15/a) and https://example.org/2026-10-15.",
                     "See [the archive](https://example.org/2026-10/) of the list.",
                     "Gutenberg #78050, release date February 26, 2026. <!-- source-date -->",
                     "Gutenberg #78255, released 2026-03-20. <!-- source-date -->",
                     "The print of October 2026. <!-- source-date -->",
                     "The 1910 print, the second edition (1927), Landini (2000), *Philosophy* 21(1) (2000), 57–77.",
                     "The printings of 1910-13 and 1925-27, the editions of 1910, 1912, 1913 and 1925.",
                     "✱24·41 and ✱25·412, *22.45, pp. 229–240, p. 142, Lean v4.30.0, 11 min 43 s, 2,784,780 cases.",
                     "The pages pp. 1910-12 and p. 2010-12 of a long volume; ISBN 978-0-2026-10-1.",
                     "Markdown 2026, Marking 1910, Decidable 2026, Octet 2026 and Junction 1910 are words.",
                     "Tool | Measured\n--- | ---\nLean | 2026-10-15",
                     "Tool | Measured\n:--- | ---:\nLean | October 15th, 2026\nRocq | 2026-10",
                     "The release 2026.1 and the tools 2026.10.15 and v2026.1.0 are versions.",
                     "A release heading is `## 2.0.1 — 2026-12-03`; the history maps `\"2026-01-03\": \"2026-01-04\"`.",
                     "Run `git log --since=2026-10-01` to list them.",
                     "Run `git log\n--since=2026-10-15` to list them.",
                     "Date | Notes\n--- | ---\n2026-10-15",
                     "> Tool | Measured\n> --- | ---\n> Lean | 2026-10-15",
                     "<!-- generated:x:start -->\n| Task | Status when it moved (2026-11-29) |\n|---|---|\n"
                     "| a | not started |\n<!-- generated:x:end -->"]:
            with self.subTest(fine):
                self.assertEqual(file_dated_prose("x.md", "# A page\n\n%s\n" % fine), [])
        frozen = ("# Roadmap\n\n<!-- generated:plan:start -->\n## Plan\n\nText.\n\n### Tracked elsewhere\n\n"
                  "The tasks as they stood when they moved on 2026-11-29.\n\n#### A part of it\n\n"
                  "Measured 2026-10-15.\n<!-- generated:plan:end -->\n\nAfter the region.\n")
        self.assertEqual(file_dated_prose("docs/ROADMAP.md", frozen), [])
        log = "# Design\n\n## 5. Decisions log\n\n1. DECIDED (2026-10-11).\n\n## 6. Next\n"
        self.assertEqual(file_dated_prose("docs/TYPES_DESIGN.md", log), [])
        self.assertTrue(file_dated_prose("docs/OTHER.md", log))
        code = 'RELEASED = "2026-12-03"\n'
        self.assertEqual(prose_dates(code_comment_lines(code, ".py"), "x.py", markdown=False), [])
        self.assertTrue({"CHANGELOG.md", "docs/HISTORY.md", "docs/EXPORT_LOG.md"} <= NOT_READ)
        findings = {where.split(":")[0] for where, _ in dated_prose_findings()}
        dated = "# A page\n\nMeasured 2026-10-15.\n"
        self.assertTrue(file_dated_prose("docs/OTHER.md", dated))  # the control: this text fails elsewhere
        for rel in sorted(NOT_READ | DATES_NOT_READ):
            with self.subTest(rel):
                self.assertEqual(file_dated_prose(rel, dated), [])
                self.assertNotIn(rel, findings)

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
