"""mmkit: a small Metamath reader and proof writer for scripts/pm_mm/pm_ramified.py.

It reads a database statement by statement, keeping each assertion's frame (its mandatory hypotheses in
order, its distinct-variable pairs, the typecode of each variable), parses expressions by the database's
own syntax axioms, decodes proofs into the steps they take, and writes a normal (uncompressed) proof from a
tree of citations. It checks no proof and no distinct-variable condition: the verifiers do
(tests/test_pm_ramified.py). A citation whose hypothesis does not match fails here only because no
substitution fits it.
"""
import re

__version__ = "0.2.0"

# the typecodes that assert something about a formula and build none: `|-`, and `Lowest` of
# metamath/pm-ramified-compr.mm (the formula is of the lowest order)
JUDGMENTS = ("|-", "Lowest")


class MMError(Exception):
    pass


COMMENT = re.compile(r"\$\(.*?\$\)", flags=re.S)


def tokenize(text):
    """The database's tokens, comments removed."""
    return COMMENT.sub(" ", text).split()


class Assertion:
    """An `$a` or `$p`: its statement (typecode first), mandatory hypotheses in order (('f', label, typecode,
    variable) or ('e', label, tokens)), its `$d` pairs among its mandatory variables, and its kind."""

    def __init__(self, label, kind, toks, mand, dvs):
        self.label, self.kind, self.toks, self.mand, self.dvs = label, kind, toks, mand, dvs
        self.essentials = [m for m in mand if m[0] == "e"]

    def variables(self):
        return {m[3]: m[2] for m in self.mand if m[0] == "f"}


class DB:
    def __init__(self):
        self.constants = set()
        self.vartype = {}        # variable -> typecode of its active $f (the outermost scope's, at the end)
        self.flabel = {}         # variable -> label of its active $f
        self.labels = {}         # label -> Assertion, or ('f', typecode, variable), or ('e', tokens)
        self.syntax = []         # the syntax axioms ($a whose typecode is not in JUDGMENTS)
        self.order = []          # labels of $a and $p in order


def read_db(text):
    """Read a database. Mandatory hypotheses are ordered as their $f and $e appear in the file."""
    toks = tokenize(text)
    db = DB()
    frames = [{"f": [], "e": [], "d": set()}]
    seen = {}
    i = 0
    while i < len(toks):
        t = toks[i]
        if t == "${":
            frames.append({"f": [], "e": [], "d": set()})
            i += 1
            continue
        if t == "$}":
            fr = frames.pop()
            for (_, _, v) in fr["f"]:
                db.vartype.pop(v, None)
                db.flabel.pop(v, None)
            i += 1
            continue
        if t in ("$c", "$v", "$d"):
            j = toks.index("$.", i)
            body = toks[i + 1:j]
            if t == "$c":
                db.constants |= set(body)
            elif t == "$d":
                for a in body:
                    for b in body:
                        if a != b:
                            frames[-1]["d"].add(frozenset((a, b)))
            i = j + 1
            continue
        if t.startswith("$"):
            raise MMError(f"unexpected keyword {t}")
        lab, kw = t, toks[i + 1]
        j = toks.index("$.", i)
        body = toks[i + 2:j]
        seen.setdefault(lab, len(seen))
        if kw == "$f":
            tc, v = body
            frames[-1]["f"].append((lab, tc, v))
            db.vartype[v], db.flabel[v] = tc, lab
            db.labels[lab] = ("f", tc, v)
        elif kw == "$e":
            frames[-1]["e"].append((lab, body))
            db.labels[lab] = ("e", body)
        elif kw in ("$a", "$p"):
            st = body[:body.index("$=")] if kw == "$p" else body
            db.labels[lab] = a = _assertion(lab, kw, st, frames, seen)
            db.order.append(lab)
            if kw == "$a" and st[0] not in JUDGMENTS:
                db.syntax.append(a)
        else:
            raise MMError(f"unknown keyword {kw} at {lab}")
        i = j + 1
    return db


def _assertion(lab, kind, st, frames, seen):
    allf = [x for fr in frames for x in fr["f"]]
    alle = [x for fr in frames for x in fr["e"]]
    tcs = {v: tc for (_, tc, v) in allf}
    mvars = {x for x in st if x in tcs}
    for (_, et) in alle:
        mvars |= {x for x in et if x in tcs}
    items = [("f",) + x for x in allf] + [("e",) + x for x in alle]
    items.sort(key=lambda it: seen[it[1]])
    mand = []
    for it in items:
        if it[0] == "f" and it[3] in mvars:
            mand.append(("f", it[1], it[2], it[3]))
        elif it[0] == "e":
            mand.append(("e", it[1], it[2]))
    dvs = {p for fr in frames for p in fr["d"] if p <= mvars}
    return Assertion(lab, kind, st, mand, dvs)


def term_builders(db, sorts):
    """The syntax axioms that build a term of one of `sorts`, as messages: none where only variables are of
    those sorts."""
    return [f"{a.label}: a syntax axiom builds a term of sort {a.toks[0]}" for a in db.syntax if a.toks[0] in sorts]


# ---------------- proofs, decoded ----------------

class Proof:
    """A proof as its steps: `nodes[i]` is (label, the steps its mandatory hypotheses are taken from, in the
    order of its frame), `root` the last step."""

    def __init__(self, nodes, root):
        self.nodes, self.root = nodes, root

    def used(self):
        """The labels of the steps the conclusion rests on."""
        seen, todo = set(), [self.root]
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                todo += self.nodes[i][1]
        return {self.nodes[i][0] for i in seen}


def decode(label, body, db):
    """The Proof of the theorem `label` whose proof's tokens are `body`, in normal or compressed form."""
    nodes, stack = [], []

    def step(lab):
        a = db.labels.get(lab)
        if a is None:
            raise MMError(f"{label}: its proof cites {lab}, which is not in the file")
        n = len(a.mand) if isinstance(a, Assertion) else 0
        if n > len(stack):
            raise MMError(f"{label}: {lab} lacks hypotheses on the stack")
        kids = stack[len(stack) - n:]
        del stack[len(stack) - n:]
        nodes.append((lab, kids))
        stack.append(len(nodes) - 1)

    if body[:1] == ["("]:
        end = body.index(")")
        labs = [m[1] for m in db.labels[label].mand] + body[1:end]
        saved, n = [], 0
        for c in "".join(body[end + 1:]):
            if c == "Z":
                saved.append(stack[-1])
            elif "U" <= c <= "Y":
                n = n * 5 + ord(c) - ord("U") + 1
            elif "A" <= c <= "T":
                n = n * 20 + ord(c) - ord("A")
                if n < len(labs):
                    step(labs[n])
                elif n - len(labs) < len(saved):
                    stack.append(saved[n - len(labs)])
                else:
                    raise MMError(f"{label}: its compressed proof names step {n + 1}, which it does not have")
                n = 0
            else:
                raise MMError(f"{label}: {c!r} in a compressed proof")
    else:
        for lab in body:
            step(lab)
    if len(stack) != 1:
        raise MMError(f"{label}: its proof leaves {len(stack)} steps on the stack")
    return Proof(nodes, stack[0])


def proofs(text, db):
    """label -> Proof, for each $p of the database."""
    toks, out, i = tokenize(text), {}, 0
    while i < len(toks):
        if toks[i] == "$p":
            j = toks.index("$=", i)
            k = toks.index("$.", j)
            out[toks[i - 1]] = decode(toks[i - 1], toks[j + 1:k], db)
            i = k
        i += 1
    return out


# ---------------- expressions, parsed by the syntax axioms ----------------

class Tree:
    __slots__ = ("label", "kids", "var", "tc")

    def __init__(self, label, kids=(), var=None, tc=None):
        self.label, self.kids, self.var, self.tc = label, list(kids), var, tc

    def toks(self, db):
        if self.var is not None:
            return [self.var]
        a = db.labels[self.label]
        sub = {m[3]: k.toks(db) for m, k in zip([m for m in a.mand if m[0] == "f"], self.kids)}
        out = []
        for x in a.toks[1:]:
            out.extend(sub.get(x, [x]))
        return out


class Parser:
    def __init__(self, db, vartype):
        self.db, self.vartype = db, dict(vartype)

    def parse(self, toks, tc):
        self.toks, self.memo = list(toks), {}
        res = [t for (t, end) in self._p(0, tc) if end == len(self.toks)]
        if len(res) != 1:
            raise MMError(f"{len(res)} parses of {tc} {' '.join(toks)}")
        return res[0]

    def _p(self, pos, tc):
        key = (pos, tc)
        if key in self.memo:
            return self.memo[key]
        self.memo[key] = []
        out = []
        if pos < len(self.toks) and self.vartype.get(self.toks[pos]) == tc:
            out.append((Tree(None, var=self.toks[pos], tc=tc), pos + 1))
        for a in self.db.syntax:
            if a.toks[0] != tc:
                continue
            fvars = {m[3]: m[2] for m in a.mand if m[0] == "f"}
            order = [m[3] for m in a.mand if m[0] == "f"]
            for kids, end in self._seq(a.toks[1:], fvars, pos):
                out.append((Tree(a.label, [kids[v] for v in order], tc=tc), end))
        self.memo[key] = out
        return out

    def _seq(self, pat, fvars, pos):
        if not pat:
            yield {}, pos
            return
        x = pat[0]
        if x in fvars:
            for (t, e) in self._p(pos, fvars[x]):
                for rest, end in self._seq(pat[1:], fvars, e):
                    if x not in rest:
                        yield dict(rest, **{x: t}), end
        elif pos < len(self.toks) and self.toks[pos] == x:
            yield from self._seq(pat[1:], fvars, pos + 1)


def rpn_of_tree(tree, flabels):
    if tree.var is not None:
        return [flabels[tree.var]]
    out = []
    for k in tree.kids:
        out += rpn_of_tree(k, flabels)
    return out + [tree.label]


def match(pat, tree, sub, db):
    """Match a pattern tree (the frame's variables are its leaves) against a tree, extending sub."""
    if pat.var is not None:
        if pat.var in sub:
            return sub[pat.var].toks(db) == tree.toks(db)
        sub[pat.var] = tree
        return True
    if tree.var is not None or pat.label != tree.label:
        return False
    return all(match(p, t, sub, db) for p, t in zip(pat.kids, tree.kids))


# ---------------- proofs ----------------

class Step:
    """A citation: a label, the proofs of its $e hypotheses, and an explicit substitution for any variable
    the hypotheses do not determine (tokens as a string or a list)."""

    def __init__(self, label, hyps=(), **subst):
        self.label, self.hyps = label, list(hyps)
        self.subst = {k: v.split() if isinstance(v, str) else list(v) for k, v in subst.items()}


class Hyp:
    def __init__(self, label):
        self.label = label


class Builder:
    """Builds proofs in the scope of one theorem: `hyps` maps its $e labels to their tokens."""

    def __init__(self, db, hyps):
        self.db, self.hyps = db, hyps
        self.parser = Parser(db, db.vartype)

    def parse(self, toks, tc):
        return self.parser.parse(toks, tc)

    def build(self, node):
        """(rpn labels, conclusion tokens) of the proof tree `node`."""
        if isinstance(node, Hyp):
            return [node.label], self.hyps[node.label]
        a = self.db.labels.get(node.label)
        if not isinstance(a, Assertion):
            raise MMError(f"{node.label} is not an assertion")
        kid = [self.build(h) for h in node.hyps]
        if len(kid) != len(a.essentials):
            raise MMError(f"{node.label}: {len(kid)} hypothesis proofs for {len(a.essentials)} $e")
        ftypes = a.variables()
        fparser = Parser(self.db, ftypes)
        sub = {}
        for v, toks in node.subst.items():
            if v not in ftypes:
                raise MMError(f"{node.label}: {v} is not a variable of its frame")
            sub[v] = self.parse(toks, ftypes[v])
        for m, (_, ctoks) in zip(a.essentials, kid):
            ptoks = m[2]
            if ptoks[0] != ctoks[0]:
                raise MMError(f"{node.label}: typecode of {m[1]}")
            tc = "wff" if ptoks[0] in JUDGMENTS else ptoks[0]
            if not match(fparser.parse(ptoks[1:], tc), self.parse(ctoks[1:], tc), sub, self.db):
                raise MMError(f"{node.label}: hypothesis {m[1]} does not match\n  pattern {' '.join(ptoks)}\n"
                              f"  given   {' '.join(ctoks)}")
        rpn = []
        kids = iter(kid)
        for m in a.mand:                     # in the order of the frame, $f and $e as they appear
            if m[0] == "f":
                if m[3] not in sub:
                    raise MMError(f"{node.label}: no substitution for {m[3]}")
                rpn += rpn_of_tree(sub[m[3]], self.db.flabel)
            else:
                rpn += next(kids)[0]
        rpn.append(node.label)
        st = []
        for x in a.toks:
            st.extend(sub[x].toks(self.db) if x in sub else [x])
        return rpn, st


def wrap(rpn, width=96, indent="    "):
    out, line = [], indent
    for t in rpn:
        if len(line) + len(t) + 1 > width and line.strip():
            out.append(line.rstrip())
            line = indent
        line += t + " "
    out.append(line.rstrip())
    return "\n".join(out)
