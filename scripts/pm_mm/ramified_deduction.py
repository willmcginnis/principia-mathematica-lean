"""ramified_deduction: proofs under a hypothesis, written as citations, for scripts/pm_mm/ramified_star13_20.py.

A `Proof` stands for |- ( h -> A ): h is the product of the hypotheses in force (`Given`), A its conclusion. Each
function below takes such proofs and gives one more, by citations of assumptions and theorems of the database: `inst` is
✱10·1 under a hypothesis, `ex_elim` the use of (∃x) . φx, and so on. The result is a tree of citations (mmkit.Step),
which ramified_writer.CBuilder turns into Metamath's steps, adding the judgment steps where a definition is unfolded
or a variable put in. Nothing here is trusted: a citation that does not fit fails there, and the verifiers check what
is written.

Formulas are trees (nested tuples) read from the notation of the files. `nf` puts variables into abstractions, `open_`
unfolds the defined sign at the head of a formula.
"""
from mmkit import MMError, Step, Hyp

__version__ = "0.1.0"

BINARY = ("->", "/\\", "\\/", "<->", "=")
P1 = "p1"


# ---- formulas ------------------------------------------------------------------------------------------------
def read(s):
    """The tree of a formula or function: a token, or the tuple of what stands between a pair of brackets."""
    toks, i = s.split(), 0

    def one():
        nonlocal i
        t = toks[i]
        i += 1
        if t == "-.":
            return ("-.", one())
        if t != "(":
            return t
        out = []
        while toks[i] != ")":
            out.append(one())
        i += 1
        return tuple(out)
    t = one()
    if i != len(toks):
        raise MMError(f"not one formula: {s}")
    return t


def show(t):
    if isinstance(t, str):
        return t
    if t[0] == "-.":
        return "-. " + show(t[1])
    return "( " + " ".join(map(show, t)) + " )"


def is_lam(t):
    return isinstance(t, tuple) and t[0] == "\\"


def lam(x, body):
    return ("\\", x, ".", body)


def tokens(t):
    return set(show(t).split())


def bound(t):
    if isinstance(t, str):
        return set()
    return ({t[1]} if is_lam(t) else set()).union(*map(bound, t))


def put(t, x, y):
    """t with y for the free x."""
    if t == x:
        return y
    if isinstance(t, str) or (is_lam(t) and t[1] == x):
        return t
    if is_lam(t) and t[1] == y and x in tokens(t[3]):
        raise MMError(f"{y} for {x} would be bound in {show(t)}")
    return tuple(put(k, x, y) for k in t)


def nf(t):
    """t with every abstraction that is applied to a variable reduced."""
    if isinstance(t, str):
        return t
    t = tuple(map(nf, t))
    if len(t) == 2 and is_lam(t[0]):
        return nf(put(t[0][3], t[0][1], t[1]))
    return t


def fresh(sort, *avoid):
    used = set().union(*map(tokens, avoid))
    names = ("i", "j", "k", "t", "o", "g", "l", "ve", "vf") if sort != P1 else ("w!", "x!", "y!", "z!", "m!", "n!")
    return next(v for v in names if v not in used)


def open_(t):
    """The formula that the defined sign at the head of t abbreviates, down to (x) or (∃x)."""
    if t[0] in ("all", "ex"):
        return t
    if len(t) == 3 and t[1] == "=":
        v = fresh(P1, t)
        return ("all", lam(v, ((v, t[0]), "->", (v, t[2]))))
    v = fresh(P1 if t[0] == "cls" or _of_functions(t[1]) else "ind", t)
    if t[0] in ("fimp", "fiff"):
        op = "->" if t[0] == "fimp" else "<->"
        return ("all", lam(v, nf(((t[1], v), op, (t[2], v)))))
    w = fresh("ind", t, v)
    if t[0] in ("fimp2", "fiff2"):
        op = "->" if t[0] == "fimp2" else "<->"
        return ("all", lam(v, ("all", lam(w, nf((((t[1], v), w), op, ((t[2], v), w)))))))
    if t[0] in ("all2", "ex2"):
        return (t[0][:-1], lam(v, (t[0][:-1], lam(w, nf(((t[1], v), w))))))
    if t[0] == "descex":
        return ("ex", lam(v, only(t[1], v)))
    if t[0] == "cls":
        return ("ex", lam(v, (("fiff", lam("x", (v, "x")), t[2]), "/\\", nf((t[1], v)))))
    if t[0] == "desc":
        return ("ex", lam(v, (only(t[1], v), "/\\", nf((t[2], v)))))
    if t[0] == "desc2":
        return ("ex", lam(v, (only(t[1], v), "/\\", nf(("desc", t[2], (t[3], v))))))
    raise MMError(f"no quantifier at the head of {show(t)}")


def _of_functions(f):
    """Whether f is a function of a predicative function: an abstraction over one, or a letter ph'."""
    return "!" in f[1] if is_lam(f) else isinstance(f, str) and f.endswith("'")


def only(f, b):
    """φx . ≡ₓ . x = b"""
    x = "x" if b != "x" else "y"
    return ("fiff", f, lam(x, (x, "=", b)))


# ---- hypotheses and proofs -----------------------------------------------------------------------------------
class Given:
    """The hypotheses in force, joined as ( ( a /\\ b ) /\\ c )."""

    def __init__(self, *fs):
        self.fs = tuple(nf(read(f)) if isinstance(f, str) else nf(f) for f in fs)

    def and_(self, f):
        return Given(*self.fs, f)

    def formula(self):
        t = self.fs[0]
        for f in self.fs[1:]:
            t = (t, "/\\", f)
        return t

    def __getitem__(self, i):
        """Hypothesis number i, counted from 0."""
        fs = self.fs
        i = range(len(fs))[i]
        if len(fs) == 1:
            return Proof(self, Step("t2_08", p=show(fs[0])), fs[0])
        if i == len(fs) - 1:
            return Proof(self, Step("t3_27", p=show(Given(*fs[:-1]).formula()), q=show(fs[i])), fs[i])
        return Given(*fs[:-1])[i].under(self)

    def __iter__(self):
        return (self[i] for i in range(len(self.fs)))


class Proof:
    """A proof `step` of |- ( given -> concl )."""

    def __init__(self, given, step, concl):
        self.given, self.step, self.concl = given, step, nf(read(concl)) if isinstance(concl, str) else nf(concl)

    def __str__(self):
        return f"{show(self.given.formula())} |- {show(self.concl)}"

    def under(self, given):
        """The same under more hypotheses."""
        if self.given.fs == given.fs:
            return self
        if given.fs[:len(self.given.fs)] != self.given.fs:
            raise MMError(f"{self} is not under hypotheses of {show(given.formula())}")
        less = Given(*given.fs[:-1])
        p = self.under(less)
        a, h, f = show(p.concl), show(less.formula()), show(given.fs[-1])
        return Proof(given, Step("qsyl", [Step("t3_26", p=h, q=f), p.step], a=f"( {h} /\\ {f} )", b=h, c=a), p.concl)

    def as_(self, concl):
        """The same formula written otherwise (a definition folded or unfolded); the builder checks it."""
        return Proof(self.given, self.step, concl)

    def then(self, step, concl):
        """|- ( given -> concl ) from `step`, a proof of |- ( self.concl -> concl )."""
        c = nf(read(concl)) if isinstance(concl, str) else nf(concl)
        return Proof(self.given, Step("qsyl", [self.step, step], a=show(self.given.formula()), b=show(self.concl), c=show(c)), c)

    def left(self):
        a, _, b = self.concl
        return self.then(Step("t3_26", p=show(a), q=show(b)), a)

    def right(self):
        a, _, b = self.concl
        return self.then(Step("t3_27", p=show(a), q=show(b)), b)

    def inst(self, *vs):
        """✱10·1, or ✱11·1 where two variables are bound together, at each of `vs` in turn."""
        p, vs = self, list(vs)
        while vs:
            if p.concl[0] in ("fiff2", "fimp2") and len(vs) > 1:
                (kind, f, g), a, b = p.concl, vs.pop(0), vs.pop(0)
                p = p.then(Step(f"{kind}-at", ph2=show(f), ps2=show(g), z=a, w=b),
                           (((f, a), b), "<->" if kind == "fiff2" else "->", ((g, a), b)))
                continue
            if p.concl[0] == "all2" and len(vs) > 1:
                f, a, b = p.concl[1], vs.pop(0), vs.pop(0)
                p = p.then(Step("q11_1", ph2=show(f), z=a, w=b), ((f, a), b))
                continue
            v = vs.pop(0)
            one, c = "!" in v, p.concl
            if c[0] == "fiff" and not one:
                p = p.then(Step("fiff-at", ph=show(c[1]), ps=show(c[2]), y=v), ((c[1], v), "<->", (c[2], v)))
                continue
            if c[1] == "=":
                p = p.then(Step("ident-at", x=c[0], y=c[2], **{"g!": v}), ((v, c[0]), "->", (v, c[2])))
                continue
            q, f = open_(c)
            assert q == "all"
            step = Step("ax-10.1-p1" if one else "ax-10.1", **{"ph'" if one else "ph": show(f), "y!" if one else "y": v})
            p = p.as_((q, f)).then(step, (f, v))
        return p

    def mp(self, p):
        """B, from A ⊃ B and a proof p of A."""
        a, op, b = self.concl
        assert op == "->", self
        return _two("ded-mp", self, p, b, p=show(a), q=show(b))

    def iff_mp(self, p):
        """B, from A ≡ B and a proof p of A."""
        a, op, b = self.concl
        assert op == "<->", self
        return _two("ded-iff", self, p, b, p=show(a), q=show(b))

    def iff_mpr(self, p):
        """A, from A ≡ B and a proof p of B."""
        a, op, b = self.concl
        assert op == "<->", self
        return _two("ded-iffr", self, p, a, p=show(a), q=show(b))


def _two(label, p1, p2, concl, **sub):
    g = max(p1.given, p2.given, key=lambda g: len(g.fs))
    p1, p2 = p1.under(g), p2.under(g)
    return Proof(g, Step(label, [p1.step, p2.step], h=show(g.formula()), **sub), concl)


def fact(given, step, concl):
    """An asserted formula, `step` its proof, under a hypothesis."""
    c = nf(read(concl)) if isinstance(concl, str) else nf(concl)
    return Proof(given, Step("ded-a", [step], h=show(given.formula()), p=show(c)), c)


def both(p, q):
    """A . B"""
    g = max(p.given, q.given, key=lambda g: len(g.fs))
    p, q = p.under(g), q.under(g)
    return Proof(g, Step("qcomp", [p.step, q.step], a=show(g.formula()), b=show(p.concl), c=show(q.concl)),
                 (p.concl, "/\\", q.concl))


def imp(given, a, f):
    """A ⊃ B under `given`, from f, which proves B under `given` and A."""
    p = f(given.and_(a))
    h, a = show(given.formula()), p.given.fs[-1]
    step = Step("ax-mp", [p.under(given.and_(a)).step, Step("t3_3", p=h, q=show(a), r=show(p.concl))],
                p=f"( ( {h} /\\ {show(a)} ) -> {show(p.concl)} )", q=f"( {h} -> ( {show(a)} -> {show(p.concl)} ) )")
    return Proof(given, step, (a, "->", p.concl))


def equiv(given, a, b, f, g):
    """A ≡ B under `given`, from f (B from A) and g (A from B)."""
    p, q = imp(given, a, lambda h: f(h).as_(b)), imp(given, b, lambda h: g(h).as_(a))
    a, _, b = p.concl
    return _two("ded-iffi", p, q, (a, "<->", b), p=show(a), q=show(b))


def gen(p, v, sign=None):
    """(x) . A(x) from A(v), v not in the hypotheses; `sign` the formula as it is to be written."""
    one = "!" in v
    x = fresh(P1 if one else "ind", p.concl)
    if not one and p.concl[1] == "<->":
        f, g = (function(p.concl[i], v, x) for i in (0, 2))
        step = Step("ded-fiff", [p.step], h=show(p.given.formula()), ph=show(f), ps=show(g), y=v)
        return Proof(p.given, step, read(sign) if sign else ("fiff", f, g))
    c = ("all", lam(x, put(p.concl, v, x)))
    step = Step("q10_11_21-p1" if one else "q10_11_21", [p.step],
                **{"p": show(p.given.formula()), "ph'" if one else "ph": show(c[1]), "y!" if one else "y": v})
    return Proof(p.given, step, read(sign) if sign else c)


def gen2(p, v, w):
    """φ(x, y) . ≡_{x,y} . ψ(x, y), or the same with ⊃, from it at v and w, which are not in the hypotheses."""
    kind = {"<->": "fiff2", "->": "fimp2"}[p.concl[1]]
    x = fresh("ind", p.concl)
    y = fresh("ind", p.concl, x)
    f, g = (lam(x, lam(y, put(put(p.concl[i], v, x), w, y))) for i in (0, 2))
    f, g = (t[3][3][0][0] if t[3][3][0][1:] == (x,) and t[3][3][1:] == (y,) and isinstance(t[3][3][0][0], str) else t
            for t in (f, g))
    step = Step(f"ded-{kind}", [p.step], h=show(p.given.formula()), ph2=show(f), ps2=show(g), z=v, w=w)
    return Proof(p.given, step, (kind, f, g))


def function(t, v, x):
    """The function of x with the value t at v; f itself where t is f(v)."""
    return t[0] if t[1:] == (v,) and "!" not in t[0] and v not in tokens(t[0]) else lam(x, put(t, v, x))


def ex_intro(p, v, sign):
    """The formula `sign`, (∃x) . A(x) once its defined sign is unfolded, from A(v)."""
    sign = nf(read(sign)) if isinstance(sign, str) else nf(sign)
    if sign[0] == "desc":
        return p.then(Step("desc-from", ph=show(sign[1]), ps=show(sign[2]), vb=v), sign)
    if sign[0] == "descex":
        return p.then(Step("descex-from", ph=show(sign[1]), vb=v), sign)
    q, f = open_(sign)
    assert q == "ex"
    step = Step("some-p1", **{"ph'": show(f), "y!": v}) if "!" in v else Step("q9_1", ph=show(f), x=v)
    return Proof(p.given, p.as_((f, v)).then(step, (q, f)).step, sign)


def ex_elim(p, v, f):
    """B from (∃x) . A(x) (p) and f, which proves B under the hypotheses and A(v)."""
    q, a = open_(p.concl)
    assert q == "ex"
    one = "!" in v
    r = f(p.given.and_((a, v)))
    if p.concl[0] in ("desc", "descex"):
        c = p.concl
        more = {"ps": show(c[2])} if c[0] == "desc" else {}
        step = Step(f"ded-{c[0]}", [p.step, r.under(p.given.and_((a, v))).step], h=show(p.given.formula()), ph=show(c[1]),
                    vb=v, q=show(r.concl), **more)
        return Proof(p.given, step, r.concl)
    step = Step("ded-ex-p1" if one else "ded-ex", [p.step, r.under(p.given.and_((a, v))).step],
                **{"h": show(p.given.formula()), "ph'" if one else "ph": show(a), "y!" if one else "y": v, "q": show(r.concl)})
    return Proof(p.given, step, r.concl)


def cases(p, f, g, a):
    """B from f (B under A) and g (B under ∼A); p gives the hypotheses."""
    x, y = imp(p.given, a, f), imp(p.given, ("-.", nf(read(a)) if isinstance(a, str) else a), g)
    return _two("ded-cases", x, y, x.concl[2], p=show(x.concl[0]), q=show(x.concl[2]))


def asserted_iff(a, b, f, g):
    """The citation that proves |- ( A <-> B ), from f (B under A) and g (A under B)."""
    p, q = f(Given(a)), g(Given(b))
    a, b = nf(read(a)), nf(read(b))
    return Step("qiffI", [p.step, q.step], a=show(a), b=show(b))


__all__ = ["Given", "Hyp", "Proof", "Step", "asserted_iff", "both", "cases", "equiv", "ex_elim", "ex_intro", "fact", "gen", "gen2", "imp"]
