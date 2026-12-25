"""ramified_writer: export step 2 for metamath/pm-ramified.mm, the writer. It turns the derivations that
scripts/pm_mm/ExportRamified.lean reads from the Lean proof terms (one JSON tree per theorem at its types)
into Metamath proofs over the file's base, one citation per node of the tree but for the hypotheses named below:

  - a rule of `PM.QThm` is the `ax-` of the base at the node's type (✱1·1–✱1·6, ✱10·1, ✱10·11, ✱10·12,
    ✱12·1, ✱12·11), with the formulas and variables the term gives as its substitution;
  - a reference to another theorem of `PM` cites that theorem, written earlier in the file;
  - a `PM.QL` lift (a ✱1–✱5 theorem with formulas of ✱10 put in) cites pm.mm's theorem in Part 1;
  - a hypothesis is the theorem's `$e`; a premise ∀ y, … (`bind`) is derived at a variable of its own. A
    hypothesis ∀ y, … that the term applies to other variables than its own (the theorem's free ones) is
    generalized over its own (✱10·11) and instantiated at the others (✱10·1, detached by ✱1·1): several steps
    for one application.

What the tree does not say, the writer supplies, and none of it is a step of the derivation:
  - the names of variables the term leaves to it: a bound variable of a cited statement, or the variable of
    a premise ∀ y, …, which in Metamath must be distinct from what the cited `$d` keep it from (a variable
    of that sort that occurs nowhere else, unless a hypothesis of the theorem is used at it);
  - the judgment steps where Lean's kernel identified two formulas (unfolding a definition, beta, eta, a
    change of bound variable): where a cited statement's hypothesis is not literally the formula provided,
    `conv` derives [ provided =Df expected ] from the rules of Parts 1, 4 and 5 and the step becomes a
    `cv-mp` (a procedure for this file's notation and its binders over individuals and over predicative
    functions of an individual);
  - each theorem's `$d`: the ones Lean's binders give (scripts/pm_mm/RamifiedBase.lean), and the ones the
    proof needs on variables that are not in the statement. A proof that needs a `$d` among the statement's
    variables that Lean's binders do not give is refused: the theorem would be weaker than Lean's.

Each theorem is tried twice: first keeping the names the term prints where the `$d` allow it (fewer judgment
steps), then, if that fails, renaming every abstraction of a citation over a variable of the statement but
one over a predicative function of two individuals, for which the base has no change of variable (a
judgment step that renames a bound variable to one of the statement's would need a `$d` Lean does not give).
Proofs are written compressed, as scripts/pm_mm/pm_mm.py writes pm.mm's.

Nothing here checks a proof or a `$d`: the verifiers do (tests/test_pm_ramified.py). A theorem the writer
cannot write is reported with the reason, never written half.
"""
from mmkit import read_db, Builder, Step, Hyp, MMError, Parser, Tree, match, rpn_of_tree, wrap

__version__ = "0.2.0"

RENAME = {"x": "x0", "y": "y0", "z": "z0", "ph": "ph0"}

# variables that Part 6 declares (sort, token): Lean names the base lacks, and spares the writer may use
EXTRA_VARS = [("wff", "e"), ("wff", "f"), ("wff", "ep"), ("wff", "fp"), ("ab00", "th2")] + [
    ("ind", v) for v in ("m", "n", "o", "d", "g", "l", "va", "vb", "vc", "vd", "ve", "vf")] + [
    ("p1", v) for v in ("m!", "n!", "o!", "h!", "k!", "va!", "vb!", "vc!", "vd!")]
# spare variables in the order the writer takes them, by sort
POOL = {
    "ind": ["v", "u", "t", "i", "j", "k", "m", "n", "o", "d", "g", "l", "va", "vb", "vc", "vd", "ve", "vf",
            "w", "z", "y", "x"],
    "p1": ["w!", "g!", "ps!", "m!", "n!", "o!", "h!", "k!", "va!", "vb!", "vc!", "vd!", "z!", "y!", "x!", "f!",
           "ph!"],
    "p2": ["g!!", "y!!", "x!!", "f!!"],
}
LVL = {"ind": "0", "p1": "1"}
# the two congruence rules (under a quantifier, inside a redex) also exist at p2, where the base has no beta:
# sort -> (suffix of cv-all and cv-red, their frame's x and y)
CONG = {"ind": ("0", "x", "y"), "p1": ("1", "x!", "y!"), "p2": ("-p2", "x!!", "y!!")}

# formula and term building: label -> (the variable names of its frame, by role)
LAM = {"ind": "tlam", "p1": "tlam-p1", "p2": "tlam-p2"}          # ( \ v . p )
LAMV = {"tlam": "x", "tlam-p1": "x!", "tlam-p2": "x!!"}
APP = {"ind": "wap", "p1": "wap-p1", "p2": "wap-p2"}             # ( T v )
APPT = {"wap": "ph", "wap-p1": "ph'", "wap-p2": "ph''"}
APPV = {"wap": "x", "wap-p1": "x!", "wap-p2": "x!!"}
ALL = {"ind": "wall", "p1": "wall-p1", "p2": "wall-p2"}          # ( all T )
ALLT = {"wall": "ph", "wall-p1": "ph'", "wall-p2": "ph''"}
SORT_OF_LAM = {v: k for k, v in LAM.items()}
SORT_OF_APP = {v: k for k, v in APP.items()}
SORT_OF_ALL = {v: k for k, v in ALL.items()}
PROP = {"wn": "cv-neg", "wo": "cv-or", "wi": "cv-imp", "wa": "cv-and", "wb": "cv-iff"}
DEFS = {"wi": "df-imp", "wa": "df-and", "wb": "df-iff", "wex": "df-ex", "wex-p1": "df-ex-p1",
        "wex-p2": "df-ex-p2", "wfimp": "df-fimp", "wfimp-p1": "df-fimp-p1", "wfiff": "df-fiff",
        "wfiff-p1": "df-fiff-p1", "wall2": "df-all2", "wall3": "df-all3", "wex2": "df-ex2", "wex3": "df-ex3",
        "wfimp2": "df-fimp2", "wfiff2": "df-fiff2", "wident": "df-ident",
        "wdesc": "df-desc", "wdescex": "df-descex", "wdesc2": "df-desc2", "wcls": "df-cls", "wmem": "df-mem"}

# the rules of PM.QThm: (label at individuals, at p1) and the frame variable of each formula argument
RULES = {
    "mp": ("ax-mp", None, ["p", "q"]), "taut": ("ax-taut", None, ["p"]), "add": ("ax-add", None, ["p", "q"]),
    "perm": ("ax-perm", None, ["p", "q"]), "assoc": ("ax-assoc", None, ["p", "q", "r"]),
    "sum": ("ax-sum", None, ["p", "q", "r"]),
}
TY_RULES = {
    ("inst", "ind"): ("ax-10.1", ["ph", "y"]), ("inst", "p1"): ("ax-10.1-p1", ["ph'", "y!"]),
    ("gen", "ind"): ("ax-10.11", ["ph"]), ("gen", "p1"): ("ax-10.11-p1", ["ph'"]),
    ("distrib", "ind"): ("ax-10.12", ["p", "ph"]), ("distrib", "p1"): ("ax-10.12-p1", ["p", "ph'"]),
    ("red1", "ind"): ("ax-12.1", ["ph"]), ("red2", "ind,ind"): ("ax-12.11", ["ph2"]),
}
GEN_VAR = {"ax-10.11": "y", "ax-10.11-p1": "y!"}

MAX_DEPTH = 400


class J:
    """A derived judgment [ lhs =Df rhs ] (trees) and its proof."""

    def __init__(self, step, lhs, rhs, refl=False):
        self.step, self.lhs, self.rhs, self.refl = step, lhs, rhs, refl


class Built:
    """A proof fragment already built: (rpn, conclusion tokens)."""

    def __init__(self, rpn, concl):
        self.rpn, self.concl = rpn, concl


class Eng:
    """Formula trees by the database's own syntax axioms, and the judgments between them."""

    def __init__(self, db, avoid=None, reserved=frozenset(), proving=None):
        self.db = db
        self.proving = proving                                    # the theorem proved, which its proof may not cite
        self.vt = dict(db.vartype)
        self.avoid = avoid if avoid is not None else set()       # never a new bound variable (shared, live)
        self.reserved = reserved                                  # the theorem's own variables
        self._fv = {}
        self._toks = {}
        self.depth = 0

    # ---- trees
    def fv(self, lab):
        if lab not in self._fv:
            self._fv[lab] = [m[3] for m in self.db.labels[lab].mand if m[0] == "f"]
        return self._fv[lab]

    def var(self, n):
        return Tree(None, var=n, tc=self.vt[n])

    def mk(self, lab, **kw):
        kids = [kw[n] if isinstance(kw[n], Tree) else self.var(kw[n]) for n in self.fv(lab)]
        return Tree(lab, kids, tc=self.db.labels[lab].toks[0])

    def kid(self, t, n):
        return t.kids[self.fv(t.label).index(n)]

    def kv(self, t, n):
        return self.kid(t, n).var

    def toks(self, t):
        k = id(t)
        hit = self._toks.get(k)
        if hit is None or hit[0] is not t:
            hit = (t, t.toks(self.db))
            self._toks[k] = hit
        return hit[1]

    def S(self, t):
        return " ".join(self.toks(t))

    def eq(self, a, b):
        return self.toks(a) == self.toks(b)

    def vars(self, t):
        return {x for x in self.toks(t) if x in self.vt}

    def occurs(self, v, t):
        return v in self.toks(t)

    def parse(self, s, tc="wff"):
        return Parser(self.db, self.vt).parse(s.split() if isinstance(s, str) else list(s), tc)

    def fresh(self, sort, avoid):
        for n in POOL[sort]:
            if n not in avoid and n not in self.avoid:
                return n
        raise MMError(f"no spare variable of sort {sort} outside {sorted(avoid)}")

    def sort(self, v):
        return self.vt[v]

    # ---- shapes
    def is_lam(self, t):
        return t.label in SORT_OF_LAM

    def lam_parts(self, t):
        return self.kv(t, LAMV[t.label]), self.kid(t, "p")

    def Lam(self, x, p):
        lab = LAM[self.sort(x)]
        return self.mk(lab, **{LAMV[lab]: x, "p": p})

    def App(self, T, x):
        lab = APP[self.sort(x)]
        return self.mk(lab, **{APPT[lab]: T, APPV[lab]: x})

    def All(self, T, s):
        lab = ALL[s]
        return self.mk(lab, **{ALLT[lab]: T})

    def Neg(self, a):
        return self.mk("wn", p=a)

    def Or(self, a, b):
        return self.mk("wo", p=a, q=b)

    def Imp(self, a, b):
        return self.mk("wi", p=a, q=b)

    def And(self, a, b):
        return self.mk("wa", p=a, q=b)

    def normal_term(self, T):
        """A variable or a partial application of variables (no abstraction inside)."""
        if T.var is not None:
            return True
        if T.label == "tap2":
            return self.normal_term(self.kid(T, "ph2"))
        if T.label == "tap3":
            return self.normal_term(self.kid(T, "ph3"))
        return False

    # ---- judgments
    def refl(self, a):
        return J(Step("cv-refl", p=self.S(a)), a, a, refl=True)

    def sym(self, j):
        return j if j.refl else J(Step("cv-sym", [j.step]), j.rhs, j.lhs)

    def trans(self, *js):
        live = [j for j in js if not j.refl]
        if not live:
            return js[0]
        j = live[0]
        for k in live[1:]:
            if not self.eq(j.rhs, k.lhs):
                raise MMError(f"trans: {self.S(j.rhs)} | {self.S(k.lhs)}")
            j = J(Step("cv-trans", [j.step, k.step]), j.lhs, k.rhs)
        return j

    def cong(self, lab, js):
        names = self.fv(lab)
        lhs = self.mk(lab, **{n: j.lhs for n, j in zip(names, js)})
        rhs = self.mk(lab, **{n: j.rhs for n, j in zip(names, js)})
        if all(j.refl for j in js):
            return self.refl(lhs)
        return J(Step(PROP[lab], [j.step for j in js]), lhs, rhs)

    def bound_vars(self, t, out=None):
        """The variables bound in t, in order of their binders."""
        out = [] if out is None else out
        if t.var is not None:
            return out
        if self.is_lam(t) or t.label in ("tlam2", "tlam3"):
            out.append(self.kv(t, LAMV.get(t.label, "x")))
        for k in t.kids:
            self.bound_vars(k, out)
        return out

    def unfold(self, t, hint=None):
        """[ t =Df its definition ] for a defined sign at the head of t; the definition's bound variables
        are taken from `hint` (a formula it is to be compared with) where they can be."""
        lab = DEFS[t.label]
        a = self.db.labels[lab]
        lhs_t = a.toks[2:a.toks.index("=Df")]
        mine = {v for v in self.fv(t.label)}
        sub = {v: self.kid(t, v) for v in mine}
        dummies = [m[3] for m in a.mand if m[0] == "f" and m[3] not in mine]
        used = self.vars(t)
        hints = self.bound_vars(hint) if hint is not None else []
        for d in dummies:
            s = self.sort(d)
            pick = next((c for c in [h for h in hints if self.sort(h) == s] + [d]
                         if c not in used and c not in self.reserved), None)
            if pick is None:
                pick = self.fresh(s, used)
            if pick in hints:
                hints.remove(pick)
            sub[d] = self.var(pick)
            used = used | {pick}
        assert lhs_t == a.toks[2:2 + len(lhs_t)]
        rhs_toks = []
        for x in a.toks[a.toks.index("=Df") + 1:-1]:
            rhs_toks.extend(self.toks(sub[x]) if x in sub else [x])
        rhs = self.parse(rhs_toks)
        return J(Step(lab, **{v: self.S(k) for v, k in sub.items()}), t, rhs)

    def eta(self, T, v, s):
        """[ ( all T ) =Df ( all ( \\ v . ( T v ) ) ) ]"""
        lab = "cv-eta" + LVL[s]
        tv = "ph" if s == "ind" else "ph'"
        xv = "x" if s == "ind" else "x!"
        return J(Step(lab, **{tv: self.S(T), xv: v}), self.All(T, s), self.All(self.Lam(v, self.App(T, v)), s))

    def cv_all(self, j, x):
        s = self.sort(x)
        if j.refl:
            return self.refl(self.All(self.Lam(x, j.lhs), s))
        lv, xv, _ = CONG[s]
        return J(Step("cv-all" + lv, [j.step], **{xv: x}), self.All(self.Lam(x, j.lhs), s),
                 self.All(self.Lam(x, j.rhs), s))

    def cbv(self, x, p, y):
        """[ ( all ( \\ x . p ) ) =Df ( all ( \\ y . p[y/x] ) ) ]"""
        s = self.sort(x)
        jb = self.beta(x, y, p)
        xv, yv = ("x", "y") if s == "ind" else ("x!", "y!")
        return J(Step("cv-cbv" + LVL[s], [jb.step], **{xv: x, yv: y}), self.All(self.Lam(x, p), s),
                 self.All(self.Lam(y, jb.rhs), s))

    def red(self, j, x, y):
        """[ ( ( \\ x . p ) y ) =Df ( ( \\ x . q ) y ) ] from [ p =Df q ]"""
        lv, xv, yv = CONG[self.sort(x)]
        return J(Step("cv-red" + lv, [j.step], **{xv: x, yv: y}), self.App(self.Lam(x, j.lhs), y),
                 self.App(self.Lam(x, j.rhs), y))

    def head(self, p, xb=None, hint=None, avoid=()):
        """One reduction at the head of p, or None: a redex; a curried redex; under a quantifier a term that
        is not an abstraction (eta), when it is not a variable or a partial application of variables, or
        when xb occurs in it; and, when xb is given, a defined sign (unfolded so that beta can pass it)."""
        if p.var is not None:
            return None
        lab = p.label
        if lab in SORT_OF_APP:
            T, a = self.kid(p, APPT[lab]), self.kv(p, APPV[lab])
            if self.is_lam(T):
                x, q = self.lam_parts(T)
                return self.beta(x, a, q)
            if lab == "wap" and T.label == "tap2":
                P, b = self.kid(T, "ph2"), self.kv(T, "x")
                if P.label == "tlam2":
                    x1, A1 = self.kv(P, "x"), self.kid(P, "ph")
                    if A1.label != "tlam":
                        raise MMError(f"no rule for the redex {self.S(p)}")
                    y1, q = self.lam_parts(A1)
                    if y1 == x1 or y1 == b:
                        raise MMError(f"cv-bl2 would capture: {self.S(p)}")
                    rhs = self.App(self.Lam(y1, self.App(self.Lam(x1, q), b)), a)
                    return J(Step("cv-bl2", x=x1, y=y1, z=b, w=a, p=self.S(q)), p, rhs)
                if P.label == "tap3":
                    R, c = self.kid(P, "ph3"), self.kv(P, "x")
                    if R.label == "tlam3":
                        x1, P2 = self.kv(R, "x"), self.kid(R, "ph2")
                        if P2.label != "tlam2" or self.kid(P2, "ph").label != "tlam":
                            raise MMError(f"no rule for the redex {self.S(p)}")
                        x2, A2 = self.kv(P2, "x"), self.kid(P2, "ph")
                        x3, q = self.lam_parts(A2)
                        if len({x1, x2, x3}) < 3 or c in (x2, x3):
                            raise MMError(f"cv-bl3 would capture: {self.S(p)}")
                        rhs = self.App(self.mk("tap2", ph2=self.mk("tlam2", x=x2, ph=self.Lam(x3, self.App(
                            self.Lam(x1, q), c))), x=b), a)
                        return J(Step("cv-bl3", x=x1, y=x2, z=x3, u=c, v=b, w=a, p=self.S(q)), p, rhs)
            return None
        if lab in SORT_OF_ALL:
            s = SORT_OF_ALL[lab]
            T = self.kid(p, ALLT[lab])
            if T.var is not None or self.is_lam(T) or s not in LVL:
                return None
            if not self.normal_term(T) or (xb is not None and self.occurs(xb, T)):
                v = self.fresh(s, self.vars(T) | ({xb} if xb else set()) | set(avoid))
                return self.eta(T, v, s)
            return None
        if xb is not None and lab in DEFS and lab not in ("wi", "wa", "wb"):
            return self.unfold(p, hint)
        return None

    def beta(self, x, y, p):
        """[ ( ( \\ x . p ) y ) =Df p[y/x] ], reducing inside p where x occurs."""
        self.depth += 1
        try:
            if self.depth > MAX_DEPTH:
                raise MMError("beta: too deep")
            return self._beta(x, y, p)
        finally:
            self.depth -= 1

    def _beta(self, x, y, p):
        s = self.sort(x)
        if s not in LVL:
            raise MMError(f"beta: no rules for an abstraction over sort {s} (x = {x})")
        lv = LVL[s]
        xv, yv = ("x", "y") if s == "ind" else ("x!", "y!")
        XY = {xv: x, yv: y}
        red = self.App(self.Lam(x, p), y)
        if x == y:
            return J(Step("cv-beta" + lv, **{xv: x, "p": self.S(p)}), red, p)
        if not self.occurs(x, p):
            return J(Step("cv-bvac" + lv, p=self.S(p), **XY), red, p)
        if p.label == "wident" and s == "ind":
            a, b = self.kv(p, "x"), self.kv(p, "y")
            rule, z = ("bt-ident-l", b) if a == x else ("bt-ident-r", a)
            if a != b and rule in self.db.labels and rule != self.proving:      # derived, in ramified_star13_20.py
                rhs = self.mk("wident", x=y if a == x else a, y=y if b == x else b)
                return J(Step(rule, z=z, **XY), red, rhs)
        h = self.head(p, xb=x, avoid={y})
        if h is not None:
            return self.trans(self.red(h, x, y), self.beta(x, y, h.rhs))
        lab = p.label
        if lab == "wn":
            a = self.kid(p, "p")
            j0 = J(Step("cv-bneg" + lv, p=self.S(a), **XY), red, self.Neg(self.App(self.Lam(x, a), y)))
            return self.trans(j0, self.cong("wn", [self.beta(x, y, a)]))
        if lab in ("wo", "wi", "wa", "wb"):
            a, b = self.kid(p, "p"), self.kid(p, "q")
            rule = {"wo": "cv-bor", "wi": "bt-imp", "wa": "bt-and", "wb": "bt-iff"}[lab] + lv
            mid = self.mk(lab, p=self.App(self.Lam(x, a), y), q=self.App(self.Lam(x, b), y))
            j0 = J(Step(rule, p=self.S(a), q=self.S(b), **XY), red, mid)
            return self.trans(j0, self.cong(lab, [self.beta(x, y, a), self.beta(x, y, b)]))
        if lab == "wapp1":
            f, z = self.kv(p, "f!"), self.kv(p, "x")
            if s == "ind" and z == x:
                return J(Step("cv-bapp0", x=x, y=y, **{"f!": f}), red, self.mk("wapp1", **{"f!": f, "x": y}))
            if s == "p1" and f == x:
                return J(Step("cv-bapp1", z=z, **XY), red, self.mk("wapp1", **{"f!": y, "x": z}))
            raise MMError(f"beta: no rule for {self.S(p)}")
        if lab == "wapp2" and s == "ind":
            f, a, b = self.kv(p, "f!!"), self.kv(p, "x"), self.kv(p, "y")
            if a == b:                      # derived, in metamath/pm-ramified-compr.mm only
                if "bt-both" not in self.db.labels:
                    raise MMError(f"beta: no rule for {self.S(p)}, where both arguments are the variable put in")
                return J(Step("bt-both", **{"f!!": f}, **XY), red, self.mk("wapp2", **{"f!!": f, "x": y, "y": y}))
            rule, z = ("cv-bapp2a", b) if a == x else ("cv-bapp2b", a)
            rhs = self.mk("wapp2", **{"f!!": f, "x": y if a == x else a, "y": y if b == x else b})
            return J(Step(rule, z=z, **{"f!!": f}, **XY), red, rhs)
        if lab == "wap-p1" and s == "p1":
            T = self.kid(p, "ph'")
            if T.var is not None and self.kv(p, "x!") == x:
                return J(Step("cv-bap1", **{"ph'": T.var}, **XY), red, self.App(T, y))
            raise MMError(f"beta: no rule for {self.S(p)}")
        if lab == "wap" and s == "ind":
            T, a = self.kid(p, "ph"), self.kv(p, "x")
            if T.var is not None:
                return J(Step("cv-bap0", x=x, y=y, ph=T.var), red, self.App(T, y))
            if T.label == "tap2":
                P, b = self.kid(T, "ph2"), self.kv(T, "x")
                if P.label == "tap3" and self.kv(P, "x") == x:
                    R = self.kid(P, "ph3")
                    if R.var is None:
                        raise MMError(f"beta: {self.S(p)}")
                    rule = {(False, False): "cv-bap3a", (True, False): "cv-bap3b",
                            (False, True): "cv-bap3c", (True, True): "cv-bap3d"}[(b == x, a == x)]
                    sub = {"x": x, "z": y, "ph3": R.var}
                    if b != x:
                        sub["y"] = b
                    if a != x:
                        sub["w"] = a
                    rhs = self.App(self.mk("tap2", ph2=self.mk("tap3", ph3=R, x=y), x=y if b == x else b),
                                   y if a == x else a)
                    return J(Step(rule, **sub), red, rhs)
                if self.normal_term(P) and not self.occurs(x, P):
                    if b == x and a != x:
                        return J(Step("cv-bap2a", x=x, y=a, z=y, ph2=self.S(P)), red,
                                 self.App(self.mk("tap2", ph2=P, x=y), a))
                    if b == x and a == x:
                        return J(Step("cv-bap2b", x=x, z=y, ph2=self.S(P)), red,
                                 self.App(self.mk("tap2", ph2=P, x=y), y))
                    if a == x:
                        return J(Step("cv-bap0", x=x, y=y, ph=self.S(T)), red, self.App(T, y))
            raise MMError(f"beta: no rule for {self.S(p)}")
        if lab in SORT_OF_ALL:
            t = SORT_OF_ALL[lab]
            T = self.kid(p, ALLT[lab])
            if self.is_lam(T):
                z, q = self.lam_parts(T)
                if t == s:
                    if z == x:
                        return J(Step("cv-bsh" + lv, p=self.S(q), **XY), red, p)
                    if z == y:
                        nz = self.fresh(s, self.vars(q) | {x, y})
                        jc = self.cbv(z, q, nz)
                        return self.trans(self.red(jc, x, y), self.beta(x, y, jc.rhs))
                    zv = "z" if s == "ind" else "z!"
                    rule = "cv-ball00" if s == "ind" else "cv-ball11"
                else:
                    if t not in LVL:
                        raise MMError(f"beta: no rule for a quantifier of sort {t} inside {self.S(red)}")
                    zv = "z!" if s == "ind" else "z"
                    rule = "cv-ball01" if s == "ind" else "cv-ball10"
                j0 = J(Step(rule, p=self.S(q), **{zv: z}, **XY), red, self.All(self.Lam(z, self.App(self.Lam(x, q), y)), t))
                return self.trans(j0, self.cv_all(self.beta(x, y, q), z))
        raise MMError(f"beta: no rule for {self.S(p)}")

    def conv(self, A, B):
        self.depth += 1
        try:
            if self.depth > MAX_DEPTH:
                raise MMError("conv: too deep")
            return self._conv(A, B)
        finally:
            self.depth -= 1

    def _conv(self, A, B):
        if self.eq(A, B):
            return self.refl(A)
        la, lb = A.label, B.label
        if la is not None and la == lb and la in PROP:
            return self.cong(la, [self.conv(a, b) for a, b in zip(A.kids, B.kids)])
        if la is not None and la == lb and la in SORT_OF_ALL and SORT_OF_ALL[la] not in LVL:
            # p2: congruence only, for two abstractions over the same variable (no change of bound variable)
            TA, TB = self.kid(A, ALLT[la]), self.kid(B, ALLT[lb])
            if self.is_lam(TA) and self.is_lam(TB) and self.lam_parts(TA)[0] == self.lam_parts(TB)[0]:
                return self.cv_all(self.conv(self.lam_parts(TA)[1], self.lam_parts(TB)[1]), self.lam_parts(TA)[0])
        if la is not None and la == lb and la in SORT_OF_ALL and SORT_OF_ALL[la] in LVL:
            s = SORT_OF_ALL[la]
            TA, TB = self.kid(A, ALLT[la]), self.kid(B, ALLT[lb])
            lamA, lamB = self.is_lam(TA), self.is_lam(TB)
            if lamA and lamB:
                xa, pa = self.lam_parts(TA)
                xb, pb = self.lam_parts(TB)
                if xa == xb:
                    return self.cv_all(self.conv(pa, pb), xa)
                if not self.occurs(xa, pb):
                    jb = self.cbv(xb, pb, xa)
                    return self.trans(self.conv(A, jb.rhs), self.sym(jb))
                if not self.occurs(xb, pa):
                    ja = self.cbv(xa, pa, xb)
                    return self.trans(ja, self.conv(ja.rhs, B))
                v = self.fresh(s, self.vars(A) | self.vars(B))
                ja, jb = self.cbv(xa, pa, v), self.cbv(xb, pb, v)
                return self.trans(ja, self.conv(ja.rhs, jb.rhs), self.sym(jb))
            if lamA and self.normal_term(TB):
                xa = self.lam_parts(TA)[0]
                v = xa if not self.occurs(xa, TB) else self.fresh(s, self.vars(A) | self.vars(B))
                jb = self.eta(TB, v, s)
                return self.trans(self.conv(A, jb.rhs), self.sym(jb))
            if lamB and self.normal_term(TA):
                xb = self.lam_parts(TB)[0]
                v = xb if not self.occurs(xb, TA) else self.fresh(s, self.vars(A) | self.vars(B))
                ja = self.eta(TA, v, s)
                return self.trans(ja, self.conv(ja.rhs, B))
        if la is not None and la == lb and la in SORT_OF_APP:
            TA, TB = self.kid(A, APPT[la]), self.kid(B, APPT[lb])
            if (self.is_lam(TA) and self.is_lam(TB) and self.lam_parts(TA)[0] == self.lam_parts(TB)[0]
                    and self.kv(A, APPV[la]) == self.kv(B, APPV[lb])):
                return self.red(self.conv(self.lam_parts(TA)[1], self.lam_parts(TB)[1]), self.lam_parts(TA)[0],
                                self.kv(A, APPV[la]))
        ha = self.head(A, hint=B)
        if ha is not None:
            return self.trans(ha, self.conv(ha.rhs, B))
        hb = self.head(B, hint=A)
        if hb is not None:
            return self.trans(self.conv(A, hb.rhs), self.sym(hb))
        if la in DEFS and (la != lb or la not in PROP):
            j = self.unfold(A, hint=B)
            return self.trans(j, self.conv(j.rhs, B))
        if lb in DEFS and (la != lb or lb not in PROP):
            j = self.unfold(B, hint=A)
            return self.trans(self.conv(A, j.rhs), self.sym(j))
        raise MMError(f"conv: no rule for\n  {self.S(A)}\n  {self.S(B)}")


# ------------------------------------------------------------------------------------------------
# a builder that inserts conversions and collects the $d a proof needs
# ------------------------------------------------------------------------------------------------
class CBuilder(Builder):
    def __init__(self, db, hyps, eng):
        super().__init__(db, hyps)
        self.eng, self.dv, self.bad, self.used = eng, set(), [], set()

    def vars_in(self, tree):
        return {x for x in tree.toks(self.db) if x in self.db.vartype}

    def build(self, node):
        if isinstance(node, Built):
            return node.rpn, node.concl
        if isinstance(node, Hyp):
            return [node.label], self.hyps[node.label]
        a = self.db.labels.get(node.label)
        if a is None or not hasattr(a, "mand"):
            raise MMError(f"{node.label} is not an assertion")
        self.used.add(node.label)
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
        pairs = list(zip(a.essentials, kid))
        trees = []
        for m, (rpn_k, ctoks) in pairs:
            tc = "wff" if m[2][0] == "|-" else m[2][0]
            trees.append((fparser.parse(m[2][1:], tc), self.parse(ctoks[1:], tc), m[2][0] == ctoks[0]))
        best = None
        for order in (range(len(pairs)), range(len(pairs) - 1, -1, -1)):
            trial, ok = dict(sub), set()
            for i in order:
                t2 = dict(trial)
                if trees[i][2] and match(trees[i][0], trees[i][1], t2, self.db):
                    trial = t2
                    ok.add(i)
            if all({x for x in pairs[i][0][2] if x in ftypes} <= set(trial) for i in range(len(pairs)) if i not in ok):
                best = (trial, ok)
                break
        if best is None:
            raise MMError(f"{node.label}: the variables of a hypothesis that needs a conversion are not given\n"
                          + "\n".join(f"  pattern {' '.join(m[2])}\n  given   {' '.join(c)}" for m, (_, c) in pairs))
        sub, ok = best
        done = []
        for i, (m, (rpn_k, ctoks)) in enumerate(pairs):
            ptoks = m[2]
            if i in ok:
                done.append((rpn_k, ctoks))
                continue
            etoks = []
            for x in ptoks:
                etoks.extend(sub[x].toks(self.db) if x in sub else [x])
            j = self.eng.conv(trees[i][1], self.parse(etoks[1:], "wff"))
            jr, jc = self.build(j.step)
            if jc != ["|-", "["] + ctoks[1:] + ["=Df"] + etoks[1:] + ["]"]:
                raise MMError(f"{node.label}: the conversion proves {' '.join(jc)}")
            done.append(self.build(Step("cv-mp", [Built(rpn_k, ctoks), Built(jr, jc)])))
        for pair in a.dvs:
            v1, v2 = tuple(pair)
            for p in self.vars_in(sub[v1]):
                for q in self.vars_in(sub[v2]):
                    if p == q:
                        self.bad.append((node.label, p))
                    else:
                        self.dv.add(frozenset((p, q)))
        rpn = []
        kids = iter(done)
        for m in a.mand:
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


# ------------------------------------------------------------------------------------------------
# from the reader's trees to citations
# ------------------------------------------------------------------------------------------------
def all_tokens(obj, out=None):
    out = set() if out is None else out
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("name", "label", "rule", "ref", "ql", "binder", "types", "ty", "inlined", "sort"):
                continue
            all_tokens(v, out)
    elif isinstance(obj, list):
        for v in obj:
            all_tokens(v, out)
    elif isinstance(obj, str):
        out.update(obj.split())
    return out


class ThmWriter:
    """One theorem: its tree (the reader's JSON) to a Step tree; `fresh_binds` names every premise's
    variable afresh, except where a hypothesis of the theorem is used at it."""

    def __init__(self, db, thm, known, policy):
        self.db, self.thm, self.known, self.policy = db, thm, known, policy
        self.taken = all_tokens(thm) | {v for v in RENAME.values()}
        self.reserved = set(all_tokens({"c": thm["concl"], "h": [h["f"] for h in thm["hyps"]]}))
        self.eng = Eng(db, avoid=self.taken, reserved=self.reserved)
        self.hlabel = [f"{thm['label']}.{i + 1}" for i in range(len(thm["hyps"]))]

    # ---- formulas
    def tree(self, s, tc):
        return self.eng.parse(s, tc)

    def rename_free(self, t, env):
        if not env:
            return t
        if t.var is not None:
            return self.eng.var(env[t.var]) if t.var in env else t
        if self.eng.is_lam(t) or t.label in ("tlam2", "tlam3"):
            b = self.eng.kv(t, LAMV.get(t.label, "x"))
            if b in env:
                env = {k: v for k, v in env.items() if k != b}
        return Tree(t.label, [self.rename_free(k, env) for k in t.kids], tc=t.tc)

    def alpha(self, t, clash):
        """t with every abstraction whose variable is in `clash` renamed to a variable used nowhere."""
        if t.var is not None:
            return t
        kids = [self.alpha(k, clash) for k in t.kids]
        t = Tree(t.label, kids, tc=t.tc)
        if self.eng.is_lam(t) or t.label in ("tlam2", "tlam3"):
            bn = LAMV.get(t.label, "x")
            b = self.eng.kv(t, bn)
            if b in clash:
                avoid = set(clash) | set(self.eng.toks(t)) | self.reserved
                nb = next((c for c in POOL[self.eng.sort(b)] if c not in avoid), None)
                if nb is None:
                    raise MMError(f"no spare variable of sort {self.eng.sort(b)} to rename {b}")
                body_n = "p" if self.eng.is_lam(t) else ("ph" if t.label == "tlam2" else "ph2")
                body = self.rename_free(self.eng.kid(t, body_n), {b: nb})
                t = self.eng.mk(t.label, **{bn: nb, body_n: body})
        return t

    def new_var(self, sort, avoid=()):
        for n in POOL[sort]:
            if n not in self.taken and n not in avoid:
                self.taken.add(n)
                return n
        raise MMError(f"no spare variable of sort {sort}")

    def fml(self, s, env, tc="wff"):
        return self.rename_free(self.tree(s, tc), env)

    # ---- nodes
    def node(self, n, env):
        if "rule" in n:
            return self.rule(n, env)
        if "ref" in n:
            return self.ref(n, env)
        if "ql" in n:
            return self.ql(n, env)
        if "hyp" in n:
            return self.hyp(n, env)
        raise MMError(f"a node the writer does not read: {list(n)}")

    def hyp(self, n, env):
        """A hypothesis of the theorem; one of the form ∀ y, … used at other variables than its own is
        generalized over its own (✱10·11, innermost first) and instantiated at the others (✱10·1), which is
        what applying it to them is in Lean."""
        h = self.thm["hyps"][n["hyp"]]
        at = [env.get(a, a) for a in n["at"]]
        hb = h.get("bind", [])
        step = Hyp(self.hlabel[n["hyp"]])
        if at == hb:
            return step
        e = self.eng
        F = e.parse(h["f"])
        for b in reversed(hb):
            srt = e.sort(b)
            if srt not in LVL:
                raise MMError(f"the hypothesis {h['binder']} is used at other variables, over sort {srt}")
            u = self.new_var(srt)
            T = self.alpha(e.Lam(u, self.rename_free(F, {b: u})), {b})
            lab = "ax-10.11" if srt == "ind" else "ax-10.11-p1"
            step = Step(lab, [step], **{"ph" if srt == "ind" else "ph'": e.S(T), "y" if srt == "ind" else "y!": b})
            F = e.All(T, srt)
        for a in at:
            srt = e.sort(a)
            T = e.kid(F, ALLT[ALL[srt]])
            u, body = e.lam_parts(T)
            lab = "ax-10.1" if srt == "ind" else "ax-10.1-p1"
            inst = Step(lab, **{"ph" if srt == "ind" else "ph'": e.S(T), "y" if srt == "ind" else "y!": a})
            step = Step("ax-mp", [step, inst], p=e.S(F), q=e.S(e.App(T, a)))
            F = e.beta(u, a, body).rhs
        return step

    def premise(self, d, env, want=None):
        """A premise ∀ y, …: its variables named (`want`, a hypothesis's own, or new), then its tree."""
        names = []
        env = dict(env)
        for i, b in enumerate(d["bind"]):
            keep = self.hyp_use(d["of"], b)
            sort = self.db.vartype[b]
            if keep is not None and self.policy == "keep":
                nb = keep
            else:
                nb = self.new_var(sort)
            env[b] = nb
            names.append(nb)
        return names, self.node(d["of"], env)

    def hyp_use(self, n, b):
        """The variable of a hypothesis of the theorem that is used at b in n (the first such), or None."""
        if isinstance(n, dict):
            if "hyp" in n and b in n["at"]:
                h = self.thm["hyps"][n["hyp"]]
                return h["bind"][n["at"].index(b)] if "bind" in h else None
            if "bind" in n and b in n["bind"]:
                return None
            for v in n.values():
                r = self.hyp_use(v, b)
                if r is not None:
                    return r
        elif isinstance(n, list):
            for v in n:
                r = self.hyp_use(v, b)
                if r is not None:
                    return r
        return None

    def cite(self, label, subst, hyps, binding):
        """Step for `label` with `subst` (frame variable -> tree) for the given variables; every other frame
        variable (`binding`, bound in the statement) gets its own name where nothing in the substitution
        mentions it, a new one otherwise; abstractions in the substitution whose variable is one of those are
        renamed."""
        a = self.db.labels[label]
        fr = a.variables()
        chosen = {}
        free_in = set()
        for t in subst.values():
            free_in |= self.free_vars(t)
        for v in fr:
            if v in subst or v in binding:
                continue
            if (self.policy == "keep" or fr[v] == "p2") and v not in free_in and v not in binding.values() and v not in chosen.values():
                chosen[v] = v
            else:
                chosen[v] = self.new_var(fr[v], free_in | set(binding.values()))
        names = set(chosen.values()) | set(binding.values())
        if self.policy == "fresh":            # no abstraction of a citation over a variable of the statement
            names |= {v for v in self.reserved if self.db.vartype.get(v) != "p2"}    # no rule renames at p2
        subst = {v: self.alpha(t, names) for v, t in subst.items()}
        full = {v: self.eng.S(t) for v, t in subst.items()}
        full.update(chosen)
        full.update(binding)
        return Step(label, hyps, **full)

    def free_vars(self, t, bound=frozenset()):
        if t.var is not None:
            return set() if t.var in bound else {t.var}
        if self.eng.is_lam(t) or t.label in ("tlam2", "tlam3"):
            bound = bound | {self.eng.kv(t, LAMV.get(t.label, "x"))}
        out = set()
        for k in t.kids:
            out |= self.free_vars(k, bound)
        return out

    def rule(self, n, env):
        r = n["rule"]
        if r in RULES:
            label, _, vs = RULES[r]
            subst = {v: self.fml(f, env) for v, f in zip(vs, n["f"])}
            hyps = [self.node(d, env) for d in n.get("d", [])]
            return self.cite(label, subst, hyps, {})
        ty = n["ty"] if isinstance(n["ty"], str) else ",".join(n["ty"])
        if (r, ty) not in TY_RULES:
            raise MMError(f"no rule of the base for {r} at {ty}")
        label, vs = TY_RULES[(r, ty)]
        fr = self.db.labels[label].variables()
        subst = {v: self.fml(f, env, fr[v]) for v, f in zip(vs, n["f"])}
        if r == "gen":
            names, sub = self.premise(n["d"][0], env)
            return self.cite(label, subst, [sub], {GEN_VAR[label]: names[0]})
        return self.cite(label, subst, [], {})

    def ref(self, n, env):
        lab = n["ref"]
        if lab not in self.known:
            raise MMError(f"cites {lab}, which is not written")
        other = self.known[lab]
        tok = {b["name"]: b["token"] for b in other["binders"]}
        fr = self.db.labels[lab].variables()
        subst = {}
        for a in n["args"]:
            v = tok[a["binder"]]
            if v in fr:                      # a binder the statement does not mention has no frame variable
                subst[v] = self.fml(a["f"], env, fr[v])
        hyps, binding = [], {}
        ds = list(n["d"])
        for h in other["hyps"]:
            d = ds.pop(0)
            if "bind" in h:
                names, sub = self.premise(d, env)
                for hv, nv in zip(h["bind"], names):
                    binding[hv] = nv
                hyps.append(sub)
            else:
                hyps.append(self.node(d, env))
        return self.cite(lab, subst, hyps, binding)

    def ql(self, n, env):
        lab = n["ql"]
        if lab not in self.db.labels:
            raise MMError(f"cites {lab}, which Part 1 lacks")
        subst = {RENAME.get(a["binder"], a["binder"]): self.fml(a["f"], env) for a in n["f"]}
        return self.cite(lab, subst, [], {})


def write_theorem(db_text, thm, known, lean_dv, policies=("keep", "fresh"), cross_sorts=False):
    """(block text, stats) for one theorem (the reader's tree `thm`), built on the database so far, whose
    theorems written earlier are `known` (label -> tree); `lean_dv` are the `$d` pairs Lean's binders give
    (RamifiedBase.lean). With `cross_sorts`, the theorem may have a `$d` more between two of its variables of two
    different atomic sorts (`cross_sort`), which its proof needs. MMError if it cannot be written."""
    label = thm["label"]
    stmt = "|- " + thm["concl"]
    hyps = []
    for i, h in enumerate(thm["hyps"]):
        hyps.append((f"{label}.{i + 1}", "|- " + h["f"]))
    errors = []
    for policy in policies:
        try:
            return _write(db_text, thm, known, lean_dv, policy, stmt, hyps, cross_sorts)
        except MMError as e:
            errors.append(f"{policy}: {e}")
    raise MMError(" | ".join(errors))


def cross_sort(pair, vartype):
    """Whether the `$d` pair is of two variables of different atomic sorts, an individual and a predicative
    function, say: no two of these can ever be the same or contain each other, since only variables are of
    those sorts, so the condition is met by every substitution."""
    sorts = {vartype[v] for v in pair}
    return len(sorts) == 2 and sorts <= set(POOL)


def _write(db_text, thm, known, lean_dv, policy, stmt, hyps, cross_sorts=False):
    label = thm["label"]
    block = ["${"] + [f"  {hl} $e {hs} $." for hl, hs in hyps] + [f"  {label} $p {stmt} $= ? $.", "$}"]
    db = read_db(db_text + "\n".join(block) + "\n")
    w = ThmWriter(db, thm, known, policy)
    b = CBuilder(db, {hl: hs.split() for hl, hs in hyps}, w.eng)
    rpn, concl = b.build(w.node(thm["proof"], {}))
    if concl != stmt.split():
        j = w.eng.conv(w.eng.parse(concl[1:]), w.eng.parse(stmt.split()[1:]))
        rpn, concl = b.build(Step("cv-mp", [Built(rpn, concl), j.step]))
    if concl != stmt.split():
        raise MMError(f"proves {' '.join(concl)}")
    if b.bad:
        raise MMError(f"a $d of a variable with itself: {sorted(set(b.bad))}")
    mand = {t for t in stmt.split() + [x for _, hs in hyps for x in hs.split()] if t in db.vartype}
    lean = {frozenset(p) for p in lean_dv}
    extra = sorted(tuple(sorted(p)) for p in b.dv if p <= mand and p not in lean
                   and not (cross_sorts and cross_sort(p, db.vartype)))
    if extra:
        raise MMError(f"the proof needs $d {extra} among the statement's variables, which Lean's binders do not give")
    dvs = sorted({tuple(sorted(p)) for p in b.dv | lean})
    out = ["${"]
    for a_, b_ in dvs:
        out.append(f"  $d {a_} {b_} $.")
    for hl, hs in hyps:
        out.append(f"  {hl} $e {hs} $.")
    mandatory = [m[1] for m in db.labels[label].mand]
    out.append(f"  {label} $p {stmt} $=\n" + compressed_text(rpn, db, mandatory) + " $.")
    out.append("$}")
    needed = {tuple(sorted(p)) for p in b.dv}
    stats = {"steps": len(rpn), "dvs": len(dvs), "policy": policy,
             "unneeded_dv": sorted(tuple(sorted(p)) for p in lean if tuple(sorted(p)) not in needed)}
    return "\n".join(out) + "\n", stats


# ------------------------------------------------------------------------------------------------
# compressed proofs, as scripts/pm_mm/pm_mm.py writes pm.mm's (`encode_num`, `compress`)
# ------------------------------------------------------------------------------------------------
def encode_num(n):
    """Metamath's compressed-proof number (1-based): A–T for the last digit, U–Y above it."""
    n -= 1
    s = chr(ord("A") + n % 20)
    n //= 20
    while n > 0:
        n -= 1
        s = chr(ord("U") + n % 5) + s
        n //= 5
    return s


def compress(rpn, db, mandatory):
    """(labels, letters) of the compressed form of the normal proof `rpn`, whose theorem's mandatory
    hypotheses are `mandatory` in order; a step used twice or more is saved (Z) once."""
    arity = {}
    for lab in set(rpn):
        a = db.labels[lab]
        arity[lab] = len(a.mand) if hasattr(a, "mand") else 0
    intern, label_of, kids_of, stack = {}, [], [], []
    for lab in rpn:
        n = arity[lab]
        kids = tuple(stack[len(stack) - n:]) if n else ()
        if n:
            del stack[len(stack) - n:]
        key = (lab, kids)
        if key not in intern:
            intern[key] = len(label_of)
            label_of.append(lab)
            kids_of.append(kids)
        stack.append(intern[key])
    if len(stack) != 1:
        raise MMError(f"a proof that leaves {len(stack)} steps on the stack")
    root = stack[0]
    count = [0] * len(label_of)
    todo = [root]
    while todo:
        k = todo.pop()
        count[k] += 1
        if count[k] == 1:
            todo.extend(kids_of[k])
    labels, seen = [], set()
    order_ = []
    todo = [(root, False)]
    while todo:                                   # post-order, iteratively
        k, done = todo.pop()
        if done:
            order_.append(k)
            continue
        if k in seen:
            continue
        seen.add(k)
        todo.append((k, True))
        for c in reversed(kids_of[k]):
            todo.append((c, False))
    for k in order_:
        lab = label_of[k]
        if lab not in mandatory and lab not in labels:
            labels.append(lab)
    number = {lab: i + 1 for i, lab in enumerate(mandatory)}
    for i, lab in enumerate(labels):
        number[lab] = len(mandatory) + i + 1
    saved, out = {}, []
    todo = [(root, False)]
    while todo:
        k, done = todo.pop()
        if done:
            out.append(encode_num(number[label_of[k]]))
            if kids_of[k] and count[k] > 1:
                out.append("Z")
                saved[k] = len(mandatory) + len(labels) + len(saved) + 1
            continue
        if k in saved:
            out.append(encode_num(saved[k]))
            continue
        todo.append((k, True))
        for c in reversed(kids_of[k]):
            todo.append((c, False))
    return labels, "".join(out)


def compressed_text(rpn, db, mandatory, width=96, indent="    "):
    labels, letters = compress(rpn, db, mandatory)
    head = wrap(["("] + labels + [")"])
    body = "\n".join(indent + letters[i:i + width] for i in range(0, len(letters), width))
    return head + "\n" + body


def order(theorems):
    """The theorems in an order where each comes after every theorem it cites."""
    by = {t["label"]: t for t in theorems}
    out, seen = [], set()

    def refs(n, acc):
        if isinstance(n, dict):
            if "ref" in n:
                acc.add(n["ref"])
            for v in n.values():
                refs(v, acc)
        elif isinstance(n, list):
            for v in n:
                refs(v, acc)
        return acc

    def visit(lab, stack):
        if lab in seen:
            return
        if lab in stack:
            raise MMError(f"a cycle of references through {lab}")
        for r in sorted(refs(by[lab]["proof"], set())):
            if r in by:
                visit(r, stack | {lab})
        seen.add(lab)
        out.append(by[lab])
    for t in theorems:
        visit(t["label"], frozenset())
    return out
