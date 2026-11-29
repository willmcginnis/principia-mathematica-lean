# pm.mm: ✱1–✱5 in Metamath, exported from the Lean derivations

`metamath/pm.mm` is a Metamath database of Principia Mathematica's propositional calculus (✱1–✱5,
Vol. I, 1910): PM's own primitive propositions, rule and definitions, and no `set.mm`. Each of its
theorems is written mechanically from the Lean proof term of the theorem of the same name, so a Metamath
verifier, a program that shares nothing with Lean, checks the same derivations again. It is step (a) of
the ramified lane of `proof-checking-across-foundations` (its lane P, item mm-1 of this repository's
roadmap); that project owns the Metamath harness and the independent audit, this one the database and the
exporter. The generated index is [PM_MM_INDEX.md](PM_MM_INDEX.md) (and `data/pm_mm_index.json`).

## Status

The subject is the first subject of `proof-checking-across-foundations`, so that the two lanes compare
theorem for theorem: the 195 ✱1–✱5 theorems at 6b95af9 whose closure avoids `PM.Pf.hy`
(`data/pm_mm_roots.txt`, a copy of its `subjects/star1-5-pin-6b95af9/star1-5-no-hy-195.txt`).
**193 of the 195** are exported, and their proofs cite nothing outside the list: 193 theorems in all, 171
of them PM propositions (✱2·73–✱2·77 twice: `t2_73 …` of PM/Replay2.lean and `pm2_73 …` of
PM/Derived.lean) and 22 derived rules of PM/Derived.lean, which have no PM number. Not exported:
`PM.Pf.dist` and `PM.Pf.self_ctx`, schemas over a list of hypotheses `Γ : List F`, which no single
Metamath statement expresses; no exported proof uses them (one that used them at a list written out would
get them inlined). All six verifiers of set.mm's CI accept the database and reject a copy with one step
of a proof altered; metamath.exe and metamath-knife find, for every theorem, the axioms the index lists.

The derivations are those of this branch's sources (public main e17bcd9), not of 6b95af9: the statements
of all 193 are the same at both, and 20 proofs differ (commit 1b3c4e6 rewrote them to follow PM's lines):
t2_08, t2_32, t2_38, t2_521, t2_56, t2_68, t3_27, t3_31, t4_1, t4_13, t4_21, t4_25, t4_3, t4_31, t4_33,
t4_64, t4_8, t4_81, t5_25, t5_4 (measured 2026-11-29 by running the exporter on a `git archive` of
6b95af9 and comparing the trees; that database, not committed, is also accepted by all six).

## Reproduce

```
python3 scripts/pm_mm/pm_mm.py            # lake build, export, write the three outputs
python3 scripts/pm_mm/pm_mm.py --check    # the same in memory; exit 1 if a committed output differs
```

Both run `lake build` of the six modules the exporter imports (`PM.Basic`, `PM.Statements`, `PM.Replay`,
`PM.Derived`, `PM.Replay2`, `PM.Complete`), then `lake env lean scripts/pm_mm/ExportDerivations.lean`
(a few seconds), then check with Lean that every statement of the database is its Lean theorem's (below).
The subject is `data/pm_mm_roots.txt`. The header of `pm.mm` carries a digest of everything the export
reads (the six Lean files, the exporter, the subject list, `lean-toolchain`, `lakefile.toml`), so the
database names the sources it was made from without naming a commit.

## How PM is rendered

| PM | pm.mm | label |
|---|---|---|
| primitive ideas: elementary propositions, ∼, ∨ (✱1·7, ✱1·71) | wff variables `p q r …`; syntax axioms `-. p`, `( p \/ q )` | `w.p …`, `wn`, `wo` |
| ✱1·1 (and ✱1·11 for real variables): what a true proposition implies is true | from `|- p` and `|- ( p -> q )`, `|- q` | `ax-mp` |
| ✱1·2 Taut, ✱1·3 Add, ✱1·4 Perm, ✱1·5 Assoc, ✱1·6 Sum | as PM prints them, with ⊃ as `->` | `ax-taut`, `ax-add`, `ax-perm`, `ax-assoc`, `ax-sum` |
| ✱1·01 p ⊃ q . = . ∼p ∨ q Df | `|- [ ( p -> q ) =Df ( -. p \/ q ) ]` | `df-imp` |
| ✱3·01 p . q . = . ∼(∼p ∨ ∼q) Df | `|- [ ( p /\ q ) =Df -. ( -. p \/ -. q ) ]` | `df-and` |
| ✱4·01 p ≡ q . = . p ⊃ q . q ⊃ p Df | `|- [ ( p <-> q ) =Df ( ( p -> q ) /\ ( q -> p ) ) ]` | `df-iff` |
| substitution of propositions for real variables | Metamath's own: every `$a` is a schema | — |

Each `$a` statement's comment gives its PM number, page and wording as the repository's transcription has
them (`data/vol1.jsonl`; for the items PM states in words, `data/pm_mm_sources.json`, read from the same
Gutenberg file by `pm_mm.py sources`), and the Lean declaration it is the same as (`PM.Thm.mp`,
`PM.Thm.taut`, …, `PM.F.imp`, `PM.F.and`, `PM.F.iff` in `PM/Basic.lean`). ✱1·4 is the 1910 print's
`q ∨ p`; the transcription's `p ∨ p` is a one-letter slip (`PM/Star2.lean`).

### Not from PM's text: Metamath scaffolding

| label | what | why |
|---|---|---|
| `wn`, `wo` | syntax: `-. p`, `( p \/ q )` are wffs | Metamath states formation as syntax axioms. PM's counterparts are ✱1·7 and ✱1·71, primitive propositions about which signs are elementary propositions |
| `wi`, `wa`, `wb` | syntax for the defined signs ⊃, ., ≡ | so that statements read as PM prints them; they assert nothing, and the `df-` judgments say what they abbreviate |
| `wdf` | syntax of the judgment `[ A =Df B ]` | the place where definitions are used (below) |
| `cv-refl`, `cv-sym`, `cv-trans`, `cv-neg`, `cv-or` | `[ A =Df B ]` is an equivalence, and holds inside ∼ and ∨ | so that a definition can be used inside a formula, as PM uses it |
| `cv-mp` | from `|- A` and `[ A =Df B ]`, `|- B` | PM replaces a definiendum by its definiens silently (Lean's kernel does the same by unfolding `F.imp`, `F.and`, `F.iff`); without it no definition could be used |

PM: "Definition is not among the primitive ideas, because definitions are concerned solely with the
symbolism, not with what is symbolised; they are introduced for practical convenience, and are
theoretically unnecessary" (p. 98). Metamath has no definitions: a database that uses one must assert
something. pm.mm asserts each definition as a judgment `[ definiendum =Df definiens ]`, never as a
proposition, and uses it only through `cv-mp`. The judgments' syntax is a wff (`wdf`) only because every
`|-` statement must parse as a wff for mmj2 and metamath-knife (a separate typecode was tried; mmj2
rejects it, E-GR-0031/E-GR-0032).

### What is assumed about the definitions

The scaffolding adds no theorem. Precisely: if pm.mm proves `|- A` and `A` contains no `[ =Df ]`, then
PM's system (✱1·1–✱1·6 and substitution, in ∼ and ∨ only) proves A\*, the formula `A` with ⊃, ., ≡
unfolded by ✱1·01, ✱3·01, ✱4·01. This is an argument, not checked by any verifier; it is the audit's to
check.

*Argument.* Fix a variable t. Translate each formula by unfolding the defined signs, and each judgment
`[ B =Df C ]` to `∼t ∨ t` when B and C translate to the same formula (call it true) and to
`∼(∼t ∨ t)` when not. By induction over the steps of every proof in the database: each step's translation
is provable in PM's system.

- An `ax-` step: an instance of an `ax-` statement translates to an instance of the same primitive
  proposition (the `ax-` statements contain no judgment, so translation commutes with substitution), and
  `ax-mp` to ✱1·1 with ⊃ unfolded.
- `df-imp`, `df-and`, `df-iff`, `cv-refl`: their instances are true judgments; `∼t ∨ t` is provable (✱2·1).
- `cv-sym`, `cv-trans`, `cv-neg`, `cv-or`: their hypotheses' translations are provable by induction, so
  the hypotheses are true (PM's system does not prove `∼(∼t ∨ t)`: it is sound for truth tables,
  `PM.sound` in `PM/Basic.lean`), so the conclusion is true.
- `cv-mp`: its judgment is true by the same reasoning, so `A` and `B` have the same translation.
- A cited theorem: its statement and hypotheses contain no judgment (every statement exported from Lean is
  a formula), so its translation is the substitution instance of a rule PM's system derives.

The other direction (every theorem of PM's system in ∼ and ∨ is provable in pm.mm) is not needed here.

## How a proof is exported

Step 1 (`scripts/pm_mm/ExportDerivations.lean`) reads, for each theorem of the subject, its type and its
proof term from Lean's environment (the kernel's `Expr`, as stored in the `.olean`; nothing is
re-elaborated) and writes a tree whose nodes are the applications the term is made of: a constructor of
`PM.Thm` (`mp`, `taut`, `add`, `perm`, `assoc`, `sum`), another theorem whose binders are all formulas
(`F`) or derivations (`Thm _`) (it is exported in turn), a hypothesis, or a cast (`Eq.mp`, `Eq.mpr`,
`cast`) between two `Thm` types. Everything else is reduced on the spot, as the kernel would: a `have` or
`let`, a beta-redex, and a theorem of another shape at concrete arguments (`Pf.dist Γ a b` for a list Γ
written out: its `List.rec` is reduced on the list). Formulas are written as the term has them, in PM's
notation: `F.neg`, `F.or` and the definitions `F.imp`, `F.and`, `F.iff` are kept; every other definition
(the statement definitions `s2_05 …`, `ctx`, `Pf`) is unfolded.

Step 2 (`scripts/pm_mm/pm_mm.py`) writes each tree as a Metamath proof: one step per node, citing `ax-…`
for a constructor and the cited theorem's label for a reference (label = the Lean name without `PM.`).
Where the formula a node proves and the formula its use requires differ (Lean's kernel accepted them as
the same by unfolding a definition), the two must be equal once ✱1·01, ✱3·01, ✱4·01 are unfolded, and
`pm_mm.py` writes the step between them: a `cv-mp` with a judgment built by unfolding the definitions only
where the two differ (the counts per theorem are the index's *definitional steps*). A difference that
unfolding does not remove stops the export. Nothing is searched for. Proofs are written compressed;
steps used twice are saved once.

### What is trusted

- **The proofs: nothing.** Every step is re-checked by the Metamath verifiers; an error of the exporter can
  only make a verifier reject the database.
- **The statements: Lean, mechanically.** `pm_mm.py` reads every `$p` and its `$e` hypotheses back from
  the written database, restates each as the type of its Lean theorem (`example (p q : F) : Thm (F.imp q
  (F.imp p q)) := @PM.t2_02 p q`) and has Lean check the file; a statement that is not the Lean theorem's
  (up to unfolding definitions) fails the build and `--check`. `tests/test_pm_mm.py` plants a wrong
  statement and checks that this fails. That the Lean statements are PM's is this repository's own claim
  (`PM/Statements.lean`, generated from the transcription; docs/FIDELITY.md).
- **The base**: that the `ax-` and `df-` statements are PM's (each comment quotes the transcription), and
  the argument above for the scaffolding.
- **The verifiers**, each on its own; six independent ones agree.

## Checking it

The six verifiers of set.mm's CI (checkmm, metamath.exe, smetamath, metamath-knife, mmj2, mmverify.py)
are built and run by `proof-checking-across-foundations` (`tools/metamath/build_verifiers.sh WORK`, then
`tools/metamath/run_verifiers.sh WORK /abs/path/to/pm.mm`; the DB path must be absolute for mmj2). The
axioms each theorem uses, as metamath.exe's `show trace_back … /axioms` and metamath-knife's `-X` find
them, against the index:

```
python3 scripts/pm_mm/pm_mm.py audit --metamath WORK/bin/metamath --knife WORK/bin/metamath-knife
```

(metamath-knife's axiom-use file lists only `ax-` labels and reads only compressed proofs, so it checks
the `ax-` part.) A copy with one step of a proof altered, which every verifier must reject:

```
python3 scripts/pm_mm/pm_mm.py plant --label t2_02 --out /tmp/pm-planted.mm
```

`tests/test_pm_mm.py` runs `--check`, the planted wrong statement, the index's accounting of the subject
and of the base, and, with `PM_MM_METAMATH=/path/to/metamath`, metamath.exe on the database and on the
planted copy.
