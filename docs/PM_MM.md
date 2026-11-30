# pm.mm: ✱1–✱5 in Metamath, exported from the Lean derivations

`metamath/pm.mm` is a Metamath database of Principia Mathematica's propositional calculus (✱1–✱5,
Vol. I, 1910): PM's own primitive propositions, rule and definitions, and no `set.mm`. Each of its
theorems is written mechanically from the Lean proof term of the theorem of the same name, so a Metamath
verifier, a program that shares nothing with Lean, checks the same derivations again. This repository's
roadmap planned, as its item mm-1, a pm.mm for ✱1–✱5 built from the finite propositional core; this export
is built directly from the Lean proof terms instead. That item is now planned and tracked on the board of
`proof-checking-across-foundations`, and kept in docs/ROADMAP.md as it stood when it moved; that page's
section "Tracked elsewhere" says that this export exists. Its subject is the first subject of `proof-checking-across-foundations` (§ "Status").
`metamath/pm-unfolded.mm`, written by the same exporter in the same run, has the same theorems
and proofs with every definition unfolded (§ "What the verifiers show"). The generated index is
[PM_MM_INDEX.md](PM_MM_INDEX.md) (and `data/pm_mm_index.json`).

## Status

The subject is the first subject of `proof-checking-across-foundations`, so that the two lanes compare
theorem for theorem: the 195 ✱1–✱5 theorems at 6b95af9 whose closure avoids `PM.Pf.hy`
(`data/pm_mm_roots.txt`, copied from that project's list of them).
**193 of the 195** are exported, and their proofs cite nothing outside the list: 193 theorems in all, 171
of them PM propositions (✱2·73–✱2·77 twice: `t2_73 …` of PM/Replay2.lean and `pm2_73 …` of
PM/Derived.lean) and 22 derived rules of PM/Derived.lean, which have no PM number. Not exported:
`PM.Pf.dist` and `PM.Pf.self_ctx`, schemas over a list of hypotheses `Γ : List F`, which no single
Metamath statement expresses; no exported proof uses them. The three verifiers this repository's CI runs
(§ "Checking it") accept both databases and reject a copy of each with one step of a proof altered, and
for every theorem of pm.mm metamath.exe finds the axioms, definitions and scaffolding the index lists
(`tests/test_pm_mm.py`). Runs of the six verifiers of set.mm's CI on 2026-11-29 (§ "Checking it") found
the same acceptances and rejections for each of the six, and metamath-knife the `ax-` part of each
theorem's axioms; a check of pm.mm as committed at 7c9b1fa, by `proof-checking-across-foundations` with
its own scripts and those six verifiers, gave the verdicts it expected (§ "Checking it").

The derivations are those of this repository's Lean files at the source commit the index names, where no
Lean file but the exporter (`scripts/pm_mm/ExportDerivations.lean`) differs from e17bcd9, not of 6b95af9:
the statements of all 193 are the same at both, and 20 proofs differ (commit 1b3c4e6 rewrote them to
follow PM's lines): t2_08, t2_32, t2_38, t2_521, t2_56, t2_68, t3_27, t3_31, t4_1, t4_13, t4_21, t4_25,
t4_3, t4_31, t4_33, t4_64, t4_8, t4_81, t5_25, t5_4 (measured 2026-11-29 by running the exporter on a
`git archive` of 6b95af9 and comparing the trees; that database, not committed, was also accepted by all
six verifiers in those runs).

## What the verifiers show

That a verifier accepts `metamath/pm.mm` shows that each of its 193 proofs follows from its
21 assumed statements (its `$a`, read from the file into the index's table *The databases*). It does not
show that those statements are PM's, and it does not show that a proof is the Lean derivation it was
written from: a verifier accepts any valid proof of the same statement (that correspondence rests on the
exporter and its check of the rules and theorems each proof cites, § "What is trusted"). The assumed
statements are of three kinds:

- 9 from PM: `ax-mp` ✱1·1, `ax-taut` ✱1·2, `ax-add` ✱1·3, `ax-perm` ✱1·4, `ax-assoc` ✱1·5, `ax-sum` ✱1·6,
  `df-imp` ✱1·01, `df-and` ✱3·01, `df-iff` ✱4·01. That they are PM's rests on reading them against the
  transcription, which each one's comment quotes; Lean checks that each `ax-` is, token for token, the
  type of the constructor of `PM.Thm` it names, and each `df-` the body of the definition of `F` it names
  (§ "What is trusted").
- 5 formula-building: `wn`, `wo` (∼ and ∨) and `wi`, `wa`, `wb` (the defined signs ⊃, ., ≡).
- 7 scaffolding statements not from PM: `wdf`, `cv-refl`, `cv-sym`, `cv-trans`, `cv-neg`, `cv-or`,
  `cv-mp`, through which the definitions are used.

A verifier checks proofs against the assumptions it is given; it does not judge the assumptions. With one
false definitional rule added to pm.mm, `[ ( p ∨ ∼p ) =Df ∼( p ∨ ∼p ) ]`, each of the three verifiers of CI
accepts a proof of ∼(p ∨ ∼p) and rejects the same proof without the rule (`tests/test_pm_mm.py`); in the
runs of 2026-11-29 all six accepted that proof. So the scaffolding needs a justification of its own.

For these 193 theorems that justification is checked by programs. `metamath/pm-unfolded.mm` assumes only 8
statements: `wn`, `wo`, and ✱1·1–✱1·6 with p ⊃ q written ∼p ∨ q (✱1·01); it has no defined sign, no
judgment and no `df-` or `cv-` statement (`tests/test_pm_mm.py` checks this on the file's tokens). Its
theorems are pm.mm's, with the same labels and in the same order. Each statement and hypothesis is pm.mm's
with ⊃, ., ≡ unfolded by ✱1·01, ✱3·01, ✱4·01 (`prim` in `pm_mm.py`), and Lean checks each, token for token,
against its Lean theorem's statement with ⊃, ., ≡ unfolded by Lean's definitions `F.imp`, `F.and`, `F.iff`.
Each proof is written by `pm_mm.py` from pm.mm's, from the same proof tree in the same run (`Unfolder`): the
syntax steps of a defined sign become those of its unfolding, each definitional step (a `cv-mp` and the
judgment it uses) is replaced by the proof of its premise, which has the same unfolding, and every other
step is kept. A verifier that accepts `pm-unfolded.mm` shows that each of its theorems, with its
hypotheses, follows from its 8 statements; that each proof is the pm.mm proof with its definitional steps
dropped rests on that translation, since a verifier accepts any valid proof of the statement. The run stops
if a proof cannot be unfolded this way; none of the 193 fails. The three verifiers of CI accept
`pm-unfolded.mm` and reject a copy with one step of `t2_02`'s proof altered (`tests/test_pm_mm.py`), and so
did all six in the runs of 2026-11-29. A verifier checks only the theorems of the file it reads; that they
are pm.mm's, unfolded, is Lean's check above. This is the conclusion of argument (A) below, checked for each
exported theorem. Argument (B), that
the scaffolding adds no theorem whatever the proof, remains an argument that no program checks; it rests on
the Lean theorem `PM.complete`.

Not every verifier reports a rejection by its exit code. At the commit CI pins, metamath.exe exits 0 on a
database it rejects, and after an error in a proof it may still print its closing line, `All proofs in the
database were verified` (it does on the planted copy of `pm-unfolded.mm`), so `tests/test_pm_mm.py` reads
its verdict from its exit code and its output: an accept is exit 0 with that line as a line of its own (it
prints it with the time taken, `… verified in` so many seconds, as `src/mmcmds.c` writes it) and no line
beginning `?`, a rejection exit 0 with an `?Error` line, and anything else, a run that does not start or
does not finish included, is neither (the tests check this on stand-in programs). checkmm exits 255 and
mmverify.py 1 on a rejection, and both 0 on an accept (where the tests also require mmverify.py's
`No errors were found.`, printed with `-v 1`, as a line of its own, and no `MMError` in its output).
checkmm prints nothing when it accepts, so its accept is its exit code alone, and every test that requires
one also requires checkmm to reject, in the same test, a copy with one step of a proof altered or, in the
false-rule test, the same proof without the rule. With the versions of the runs of
2026-11-29, smetamath and mmj2 also exited 0 on the planted copy of `pm-unfolded.mm` and on a small
database with a wrong proof, reporting the error in their output, and metamath-knife exited 1 (measured
that day). These exit codes are as measured for those versions (§ "Checking it"); another version may
behave otherwise.

## Reproduce

```
python3 scripts/pm_mm/pm_mm.py            # lake build, export, write the four outputs
python3 scripts/pm_mm/pm_mm.py --check    # the same in memory; exit 1 if a committed output differs
```

Both run `lake build` of the six modules the exporter imports (`PM.Basic`, `PM.Statements`, `PM.Replay`,
`PM.Derived`, `PM.Replay2`, `PM.Complete`), then `lake env lean scripts/pm_mm/ExportDerivations.lean`,
then check with Lean that each `$p` of both databases with its `$e` hypotheses, each `ax-` statement and
pm.mm's `df-` statements are, token for token, the statements of the Lean declarations they name (below).
The syntax statements (the `$f`, the formula building, `wdf`) and the `cv-` statements have no Lean
counterpart: they are fixed text of `pm_mm.py`, each `$a` is classified in the index, every `$f` must be
`wff` and a variable, and `pm-unfolded.mm` has none of them but `wn`, `wo` and the `$f` (§ "What the
verifiers show"). The subject is `data/pm_mm_roots.txt`. The headers of both databases carry a digest of every file
the export reads (the six Lean files, `ExportDerivations.lean`, `pm_mm.py`, the subject list,
`data/vol1.jsonl`, `data/pm_mm_sources.json`, `data/export_names.json`, `data/naming/pm_names.json`,
`lean-toolchain`, `lakefile.toml`) and the *source commit*: the last commit that changed one of those
files, named only if none of them has changed since (otherwise the header says none, and why). The outputs
are not among those files, so the commit that adds regenerated outputs leaves the source commit as it was
and `--check` still passes there; after a change to a source file, commit it, then regenerate and commit
the outputs. The index names the source commit and each database's sha256 (its table *The databases*).
The digest is of each file's bytes as the export reads them, and the source commit is named only if those
bytes are, for every file, the blob committed there; `.gitattributes` has git check these files and the
four outputs out as text with LF line endings, whatever `core.autocrlf` says, and `--check` compares the
outputs byte for byte. The digest and the commit are taken from one reading of those files, made first;
they are read again after the build and the export, and if any differs the run stops (exit 2) and writes
nothing. `--check` with `--from-json F` (an export already made) exits 1 before anything is built, since
the sources of F are not known; `--no-lean-statements`, which skips the Lean check of the statements, is
taken only with `--check`, so that no output is written without that check; `--keep-json` is refused with
`--check`, which writes none of the outputs and no JSON; and `--from-json`, `--keep-json` and
`--no-lean-statements` are refused with the subcommands (`audit`, `plant`, `sources`), as is `--check`
with `audit` and `plant`, before they run (each refusal exits 2; `tests/test_pm_mm.py`).

The source commit is read from git, so `--check` needs a git checkout whose history reaches it: an archive
or a ZIP download has no history, and a shallow clone may stop before it; in each the header names another
commit or none, and `--check` fails. For the same reason the commits that change these files must reach
the main branch as they are, by a fast-forward or a merge commit: a squash or a rebase gives the source
files a new commit, and the outputs must then be regenerated from it and committed.

## How PM is rendered

| PM | pm.mm | label |
|---|---|---|
| primitive ideas: elementary propositions, ∼, ∨ (✱1·7, ✱1·71) | wff variables `p q r …`; syntax axioms `-. p`, `( p \/ q )` | `w.p …`, `wn`, `wo` |
| ✱1·1 (and ✱1·11 for real variables): what a true proposition implies is true | from `\|- p` and `\|- ( p -> q )`, `\|- q` | `ax-mp` |
| ✱1·2 Taut, ✱1·3 Add, ✱1·4 Perm, ✱1·5 Assoc, ✱1·6 Sum | as PM prints them, with ⊃ as `->` | `ax-taut`, `ax-add`, `ax-perm`, `ax-assoc`, `ax-sum` |
| ✱1·01 p ⊃ q . = . ∼p ∨ q Df | `\|- [ ( p -> q ) =Df ( -. p \/ q ) ]` | `df-imp` |
| ✱3·01 p . q . = . ∼(∼p ∨ ∼q) Df | `\|- [ ( p /\ q ) =Df -. ( -. p \/ -. q ) ]` | `df-and` |
| ✱4·01 p ≡ q . = . p ⊃ q . q ⊃ p Df | `\|- [ ( p <-> q ) =Df ( ( p -> q ) /\ ( q -> p ) ) ]` | `df-iff` |
| (no rule: PM relies on real variables, ✱1·11) | substitution is Metamath's own: every `$a` is a schema | — |

Each `$a` statement's comment gives its PM number, page and wording as the repository's transcription has
them (`data/vol1.jsonl`; for the items PM states in words, `data/pm_mm_sources.json`, read from the same
Gutenberg file by `pm_mm.py sources`), and the Lean declaration it is the same as (`PM.Thm.mp`,
`PM.Thm.taut`, …, `PM.F.imp`, `PM.F.and`, `PM.F.iff` in `PM/Basic.lean`); Lean checks that the database
states each `ax-` as that constructor's type, its hypotheses in order and its conclusion, token for token,
and each `df-` with the defined sign over the definition's parameters `p`, `q` on the left and the
definition's body, token for token, on the right (and that the two sides are equal by `rfl`)
(§ "What is trusted"). The
`cv-` and syntax statements have no Lean counterpart and are checked by no one but `--check` (they are fixed
text of `pm_mm.py`), except that the statement check refuses a `$f` that is not `wff` and a variable (a
`w.p $f |- p $.` would make every use of p need a proof of it). PM's names (Taut,
Add, …) are from its own list of propositions referred to by names (`data/naming/pm_names.json`); ✱1·1 and
the definitions have none. ✱1·4 is the 1910 print's `q ∨ p`; the transcription's `p ∨ p` is a one-letter
slip (docs/FIDELITY.md, "What the proofs found in the text").

### Not from PM's text: formula building and scaffolding

The first three rows below are formula building (`wn`, `wo`, `wi`, `wa`, `wb`, with the symbols and
variables); the last three are the seven scaffolding statements.

| label | what | why |
|---|---|---|
| `$c`, `$v`, `w.p`, `w.q`, … | the symbols, the variables and their `$f` hypotheses | Metamath declares every symbol and variable. The variables are `p q r s` (PM's letters) and the binder names of the Lean theorems (`a b c h ph x y z`), so that each statement reads as its Lean theorem |
| `wn`, `wo` | syntax: `-. p`, `( p \/ q )` are wffs | Metamath states formation as syntax axioms. PM's counterparts are ✱1·7 and ✱1·71, primitive propositions about which signs are elementary propositions |
| `wi`, `wa`, `wb` | syntax for the defined signs ⊃, ., ≡ | so that statements read as PM prints them; they assert nothing, and the `df-` judgments say what they abbreviate |
| `wdf` | syntax of the judgment `[ A =Df B ]` | the place where definitions are used (below). A side effect: since a judgment is a wff, an `ax-` schema can be instantiated with one; no exported proof does (checked), and argument (B) below covers any proof that would |
| `cv-refl`, `cv-sym`, `cv-trans`, `cv-neg`, `cv-or` | `[ A =Df B ]` is an equivalence, and holds inside ∼ and ∨ | so that a definition can be used inside a formula, as PM uses it |
| `cv-mp` | from `\|- A` and `[ A =Df B ]`, `\|- B` | PM replaces a definiendum by its definiens silently (Lean's kernel does the same by unfolding `F.imp`, `F.and`, `F.iff`); without it no definition could be used |

PM: "Definition is not among the primitive ideas, because definitions are concerned solely with the
symbolism, not with what is symbolised; they are introduced for practical convenience, and are
theoretically unnecessary" (p. 98). Metamath has no definitions: a database that uses one must assert
something. pm.mm asserts each definition as a judgment `[ definiendum =Df definiens ]`, not as an
equivalence of PM's logic, and every exported proof uses a judgment only through `cv-mp`. The judgments'
syntax is a wff (`wdf`) only because every `|-` statement must parse as a wff for mmj2 and metamath-knife
(a separate typecode was tried; mmj2 rejects it, E-GR-0031/E-GR-0032), so the axiom system itself lets a
judgment stand for a variable of an `ax-` schema.

### What is assumed about the definitions

Two arguments. For the exported theorems, (A) is checked by programs, through `metamath/pm-unfolded.mm`
(§ "What the verifiers show"); (B) is checked by none.

**(A) Every exported proof is a derivation in PM's system once the definitions are unfolded.** No exported
statement or `$e` contains a judgment: they are formulas read from Lean, and `F` has no judgment. And
no `ax-` step and no cited theorem is instantiated with a formula containing one (the formulas come from
the Lean term; `pm_mm.py` also checks it, as a guard against its own errors). So every judgment step of
the proof is a `df-` or `cv-` step. By induction over
those rules, each such judgment relates two formulas with the same unfolding (the formula with ⊃, ., ≡
replaced by ✱1·01, ✱3·01, ✱4·01). Now unfold every formula of the proof and drop the judgment steps: each
`cv-mp` step joins a formula to itself, each `ax-` step is an instance of ✱1·2–✱1·6 or ✱1·1 in ∼ and ∨,
each `$e` is its unfolded hypothesis, and each cited theorem is, by induction over the database, a
derivation from its unfolded hypotheses. So each exported theorem, with its hypotheses, is derivable in
PM's system (✱1·1–✱1·6 and substitution, in ∼ and ∨ only), unfolded. `metamath/pm-unfolded.mm` writes out
such a derivation for each exported theorem; the verifiers that accept it check the conclusion of (A) for
these theorems, that each, unfolded and with its hypotheses, is derivable in PM's system, without relying
on the argument. That each of its proofs is the derivation the argument describes, the pm.mm proof with its
judgment steps dropped, rests on the exporter.

**(B) The scaffolding adds no theorem, whatever the proof.** This covers proofs other than the exported
ones, in which a judgment may stand for a variable of an `ax-` schema. Unfold a formula everywhere, inside
judgments too (as `prim` in `pm_mm.py` does). Give a judgment `[ B =Df C ]` the value *true* when B and C
unfold to the same formula and *false* otherwise, under every valuation (a syntactic test; since unfolding
twice is unfolding once, a judgment has the same value read before or after unfolding), and a formula the
value of its unfolding with judgments as those constants. Then every `$a` is truth-preserving
under every valuation, for every substitution instance: the `ax-` schemas are tautologies whatever their
variables stand for, `ax-mp` and `cv-mp` preserve truth (a true judgment's two sides have the same
value), and `df-`, `cv-refl`, `cv-sym`, `cv-trans`, `cv-neg`, `cv-or` take true judgments to true
judgments. Metamath proofs are closed under substitution, so every `$p` is truth-preserving too. Take a
`$p` whose `$e` hypotheses e₁ … eₙ and statement c contain no judgment. Then e₁ ⊃ (… ⊃ (eₙ ⊃ c)) is a
tautology, and so is each of its instances; `PM.complete` in `PM/Complete.lean` (`complete (p : F) (h :
p.isTaut = true) : Thm p`, for each formula) makes each instance a `Thm`, and n uses of ✱1·1 give the
instance of c from those of e₁ … eₙ. So PM's system derives every such `$p`, hypotheses and all.

(A) is the reading that matters for "the same derivations": each proof, its definitional steps erased, is
a derivation in PM's system, written by the exporter step for step from the Lean term (that correspondence
is the exporter's, § "What is trusted"; it is not PM's own printed proof, and how close the Lean terms
follow PM's lines is the replay ledgers' business). (B) is the guarantee about the axiom
system. Neither needs PM's consistency; (B) needs its completeness, which is proved in Lean.

## How a proof is exported

Step 1 (`scripts/pm_mm/ExportDerivations.lean`) reads, for each theorem of the subject, its type and its
proof term from Lean's environment (the kernel's `Expr`, as stored in the `.olean`; nothing is
re-elaborated) and writes a tree whose nodes are the applications the term is made of: a constructor of
`PM.Thm` (`mp`, `taut`, `add`, `perm`, `assoc`, `sum`), another theorem whose binders are all formulas
(`F`) or derivations (`Thm _`) (it is exported in turn), a hypothesis, or a cast (`Eq.mp`, `Eq.mpr`,
`cast`) between two `Thm` types. Everything else is reduced on the spot, as the kernel would: a `have` or
`let`, a beta-redex, and a theorem of another shape at concrete arguments (`Pf.dist Γ a b` for a list Γ
written out: its `List.rec` is reduced on the list; an `opaque` constant is never unfolded). A theorem
whose term cannot be read (an axiom, `sorry`, a recursor on a list that is not written out) is listed as
not exported, with the error, and so is every theorem that cites it. In this export no cast occurs and
nothing is inlined (the index's `casts` and `inlined`); `tests/test_pm_mm.py` exercises both paths, and the
rejections, on theorems written for the test. Formulas are written as the term has them, in PM's
notation: `F.neg`, `F.or` and the definitions `F.imp`, `F.and`, `F.iff` are kept; every other definition
(the statement definitions `s2_05 …`, `ctx`, `Pf`) is unfolded.

Step 2 (`scripts/pm_mm/pm_mm.py`) writes each tree as a Metamath proof: one step per node, citing `ax-…`
for a constructor and the cited theorem's label for a reference (label = the Lean name without `PM.`).
Where the formula a node proves and the formula its use requires differ (Lean's kernel accepted them as
the same by unfolding a definition), the two must be equal once ✱1·01, ✱3·01, ✱4·01 are unfolded, and
`pm_mm.py` writes the step between them: a `cv-mp` with a judgment built by unfolding the defined signs on
the path from the root to each place where the two differ, on both sides, and nowhere else (the counts per
theorem are the index's *definitional steps*). A difference that
unfolding does not remove makes the theorem not exported, with the reason, and every theorem citing it. The exporter searches for nothing (many of the Lean terms it reads were themselves found by a search over
PM's cited propositions, `PM/Replay.lean`'s header says). Proofs are written compressed; steps used twice
are saved once.

### What is trusted

- **That each proof is valid: nothing.** Every step is re-checked by the Metamath verifiers: an error of the
  exporter that makes a proof invalid makes them reject the database. An error that writes another valid
  proof of the same statement is not one they can see (next item).
- **That each proof is the Lean derivation: the exporter's code** (`ExportDerivations.lean` and
  `Builder.proof` in `pm_mm.py`), which writes one Metamath step per node of the term. A verifier would
  accept any valid proof. One check from outside the tree: for every theorem, the set of rules and theorems
  its Metamath proof cites is the set of rules and theorems the Lean term names (`Expr.getUsedConstants`,
  read separately by the Lean exporter; the index's `lean_term_match`), and the run stops otherwise. It is
  made on the proof tree and again on each proof as written in both databases, read back from their text
  (`written_citations`: the labels its compressed proof's letters refer to), so that a writer citing
  `pm2_73` where the tree has `t2_73`, the same statement with the same proof, fails it
  (`tests/test_pm_mm.py`). It compares sets: not how often each is used, in what order, with which
  formulas, or which derivation feeds which hypothesis.
- **The statements: Lean, mechanically, token for token.** `pm_mm.py` reads every `$p` and its `$e`
  hypotheses back from the written database (`parse_mm_db`, which refuses a `$d` statement, any keyword
  the databases do not use and any `$f` that is not `wff` and a variable, and `mm_to_lean`: these two small
  functions are trusted) and has Lean check them in two directions; a failure of either stops the run (and
  `--check`). First, each is restated as the
  type of an `example` whose proof is its Lean theorem applied to explicit arguments, one for each of its
  binders in order, formulas and hypotheses
  (`example («p» «q» : PM.F) : PM.Thm (PM.F.imp «q» (PM.F.imp «p» «q»)) := @PM.t2_02 «p» «q»`), and the
  same for the base (`… := @PM.Thm.add «p» «q»`;
  `example («p» «q» : PM.F) : PM.F.imp «p» «q» = PM.F.or (PM.F.neg «p») «q» := rfl`, after `pm_mm.py` has
  checked that each `df-` has the defined sign over `p`, `q` on the left and not on the right). Lean accepts
  such an example up to unfolding definitions. Second, Lean reads each declaration's own statement (a
  theorem's or a constructor's type, a definition's body) and prints it in the database's notation, with ⊃,
  ., ≡ as the Lean statement has them (for `pm-unfolded.mm`, unfolded by Lean's definitions), and `pm_mm.py`
  requires the database's to be the same, token for token: the same hypotheses in the same order, the same
  conclusion, the same variables. `tests/test_pm_mm.py` plants statements that must fail: a changed
  statement, an `$e` dropped, `df-and` reversed and changed, `ax-add` changed, `ax-add` with an extra
  hypothesis and `ax-mp` inferring p from p and p ⊃ p (each fails both directions); and a statement written
  with ⊃ unfolded, `df-iff` with a right side equal to the definition's by `rfl` but not its body, and a
  variable of `syl` renamed, each of which Lean's examples accept and the comparison rejects. So the check
  confirms that each statement is written with PM's defined signs where the Lean statement has them; that
  the Lean statements are PM's comes from the transcription (`PM/Statements.lean`, `scripts/gen_lean.py`;
  docs/FIDELITY.md).
- **The base**: that the `ax-` and `df-` statements are PM's (each comment quotes the transcription). For
  the scaffolding, nothing more for the exported theorems, whose unfolded derivations `pm-unfolded.mm`
  gives to the verifiers (argument (A), checked); argument (B) for any other proof.
- **The verifiers**, each on its own: the three that CI runs agree, and so did six in the runs of
  2026-11-29 (§ "Checking it").

## Checking it

CI (`.github/workflows/check.yml`) runs `scripts/pm_mm/fetch_verifiers.sh`, which fetches and builds three
Metamath verifiers, each at a pinned commit of its upstream repository, and then `tests/run_all.sh` with
`SKIP_EXTERNAL=1` (every check of that script but the external checkers, which run before a release), with
all three verifiers named and required, so that `tests/test_pm_mm.py` runs them and fails, rather than
skips, if one is missing:

| verifier | upstream repository | pinned commit | licence, as its project states it |
|---|---|---|---|
| metamath.exe (C, Norman Megill and others) | github.com/metamath/metamath-exe | `580b4bd5ae6f2a0d746398b0033cddccba1b418b` | GPL-2.0-or-later |
| checkmm (C++, Eric Schmidt) | github.com/EricSchmidt-119/checkmm | `c1c7245365894996c272ae29cc6bd27cfa47a714` | CC0 1.0 |
| mmverify.py (Python, Raph Levien, David A. Wheeler and others) | github.com/david-a-wheeler/mmverify.py | `63a2aa3815cd5bf67892dbfc7f2048cbb177524c` | MIT |

Each pin was its repository's default-branch head on 2026-11-29. The pins, and the sha256 of the two
single files fetched by URL (`checkmm.cpp`, `mmverify.py`), are in the script; `tests/test_pm_mm.py` reads
them from it and fails unless this table names each repository and commit, and unless the workflow, read
as YAML, sets `PM_MM_REQUIRE_VERIFIERS` to `"1"` in the step that runs `tests/run_all.sh` and exports there
the three settings the script prints for the directory it builds into. The script fetches them when it
runs; none is copied into this repository. A directory that already holds a build is reused only if its
pins, the sha256 of the two fetched files and the sha256 the script recorded for the two binaries it built
(a record that lists exactly those two) all match; otherwise the script builds again, metamath.exe from a
clean checkout of its pinned commit.
These checks find a binary changed or replaced after its build, not one replaced together with its
record. The same run by hand (the script prints the three settings):

```
bash scripts/pm_mm/fetch_verifiers.sh .lake/pm_mm/verifiers
export PM_MM_METAMATH=… PM_MM_CHECKMM=… PM_MM_MMVERIFY=… PM_MM_REQUIRE_VERIFIERS=1
python3 -m unittest tests.test_pm_mm -v
```

With the three named, `tests/test_pm_mm.py` has each verifier accept both databases and reject a copy of
each with one step of `t2_02`'s proof altered; accept pm.mm with one false definitional rule added and a
proof of ∼(p ∨ ∼p) from it, and reject that proof without the rule; and accept both databases written from
the test's own theorems (below) and reject a copy of each with one step altered. Each verdict is read as
that verifier reports it (§ "What the verifiers show"). It also has metamath.exe find, for every theorem of
pm.mm, the axioms the index lists, as `show trace_back … /axioms` finds them; the audit counts only a run
that exits 0 and prints metamath.exe's closing line, as a line of its own, after `verify proof *`, with no
line beginning `?`:

```
python3 scripts/pm_mm/pm_mm.py audit --metamath "$PM_MM_METAMATH"
```

A copy with one step of a proof altered, which every verifier must reject. The altered step is the first
that cites the theorem's first mandatory hypothesis, which it replaces by the second: for `t2_02`, `wff q`
where the proof has `wff p`. The stack keeps its shape and its typecodes, and the proof fails because an
inference no longer fits: for the planted pm.mm, metamath.exe reports that the hypotheses of `cv-sym` cannot
be unified, and for the planted `pm-unfolded.mm` that the result of the proof does not match its statement;
mmverify.py reports the same two failures (measured with the pinned versions on 2026-11-29).

```
python3 scripts/pm_mm/pm_mm.py plant --label t2_02 --out /tmp/pm-planted.mm
python3 scripts/pm_mm/pm_mm.py plant --db metamath/pm-unfolded.mm --label t2_02 --out /tmp/pm-unfolded-planted.mm
```

**Six verifiers.** set.mm's own CI runs six verifiers: these three, metamath-knife
(github.com/metamath/metamath-knife), smetamath (github.com/sorear/smetamath-rs, installed as the crate
smetamath 3.0.0) and mmj2 (github.com/digama0/mmj2). On 2026-11-29 (the date of the runs' ids, which the
harness writes) all six were run, with a harness of `proof-checking-across-foundations`. That project's
public repository (github.com/willmcginnis/proof-checking-across-foundations) has its Metamath harness in
`metamath-harness/`, at commit `840d746bee61397448483f927d6f21f2e23ccb5c` with `build_verifiers.sh`,
`run_verifiers.sh`, two fixtures, the scripts of the check of pm.mm below and a README that calls the
scripts alpha; whether its `build_verifiers.sh` and `run_verifiers.sh` are, byte for byte, the scripts of
these runs was not compared. The runs were on the databases of commit `0e9dd2c`, which have the theorems and proofs of those `pm_mm.py` 0.2.1 writes
(they differ only in comments). All six accepted both databases, rejected the planted copy of each and
accepted the false rule's proof, and `pm_mm.py audit --knife` found with metamath-knife, for every theorem, the `ax-`
statements the index lists (its axiom-use file lists only `ax-` labels; on a small database with
uncompressed proofs its `-X` panicked, one reason pm.mm's proofs are compressed). The versions of those runs:
metamath.exe from metamath-exe `9898f5d1bb27045d764dd01672862a1c2a3b4f5e`, an earlier commit than the pin
above; checkmm.cpp and mmverify.py the files pinned above (the same sha256; mmverify.py run with its
`vprint` lines removed, as set.mm's CI runs it); metamath-knife `76fc9f7f39f46f4c43499a0c2bd1402eb8b1cf9a`
(0.3.9); smetamath 3.0.0; and mmj2's `mmj2.jar` as fetched from its default branch on 2026-10-15 (sha256
`a2d0bb19372d6347c65abeaf5d14a5d6c859025bfc0c89259cecc5751fc86e8c`), run on Java 11.

**A check by `proof-checking-across-foundations`.** The README of its `metamath-harness/` at commit
`840d746` describes a check, run by that project in throwaway containers on 2026-11-29 (2026-11-30 in
UTC), of this repository's `metamath/pm.mm` as committed at `7c9b1fa` (sha256
`84943fbd748c1c01cb602b6985003e47bd4f3493155a321c3e27e0f7f04c97e1`), and publishes the scripts it used, as
run apart from comments: `verify_matrix.sh`, `make_mutants.py`, `unfold_db.py`, `unfolded_control.py`,
`axiom_audit.py` and the reader `mmlib.py` (not the script that ran them together). The six verifiers,
built by its `build_verifiers.sh` and run by `verify_matrix.sh`, gave 78 verdicts, all 78 the ones
expected; among them, each accepted pm.mm, and each rejected every one of seven altered copies written by
`make_mutants.py`, each with one fault in one proof or statement. They also accepted a copy with a false
rule added and a contradiction proved from it, as expected, since a verifier checks proofs against
whatever is assumed. From pm.mm, `unfold_db.py` writes a database whose only assumptions are the two
formula-building rules for ∼ and ∨, ✱1·1 and ✱1·2–✱1·6, with the definitions written out and the
definitional steps dropped; all six verifiers accepted proofs of its 193 unfolded statements from those
assumptions, and rejected its altered control. Acceptance shows derivability and leaves step-for-step
correspondence with pm.mm's proofs unchecked. That database is not byte-equal to this repository's
`metamath/pm-unfolded.mm` as committed at `7c9b1fa` (their header comments differ, and their proofs are encoded differently), but
outside comments and proofs the two have the same statements, with the same labels in the same order, and
the same eight assumptions; the six verifiers accepted this repository's file too. For each of the 193
theorems, the list `axiom_audit.py` makes of the statements its proof rests on agreed with metamath.exe's,
with metamath-knife's on the `ax-` part and with this repository's index on the `|-` assertions. That
README notes that five of the six verifiers were fetched from their default branches rather than pinned
versions. As with the runs above, none of this checks that the statements are PM's printed text.

`tests/test_pm_mm.py` runs `--check` (all four outputs up to date, byte for byte) and `--check` with a
tampered `pm-unfolded.mm` and a `PM_MM_INDEX.md` with other line endings (each must fail); the statement
check's plants above (each must fail it, in the direction named); a `$d` statement or another keyword, and
a `$f` that is not `wff` and a variable (each must be refused); `--check` with `--from-json`,
`--no-lean-statements` without `--check`, `--keep-json` with `--check`, and the build's options with a
subcommand (refused, and no file written); a source file read differently after the export than before
(the run stops); the two guards of the exporter's output, the citation check on the written proofs (the
substitution above must fail it), a rule step with a derivation too many, and the two guards of the
unfolding (each must stop the run or the theorem); `pm-unfolded.mm` against pm.mm unfolded
(its `$a`, its tokens, each statement and `$e`) and the index's account of both databases; the source
commit (an ancestor of `HEAD` whose files have the index's source digest; a source file not in it, or one
whose bytes differ from its blob in their line endings, gives none) and the line endings `.gitattributes`
pins; the index's accounting of the subject and of the base against the transcription data; the exporter
on theorems written for the test (a cast, an inlined `Pf.dist`, and a `sorry`, an axiom and a cast that
unfolding cannot justify, which must be listed as not exported); the verifier pins against this page and
the script; `fetch_verifiers.sh`'s check of its record of the binaries (a record with one binary must
fail it); the workflow, read as YAML, against the settings it must have (and with `PM_MM_REQUIRE_VERIFIERS`
`"0"`, the exports commented out, or an `if:` or a `continue-on-error:` on the step or the job, it must
fail; with a comment after a quoted value it must pass); the audit and the verdicts on stand-in programs (a
program that is missing, exits 1 after printing a verifier's success line, prints nothing, prints the
success line only inside another line, prints an error line, or, for mmverify.py, prints its success line
beside an `MMError` line must give no accept); and, with the verifiers named, the verifier tests above. A verifier not
named is skipped, unless `PM_MM_REQUIRE_VERIFIERS=1` (as in CI): then a verifier not named, or one that does
not print its own banner or usage line, fails the tests' setup. The tests run `pm_mm.py` at INFO level
whatever `PM_MM_LOG_LEVEL` is set to.
