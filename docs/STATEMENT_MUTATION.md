# Statement mutation: are statements tied to their proofs and to PM?

A *mutant* is a statement with one change. The check rejected all 37,009 mutants of 3,345 statements against their
original proof terms, and none was undecided ([Results](#results)). The full run had 26,284 of them, of 2,469 statements. The other 10,725
are of ✱74, ✱80 to ✱85, ✱88 and ✱90 to ✱97, which came after it and were checked alone. From ✱9 on this check makes no comparison with PM's
text ([below](#what-this-says-about-the-tie-to-pms-text)).

There are two commands ([How to run](#how-to-run), [Where it runs](#where-it-runs)):

- `python3 scripts/mutation/mutate.py --quick`, on a sample, is a step of `tests/run_all.sh` and a check an export must pass
  before upload;
- `python3 scripts/mutation/mutate.py --full`, on all the statements [that the check takes](#what-it-checks), is a step of
  `scripts/release_check.sh`.

Lean checks a proof against the statement supplied. We change the statement and ask whether the original proof still
fits. A surviving change may be an equivalent reformulation. A proof that Lean accepts can still have a statement that
is weaker than intended (it has a premise that it does not need, or one that its proof never uses) or wrong in another
way. We ask two questions:

- **Is each statement tied to its proof?** Change the statement a little. Does the original proof still fit?
- **Is each statement tied to PM's text?** For ✱1–✱5 the statements are generated from the transcription
  (`scripts/gen_lean.py`), and `PM/Statements.lean` checks each one with a truth table. A misreading that
  is still a tautology passes that check. The question is whether anything else would catch it.

## Measured code

The figures below of the comparison on normal forms (the full run on `608ba9d`, the side-by-side check, the
times by chapter, the audit's cost, and `--quick` by both methods) were measured on the
Lean code and scripts of commit `608ba9d`, whose audit decides by the kernel's own reduction, visits
every node of the normal forms, and remembers a subterm as audited only once its classification has
succeeded. Nothing else ran on the machine (8 cores, 24 GiB): the load average was 1.2 before the full
run; the load of about 27 at its end was the run's own, its recompilations running eight Lean processes at once. The
times are still those of one run, not bounds. Figures kept from earlier runs identify the measured code
or the chapters and conditions of the run. The earlier full run, which compared by `direct`, is that of
the Lean code and scripts of `07f82e0`.

## What it checks

`scripts/mutation/StatementMutation.lean` is a Lean meta-program over the proof terms.
`scripts/mutation/mutate.py` runs it and does the recompilations.

**Part 1: unused hypotheses (every theorem in the `PM` and `Checks` libraries).** That means every
theorem written in the source, private ones and Prop-valued structure fields included. Lean records a
declaration range for each of these and for nothing it generates itself (equation lemmas, injectivity
and `sizeOf` lemmas, auxiliary proofs …). The check uses that range, not the name, to tell the two
apart, since a theorem of ours may well be called `eq_…`. As a cross-check, every theorem without a
range must carry one of Lean's own marks of a generated declaration (an internal or reserved name, an
auxiliary recursor or matcher, or a lemma attached to a constructor or an inductive type). If any does
not, the run fails.

A hypothesis is any one of these:

- a premise (a binder whose type is a proposition);
- an instance of one of our classes (`[Reducibility S]`, `[Comprehension S]`);
- a variable that occurs nowhere else in the statement, such as ✱10·25's `y`, which only asks for an
  argument to exist.

Typeclass arguments of Lean's own (`Decidable` …) are left out. A hypothesis is *unused* when the proof
term, with the binder instantiated, does not mention it. Two refinements can only turn "used" into
"unused":

- a `have` or `let` whose value is never used does not count;
- neither does an argument passed to another theorem in a position that theorem does not use. This is
  computed for all theorems together, to a fixed point.

The check plants seven cases of its own and one used premise, and fails unless it flags exactly those
seven. The seven are:

- a plain unused premise;
- one feeding only a dead `have`;
- one passed only to the first;
- an unused variable;
- an unused class;
- a plain unused premise in a theorem named like an equation lemma (`eq_…`);
- a plain unused premise in a private theorem.

The last two are named the way Lean names what it generates, so they would be lost if generated
declarations were told apart by name. Lean's unused-variables linter flags four of the seven: the three
plain premises and the variable.

**Part 1, recompiled (`--full`).** Each hypothesis of a theorem proved by tactics, and every 25th of the
others, is replaced by `True` (a class argument is removed) in a copy of its source file. The copy is cut
after the theorem and compiled. A tactic proof can find another route where the term analysis sees a use.
A copy on which Lean neither succeeds nor reports an error, because it was killed for instance, fails the run.
For a helper in a `where` clause, the proof that calls it can fail as well, since the signature has changed. That error alone does
not show whether the helper needs the hypothesis, so the run fails if the helper's own proof has none.

**Part 2: statement mutants.** The targets are:

- **✱1–✱5:** every `t…` and `pm2_7…` theorem with a statement `Thm (s… p q …)`, and ✱1·2–✱1·6 against
  `Thm`'s constructors. The definition `s…` is unfolded, and its formula is mutated.
- **From ✱9 on** (✱9–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 so far): the theorems concluding in `QThm` or `Thm9` whose
  names begin `PM.q`, `PM.QL.t` or `PM.F9.f` and continue with a digit and then only digits and underscores. These include the 188
  generated lifts `QL.t…` and helpers such as `q10_11_27`, so they are not the numbered assertions that
  [PROGRESS.md](PROGRESS.md#units) counts.
- **Not taken:** the other numbered theorems, whose name has a suffix (`q14_21_neg`, `q23_45_iff`, `F9.f9_31_printed`) or
  stands in a namespace of its own. The full run of release 11.0.0 left out 58 of them. The seven propositions of ✱95 and
  ✱96 that PM asserts without a number (`q95_71_a` and so on) fall outside the rule too, and have no mutants.

Each statement gets a fixed family of one-change mutants:

| Operator | What changes |
|---|---|
| `orAnd` | ∨ ↔ ∧ at one node |
| `dropAntecedent` | an implication replaced by its consequent |
| `iffImp` | ≡ → ⊃ at one node (and ≡ₓ → ⊃ₓ) |
| `negate` | one subformula negated |
| `substOcc` | one occurrence of a variable replaced by another of the same type. This is the shape of the ebook's slip in ✱1·4, `q ∨ p` read as `p ∨ p` ([FIDELITY.md](FIDELITY.md)) |
| `swap` | two variables of the same type exchanged throughout: a renaming of a schema, so the same proposition. Kept as a control |

The first four operators descend through recognized connectives, binders and wrappers only. Variable changes use
explicit parameters of the same type occurring in the formula. Two mutants of a statement can be the same formula, as
where ∼p is negated and where the p in it is; each is counted.

Each mutant gets two results:

- **Does the original proof term check against it?** `Kernel.check` infers the proof's type once.
  Where an audit of the two permits it, it and the mutant are brought to normal form by the kernel's own reductions, and
  `Kernel.isDefEq` compares the normal forms. Otherwise the kernel checks `fun h => h` against the implication from the
  proof's type to the mutant, as for 33 of the 36 statements of ✱9 ([below](#how-a-mutant-is-compared)). The answer is *accepted*, *rejected*, or
  *not decided*, when the kernel is stopped before it has one ([below](#not-decided)).
- **Is it a tautology?** This uses the repository's own test `F.isTaut`. For ✱1–✱5 it runs as compiled code in quick mode and by
  kernel reduction otherwise. From
  ✱9 on the test is run on the propositional skeleton: each subformula not built by a connective
  (`(x).φx`, `φx`, …) becomes an atom. There it always runs as compiled code. Its result is a figure in the report and no
  part of a verdict, and in the kernel the table doubles with each atom: ✱95 alone would take more than three hours.

The control for each statement is the unchanged formula, rebuilt the way mutants are. The proof must check
against it. A second seeded case is the ebook's ✱1·4: it must turn up among ✱1·4's mutants, not be a
tautology, and be rejected.

### How a mutant is compared

The question for each mutant is whether the proof's type and the mutant are *definitionally equal*: whether Lean's
kernel takes one for the other, by unfolding definitions and computing, so that a proof of the one is a proof of the
other. A term's *normal form* is what is left when everything in it that can be unfolded or computed has been. A
*unit-like* type has one constructor, and that takes no data, so the kernel counts all its elements as one. The kernel
decides the question. There are two ways to ask it (`--method`; `normal` is the default):

- **`direct`**: the two terms as they are, the tool's first method. The kernel checks `fun h => h` against
  "the proof's type → the mutant", which makes it compare the two, and it is stopped after a number of its
  own steps ([below](#not-decided)). The figures of this page from release 10.0.0 and before were taken with
  the same question put by `Kernel.isDefEq`, without a bound. On the class and relation statements of ✱22–✱25 it is
  slow and memory-hungry: the statement and the
  mutant differ at one place deep inside nested definitions, and the kernel's lazy unfolding tries
  many unfoldings before it concludes "not equal". The full run with ✱25 that compared this way, on the
  Lean code and scripts of `07f82e0`, took 9142 s, 8519 s of it in these comparisons, and `/usr/bin/time` reported a
  maximum resident set of about 22 GiB (MEASURED; [below](#how-to-run)). ✱25·431 alone
  spent 3452 s comparing its 24 mutants.
- **`normal`**: each term is first brought to its normal form, and `Kernel.isDefEq` compares the two
  normal forms. The normal form is computed by the kernel's own `Kernel.whnf`, applied at the root and
  then, recursively, in every argument, under every binder (with a local variable, abstracted
  again afterwards) and in every binder type. The work is memoized for each statement: a subterm met
  again, such as a definition's parameter used twice, is normalized once, and equal results are kept
  as one shared copy. While one statement is treated, a binder of the same type with as many binders
  around it gets the same variable, so what a mutant leaves unchanged under a binder is met again too. The proof's
  type is normalized once for all of its mutants.

**Why the verdicts should be the same, and how far this is shown.**

1. Every step replaces a subterm by its weak head normal form, which the kernel reaches from it by its
   own reductions: β, δ, ι (with the K-like rule, and eta for structures on a recursor's major
   premise), ζ, projections, quotients, and the rules for Nat and String literals. So the two are
   definitionally equal. Definitional equality is a congruence (it holds under application and under
   binders), so each normal form is definitionally equal to its term.
2. If definitional equality were transitive on the four terms (the proof's type, the mutant, and their
   normal forms), the proof's type would equal the mutant exactly when their normal forms are equal.
   The kernel decides both questions, so it would give both the same verdict.

Lean's definitional equality is not transitive in general. These are the rules of its kernel (v4.34.1,
`src/kernel/type_checker.cpp` and `src/kernel/inductive.h`) that can break transitivity, or that
compare anything but the two trees, and what each needs in the terms compared:

| Rule (kernel function) | What it does | Needs, in the terms compared |
|---|---|---|
| proof irrelevance (`is_def_eq_proof_irrel`) | any two proofs of the same proposition are equal | a proof: a term whose type is a proposition |
| K-like reduction (`to_cnstr_when_K`) | a recursor of `Eq` (or any K-like type) computes on any proof of `a = a`, not only on `Eq.refl a` | a proof: the recursor's major premise (K-like types are propositions) |
| eta for structures (`try_eta_struct`) | `S.mk t.1 … t.n` equals `t` | an application of the constructor of a structure (one constructor, no indices, not recursive) to the projections of one term |
| eta for unit-like types (`is_def_eq_unit_like`) | any two terms of a structure with no fields are equal | a term of a unit-like type, or, after eta for functions, a function into one |
| string literals (`try_string_lit_expansion`) | a literal equals `String.ofList` applied to its characters | an application of `String.ofList`. That is a definition, so in a normal form it is unfolded, to an application of `String`'s constructor `String.ofByteArray`; a literal equals this by eta for structures |

The kernel's other rules are eta for functions, universe levels up to normalization, a Nat literal
against `Nat.zero` and `Nat.succ` (`is_def_eq_offset`), the Nat operations on literals (`reduce_nat`),
the shortcut that reduces a closed term compared with `Bool.true`, and lazy unfolding. Each identifies a
term with one it reduces to, or decides by the same reductions `nf` performs. None is known to break
transitivity, and the argument assumes that none does.

The audit once missed a case. A release review found this witness, now one of the planted cases
(`PMNfTest` in `scripts/mutation/StatementMutation.lean`):

```
def accRel (_ _ : Nat) : Prop := False
structure ProofBox : Type where
  proof : Acc accRel 0
noncomputable def pick (h : Acc accRel 0) : Nat :=
  @Acc.rec Nat accRel (fun _ _ => Nat) (fun _ _ _ => 0) 0 h
def witnessLeft : Prop := ∀ b : ProofBox, pick b.proof = 0
def witnessRight : Prop := ∀ _b : ProofBox, pick (Acc.intro 0 (fun _ h => False.elim h)) = 0
```

`direct` says the two are equal: it unfolds `pick` on both sides, and the two proofs of `Acc accRel 0`
are equal by proof irrelevance. Their normal forms are not equal: the recursor on `b.proof`, a stuck
projection, does not compute, and the one on `Acc.intro` computes `0`. So `pick b.proof ≡ pick
(Acc.intro …)` by proof irrelevance and `pick (Acc.intro …) ≡ 0` by ι, but `pick b.proof ≢ 0`. The
audit then checked only the heads of applications and the constants and variables standing alone. The
proof `b.proof` is a projection, so the audit was clean, and the comparison on normal forms would have
said "not equal" where `direct` says "equal". With the audit bypassed the two comparisons still
disagree on it; with the audit, it flags the projection, `direct` decides, and they agree.

A second release review found that the audit still decided differently from the kernel. It asked
whether a type is a proposition, or unit-like, by reducing it at the elaborator's default transparency,
which does not unfold a definition marked irreducible. The kernel ignores reducibility attributes. The
review's witness, now a planted case too:

```
def HiddenProp := Prop
def HiddenAcc : HiddenProp := Acc accRel 0
noncomputable def hiddenPick (h : HiddenAcc) : Nat :=
  @Acc.rec Nat accRel (fun _ _ => Nat) (fun _ _ _ => 0) 0 h
def hiddenLeft : Prop := ∀ h : HiddenAcc, hiddenPick h = 0
def hiddenRight : Prop := ∀ _h : HiddenAcc, hiddenPick (Acc.intro 0 (fun _ h => False.elim h)) = 0
attribute [irreducible] HiddenProp
```

The variable `h` is a proof, for the kernel: its type's type `HiddenProp` unfolds to `Prop`. The audit
did not unfold it, so it was clean, and the normal forms said "not equal" where `direct` says "equal",
as in the first witness. A projection whose type is `PUnit` behind an irreducible definition was
likewise not seen as unit-like.

A third release review found that a failed classification was remembered as a successful one. The
audit keeps the set of subterms it has checked for all normal forms of a statement, so that each is
checked once; the flag that makes a comparison fall back is kept for one normal form only. A subterm
entered the set before its classification. When the classification failed, that normal form fell back,
but a later mutant of the same statement containing the subterm skipped it, and its audit could be
clean. The review's witness, now a planted case:

```
def FailedSort := Prop
opaque failedProof : (p : FailedSort) → p → p := fun _ h => h
opaque failedObserve : ((p : FailedSort) → p → p) → Prop := fun _ => True
def failedFirst : Prop := failedObserve failedProof
def failedSecond : Prop := failedObserve failedProof ∨ False
def failedThird : Prop := failedObserve failedProof ∧ True
attribute [irreducible] FailedSort
```

Normalized in one state, in that order, the first two fell back: the type of `failedProof`'s type
cannot be inferred, because Lean's `getLevel`, which inference calls on a `∀`, reduces at the default
transparency whatever transparency is asked for and does not unfold `FailedSort`. The third then
audited clean and was decided on its normal forms, although they contain `failedProof`, a proof for the
kernel. Both comparisons rejected it, so no verdict differed, but the clean audit did not mean what it
says. Now a subterm enters the set only once its classification has succeeded, together with what it
found; a subterm whose classification failed is classified again wherever it is met, so every normal
form containing it falls back. That was chosen over keeping a second set of failed subterms: one set,
whose every member has its findings recorded, and no reliance on a second inference failing as the
first did (if it succeeded, its findings would be recorded like any other's).

So the run checks the normal forms for what the table needs:

- **The audit.** Every subterm of both normal forms is checked, each distinct subterm once. Is it a
  proof, that is, is its type a proposition? Is its type a unit-like type, or, under its `∀`s, the type
  of a function into one, and is it something else than that type's constructor? Is it an application of a
  constructor of a structure that may be `S.mk t.1 … t.n` for some term `t`? Each question is decided
  as the kernel decides it, whatever the reducibility attributes:
  - a proof: the type of its type, reduced by `Kernel.whnf`, is a sort whose level is zero up to
    normalization. This is the kernel's `is_prop`, which reduces by its own `whnf`;
  - unit-like: its type (or the result of its type under `∀`s), reduced by `Kernel.whnf`, is a structure
    with one constructor, no indices and no fields, as in the kernel's `is_def_eq_unit_like`. The
    constructor itself, such as `PUnit.unit`, is not flagged: where it is the only term of a unit-like type
    in the two normal forms, the rule has no two different terms to identify;
  - a structure's constructor: read from the head and the environment. The head of a normal form is
    already the kernel's weak head normal form, so a constructor hidden behind a definition has been
    unfolded. `S.mk a₁ … aₙ` is flagged unless one field `aᵢ` settles that it is not `S.mk t.1 … t.n`: a
    field that is not of a unit-like type (nor a function into one), and whose head, under its `fun`s, is
    not a projection `t.i` of `S`. For the normal form of `t.i`, when `t` is not itself such an application,
    is that projection, or a `fun` over an application of it, or the constructor of another structure
    applied to its projections, and that inner application is a subterm which is flagged on its own. This is
    not so where `t` is a String literal, whose projections compute, so this test passes `String.ofByteArray`
    applied to them. Its second field is a proof, and the audit flags that. A constructor that lacks a field is
    flagged.

  The types themselves are inferred by `inferType` at transparency `all`, which unfolds whatever the
  kernel unfolds. Inference only has to produce some type of the subterm, and any two are
  definitionally equal; the decisions are taken on the kernel's reduction of it. If inference or the
  kernel fails, the comparison falls back to `direct`, and so does every later comparison of the
  statement whose normal forms contain that subterm (above). Which subterms are checked, by the constructor of
  `Expr` a subterm has after `Kernel.whnf`:
  - an application (`app`) `h a₁ … aₙ`: the application, its head, and each partial application
    `h a₁ … aₖ` (0 < k < n), so every `app` node of the tree. The head is a constructor, a variable, a
    constant without a definition (an inductive type, an axiom, a stuck recursor) or a stuck
    projection. A projection's structure argument and every argument are normalized and checked in turn;
  - a function (`lam`): checked; its binder type and its body (under a variable) in turn;
  - a projection (`proj`), stuck because its structure argument is not a constructor application:
    checked, the projection itself and then its structure argument;
  - a constant (`const`), a variable (`fvar`), a literal (`lit`): checked;
  - a `∀` (`forallE`) and a sort (`sort`): types, whose type is a sort, so neither a proof nor
    unit-like nor an application; their binder types and bodies are checked;
  - metadata (`mdata`) and `let` (`letE`): `Kernel.whnf` removes metadata and reduces a `let` at the
    root, so neither survives; a loose bound variable (`bvar`) or a metavariable (`mvar`) cannot occur
    in a closed term whose binders are opened with variables. If one were met, the comparison would fall back.
- **The response.** If anything in a statement's normal forms is flagged, the flagged comparison and all subsequent
  comparisons of that statement are decided by `direct` instead, and the normal forms of its remaining mutants are not
  computed. A comparison made before the finding keeps its verdict: its own two normal forms were clean.
- **Across the mutants of a statement.** The mutants of a statement share the normal forms' state:
  the memo of normal forms, the shared copies, the set of subterms checked, and what the audit found.
  The audit holds for each comparison because of what that state may contain. A subterm is in the
  set of subterms checked only once its classification has succeeded, and what it found stays in the
  statement's findings, which every later comparison of the statement consults. A normal form enters
  the memo only if it was completed without a fallback, and then each of its subterms has been
  classified, in this statement, successfully. The shared copies only replace a term by an equal one.
  The state of a normal form that fell back (the count of steps, the flag itself) is reset for the next
  term. So for each comparison, every subterm of both normal forms has been classified successfully in
  the statement, and none was flagged. The planted case above checks the one way this once failed. A
  variable that stands for a binder is shared by binders of one type only, and never by two that are in scope
  together, so what is remembered of a subterm holds wherever it is met.
- **What the audit shows, and what it does not.** With a clean audit the two normal forms contain,
  at any position, no proof, no term of a unit-like type but its constructor, and no constructor of a
  structure applied as in `S.mk t.1 … t.n`, and every subterm is in weak head normal form. So the
  kernel's comparison of the two normal forms takes the trees apart in step and compares them as
  trees, up to the other rules above. Two things are not shown. First, that a proof, a constructor or a
  unit-like term that `direct` meets only inside a reduction that removes it from both normal forms
  (an ι step or a projection taken on both sides) cannot change `direct`'s verdict. Second, that the
  kernel's algorithm finds every equality of its own relation; both methods rely on it. So this is a
  conservative syntactic check with a fallback, not a proof of transitivity. The side-by-side check
  below is the evidence for the rest.
- **A mutant that is not well typed** may be counted as rejected if normalization succeeds. A direct type-checking error
  leaves it undecided. The tool does not check that each mutant is well typed: the check of all of them by the kernel had not ended after
  19 minutes when it was tried. None is known. Every operator exchanges a part for one of the same type, which keeps a
  term well typed unless the type of another part depends on it.
- **The result** (MEASURED, the full run under [How to run](#how-to-run), [measured
  code](#measured-code)). Nothing is flagged from ✱10 on, nor in ✱1–✱5, among 2,321,447 subterms
  checked (1,767,312 before the partial applications were checked; the same findings; ✱1–✱25, with an audit
  that flagged every constructor of a structure and every term of a unit-like type). The 36
  statements of ✱9 (`F9.f…`, PM/Found9/Star9.lean) are flagged: their normal forms contain `Reading.mk` (a reading of ✱9 is a structure) and `PProd.mk` and `PUnit.unit` (from Lean's
  compilation of the recursive definitions they unfold to). No proof is flagged anywhere. All 488 of
  their mutants, and 34 of their 36 controls, are decided by `direct`, which takes 0.3 s for them. These
  522 are all the fallbacks of the run, the same number as on `28757e6`, before the failed
  classifications were fixed: no comparison outside ✱9 meets a subterm whose classification fails, so
  that fault decided no comparison of the full run.
- **Why the statements from ✱38 on used to fall back.** The kinds of ✱38 are an inductive type `Arg`
  (PM/Star38.lean), and what a symbol of a kind is, and how it is eliminated, are recursive functions on it.
  Lean compiles these to `Arg.rec` with pairs, so for a kind that is a variable the normal forms contain
  `PProd.mk` and `PUnit.unit`. The audit flagged both wherever they stood, and in release 10.0.0 all 2,331
  mutants of the 387 statements of ✱38, ✱40–✱43 and ✱50–✱54 were left to `direct`. There, as on
  ✱22–✱25, the kernel unfolds two terms that differ at one place in many different orders. 1383 s of
  that run went into it, 614 s of them into ✱40·42, and on seven statements of ✱55 it did not finish. These
  pairs are not of the form `S.mk t.1 … t.n`, and `PUnit.unit` is the only term of its type there, so the
  audit now passes them, and the normal forms decide: ✱40·42 in 1.0 s, ✱55·43, which `direct` did not
  finish, in 4.3 s. Only 33 of the 36 statements of ✱9, with 479 mutants, are still decided by `direct`: their
  normal forms contain `PProd.mk` applied to a `fun` over a projection, which the audit does not tell from that form.
- **The planted cases.** The run fails unless the audit flags a proof (`rfl`, which normalizes to
  `Eq.refl`), five uses of `Prod.mk` (on the projections of its argument, the same with a `fun` around one, the
  same with a field of a unit-like type, the same with one that is a function into such a type, and one that lacks a
  field), the first
  witness's projection `b.proof` as a proof, the second witness's variable `h` as a proof, and two
  projections of a unit-like type, one plain (`PMNfTest.unitProjection`) and one whose type is `PUnit`
  behind an irreducible definition (`PMNfTest.hiddenUnitProjection`). It fails if the audit flags `Prod.mk`
  on the projections in the wrong order or on a literal, `Subtype.mk` on a literal, or `PUnit.unit`; the
  kernel must find the first four uses of `Prod.mk` equal to their argument, and these not. It fails if a flagged
  constructor, projection or closed proof is not flagged again when it comes back in a second statement. It fails if two nested
  binders of one type are given one variable, or if a proof bound beside a number is not flagged. It also fails unless the
  comparison of each witness takes `direct`'s verdict, and unless each of the third witness's three
  propositions, normalized in one state in that order, falls back to `direct`. The run records all of
  it (record `selfTest`: for each of the first two witnesses `direct` true, the normal forms with the
  audit bypassed false, the proof flagged, the verdict true; both projections; for each of the three
  propositions, under `failedClassification`, its normal form not reached, the audit clean, and the
  fallback); the report prints the witnesses and the number of the three that fell back, and
  `tests/test_statement_mutation.py` pins the record. A copy of the tool of `10fb7d0` whose audit leaves out
  projections fails on the first witness (checked). A copy of the tool of `28757e6` that decides "a proof" at
  the default transparency, as before, fails on the second; one that decides "unit-like" that way fails on
  the hidden projection (both checked). A copy of the tool of `608ba9d` that enters a subterm in the set of
  subterms checked before its classification, as before, fails on the third proposition (checked).

**The bound on a normal form.** A comparison also falls back to `direct` in two other cases. One is a normal form that
needs more than 200,000 steps, where a step is a call of `Kernel.whnf` on a term not met before in the
statement. The other is a kernel error. No verdict therefore depends on the bound. The bound counts
steps rather than seconds, so the fallbacks are the same from run to run. The largest normal form of
the full run on `608ba9d` needs 968 steps (✱25·491), that of the run on `46ccd5b` 11,647 (✱42·22), and no
comparison reaches the bound. A planted case checks that a
bound of three steps stops a term needing more. `PM_MUTATION_NF_BUDGET` sets another bound.

**The check that the verdicts are the same** (MEASURED, on the Lean code and scripts of `608ba9d`, the
code of the full run under [How to run](#how-to-run); [measured code](#measured-code)).
`mutate.py --compare-methods` runs both methods on every mutant and records both verdicts. It fails if
they differ anywhere. It ran in three parts:

| Statements | Mutants | Disagreements | Decided by `direct` (audit) | `direct` | `normal` | Memory |
|---|---|---|---|---|---|---|
| ✱1–✱22 (787 statements) | 13,556 | 0 | 522 (✱9) | 73.0 s | 24.8 s | 1.70 GiB |
| ✱23–✱24 (142) | 1,902 | 0 | 0 | 960.8 s | 26.4 s | 5.48 GiB |
| ✱25, all but ✱25·431 and ✱25·432 (68) | 1,006 | 0 | 0 | 1152.5 s | 25.5 s | 2.69 GiB |

The columns `direct` and `normal` give each method's comparison time in the same run, `normal` with the
audit of every subterm; memory is the run's maximum resident set (`/usr/bin/time -v`). On ✱23–✱25 most
of it is `direct`'s: `normal` alone on Part 2 of ✱24 and ✱25 peaked at 1.33 GiB. The third part ran at
71% CPU, the others at 100%. The controls agree too. All of ✱1–✱24 was compared: 929 statements and 15,458 mutants.
✱25·431 and ✱25·432 were left out of this check (`--skip`) because `direct` takes about an hour on each.

They are covered by the records of the two full runs instead. One is the earlier full run on the Lean
code and scripts of `07f82e0`, which compared by `direct`. The other is the full run by `normal` on
`608ba9d` described under [How to run](#how-to-run). The two give the same verdict on every mutant:
16,512 mutants of 999 statements, the 48 of ✱25·431 and ✱25·432 among them. They also agree on every
control, every tautology result and every printed mutant. Outside Part 1 their records differ only in
the timings, in the line numbers of 140 statements, and in what only the later run writes (`method`,
`fallbacks`, `normalMs`, `normalStepsMax` and `disagreements` for each statement, `fallback` for each
mutant, `method`, `nfBudget`, `auditNodes`, `auditProofs`, `auditStructCtors` and `auditUnitLike` in
the timing record, and a self-test record). In Part 1 the later run has
the 30 hypotheses of the check theorems, and three hypotheses whose types changed with ruling 64
([Results](#results)); line numbers differ there too.

Every mutant compared in these checks is rejected by both methods, and every control is accepted by
both. So the agreement on "accepted" rests on the 999 controls, since no mutant is accepted.

**The same check from ✱38 on** (MEASURED, the scripts of `9df6aab`). The full run of release 10.0.0
decided 2,331 mutants of ✱38–✱54 by `direct`, without a bound. The full run on `9df6aab` decides them on
their normal forms, and gives the same verdict on each, and on each control. The two runs
agree on every mutant they share, 21,466 of 1,854 statements: text, verdict and tautology result. For
✱55 there is the direct comparison made without a bound when the chapter was added: 542 mutants of 72 statements,
and 150 of the other seven before it was stopped. The normal forms give the same verdict on all 692.

For the seven statements of ✱55 that did not finish, and ✱40·42, `--compare-methods` with the bound of
20,000,000 steps gives both verdicts on 429 of 501 mutants, with no disagreement. On the other 72 `direct` was
stopped. 17 of these have a verdict from the runs without a bound; for 55, all of ✱55, the normal forms are the
only judge.

| | Mutants | `direct` stopped | `direct` | `normal` |
|---|---|---|---|---|
| ✱40·42 | 30 | 15 | 262 s | 2.0 s |
| ✱55·232 | 17 | 3 | 108 s | 1.7 s |
| ✱55·233 | 12 | 3 | 116 s | 1.2 s |
| ✱55·43 | 34 | 4 | 174 s | 4.8 s |
| ✱55·431 | 109 | 17 | 1753 s | 21.9 s |
| ✱55·44 | 241 | 20 | 1458 s | 46.7 s |
| ✱55·632 | 25 | 4 | 503 s | 4.7 s |
| ✱55·64 | 33 | 6 | 496 s | 6.0 s |

`tests/test_statement_mutation.py` reruns the side-by-side check on a fixed sample of 19 statements (about 20 s). The
sample takes 16 statements through ✱25, one per module except `PM.Star12`, and ✱38·1, ✱50·1 and ✱55·1. That test is part
of `tests/run_all.sh`.

**Time by chapter** (MEASURED, [measured code](#measured-code)). The time spent comparing, normal forms
and their audit included:

| | `direct` | `normal` |
|---|---|---|
| ✱22 | 71 s | 7.0 s |
| ✱23 | 261 s | 8.4 s |
| ✱24 | 699 s | 18.0 s |
| ✱25, all but ✱25·431 and ✱25·432 | 1153 s | 25.5 s |
| ✱25·431 | 3452 s | 0.6 s |
| ✱25·432 | 3282 s | 0.6 s |

The rows for ✱22–✱25 come from the side-by-side check above. Those for ✱25·431 and ✱25·432 come from
the records of the two full runs, `direct` from the earlier one (Lean code and scripts of `07f82e0`) and
`normal` from the run on `608ba9d`. `normal`'s time includes the audit, which infers the type of
every subterm of every normal form. The comparisons of the full run took 45 s in all before the audit
covered every subterm (code of `6aba237`), 276 s once it did (`10fb7d0`),
469 s on `28757e6`, and 74 s on `608ba9d`. The fall is one line (measured below): from
`10fb7d0` to `28757e6` the audit added a subterm to its set of subterms checked through a copy of the
state, so the set was shared and each insertion copied it; `608ba9d` inserts in place. The copying was
part of the rise from 45 s too; by how much was not measured on `10fb7d0`. In
the full run on `608ba9d` the statements from ✱9 on spent 72 s in their comparisons and 150 s in the
tautology test (`F.isTaut` in the kernel).

**The audit's cost** (MEASURED; [measured code](#measured-code)). Copies of the tool were
run side by side on Part 2 of ✱24 and ✱25 (140 statements, 2117 mutants), comparing on normal forms,
on the idle machine. The time in their comparisons: 40.1 s with `608ba9d`'s audit, 38.9 s with the
same audit deciding at the default transparency as before, and 30.4 s without the partial applications
(1,215,026 subterms checked against 937,354). So deciding by the kernel's reduction costs about 3%, and
checking the partial applications about a third, seconds in the full run; both are kept. A second set
of copies measured the insertion: 377.7 s with `28757e6` as committed, 41.9 s with only its insertion
made in place, and 42.4 s with `608ba9d`. The figures of the same comparison on `28757e6` (539.5 s with
its audit, 328.0 s without the partial applications) included the copying, which grows with the set,
and so overstated what the partial applications cost. A per-statement cache of each type's
classification saved 2% on `28757e6` and was not kept. Every copy gave the same verdicts.

**Part 2, re-elaborated (`--full`, ✱1–✱5).** A proof *term* is tied to its statement almost by
construction. A proof *script* is not: `by decide`, a decision procedure or `complete` would prove any
tautology. So each ✱1–✱5 mutant that is a tautology is compiled with the original proof script, with the
statement's definition `s…` replaced by the mutant. So is every 10th mutant that is not a tautology, and
the unchanged statement as a control. The primitive propositions ✱1·2–✱1·6 are left out. Their proofs
are `Thm`'s constructors, whose type is the statement itself, and there is no script to re-elaborate.
Their mutants are checked against the proof term only.

Only a tautology can have a proof at all, since ✱1–✱5 is sound (`PM.sound`). The tautological mutants are
therefore exactly the ones a proof by decision procedure could still prove.

### Not decided

A direct comparison can take the kernel hours, and many gigabytes of memory. So it is stopped, and
the mutant is then **not decided**: nothing is known of it. It is not counted as rejected, nor as accepted.
Quick and full list undecided mutants with reasons, by statement. Comparison mode reports aggregate stops, for each
module. In quick and full one that
`scripts/mutation/expected.json` does not list under `undecided` makes the run fail, and so does, in `--full`,
one listed there that is decided after all.

**There are none**: 37,009 mutants and 3,345 controls of ✱1–✱5, ✱9–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 are all
decided, and the list is empty (MEASURED, the full run on `eadb13e` and, for ✱74 and after, the runs on those chapters
alone, [Results](#results)).

What stops the kernel:

- **Its own steps**, with the default bound of 20,000,000 for one comparison (`--direct-steps N` sets another, 0 none). A step is
  one entry into the kernel's type inference, weak head reduction or comparison. The kernel counts them itself, for
  the option `maxHeartbeats`; no clock and no measure of memory enters, so the same comparison stops at the same step
  on every machine with the same Lean. The count runs on from one check to the next within a thread, so each
  comparison is given a task of its own.
- **Memory**, 8000 MB for the meta-program (`lean -M`). A kernel comparison that meets it is not decided, for that
  reason; if Lean meets it anywhere else, the run stops and fails. This does depend on the machine, and is there
  so that the system does not kill the run. The side-by-side check below, in which the kernel was stopped 72 times,
  had a maximum resident set of 2.2 GiB.
- **Any other error of the kernel**, recursion too deep for the stack for instance. Up to release 10.0.0 an error
  of the kernel in a direct comparison was counted as a rejection.

The bound applies to `direct` only. The comparison of two normal forms has none: with a clean audit it takes
two trees apart in step. Nor has a single step of a normal form, a call of `Kernel.whnf`, a bound of its own: a
statement whose reduction alone runs on would still hold up the run.

The bound is not what makes the check finish. With the bound alone, and every mutant left to `direct`, 15 of the
30 mutants of ✱40·42 and 4 of the 34 mutants of ✱55·43 would not be decided (MEASURED; the side-by-side check
from ✱38 on, below). Planted cases check it in every run: two comparisons that need more than 1000 steps, of an
equal and an unequal pair, are not decided with that bound, are accepted and rejected with the bound of the run,
and do not use up the steps of the next one.

## Results

The last full run is on the Lean code and scripts of `eadb13e`, with ✱1–✱5, ✱9–✱62 and ✱70–✱73. It was made for release
14.0.0, whose Lean code differs from that commit in comments only. It exited 0, "statement mutation: no unexpected
finding":

| | Statements | Mutants | Rejected by the proof term | Accepted | Not decided |
|---|---|---|---|---|---|
| ✱1–✱5 | 198 | 4668 | 4668 | 0 | 0 |
| ✱9–✱54 | 1656 | 16798 | 16798 | 0 | 0 |
| ✱55 | 79 | 1013 | 1013 | 0 | 0 |
| ✱56 | 47 | 436 | 436 | 0 | 0 |
| ✱60 | 47 | 230 | 230 | 0 | 0 |
| ✱61 | 44 | 247 | 247 | 0 | 0 |
| ✱62 | 28 | 73 | 73 | 0 | 0 |
| ✱70 | 43 | 341 | 341 | 0 | 0 |
| ✱71 | 139 | 1032 | 1032 | 0 | 0 |
| ✱72 | 114 | 841 | 841 | 0 | 0 |
| ✱73 | 74 | 605 | 605 | 0 | 0 |

The rows up to ✱71 have the counts of release 13.0.0's full run. Part 1 finds none of 9375 hypotheses unused in 7964
theorems. It compiled 1233 copies, each with one hypothesis replaced by `True` or one class argument removed (949 in
tactic proofs, 284 sampled from term proofs), and none is accepted; 288 hypotheses cannot be edited in the source. Of the
✱1–✱5 scripts, all 193 controls compile, and none of 1155 tautological mutants and 439 others does. 58 numbered theorems
with a suffix or in a namespace of their own are not taken. The run took 4056 s with 4 jobs, 1402 s of it in the
meta-program, on a machine doing other work.

The files on classes of p. 60, the map of ✱30 to ✱38, and PM/Types/, on typical ambiguity, on significance, that of ✱63 to
✱65 included, and on type indices, have no statement that Part 2 takes. Part 1 takes their theorems. For release 11.0.0
the search for a hypothesis in a proof was changed: a subterm that occurs at many places is searched once. In the proofs
of that map subterms are repeated so often that the quick run took 727 s without the change, and 31 s with it, on a
machine doing other work. The 7519 records of the two runs are the same but for their times.

The full run of release 13.0.0 is on `cf35e1e`, without ✱72, ✱73 and PM/Types/IndexArithmetic.lean: 7362 theorems with
8554 hypotheses, 1135 such copies, and 24,838 mutants of 2,281 statements. It took 3589 s with 4 jobs, 1625 s of it in the
meta-program. An earlier run for that release had accepted one copy: the helper theorem `full_total` of
PM/Types/TrueByShape.lean had a hypothesis that its proof handed on to itself and used nowhere else. It has been taken
out.

The full run of release 12.0.0 is on `86fe081`, without ✱70, ✱71 and the files on ✱63 to ✱65: 6755 theorems with
7690 hypotheses, 1034 such copies, and 23,465 mutants of 2,099 statements. It took 2583 s with 8 jobs, 912 s of it in the
meta-program. The one before that, on `a6a6271`, is that of release 11.0.0, without ✱60 to ✱62 and PM/Types/: 6232 theorems with 7034
hypotheses, 972 such copies, and 22,915 mutants of 1,980 statements. It took 2609 s with 8 jobs. The one on
`b6e1e79`, earlier again, has the same mutants as that of `a6a6271` with the same verdicts. It was made without the classes and
the map: 5554 theorems with 6258 hypotheses, and 829 such copies. It took 2312 s with 2 jobs, with a maximum resident
set of 1.2 GiB. The run on `46ccd5b`, earlier still, was made before the tool pinned which mutants there are and asked
for a verdict of each recompilation. It has the same mutants, with the same verdicts and tautology results. An earlier
run, on the scripts of `9df6aab` and without ✱56, gave the same verdict on each of its 22,479 mutants. It took 2560 s
with 4 jobs, 921 s of it in the meta-program; release 10.0.0's, without ✱55, had taken 5037 s with 8 jobs, 2380 s of
it in the meta-program. The comparisons of the statements that both have took 1793 s in the older and 207 s in the
newer.

The rest of this section describes earlier runs, which looked at the results in more detail.

Results below are from the full run on `608ba9d` (`mutate.py --full`; [measured code](#measured-code)),
comparing on normal forms, with ✱1–✱25 included. It ran to completion and exited 0: "statement mutation:
no unexpected finding". It took 11 min 43 s with 8 jobs
([below](#how-to-run)). A later full run, on the Lean code of `1b3c4e6`, in which eight proofs are
rewritten as explicit terms, is compared with the full run on the Lean code of `8b40786` under *Part 2,
re-elaborated* below. The earlier full run, which compared by `direct` on the Lean code and scripts of
`07f82e0`, found the same in Part 2, verdict for verdict (its records differ only in the timings, line numbers
and what the later run adds; [How a mutant is compared](#how-a-mutant-is-compared)), and the same
re-elaboration results, result for result; in Part 1 it counted fewer theorems and recompiled a slightly
different set of hypotheses (below).

**Part 1.** No unused hypotheses: 1784 theorems, 1039 hypotheses (520 premises, 478 class arguments, 41
unreferenced variables), and 0 unused, by both the plain and the refined test. The 313 check theorems are
among them; they were `example`s in the earlier run, which counted 1471 theorems and 1009 hypotheses, the
30 more hypotheses being those of the check theorems. The seven planted cases are flagged. Left out as
generated by Lean: 183 theorems, each with one of Lean's marks (101 lemmas of constructors, 17 of
inductive types, 7 equations of auxiliary recursors, 4 reserved equation-lemma names, 54 internal names).

A first version of the check told generated theorems apart by name, and it was wrong both ways. It
left out 22 theorems written in the source: 10 private theorems and 12 Prop-valued structure fields. It
also counted 9 generated ones (`brecOn.eq`, `ofNat_ctorIdx`). It reported 1134 theorems and 661
hypotheses. Before publication, a release review found a handwritten `eq_…` theorem with an unused premise
that the check passed over, and the fix found the rest. None of the 22 has an unused hypothesis.

Recompiled: 188 hypotheses were replaced by `True` (153 in tactic proofs, 35 sampled from term proofs),
and none of the copies compiles. In an earlier run a sample of the failures was read, to make sure each
fails for the expected reason inside the theorem. The earlier full run recompiled 190 (158 and 32): five
hypotheses of `PM.Pf.hy`, `qclsEqCongr` and `qrelEqCongr` counted as in tactic proofs while their premise
was filled in by a tactic (`:= by …`), which it no longer is ([KERNEL_CENSUS.md](KERNEL_CENSUS.md)), and
the longer list of term-proof hypotheses moves the every-25th sample.

26 of the hypotheses chosen cannot be edited in the source, so the term analysis is their only check:

- 11 anonymous premises of an arrow type `A → B`: 7 in `PM/Complete.lean`, 4 in `PM/Found9/Base.lean`;
- 15 hygienic names that a macro generates, in `PM/Found9/Simul.lean`.

The earlier run's sample also took the structure argument `self` of a Prop-valued field,
`PM.F9.Rep.assoc` in `PM/Found9/FromStar10.lean`, which cannot be edited either (27 in all).

**Part 2, against the original proof term.**

| | Statements | Mutants | Tautologies (from ✱9 on: skeleton) | Accepted by the proof term |
|---|---|---|---|---|
| ✱1–✱5 | 198 | 4668 | 1186 | 0 |
| ✱9–✱25 | 801 (577 `q…`, 188 `QL.t…`, 36 `F9.f…`) | 11844 | 1275 | 0 |

✱30–✱38 came after that run. In release 8.0.0 they were run alone, also comparing on normal forms: 481 statements and
2,672 mutants, none accepted by the proof term, in 209 s on one core of a machine doing other work. The term analysis of
Part 1, on the whole of that release, finds none of 3,416 hypotheses unused in 3,486 theorems. No hypothesis of these chapters
has been replaced by `True` and recompiled.

✱40–✱43 came later still. In release 8.2.0 they were run alone: 152 statements and 595 mutants, none accepted by the proof
term. The audit of the normal forms, as it then was, flagged these, so all were compared directly
([why](#how-a-mutant-is-compared)). The term analysis of Part 1, on the
whole of that release, finds none of 4,528 hypotheses unused in 4,374 theorems.

✱50–✱52 were run alone in the same way in release 9.0.0: 137 statements and 1,028 mutants, none accepted by the proof term. The
term analysis of Part 1, on the whole of that release, finds none of 5,064 hypotheses unused in 4,777 theorems.

✱53 and ✱54 were run alone in the same way in release 10.0.0: 85 statements and 659 mutants, none accepted by the proof term.
The term analysis of Part 1, on the whole of that release, finds none of 5,559 hypotheses unused in 5,102 theorems.

✱55 and ✱56 came after that release, and their 126 statements are in the full runs of release 11.0.0 and later. A first run
on ✱55 alone, comparing directly, did not finish on seven (✱55·232, ✱55·233, ✱55·43, ✱55·431, ✱55·44, ✱55·632 and ✱55·64).

✱60, ✱61 and ✱62 were first run alone, on normal forms, before the full run at the head of this section, which has the same
numbers of statements and mutants for them, and the same verdicts.

✱70 and ✱71, and then ✱72 and ✱73, were first run alone in this way too, before that full run, with the same numbers and the
same verdicts.

✱74, ✱80 to ✱85, ✱88 and ✱90 to ✱97 came after that full run. The comparison with the proof term was run on them alone, on
normal forms: 86 statements and 869 mutants of ✱74, 75 statements and 1,249 mutants of ✱80, 18 statements and 239 mutants of
✱81, 32 statements and 349 mutants of ✱82, 54 statements and 345 mutants of ✱83, 50 statements and 412 mutants of ✱84, 46
statements and 437 mutants of ✱85, 43 statements and 259 mutants of ✱88, 43 statements and 264 mutants of ✱90, 113
statements and 828 mutants of ✱91, 41 statements and 889 mutants of ✱92, 57 statements and 421 mutants of ✱93, 27 statements
and 267 mutants of ✱94, 58 statements and 1,772 mutants of ✱95, 82 statements and 1,562 mutants of ✱96, and 51 statements
and 563 mutants of ✱97. All were rejected and none was undecided. The term analysis of Part 1, on the whole library with
them, finds no hypothesis unused.

✱33·29 and seven statements of ✱54 were widened after that full run. ✱33, ✱34, ✱35, ✱38 and ✱54, whose files changed with
them, were run again, with the same numbers of statements and mutants and the same verdicts.

Mutants by operator, with the number that are tautologies:

| Operator | ✱1–✱5 mutants | tautologies | ✱9–✱25 mutants | skeleton tautologies |
|---|---|---|---|---|
| `orAnd` | 303 | 77 | 577 | 82 |
| `dropAntecedent` | 371 | 107 | 645 | 103 |
| `iffImp` | 133 | 97 | 473 | 97 |
| `negate` | 1982 | 60 | 4514 | 70 |
| `substOcc` | 1529 | 495 | 4619 | 594 |
| `swap` | 350 | 350 | 1016 | 329 |

Every control checks. The seeded ✱1·4 slip is `substOcc q p #1` of ✱1·4: not a tautology, and rejected.

**Part 2, re-elaborated.** All 193 controls compile. Of the 1155 tautological mutants, 14 compile, and none
of the 439 sampled non-tautologies does. The 14 are all `swap`s, in eight natural-deduction proofs: ✱4·7,
✱4·71, ✱4·72, ✱4·78, ✱4·79, ✱5·71, ✱5·74 and ✱5·75 (`PM/Replay2.lean`). These scripts (`ofPf <| by
unfold s…; split_iff; …`) name their hypotheses by position (`hy n rfl`) and name no formula. So they prove the
statement under any renaming of its variables, which is the same proposition. Every other re-elaborated
mutant of the same eight fails.

The eight are now explicit terms that follow PM's Dem. lines ([FIDELITY.md](FIDELITY.md)).
A full run on the Lean code of `1b3c4e6` (11 min 36 s with 8 jobs, a maximum resident set of about 1.7 GiB)
gives the same proof-term records as the full run on the Lean code of `8b40786`, apart from the timings and the
line numbers of the 188 statements of `PM/Replay.lean` and `PM/Replay2.lean`. Its re-elaboration differs: none of
the 1155 tautological mutants compiles, so the 14 renamings above no longer survive, and
`scripts/mutation/expected.json` no longer lists them.

Not re-elaborated: the 31 tautological mutants of the primitive propositions ✱1·2–✱1·6 (23 of them not
renamings). These propositions are `Thm`'s constructors and have no script. The 1155 and the 31 make up
all 1186 tautological mutants of ✱1–✱5.

### Survivors by category

| Category | Meaning | Found |
|---|---|---|
| harmless: PM's own superfluous premise | an unused hypothesis that PM's statement also has (cite the page) | none |
| our transcription weaker or stronger than PM | an unused hypothesis PM does not have, or a mutant accepted because our statement says less than PM's | none |
| a proof that does not use what it claims | an unused hypothesis the docstring or ledger says is used | none |
| a script that may decide the formula instead of following PM's derivation | a tautological, non-renaming mutant whose proof script still compiles | none |
| equivalent mutant | a renaming (`swap`), or a mutant definitionally equal to the statement | 14 script-level `swap`s in the run above; none in the run on the Lean code of `1b3c4e6` |

Findings that have been examined are listed, with their category, in `scripts/mutation/expected.json`.
Anything else makes the run fail, and so does an entry that `--full` no longer finds.

A part of the check should not fall away unseen:

- **Which statements and mutants there are.** The same file has, for each module, the number of statements, the number of
  mutants, and a digest of which they are: the name of each statement, and the operator, the number and the text of each
  mutant. `--full` fails on any difference, and `--quick` on one in its sample. Equal numbers would not do, since one
  mutant could be lost and another gained. After a chapter is added, the run fails and prints what to put in the file.
  `tests/test_statement_mutation.py` compares the numbers of statements with the source files, without Lean.
- **In every mode,** `--compare-methods` included, a statement without a mutant fails the run, and so does one whose own
  record gives another number of mutants than there are, and a statement or a mutant with two records.
- **What counts as a rejection by a proof script.** Only an error of Lean's in the theorem. The run fails if whether a mutant
  of ✱1–✱5 is a tautology is not known, or if the mutant has no source or one with a part that was not rendered; if there is
  an error in the mutant's own definition, or outside the statements; if Lean panics, or ends in any other way than with
  exit code 0 and no error or 1 and an error; and if Lean stops at a limit of its own (steps, recursion, memory). Before
  release 11.0.0 the tool looked only at how Lean ended, and only where a hypothesis is replaced.

### What a survivor would mean

An unused binder or surviving script calls for inspection.

- **An unused hypothesis.** The proof does not use it, so the theorem holds without it. PM's statement may have the
  premise too (harmless; the page should be cited), our transcription may have added it (weaker than PM), or a docstring
  or ledger row may claim a use the proof does not make.
- **A mutant accepted by the proof term.** The mutant is definitionally equal to the statement: the
  operator produced an equivalent formula, or the statement's definition is looser than it reads.
- **A tautological, non-renaming mutant accepted by the proof script.** The script may decide the formula rather than
  follow PM's derivation, or it may prove an equivalent reformulation. That is a question about the proof, not a wrong
  statement.
- **A non-tautology.** A verified proof of a non-tautology in ✱1–✱5 would contradict soundness (`PM.sound`). From ✱9 on the
  propositional skeleton may omit reasoning essential to the proof, so a mutant whose skeleton is no tautology can have
  one.

### What this says about the tie to PM's text

Leaving out the renamings, 836 one-change mutants of ✱1–✱5 are tautologies. A misreading of that shape
would pass `PM/Statements.lean`'s truth-table test. Every one is rejected by the proof term. For the 813
mutants of statements proved in the replay files, the proof script rejects them too. So such a misreading
would have broken its replay. In all but six of the 188 proofs a replay uses propositions that PM cites
([FIDELITY.md](FIDELITY.md#by-chapter)).

The other 23 are mutants of the primitive propositions ✱1·2–✱1·6. They have no script, so the term
check is their only check here. That check ties each constructor to the definition `s1_…` it is declared
with, and to nothing more: no replay derives a primitive proposition.

The statements of ✱1–✱5 are generated from `data/vol1.jsonl`. `tests/test_regeneration.py` checks that the committed
generated files agree byte for byte with regeneration from the repository's data. It fails on a line added by hand to any
of them, and on a formula of `data/vol1.jsonl` changed without regenerating. Agreement of that data with the printed text
is a separate question, which neither check asks.

From ✱9 on the statements are written by hand, with PM's formula quoted in each docstring. This trial
does not compare them with the text.

No fidelity problem was found.

## How to run

```
python3 scripts/mutation/mutate.py --quick   # 31 s in release 11.0.0, on a machine doing other work; in tests/run_all.sh
python3 scripts/mutation/mutate.py --full    # about 68 minutes with 4 jobs, see Results (--jobs N); in scripts/release_check.sh
python3 scripts/mutation/mutate.py --compare-methods [--modules M,…] [--only D,…] [--skip D,…]
```

`--direct-steps N` sets the bound of a direct comparison in any of them ([Not decided](#not-decided)).

`--method direct` makes `--quick` or `--full` compare the old way ([How a mutant is
compared](#how-a-mutant-is-compared)). `--compare-methods` runs Part 2 with both comparisons on every
mutant and exits 1 if they differ anywhere, if a module or declaration asked for has no statement, or if no mutant has
two verdicts. Where `direct` is stopped there is nothing to compare with, and the report counts these mutants apart. It runs on all of Part 2 or on the given modules or
declarations, and it takes as long as `direct` does (see the table there).

Both modes first run `lake build` on the modules the meta-program imports (`PM`, `Checks.PinnedStatements`).
The meta-program reads proofs from the build, so without that step a run after an edit would analyse the
proofs as they were at the last build. On an up-to-date tree the step takes about a second. If the build
fails, the run stops before analysing anything. `tests/test_statement_mutation.py` checks this order
without running Lean. To check it end to end, append the following to `PM/Derived.lean` and run `--quick`
without building first:

```
theorem eq_self_with_premise (n : Nat) (h : True) : n = n := rfl
```

The run rebuilds `PM/Derived.lean`, reports `eq_self_with_premise:h` as a NEW unused hypothesis, and
exits 1. Remove the line afterwards.

`--quick` runs Part 1 on every theorem (at release 2.0.0, 1791 theorems, the 316 check theorems
included, and 1039 hypotheses: 520 premises, 478 class arguments, 41 unreferenced variables; 0 unused),
and Part 2 against the proof term for a fixed sample of 13 ✱1–✱5 statements: ✱1·4, ✱1·6, ✱2·06, ✱2·15, ✱2·32, ✱2·74, ✱3·43, ✱3·47, ✱4·22, ✱4·7, ✱4·87, ✱5·32 and ✱5·75.
These are proofs from both replay files, all explicit terms, plus ✱1·4 (whose mutants include the ebook's
slip) and ✱1·6, which are constructors of `Thm`.
Here `F.isTaut` runs as compiled code rather than in the kernel. It is the same definition, and on the
sample it gives the same verdict on all 469 mutants. The run measured 8 s: Part 1 took 4.6 s, the sample
0.2 s, the build step under a second, and the rest is Lean's start-up. The sample could grow at little cost.
With the comparison by normal forms the verdicts of `--quick` are unchanged: run with `--method normal`
and with `--method direct`, it gives the same 1524 records apart from the method, the times and the
normal forms' step counts (`normalStepsMax`) in the 13 statement records, and the method, the times and
the audit's node count (`auditNodes`, 0 under `direct`) in the timing record (10 s and 9 s; [measured
code](#measured-code)).

`--full` runs everything above. Its time with ✱73 is given under [Results](#results). With ✱1–✱25, comparing on
normal forms, it measured 703 s, 11 min 43 s,
with `--jobs 8` (the default on an 8-core machine; [measured code](#measured-code)), on a machine doing
nothing else. These are the figures of one run, not a bound:

- the meta-program, 329 s: Part 1 5 s, the ✱1–✱5 statements 65 s, the statements from ✱9 on 253 s;
- re-elaboration, 61 s;
- hypothesis recompilation, 313 s.

The kernel's comparisons of each proof's type with its mutants, normal forms and their audit included,
took 74 s (3 s for ✱1–✱5, 72 s from ✱9 on), and the tautology tests 199 s (49 s and 150 s). The
meta-program is a single process; `--jobs` applies only to the recompilations. For the whole run
`/usr/bin/time -v` reported a maximum resident set of 2,037,348 kB (about 1.94 GiB), 439% CPU and
198,392 major page faults. On the code of `28757e6` (the same audit, inserting into its set
by copying it) the same run measured 1141 s, of which 777 s in the meta-program and 469 s in the
comparisons; its maximum resident set was 1,158,060 kB, with 1,426,772 major page faults, and a second
run of the same code took 1386 s. On the code of
`10fb7d0` (the audit at the default transparency, partial applications not checked) the
same run measured 899 s, of which 531 s in the meta-program and 276 s in the comparisons, and
1,551,856 kB; before the audit covered every subterm, on the code of `6aba237`, 979 s, 360 s, 45 s and
1,204,916 kB.

The earlier full run compared by `direct` ([How a mutant is compared](#how-a-mutant-is-compared)). With
✱1–✱25 it measured 9142 s, 2 h 32 min, on the Lean code and scripts of commit `07f82e0`.
Other work of this project ran on the machine during part of the run (a rebase with the standing checks,
then the verification of a fresh clone, then the Python tests). The run's own Lean process reached a
maximum resident set of 23,093,504 kB, about 22 GiB, on a machine with 24 GiB, with 247,331,127 major page
faults. The load average was not recorded. The figures are those of one run, not a bound:

- the meta-program, 8763 s: Part 1 5 s, the ✱1–✱5 statements 64 s, the statements from ✱9 on 8691 s
  (99% of the meta-program);
- re-elaboration, 72 s;
- hypothesis recompilation, 307 s.

Nearly all of that time went to the kernel's definitional-equality comparisons of each proof's type with
its mutants (`Kernel.isDefEq`): 8519 s, 97% of the meta-program. That time grows steeply with the nesting
of the class and relation definitions the statements are built from. By chapter, with the comparisons on
normal forms from `608ba9d` for contrast:

| | ✱1–✱21 | ✱22 | ✱23 | ✱24 | ✱25 |
|---|---|---|---|---|---|
| comparisons by `direct` (earlier run) | under 2 s | 70 s | 276 s | 689 s | 7482 s |
| comparisons on normal forms (`608ba9d`) | 18 s | 7 s | 10 s | 18 s | 22 s |

On the small statements of ✱1–✱21 computing and auditing the normal forms costs more than the direct
comparison saves. ✱9 takes 1.3 s of the 18 s: once a statement's audit has flagged something, the normal
forms of its remaining mutants are not computed.

A few statements took most of it, each with 6 to 52 mutants: ✱25·431 3452 s and ✱25·432 3282 s
(together 77% of the meta-program), ✱24·431 260 s, ✱24·432 241 s, ✱25·491 206 s, ✱25·493 166 s,
✱25·44 94 s, ✱23·93 71 s. The skeleton tautology tests of the statements from ✱9 on took 142 s.

For that whole run, `/usr/bin/time -v` reported a maximum resident set of 23,093,504 kB (about 22 GiB),
247 million major page faults and 118% CPU.

Both modes exit 1 on any finding not in `expected.json`, a mutant that is not decided included, or if a control, a
planted case or the seeded
case fails. Working files go to `.lake/mutation/`.

## Where it runs

The trial ended with a recommendation. The maintainer's ruling on checks settles where each tier runs:
long checks on our own machines, a small, fast subset on time-limited remotes and on the export path.
What is wired now:

- **`--quick` is standing**, in two places.
  - It is a step of `tests/run_all.sh`, so it runs on every push in CI. It covers
    Part 1 on every theorem (self-checking through its planted cases) and the 13 sampled statements, and
    it fails on a new unused hypothesis. It measured 8 s on an idle machine and 30–40 s on a loaded
    shared one, nearly all of it in the build step and Lean's start-up.
  - It is check 0 of `scripts/prove2me/verify.py`, the checks an export must pass before upload
    ([scripts/prove2me/README.md](../scripts/prove2me/README.md)). It runs on the copy of the commit
    exported, built with the platform's Lean v4.33.1, with that commit's own tool. It gives the same
    counts there as with the repository's Lean, and it fails on the planted unused hypothesis above. A
    commit older than the tool fails the check rather than skipping it, unless `--no-mutation` is given
    (for re-checking such a commit, for example the 1.0.0 export). Then the report records that the check
    was skipped and why, and for a commit that has the tool the option fails the check.
- **`--full` is run by hand**, in `scripts/release_check.sh`, with the other long checks, which from release
  5.0.0 on must pass before a release is pushed ([VERIFICATION.md](VERIFICATION.md#the-long-checks)). That means all of Part 2 and the
  re-elaboration, which can show that a script proves more formulas than its statement. It runs on our own machines only ([its time](#results)).
- **Hypothesis recompilation stays part of `--full`** (the maintainer's ruling 68). The
  recommendation called it optional: it found nothing beyond the term analysis. It took 313 s in the run on
  `608ba9d`, with ✱25, and costs only time on our own machines.
- **The generated statements** are compared with their data by `tests/test_regeneration.py`, a test in `tests/run_all.sh`.
  Whether that data agrees with the printed text is a separate question
  ([above](#what-this-says-about-the-tie-to-pms-text)).
