# How far each formalization of PM got

A survey of the formalizations of *Principia Mathematica*, this one included. The **Measured** column gives
the date each row was last measured and, where it was recorded, the commit. If your project's row is wrong or
out of date, please open an issue.

**License.** As in the companion [text audit](https://github.com/willmcginnis/principia-mathematica-text-audit),
this document is dedicated to the public domain under
[CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/); the legal code is in [LICENSE-CC0](../LICENSE-CC0).
The rest of this repository is under `MIT OR Apache-2.0` (see [the README](../README.md#license)).

Measured by us from each project's own files. Only facts and numbers are given here; no code or text from the
projects is included beyond the names and short expressions that the notes discuss.

**How to read it.** The unit is one of PM's own numbered propositions (✱N·M). Only *assertions* count. A numbered
assertion is an item classified as `assertion` in `data/vol1_items.json`. Definitions and primitive propositions are
excluded. Through ✱14, rules stated in words are also excluded. From ✱20 on, the count includes such items as ✱20·62 and
✱21·62, and includes ✱35·832 despite its missing assertion sign. Each cell reads **S / P / F**:

- **S**: the number of PM assertions in that range for which the project states a formal statement labelled
  with that PM number. Several declarations for one number count once.
- **P**: of those, the number with at least one completed proof of a statement so labelled. No `sorry`,
  `Admitted`, `postulate` or `axiom` stands in for the proof; it takes no extra hypothesis that is never
  discharged; and it does not depend on a PM assertion that the project leaves unproved, or on an admitted
  variant of an assertion, even where another version of that assertion is proved. Definitions, primitive
  propositions, rules stated in words and auxiliary constants that a project admits do not count against P. Nor
  does an assertion that PM takes as primitive in the method the project follows, as ✱10's alternative method
  takes ✱10·1 and ✱10·12 (p. 144); an assertion that a project takes as a rule or an axiom is not itself counted
  in P.
- **F**: of those proved, the number where the project itself records, *for that proposition*, that the proof
  follows PM's own proof. The record can be a ledger entry or a per-declaration tag. It need not say whether the
  proof also uses propositions PM does not cite, so F means the same for every project, ours included. **ns**
  means "not stated" per proposition. Project-wide claims, and PM's Dem. quoted beside a proof, do not count.

The denominator row gives how many assertions PM prints in each range (counted from the Gutenberg text with a
few corrections, [`data/vol1_items.json`](../data/README.md); for ✱20–✱97 our counts agree with the PM-MATS citation graph's to within about 2%, which is
agreement between two counts, not a measured error bound). Read every cell against it, and against the
**Emb.** and **Check** columns. In a *deep* embedding, P means the statement was derived from the project's
primitive rules. In a *shallow* one, P means the statement is proved in the host logic (for example classical
Coq or Lean), together with whatever the project admits there. That does not by itself show that the statement
is derivable from PM's primitive propositions; and where what a proof uses is inconsistent (note ‡), it does
not show that the statement holds.
**Check** says how P was established: `build` means we compiled the project; `static` means P comes from reading
and searching the source, with nothing compiled;
`D-recheck` means we re-ran the condensed-detachment proofs with our own checker. **Fits within PM**:

- **yes**: the embedding is deep; its formulas are built from PM's own primitive ideas (∼ and ∨, and (x) from
  ✱9 on); every rule used by a proof counted in P is one of PM's own primitive propositions for the method it
  follows (✱1·1–✱1·6 with ✱1·11; for ✱9–✱10 those of ✱9 or those of ✱10's alternative method; from ✱12 on also
  ✱12·1 and ✱12·11), and we have checked this against the source (for ✱12·1/✱12·11, the transcription); and no proof counted in P takes an extra
  assumption. An extra rule that no proof counted in P uses is allowed, and is noted in a footnote.
- **partly**: deep, and the rules are PM's ✱1 primitive propositions, but the formulas are built from other
  primitive signs.
- **not verified**: deep, but we have not checked that the rules are exactly PM's primitive propositions.
- **no**: shallow, or the rules are another axiom system. The column says what kind of foundation a project
  has, not how closely its proofs follow PM's: proofs in a shallow embedding can be built from instances of PM's own
  propositions, as principia-rewrite's are⁹.

| Project | Measured | Prim. | Emb. | Check | Fits within PM | ✱2–✱5 | ✱9 | ✱10 | ✱11–✱14 | ✱20–✱56 | ✱60–✱97 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **PM assertions (denominator)** | 2026-12-22, `data/vol1_items.json` at `363d9c5` | | | | | **188** | **28** | **48** | **123** | **1368** | **1480** |
| [ours](../README.md) (Lean 4) | 2026-10-12, `27b4f85` | PM ✱1·1–✱1·6; ✱10 alt. method; ✱12·1/✱12·11 | deep | build | yes for its PM propositions (✱1–✱5, ✱9–✱21); has an extra comprehension rule that no numbered PM proposition uses⁶ | 188/188/ns (historical count 177¹) | 6/4/ns | 48/46/ns | 123/123/123⁷ | 99/99/98⁷ | – |
| [l-pommeret](https://github.com/l-pommeret/Principia-Mathematica) (Lean 4) | 2026-10-11, `3fb187a` | PM ✱1·1–✱1·6, ✱1·11; ramified system | deep (shallow from ✱70) | build⁴ | yes for ✱1–✱5; not verified for its ramified ranges; no for its shallow ones⁵ | 188/188/171 | 28/26/21 | 35/34/34 | 71/68/66 | 183/128/88 | 160/151/98 (6 deep) |
| [Neo-Principia](https://github.com/MudroadWhite/Neo-Principia) (Rocq) | 2026-12-22, `752b04e` | host logic (classical Coq with propositional extensionality; three counted ✱14 proofs also use functional extensionality); from ✱9 on also admitted constants: PM definitions, primitive propositions and rules, auxiliary constants, and PM assertions left unproved | shallow | build¹⁰ | no | 186/186/ns² | 28/28‡/ns | 48/47‡/ns | 123/66‡/ns | 51/1/ns | – |
| [PrincipiaMathematica_Agda](https://github.com/yangg1g/PrincipiaMathematica_Agda) (Agda) | 2026-10-11, commit not recorded | Sheffer stroke; PM ✱1·1–✱1·6 | deep | static | partly (its primitive connective is the Sheffer stroke) | 188/188/ns | 28/0/ns | – | – | – | – |
| [principia-rewrite](https://github.com/LogicalAtomist/principia-rewrite) (Coq, its file PL.v) | 2026-12-22, `3f3bfc0` | host logic (classical Coq with propositional extensionality); ✱1·1–✱1·6 proved as Coq theorems | shallow | static | no | 188/188/ns⁹ | – | – | – | – | – |
| [luk-pmproofs](https://github.com/xamidi/luk-pmproofs) | 2026-10-11, commit not recorded | Łukasiewicz's 3 axioms + condensed detachment | CD text | D-recheck | no | 188/188/ns | – | – | – | – | – |
| [Metamath pmproofs.txt](https://us.metamath.org/mmsolitaire/pmproofs.txt) | 2026-10-11, version not recorded | ax-1–ax-3 + condensed detachment | CD text | D-recheck | no | 188/188/ns | – | – | – | – | – |
| [Metamath set.mm](https://github.com/metamath/set.mm) (pm\* theorems) | not measured | ax-1–ax-3 + ax-mp | – | – | no | not measured³ | | | | | |
| [ndrwnaguib/principia](https://github.com/ndrwnaguib/principia) (Lean 4) | 2026-10-11, commit not recorded | host logic (Lean + Mathlib) | shallow | static | no | 47/47/ns | – | – | – | – | – |
| [Lacrimae-Angeli](https://github.com/MudroadWhite/Lacrimae-Angeli) (Rocq) | 2026-12-22, `dbdd4ac` | a typed expression language of its own; ✱1·7, ✱1·71 and ✱1·72 as axioms | deep, begun | static | – | – | – | – | – | – | – |
| [PM-MATS](https://github.com/LogicalAtomist/PM-MATS) | 2026-12-22, `53c587c` | not a formalization: a map and a searchable table of PM's numbered items, showing what each item's demonstration cites and which demonstrations cite the item | – | – | – | – | – | – | – | – | – |

In a numerical column, "–" means that there is no formal statement counted in S. Elsewhere it means that the
column does not apply or that no assessment is given. "Not measured" means that we did not make the count. CD
text: a text file of condensed-detachment proofs.

‡ Neo-Principia describes itself as a shallow embedding and keeps
[an audit](https://github.com/MudroadWhite/Neo-Principia/blob/752b04e18a9f1106b7088f6bdd05932a1876f8b5/docs/5_audit.md) of its
known defects. Four admitted constants that its counted proofs use, stand-ins for PM's rules of generalization
(✱9·13, ✱10·11, ✱11·11), each imply `False` in Coq: `n9_13`, `n10_11`, `ch13.n10_11_pred` and `n11_11`. A proof
that depends on one of them, directly or through other theorems, does not by itself establish its statement.
This concerns those dependencies only: it does not show that any statement is false, and not every counted
proof from ✱9 on has such a dependency.

| PM range | Numbers counted in P | Every counted proof uses one of the four | At least one counted proof uses none |
|---|---|---|---|
| ✱2–✱5 | 186 | 0 | 186 |
| ✱9 | 28 | 25 | 3 |
| ✱10 | 47 | 35 | 12 |
| ✱11–✱14 | 66 | 56 | 10 |
| ✱20–✱56 | 1 | 0 | 1 |

At ✱10·253 the counted proof that uses none gives only one direction of PM's equivalence (note ¹⁰). The counted
proofs of ✱2–✱5 rest on at most classical logic and propositional extensionality. The others are complete
relative to the admitted constants they use. We did not check whether those constants, leaving these four aside,
are consistent together.

<details>
<summary>Why each stand-in implies <code>False</code></summary>

By ✱9·13 and ✱10·11, when φy is asserted for a real variable y, (x) . φx may be asserted; ✱11·11 is the analogue
for two variables. The four constants are admitted instead as implications from given arguments.

- `n9_13` and `n10_11` say `φ Y → ∀ x, φ x`, for a given `Y`. Take the identity for `φ` and `True` for `Y`. The
  result is `∀ x : Prop, x`; apply it to `False`.
- `ch13.n10_11_pred` says the same where the variable is a function. Take `f ↦ f True` for `φ` and the identity
  for `Y`, and apply the result to the function that is always `False`. (Chapters 14 and 20 declare constants of
  the same name, which no counted proof uses.)
- `n11_11` says `φ Z W → ∀ x y, φ x y`, for a given `Z` and `W`. Take `x, y ↦ x` for `φ` and `True` for both `Z`
  and `W`, and apply the result to `False` and `True`.

We compiled all four derivations.

</details>

¹ A historical figure. At `27b4f85` we counted 177 proofs of ✱2–✱5 as following PM's. That classification overstated what
the ledgers establish. They recorded 112 proofs without additional propositions and 65 with them. The other 11 were recorded as having no PM proof to follow, because our parsed transcription data had no
Dem. lines for them; PM prints a Dem. for each, and they are now written from it ([FIDELITY.md](FIDELITY.md)). 112 + 65 +
11 = 188. The ledgers compare citations. Today six of the 188 proofs use none of the propositions PM cites
([FIDELITY.md](FIDELITY.md#by-chapter) names them).

² The project also proves ✱4·8 and ✱4·81, under the names `n_8` and `n_81`. They are not counted, because S goes
by the full PM number in the name.

³ set.mm was not measured.

⁴ Built by us (Lean v4.30.0, upstream commit `3fb187a`, 319 jobs, no errors). P was mapped
statically from names and proof status; the build confirms they compile. F comes from the project's own
per-declaration tags, which we did not verify. The project also states 404 assertions from Vols II–III, 375
of them with proofs, all in its shallow part (no denominator here).

⁵ For ✱1–✱5 its rules are ✱1·1, ✱1·11 and ✱1·2–✱1·6. Its ramified system has 20 rules, each labelled with a PM
number: the same seven, ✱9·1, ✱9·11–✱9·13, ✱10·1, ✱10·11, ✱10·121, ✱10·122, ✱11·07, ✱11·1, ✱11·11, ✱12·1 and ✱12·11 (the
axiom of reducibility). By their numbers, those of ✱1, ✱9 and ✱12 and ✱11·07 are primitive propositions of PM, those of ✱10
are primitive in ✱10's alternative method (p. 144), and ✱11·1 and ✱11·11 are propositions that PM proves from ✱10·1 and
✱10·11 (p. 159). We have not compared what each rule says with the print. 59 PM numbers have deep proofs that take an extra hypothesis that is never discharged,
such as an assumption about carrying reducibility across scopes; those are counted as not proved, unless the
same number has another, unconditional proof.

⁶ Our row was measured at commit `27b4f85` of this repository, which we built. Every
PM proposition counted in P is derived from PM's primitive propositions: ✱1·1–✱1·6, those of ✱10's alternative
method, and ✱12·1 and ✱12·11. The system also has an opt-in comprehension rule (our reading of ✱9·15/✱10·122); no
PM proposition counted in P uses it. `RedCheck.lean`, which follows each proof down to the rules, finds 1 of
the 485 declarations it treats as PM propositions using it, the helper `q12_1_of_var` (not a numbered PM
proposition). Besides the rule's own statements, 9 other declarations that are not PM propositions
(metatheorems about the system, the trap and the styles of predicativity) also use it. Consistency is proved in a
finite model with no Lean axioms, stated at the model's variables (see [SEMANTICS.md](SEMANTICS.md)). The formula type
also contains terms that correspond to no finite PM formula; there is no adequacy theorem yet (see
[SEMANTICS.md](SEMANTICS.md)).

⁷ ✱11–✱14: all 51 ✱11 assertions, all 25 of ✱13 and all 47 of ✱14, ✱14·3 as a schema, not as printed. As printed
it takes propositions as apparent variables, and the formalization's types, following p. 172, have none. So the
Lean statement is one theorem per instance, with PM's antecedent (p, q real) as a premise to be proved, not assumed;
this repository proves it for every truth-function built by ✱1–✱11's processes (p. 193). Whether to add a type
of propositions is an open design question ([TYPES_DESIGN.md](TYPES_DESIGN.md) §5, Q8). ✱12 has no assertions: ✱12·1 and ✱12·11 are primitive propositions,
here primitive rules. F comes from the per-proposition ledgers, which record what PM gives for each proof and what the
Lean proof uses. One ledgered proof is left out of F: by its row, ✱20·59 is not proved by its Dem. As in
[FIDELITY.md](FIDELITY.md), `pm-lines` means that the proof uses only the propositions PM cites (with the steps PM
leaves tacit), `pm-lines+extra` that it also uses at least one that PM does not cite: ✱11 34/17, ✱13 12/13, ✱14 9/38⁸
(123 in all). ✱20–✱56: 53 of ✱20's 55 assertions and 46 of ✱21's 48, F = 98⁸: ✱20 18/33 and ✱21 12/32, plus two numbered
propositions in each that are proved as rules (✱20·62, ✱20·633, ✱21·62, ✱21·633, all `pm-lines`), less ✱20·59.
✱20·631, ✱20·632, ✱21·631 and ✱21·632 concern significance and are built into the syntax, so they are not counted.
✱20·4, ✱20·41, ✱21·4 and ✱21·41 use classes of classes (✱20·03, ✱20·08, ✱20·081, ✱21·03, ✱21·08–✱21·083), built
as printed. Not done: ✱14·3 as printed; ✱30 onward (✱22–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97, proved after this row's commit `27b4f85`, are not
counted in the row: [PROGRESS.md](PROGRESS.md)); whether, with comprehension and without reducibility, the matrix
style with the p. 55 reading proves p. 171 (1)'s existential (in that system no two styles of predicativity prove the
same formulas at every variable family, as schemas uniform in the variable family show: `styles_not_equiv`,
[TYPES_DESIGN.md](TYPES_DESIGN.md), test S2); an adequacy theorem; and functions of three or more arguments.

⁸ [FIDELITY.md](FIDELITY.md) gives three readings of the ✱11, ✱13, ✱14, ✱20 and ✱21 counts, which differ in whether the
structural steps PM leaves unstated (what FIDELITY.md calls "glue": joining the lines of a displayed chain, putting factors in order,
carrying a step under (∃x)) count as tacit or as extra: strict (all glue extra), as recorded (the ledgers'
`fidelity` field) and all glue tacit. The counts shown here are the ones as recorded, in which joining chain
lines is tacit (PM p. 123: "The use of ✱4·22 will often be tacit") and the other glue is extra. We do not choose
among the readings; all three are in the fidelity table of
[FIDELITY.md](FIDELITY.md) (section "The three counts").

⁹ The row is about the Coq file `PL.v`; the repository also holds the TeX package `principia` and other
material. Each of the 188 ✱2–✱5 proofs is built from instances of earlier numbered propositions of PM, joined by
tactics for steps such as modus ponens, syllogism and conjunction (`MP`, `Syll`, `Conj`), with PM's definitions
applied by rewriting. In 53 of them one side of a proved equivalence is also replaced by the other, through
Coq's propositional extensionality. In 23 of the 188 proofs the source marks individual steps with the comment
`(*Not cited*)` or `(*not cited*)`. A mark can stand at a further use of a proposition PM does
cite, as at the second use of ✱4·77 in ✱5·53, and some uses of propositions PM does not cite are unmarked, for
example ✱2·32 in ✱3·2. The marks do not say whether a proof as a whole follows PM's, so F does not count them.

¹⁰ Built by us (upstream commit `752b04e`, the project's own `make`, Coq 8.20.1 in the container image its CI
uses, no errors). S comes from the names of the declarations in `pm/ch*.v` that bear a full PM assertion
number. We ran Coq's `Print Assumptions` on each of those declarations. A declaration counts towards P when it
is proved and none of the constants it rests on is an admitted PM assertion or an admitted variant of one.
Declarations are grouped by PM number, whether or not their statements are the same. Three numbers have two
counted declarations each. At ✱10·23 both state the same equivalence, and one of the two proofs uses none of
the four stand-ins of note ‡; at ✱10·252 both state the same equivalence, and neither proof uses one. At
✱10·253 the statements differ: `n10_253`, whose proof uses none, states that ∼{(x) . φx} implies (∃x) . ∼φx,
and `n10_253_alt`, whose proof uses `n10_11`, states PM's equivalence. All three numbers are among the 12 in
✱10 with a counted proof that uses none.

**Of the deep formalizations, as this table measures them, l-pommeret's has proofs in the latest
chapters.** Its ramified system includes ✱12·1 and ✱12·11. We built it at `3fb187a`. It records per
proposition whether a proof follows PM's; our ledgers record what PM gives for each proof and what the
Lean proof uses.

**How types are treated.** Two of the deep formalizations in the table have PM's types and ✱12·1 and ✱12·11: l-pommeret's, as
we read it at `3fb187a`, and ours.

| | l-pommeret | ours |
|---|---|---|
| Types | individuals; propositions of each order; functions of any number of arguments, with the order of their values and an excess | individuals; functions of one and of two arguments, with an excess; no type of propositions |
| Formulas | finite data, each with its order; a variable is a place in a list of types | built with functions of the host language (`QF`). Beside them there is a finite calculus (`PM/Types/Finite.lean`), into which the proofs of the library are not carried |
| Typical ambiguity | many theorems have the types as parameters, so that one Lean proof serves many types. `TypicalAmbiguityToy.lean`, which calls itself an isolated architecture test, declares one formula once, with its type as a parameter, puts it at two types, and proves that the two types differ. It says that it does not claim that PM's convention "has already been reconstructed in full". We found no theorem there that turns a proof at one type into a proof at another | the propositions have the types as parameters, likewise; and there are theorems that turn a proof into one at higher types ([TYPICAL_AMBIGUITY.md](TYPICAL_AMBIGUITY.md)) |
| Significance | ✱10·121 and ✱10·122 are kept as statements of their own kind, each with a rule that gives it for every typed formula φx̂ with one place for an apparent variable and any number of real variables | ✱10·121 and ✱10·122 have no rule and are not proved. ✱10·121 is built into the syntax, which fixes the types of arguments. Of ✱10·122 one half is, and its converse is not, since a type may have nothing in it. For a small part of the signs there are the conditions for a formula printed without types ([SIGNIFICANCE.md](SIGNIFICANCE.md)) |
| ✱63–✱65 | PM's text is recorded, and no proposition of these numbers is derived in its ramified system; its files say that relative types are not yet defined in the syntax | not formalized |

Its finite formulas are nearer to PM's page than ours are, and it has types that ours lacks.

**Where proofs go beyond PM's citations.** At least four projects in the table, ours among them, record
something about this, each in its own way:

- Ours: the ledgers list, for each proof they cover (at release 4.0.0: ✱2–✱5, ✱9 by its own method with the four
  ✱10 propositions it proves, ✱11, ✱13, ✱14 and ✱20–✱25), the propositions it needs, beyond the steps PM leaves
  tacit, that PM does not cite.
- l-pommeret: for 151 of the 188 ✱2–✱5 propositions, the metadata at `3fb187a` gives both the dependencies it
  attributes to PM's demonstration (`printed_dependencies`) and the PM numbers it associates with the Lean proof
  (`normalized_dependencies`). The first list can include a rule PM leaves tacit, as ✱1·11 at ✱3·2. For 78 of the
  151 it also lists the numbers it counts as additional (`added_beyond_print`). The project's status document
  reports how many proofs reach a proposition by a route PM does not print.
- principia-rewrite: at `3f3bfc0` the source marks individual steps as "Not cited" in 23 of its ✱2–✱5 proofs⁹.
- Neo-Principia: at `752b04e` the source marks individual steps in the same way in 22 of its ✱2–✱5 proofs. By its
  own account, its ✱1–✱5 are inherited from Landon Elkind's formalization.

This repository's proofs can be checked by building it ([build steps](../README.md#build-and-check)). Its row's
fidelity counts come from its ledgers (`data/*_ledger.json`), not from the build; which rules each theorem uses
comes from the rule table in [VERIFICATION.md](VERIFICATION.md), which `RedCheck.lean` cross-checks against the proofs.
