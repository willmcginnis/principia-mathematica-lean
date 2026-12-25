# Fidelity: how closely the proofs follow PM

A proof can be correct without being PM's proof. This page says how each Lean proof is compared with the
proof PM prints, what the labels in the ledgers mean, and how the counts are made. The ledger files and their
fields are described in [data/README.md](../data/README.md); the counts below are re-made by
`python3 data/fidelity_counts.py`.

## The standard

The ledgers cover ✱2–✱5, ✱9 by its own method, and each formalized chapter from ✱11 on. A row compares the citations of the
proof with those of PM's *Dem.* or bracketed hint where one is given. Where PM refers to an earlier proof instead ("Proof as
in ✱35·93", or the note after ✱32·35 for ✱32·31 to ✱32·35), the comparison is with that proof. For 37 propositions of ✱33,
✱35 and ✱43 PM prints no proof, hint or reference. Thirty-two rows make the comparison with the proof of an earlier
proposition, and ✱43·102's with that of the later ✱43·2. The other four record how ✱35·473, ✱35·474, ✱43·1 and ✱43·101 are
derived from ✱35·471, ✱35·472, ✱38·1 and ✱38·101 respectively. A Lean step may combine several printed steps, and a printed
step may require several Lean steps. The ledgers compare citations. The ledgers and comments describe some differences of
steps. Steps that PM leaves tacit throughout are done silently, and a file header lists them: `PM/Replay2.lean`'s for ✱2–✱5,
and `PM/Star11.lean`'s from ✱11 on (Syll, ✱3·2, ✱4·21, ✱4·22, the definitions, and ✱10·11 with ✱10·27/271/28/281, pp.
161–162). Every other proposition a proof needs is recorded per proposition, in a ledger, with the reason except in the first
ledger of ✱2–✱5. The docstrings of ✱9–✱10 name tacit steps.

The first ledger of ✱2–✱5, for the 103 proofs of `PM/Replay.lean`, lists the propositions that a proof adds,
without a reason for each, and does not compare the proofs step by step.

## The labels

Each ledger row has a `fidelity` field:

- **`pm-lines`**: the proof uses only the propositions cited in the proof or hint that it is compared with (translated,
  where that is another proposition's), and the steps PM leaves tacit throughout.
- **`pm-lines+extra`**: the proof uses at least one proposition that is not cited there. `extra_used` lists them and
  `reason` says why. The label does not say how closely such a proof keeps to PM's lines. ✱20·59 is not proved
  by its Dem., nor ✱35·94, ✱35·941 and ✱35·942 by their hints. In ✱5·36, ✱5·54, ✱20·19, ✱21·19, ✱30·41, ✱37·12, ✱37·24, ✱37·702,
  ✱37·703 and ✱38·24, among others, a proposition that PM cites is not used, and the row says why.
- **`unchanged`**: PM gives no demonstration or hint (the item is a primitive proposition, or the
  transcription has neither), so the earlier proof is kept (here the two rows of ✱12).

The ✱2–✱5 ledger of `PM/Replay.lean` is older and uses tags instead: `FAITHFUL` (only the propositions PM
cites, and the tacit steps listed in the row's `tacit` where it has one) and `REPAIRED` (at least one that
PM does not cite, listed in `extra`). See [data/README.md](../data/README.md) for how
it combines with `replay2_ledger.json`.

**What "use" means.** In both ledgers of ✱2–✱5 a proof *uses* a proposition if it refers to it, itself or through a
derived rule of `PM/Derived.lean` that it names. What a proof writes out without referring to it is not counted. So the
proof of ✱2·36 is not said to use Syll, although it writes out two instances of ✱2·05 from Sum; and that of ✱5·14 is not
said to use Simp, although it writes out one of ✱2·02 from Add. PM gives three names to several propositions each, Simp,
Syll and Transp. A citation by such a name counts as used if the proof uses one of them, and the row lists each one it uses,
also where the proof uses it only for a step in `tacit`.

## Glue

`glue` is a separate field of the ✱11, ✱13, ✱14, ✱20, ✱21, ✱22, ✱23, ✱24, ✱25, ✱30–✱38, ✱40–✱43,
✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 ledgers. It leaves `fidelity` unchanged and lists the propositions a proof uses only for structural
moves PM leaves unstated, each with its kind (`glue_kind`):

- **`chain`**: joining the lines of a displayed chain. These are the `Trans` instances of `PM/Chain.lean`:
  ✱4·22 for two ≡ lines; ✱3·43, ✱2·02, ✱2·83 or ✱2·05 under a hypothesis; ✱3·26 where a ≡ line is followed
  by a ⊃ line. In ✱24, a chain of identities of classes, "α = β [✱x] = γ", is joined the same way by
  ✱20·22, the transitivity of identity of classes (the `Trans` instances of PM/Star24.lean), and in ✱25 a
  chain of identities of relations by ✱21·22 (PM/Star25.lean); PM states no warrant for leaving it tacit
  beyond that for ✱4·22 ("The principle is the same", p. 123), so the strict count below counts it as
  extra.
- **`order`**: putting factors, disjuncts, members, antecedents or apparent variables in the order the next
  cited proposition needs (✱4·3, ✱3·22, ✱4·31, ✱4·32, ✱2·04, ✱2·06, ✱4·21, ✱11·2, ✱11·23, with ✱4·36,
  or ✱4·38 and ✱4·2, inside such a permutation).
- **`under-exists`**: carrying a step under an apparent variable, (x) or (∃x): ✱10·11 with ✱10·21, ✱10·27,
  ✱10·271, ✱10·28 or ✱10·281, and their forms for two variables, ✱11·11·33·34·341 (✱11·33, the form of
  ✱10·271, first used so in ✱25). The steps ✱10·11 + ✱10·27/271/28/281 are tacit where a
  row's own proof takes them (pp. 161–162, below); taken inside a helper lemma, or with ✱10·21, which that
  passage does not cover, they are listed as `under-exists` glue.

**PM's warrant** for leaving the first kind unstated: "The use of ✱4·22 will often be tacit" (p. 123), as Syll
is in a chain of implications (✱2·31, pp. 109–110; Introduction p. 9). `PM/Chain.lean`'s header gives these
passages.

**A hypothesis carried along a chain.** PM explains "a . ⊃ . b . ⊃ . c" as the assertions a ⊃ b and b ⊃ c (✱2·31, pp. 109–110). In
some chains that begin with "Hp . ⊃" a link holds under Hp and not by itself. At ✱37·68, ✱40·42 and ✱40·45 PM writes Hp in the
reference of such a step. At ✱30·41 (2), ✱60·38 (4) and ✱71·58 (2) it cites an earlier line that has Hp, and at ✱37·353, ✱37·69,
✱62·51 and ✱71·53 it does neither. These last two lists have eight links in seven Dem.s, since ✱71·53 has two. We understand these
links as retaining Hp. This is an interpretation of the proofs, beyond the chain convention of ✱2·31. The list may be incomplete.

The `fidelity` field counts chain glue as tacit and the other glue as extra. So `extra_used` lists neither
chain glue nor a step in the row's `tacit` list; `data/fidelity_counts.py` reports any row that does.

**An equivalence read as an implication.** PM passes from p ≡ q to p ⊃ q (or q ⊃ p) without citing
anything: p ≡ q is (p ⊃ q) . (q ⊃ p) by definition (✱4·01), and Simp (✱3·26, ✱3·27) takes one factor. The
ledgers count this step as follows.
- Outside a displayed chain it is the tacit "definitions" step of every row's `tacit` list, so it is not
  listed. In Lean it is `qiffMp` or `qiffMpr`, or ✱3·26 or ✱3·27 written out on (p ⊃ q) . (q ⊃ p).
- Inside a displayed chain, where a ≡ line is joined to a ⊃ line (the `Trans` instances `transIffImp` and
  `transImpIff` of `PM/Chain.lean`), it is chain glue: ✱3·26 is listed in `glue` with kind `chain`, as for
  ✱14·145 and ✱20·14.
- Simp on any other product (dropping an asserted factor, taking one factor of a hypothesis) is an
  ordinary step, listed in `extra_used` unless PM cites it. If a proof uses ✱3·26 both ways, it is listed
  once, in `extra_used` (✱14·142).

**A line that is a definition.** A definition is a macro in Lean, so a line PM takes by a proposition that
only restates a definition (✱13·1, ✱14·1, ✱14·11, ✱20·1, ✱21·1, or ✱4·2 with a definition) is often the
same Lean statement as the line before, and the proof uses nothing for it. Such a citation is listed in
`cited_unused`, with the reason "the ✱14·1 line is the definition (✱14·01, a macro in Lean)". A
definition itself (✱14·01) is listed in `cited_used` only where the proof states or uses the Lean
declaration that realizes it (`QF.desc`).

`Checks/LedgerCheck.lean` applies these rules to every row of the ledgers of ✱11–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74,
✱80–✱85, ✱88 and ✱90–✱97, and of ✱9's own ledger, in both directions: each proposition a proof uses is listed in its row, and each proposition a row
claims as used (`cited_used`, `extra_used`, `glue`) is used by its proof, through helpers; a definition counts as used where its
realizing declaration is referenced, and ✱1·2–✱1·6, ✱10·1, ✱10·11, ✱10·12, ✱12·1, ✱12·11 and the rule (✱1·1, ✱1·11) where their
constructor is applied. A row lists ✱3·26 or ✱3·27 as extra or glue only if its proof uses it in one of the listed ways. LedgerCheck
does not read the ✱2–✱5 ledgers. `tests/test_prove2me_explanations.py` compares those with the names in the Lean source.

## The three counts

Since counting glue one way or the other is a choice, `data/fidelity_counts.py` gives three counts of
`pm-lines` / `pm-lines+extra` for each chapter with a ledger. All three are shown here; that is the
maintainer's decision ([TYPES_DESIGN.md](TYPES_DESIGN.md) §5, Q7). The counts are for
release 15.0.0 (`python3 data/fidelity_counts.py`).

| Chapter | strict (all glue extra) | as recorded (`fidelity`) | all glue tacit |
|---|---|---|---|
| ✱11 (51) | 34 / 17 | 34 / 17 | 39 / 12 |
| ✱13 (25) | 12 / 13 | 12 / 13 | 16 / 9 |
| ✱14 (47) | 8 / 39 | 9 / 38 | 13 / 34 |
| ✱20 (51) | 18 / 33 | 18 / 33 | 19 / 32 |
| ✱21 (44) | 12 / 32 | 12 / 32 | 14 / 30 |
| ✱22 (72) | 19 / 53 | 19 / 53 | 21 / 51 |
| ✱23 (72) | 19 / 53 | 19 / 53 | 21 / 51 |
| ✱24 (70) | 14 / 56 | 16 / 54 | 16 / 54 |
| ✱25 (70) | 14 / 56 | 15 / 55 | 17 / 53 |
| ✱30 (31) | 15 / 16 | 15 / 16 | 15 / 16 |
| ✱31 (25) | 2 / 23 | 2 / 23 | 5 / 20 |
| ✱32 (38) | 4 / 34 | 4 / 34 | 4 / 34 |
| ✱33 (69) | 1 / 68 | 1 / 68 | 1 / 68 |
| ✱34 (53) | 3 / 50 | 4 / 49 | 6 / 47 |
| ✱35 (97) | 4 / 93 | 4 / 93 | 6 / 91 |
| ✱36 (23) | 6 / 17 | 6 / 17 | 6 / 17 |
| ✱37 (132) | 6 / 126 | 6 / 126 | 7 / 125 |
| ✱38 (13) | 0 / 13 | 0 / 13 | 0 / 13 |
| ✱40 (63) | 1 / 62 | 1 / 62 | 1 / 62 |
| ✱41 (43) | 1 / 42 | 1 / 42 | 1 / 42 |
| ✱42 (9) | 0 / 9 | 0 / 9 | 0 / 9 |
| ✱43 (37) | 0 / 37 | 0 / 37 | 0 / 37 |
| ✱50 (51) | 1 / 50 | 1 / 50 | 1 / 50 |
| ✱51 (51) | 1 / 50 | 1 / 50 | 1 / 50 |
| ✱52 (35) | 6 / 29 | 6 / 29 | 6 / 29 |
| ✱53 (53) | 0 / 53 | 0 / 53 | 0 / 53 |
| ✱54 (32) | 2 / 30 | 2 / 30 | 2 / 30 |
| ✱55 (79) | 0 / 79 | 0 / 79 | 0 / 79 |
| ✱56 (47) | 1 / 46 | 1 / 46 | 1 / 46 |
| ✱60 (47) | 0 / 47 | 0 / 47 | 0 / 47 |
| ✱61 (44) | 0 / 44 | 0 / 44 | 0 / 44 |
| ✱62 (28) | 0 / 28 | 0 / 28 | 0 / 28 |
| ✱70 (43) | 1 / 42 | 1 / 42 | 1 / 42 |
| ✱71 (139) | 21 / 118 | 21 / 118 | 24 / 115 |
| ✱72 (114) | 0 / 114 | 0 / 114 | 0 / 114 |
| ✱73 (74) | 3 / 71 | 3 / 71 | 4 / 70 |
| ✱74 (86) | 5 / 81 | 5 / 81 | 5 / 81 |
| ✱80 (75) | 1 / 74 | 1 / 74 | 1 / 74 |
| ✱81 (18) | 0 / 18 | 0 / 18 | 0 / 18 |
| ✱82 (32) | 0 / 32 | 0 / 32 | 0 / 32 |
| ✱83 (54) | 7 / 47 | 7 / 47 | 7 / 47 |
| ✱84 (50) | 0 / 50 | 0 / 50 | 0 / 50 |
| ✱85 (46) | 0 / 46 | 0 / 46 | 0 / 46 |
| ✱88 (43) | 1 / 42 | 1 / 42 | 1 / 42 |
| ✱90 (43) | 2 / 41 | 2 / 41 | 2 / 41 |
| ✱91 (113) | 3 / 110 | 3 / 110 | 3 / 110 |
| ✱92 (41) | 0 / 41 | 0 / 41 | 0 / 41 |
| ✱93 (57) | 0 / 57 | 0 / 57 | 0 / 57 |
| ✱94 (27) | 0 / 27 | 0 / 27 | 0 / 27 |
| ✱95 (58) | 0 / 58 | 0 / 58 | 0 / 58 |
| ✱96 (82) | 0 / 82 | 0 / 82 | 0 / 82 |
| ✱97 (51) | 0 / 51 | 0 / 51 | 0 / 51 |

- ✱11 is counted without its four numbered rules (✱11·07, ✱11·11, ✱11·13, ✱11·311). ✱20 and ✱21 are
  counted without their two rules each (✱20·62, ✱20·633, ✱21·62, ✱21·633, all `pm-lines`).
- In ✱11–✱23 the strict count differs from the recorded one only at ✱14·25, whose displayed chain under
  φx ≡ₓ x = b needs ✱3·43 and ✱2·02, which its Dem. does not cite. (✱20·11 and ✱21·11 also have such a
  chain, for a ✱4·86 step, but their ✱10·21 makes them `pm-lines+extra` in both readings.)
- In ✱20 and ✱21 the last column differs from the recorded one at ✱20·11, ✱21·11 and ✱21·21, whose only
  extras are steps carried under an apparent variable (✱10·21, or ✱10·11 with ✱10·27 or ✱10·271 inside a
  helper).
- In ✱22 it differs at ✱22·46 and ✱22·74, whose only extras put factors in order (✱3·22 for PM's "Perm",
  ✱4·3).
- ✱23 has no numbered rules. Its last column differs from the recorded one at ✱23·46 and ✱23·74, whose
  only extras put factors in order (✱3·22, ✱4·3).
- In ✱24 the strict count differs from the recorded one at ✱24·33 and ✱24·561, whose chains need only chain
  glue (✱20·22 with ✱3·43 and ✱2·02 under Hp; ✱3·26 where a ≡ line is followed by a ⊃ line).
- In ✱25 the strict count differs from the recorded one at ✱25·33, whose chain needs only chain glue
  (✱21·22 with ✱3·43 and ✱2·02 under Hp), and the last column at ✱25·56 and ✱25·561, whose only extras
  carry a step under (∃x, y) (✱11·11, ✱11·341), where ✱24·56 and ✱24·561 carry it under (∃x) by the tacit
  ✱10·11·281.
- In ✱30 the three counts agree. In ✱31 the last column differs from the recorded one at ✱31·111, ✱31·23 and
  ✱31·32, whose only extras carry a step under (x, y) (✱11·11, with ✱11·33 in ✱31·32). In ✱32 and in ✱33 the
  three counts agree.
- In ✱34 the strict count differs from the recorded one at ✱34·54, whose chain uses only chain glue (✱3·26 where a ≡
  line follows a ⊃ line), and the last column at ✱34·12, whose only extra carries a step under (x, z) (✱11·11), and
  ✱34·27, whose only extras bring z under (x) (✱10·21, ✱11·2).
- In ✱35 the last column differs from the recorded one at ✱35·44 and ✱35·441, whose only extra carries a step under (x, y)
  (✱11·11). In ✱36 the three counts agree.
- In ✱37 the last column differs from the recorded one at ✱37·35, whose only extra carries a step under (γ) (✱10·21). In ✱38 the
  three counts agree.
- In ✱40, ✱41, ✱42 and ✱43 the three counts agree.
- In ✱50, ✱51 and ✱52 the three counts agree.
- In ✱53 and ✱54 the three counts agree.
- In ✱55, whose proofs came after that release, the three counts agree.
- In ✱56, whose proofs came after that release too, the three counts agree.
- In ✱60, ✱61 and ✱62, whose proofs also came after it, the three counts agree.
- In ✱70 the three counts agree. In ✱71 the last column differs from the recorded one at ✱71·24, ✱71·241 and ✱71·243, whose only extra
  exchanges the factors of the hypothesis (✱3·22).
- In ✱72 the three counts agree. In ✱73 the last column differs from the recorded one at ✱73·27, whose only extra does the same.
- In ✱74 the three counts agree.
- In ✱80 to ✱85, ✱88 and ✱90 to ✱97 the three counts agree.

## By chapter

**✱2–✱5** (188 propositions; `replay_ledger.json`, `replay2_ledger.json`).
- 140 proofs use only propositions PM cites and the steps PM leaves tacit: 94 in `PM/Replay.lean`, 46 in `PM/Replay2.lean`.
- 48 use at least one further proposition, each listed: 9 + 39. The 39 are written from PM's demonstration or hint; three of them, ✱4·32,
  ✱5·36 and ✱5·54, leave out one proposition that PM cites, for the reason their rows give. The 9 are not written from it:
  a search found them, in the case of ✱3·2 with the proposition that Elkind's Rocq formalization uses there. Six of the 9 (✱4·51,
  ✱4·54, ✱4·55, ✱4·67, ✱5·14 and ✱5·62) use none of the propositions PM cites, in the sense [above](#the-labels).
- In `PM/Replay.lean`, ✱2·36, ✱2·85, ✱3·45 and ✱4·63 use some of the propositions PM cites and leave out others. Each row
  has what PM prints (`pm_cites`) and what the proof does not use (`cited_unused`).
- 0 are `unchanged`: the transcription's data (`data/vol1.jsonl`) recorded no Dem. lines for eleven rows,
  which were `unchanged` for that reason, but PM prints a Dem. for each (✱4·7, ✱4·71, ✱4·72, ✱4·78,
  ✱4·79, ✱5·15, ✱5·16, ✱5·17, ✱5·71, ✱5·74, ✱5·75), and the proofs are now written from it. The parser
  now reads these Dems, which are set `\begin {array}` (with a space).

`PM/Replay.lean` replays 103 propositions as explicit `Thm` terms, in all but the six just named
from propositions that PM cites, alone or with others. Most were found by a search; 22 that the search could only prove with further propositions (`REPAIRED`)
have since been rewritten to follow PM's Dem. or hint with its citations alone and the tacit steps below
(`FAITHFUL`). The 9 still `REPAIRED` need a step PM leaves tacit (✱3·2, ✱4·54, ✱5·13, ✱5·14) or a
proposition proved only in `PM/Replay2.lean` (✱2·85, ✱4·51, ✱4·55, ✱4·67, ✱5·62).
The other 85 were first proved with derived rules (`PM/Derived.lean`). 85 of these, all of them, have since
been rewritten in `PM/Replay2.lean` from PM's demonstration or hint. Of the 46 that are `pm-lines`,
43 also use tacit steps, and 28 follow only a bracketed hint, because PM prints no Dem. lines for
them. The 39 `pm-lines+extra` proofs need, for example:
- Comp (✱3·43) to join two halves into a product or an equivalence;
- Id (✱2·08) for the trivial half `p ⊃ p` of such a join or of a replacement;
- ✱4·11 to remove a double negation inside a larger formula;
- ✱3·22, ✱3·26 or ✱3·27 to swap the halves of an equivalence or take an implication out of it;
- ✱2·31, ✱2·32 or Perm to move brackets or permute a sum, and ✱4·3 to commute a product;
- ✱2·54 to turn `∼p ⊃ q` into `p ∨ q`, and ✱3·47 to replace one factor of a product;
- ✱4·21 to turn an equivalence round inside a line, and ✱4·38, ✱4·39 or ✱4·86 to replace a part of a
  product, a sum or an equivalence.

**✱9–✱10.** The proofs follow PM's lines, and the docstrings name steps that PM leaves tacit. There is no
per-proposition ledger for ✱9–✱10 by ✱10's method, the method these counts and [PROGRESS.md](PROGRESS.md)
cover, so they count 0 in its column "Proof compared with PM". ✱9 by its own method (`PM/Found9`) has a
ledger, `data/star9f_ledger.json`, which these counts do not read
([STAR9_FOUNDATION.md](STAR9_FOUNDATION.md)).

**✱11** (51 assertions; `star11_ledger.json`). All 51 are written from PM's Dem. or bracketed hint:
34 `pm-lines`, 17 `pm-lines+extra`. Typical reasons for an extra:
- ✱10·33 or ✱10·35 used with the factors in the other order (✱4·3);
- double negations PM drops silently;
- three places where PM cites a proposition that does not give the step (the hints of ✱11·341 and
  ✱11·371, and line 4 of ✱11·6's Dem.; see their docstrings).

**✱12** (`star12_ledger.json`). The two primitive propositions have no Dem. (`unchanged`).

**✱13, ✱14, ✱20, ✱21** (`star13_ledger.json` … `star21_ledger.json`), as recorded: ✱13 12 / 13 of 25; ✱14
9 / 38 of 47; ✱20 20 / 33 of 53 and ✱21 14 / 32 of 46 (rules included). Typical extras:
- factors commuted (✱3·22, ✱4·3), or a lemma applied to one factor (✱3·45, ✱3·47), where PM's cited
  proposition has them in the other order;
- one factor of a product taken by Simp (✱3·26, ✱3·27), where the product is not an equivalence;
- ✱13·16 to turn y = x into x = y; ✱10·32 for the orientation of ≡ₓ in ✱20;
- ✱10·28 or ✱10·281 (with ✱10·11) to carry a step under (∃b) where PM does not cite them, and ✱10·11
  before an uncited ✱10·23.

✱20·59 is not proved by its Dem. The Dem. eliminates ẑ(φz) first, by ✱20·1, and then cites ✱14·13 for the description. The
proof here eliminates the description first on both sides (p. 204) and takes the step of ✱14·13 by ✱20·21, so neither
citation is used.

Where PM prints only "Proof as in" an earlier number (14 propositions of ✱21, after ✱20; ✱14·112, after ✱14·111;
✱20·702, after ✱20·701; ✱33·31, ✱33·33, ✱33·351, ✱33·46 and ✱33·48, after ✱33·3, ✱33·32, ✱33·35, ✱33·45 and ✱33·47;
✱34·351, after ✱34·35; nine of ✱37, five of ✱40, ten of ✱41 to ✱43, three of ✱50, twelve of ✱53,
five of ✱55, three of ✱56 and one of ✱60, below), the proof follows that analogue's, with
its citations translated, and the row's `pm_text` is `analogue`, as in ✱23, ✱25, ✱32·31 to ✱32·35, 20 rows of ✱35 and
41 of ✱61 below ([data/README.md](../data/README.md) defines the value). ✱11·13 and ✱11·311 ("Proof as in ✱10·13") keep `hint`:
their proofs apply the rule ✱10·13 rather than follow its proof. ✱22 and ✱24 print no "Proof as in".

A reference to an earlier proof that names no number keeps `hint`, and the row's note says why: the
reference names no number, ruling 63's `analogue` is a proof that follows an analogous earlier number, and
the maintainer has been asked whether such references count. These rows, found in the transcription's
hints (`data/vol1.jsonl`), are listed here; `tests/test_ledger_files.py` checks that every row whose hint
is such a reference is `analogue` or carries the reason:
- ✱9 (`star9f_ledger.json`, pp. 140–142): ✱9·33 and ✱9·35 ("Proof as above"); ✱9·361, ✱9·37 and ✱9·371
  ("Similar proof"); ✱9·401, ✱9·41, ✱9·411, ✱9·42, ✱9·421, ✱9·501, ✱9·511 and ✱9·521 ("As above"). The
  notes describe changes from the proof above (✱9·35: ✱9·34's proof, with ✱9·22, ✱9·06 for ✱9·21,
  ✱9·04).
- ✱22 (`star22_ledger.json`): ✱22·391, ✱22·392 ("[Similar proof]", p. 220) and ✱22·69 ("[Similar proof,
  by ✱4·41]", p. 223), which follow the lines of ✱22·39 and ✱22·68.
- ✱31 (`star31_ledger.json`): ✱31·15, ✱31·22 and ✱31·24 ("[Similar proof]", pp. 252–253), which follow the
  lines of ✱31·14, ✱31·21 and ✱31·23.
- ✱32 (`star32_ledger.json`): ✱32·15 and ✱32·241 ("[Similar proof]", pp. 258–259), which follow the lines of
  ✱32·14 and ✱32·24.
- ✱33 (`star33_ledger.json`): ✱33·182, ✱33·21, ✱33·251, ✱33·252, ✱33·261, ✱33·264, ✱33·271 and ✱33·41 ("[Similar proof]",
  pp. 263–267), each of which follows the lines of the proposition named in its note.
- ✱34 (`star34_ledger.json`): ✱34·203, ✱34·24, ✱34·26, ✱34·28 and ✱34·703 ("[Similar proof]", pp. 270–271, 276), which
  follow the lines of ✱34·202, ✱34·23, ✱34·25, ✱34·27 and ✱34·702.
- ✱35 (`star35_ledger.json`): ✱35·452, ✱35·453, ✱35·454, ✱35·461, ✱35·462, ✱35·481, ✱35·672, ✱35·86 and ✱35·882 ("[Similar proof]",
  pp. 283–285, 288), each of which follows the lines of the proposition named in its note.
- ✱37 (`star37_ledger.json`): ✱37·201, ✱37·211, ✱37·221, ✱37·301, ✱37·311, ✱37·401, ✱37·502 and ✱37·52 ("[Similar proof]", pp. 298, 299,
  301, 303, 305), each of which follows the lines of the proposition named in its note.
- ✱40 (`star40_ledger.json`): ✱40·36 and ✱40·41 ("[Similar proof]", pp. 325, 326), which take the lines of ✱40·35 and ✱40·4 with
  changes that their rows describe in part.
- ✱53 (`star53_ledger.json`): ✱53·21 ("[Similar proof]", p. 370), which takes the lines of ✱53·2 with ✱41·1 and ✱41·11 for ✱40·1 and
  ✱40·11.

✱23·391, ✱23·392 and ✱23·69 are `analogue` for ✱23's own reason (below).

**✱22** (72 propositions; `star22_ledger.json`), as recorded: ✱22 19 / 53 of 72. Most of PM's hints for ✱22
cite a single proposition of ✱3–✱5, to be carried under (x); the proof also needs the steps that PM's own
Dem. of ✱22·5, ✱22·68 and ✱22·91 print, so they are listed as extras where the hint leaves them out:
- ✱22·33, ✱22·34, ✱22·35 to write a membership in α ∩ β, α ∪ β or −α as a product, sum or negation of
  memberships, and ✱20·43 to get the identity of classes;
- a ✱4 proposition to rewrite inside a product, sum or negation (✱4·36–✱4·39, ✱4·11, ✱4·84–✱4·86);
- ✱20·18's proof (✱20·11·15, `qcls20_18`) for an expression such as α ⊂ γ (✱22·54, ✱22·55, ✱22·94),
  where ✱20·18 itself, for a generic context, is cited and unused; and ✱10·1 at a class whose defining
  function is not predicative (✱22·6, ✱22·94); each through the expression's extensionality (p. 200;
  [CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md)).

**✱23** (`star23_ledger.json`; 72 propositions). PM prints no proof in ✱23: "Proofs will be omitted in the
present number, as they are precisely analogous to those of analogous propositions in ✱22" (p. 226). The
rows' `pm_text` is `analogue`: the proof followed is that of the analogous ✱22 proposition (its Dem. lines
or its hint, pp. 220–225, named in each row's `note`), with ✱21 for ✱20, ✱11 for ✱10 and ✱23 for ✱22, and
`cited_used`, `cited_unused` are its citations so translated. Where ✱10 has no counterpart in ✱11 (✱10·251,
✱10·411, ✱10·413), the ✱10 proposition is listed as cited and unused, and its proof for two variables is
listed instead. As recorded, 19 / 53. Typical extras:
- ✱11·11 to generalize a line over (x, y) and ✱21·43 to read R = S as xRy ≡_{x,y} xSy, where ✱22's proof
  cites neither (✱10·11, ✱20·43);
- ✱23·33, ✱23·34, ✱23·35 to read x(R ∩̇ S)y, x(R ⊍ S)y, x ∸R y, which ✱22's proofs often leave tacit
  (for classes, x ∈ α ∩ β is read as x ∈ α . x ∈ β);
- ✱4·36–✱4·39 and ✱4·84–✱4·86 to replace a part of a formula by an equivalent, and ✱11·33 to do so under
  (x, y);
- ✱21·18 for an extensional expression of R that is not a generic context f{R} (R ⪽ T, T ⪽ R, and fR in
  ✱23·94), by its proof (`qrel21_18`, as `qcls20_18` in ✱22), with `relExpr_ext` (PM/Star21.lean) for the expressions of
  relations between terms generated by `RelExpr`.

**✱24** (70 propositions; `star24_ledger.json`), as recorded: ✱24 16 / 54 of 70. Most of ✱24 is the algebra of
classes, proved by chains of identities, and the extras are the steps of that algebra PM leaves out:
- putting a class for an identical one inside an expression (✱20·18 for the expression with ✱20·2,
  `qclsEqCongr`, whose extensionality, p. 200, brings ✱4·2, ✱4·11, ✱4·39, ✱20·11 and steps under (x)), or
  ✱22·481, ✱22·551 where PM's lines do so;
- commuting and regrouping products and sums (✱22·51, ✱22·52, ✱22·57, ✱22·7) where PM's line has them in
  another order, ✱22·68 with the common factor second, and turning an identity (✱20·21);
- using ✱24·11 or ✱24·12, about an apparent class, at a real one (the class analogue of ✱10·1, p. 206).

**✱25** (70 propositions; `star25_ledger.json`), as recorded: ✱25 15 / 55 of 70. PM prints no proof in ✱25:
"Proofs will not be given, as they proceed precisely as in ✱24" (p. 241). As for ✱23, the rows' `pm_text`
is `analogue`: the proof followed is that of the analogous ✱24 proposition (its Dem. lines or its hint,
named in each row's `note`), with ✱21 for ✱20, ✱23 for ✱22, ✱25 for ✱24 and the forms of ✱10's
propositions for two variables in ✱11 (and ✱13·21 for ✱13·191), and `cited_used`, `cited_unused` are its
citations so translated. The extras are ✱24's, for relations: putting a relation for an identical one
inside an expression (✱21·18 for the expression with ✱21·2, `qrelEqCongr`, with `relExpr_ext`, p. 213),
commuting and regrouping (✱23·51, ✱23·52, ✱23·57, ✱23·7), turning an identity (✱21·21), and using ✱25·11
or ✱25·12 at a real relation (`qrelAllAt`); and, where ✱24's proofs carry a step under (x) by the tacit
✱10·11·271 or ✱10·11·281, its form for two variables, ✱11·11 with ✱11·33 or ✱11·341, listed as
`under-exists` glue.

**✱30** (31 propositions; `star30_ledger.json`), as recorded: ✱30 15 / 16 of 31. "The majority of the
propositions of the present number are immediate consequences of the corresponding propositions in ✱14"
(p. 247): with R'y written by the condition of its description, twelve of the 31 are, as formalized,
propositions of ✱14 as they stand, at the condition xRy (✱30·17 at xRy and xSz, ✱30·34 at xRy and xSy), and
others follow from one by a step such as turning an equivalence or joining two hypotheses. Among the extras,
all listed with their reasons in the ledger, are:
- links taken out of a chain that ✱14 states in one proposition (✱3·26, ✱3·27: ✱30·3, ✱30·31, ✱30·33), and
  Imp, Exp and Comp where PM's line leaves them out;
- ✱21·43 used at one y (✱10·1, with ✱10·11·27), in ✱30·35 and ✱30·36;
- ✱14·28 for R'y = R'y read as two descriptions, in ✱30·22 and ✱30·37 (`qdescSelf`: ✱14·242, ✱5·32);
- ✱14·131 in ✱30·41, where the Dem. cites ✱14·13 (below);
- in ✱30·501, the change of scope between the first line and "[✱14·205]", which PM does not mention
  (`qdescScopeProd`).

**✱31** (25 propositions; `star31_ledger.json`), as recorded: ✱31 2 / 23 of 25. Two kinds of step bring most
of the extras:
- PM uses ✱14·21, ✱21·3, ✱30·31 and ✱30·4 for relations of relations and for descriptions of relations by
  their own numbers; each analogue is proved here (`qdescRelE`, `qrelRel21_3`, `qrel30_31`, `qrel30_4`),
  and the row lists what its proof uses;
- Cnv'P is a description, and PM's lines use ✱21·43, ✱23·33 (printed ✱21·33) and ✱23·35
  (printed ✱21·35, corrected in the "Additional Errata" of Vol II) for it as for a
  relation. P̆ is put for Cnv'P by ✱31·12 with ✱21·57, or with ✱21·57's lines for an expression that is not a
  generic context f{R} (`qcnvAtRel`, `qcnvAt`).

**✱32** (38 propositions; `star32_ledger.json`), as recorded: ✱32 4 / 34 of 38. R⃗ relates a class to a term, and
sg such a relation to a relation (PM/MixedRelations.lean). Many of the extras come from two kinds of step:
- PM cites ✱14·21, ✱21·2, ✱21·3, ✱21·43, ✱21·57, ✱30·3 and ✱30·4 by their own numbers where the statement is about
  relations with these arguments, descriptions of classes or descriptions of such relations. Each analogue
  is proved here, ✱30·4's not by the lines of ✱14·241, which PM cites for ✱30·4, and the row lists what its proof
  uses;
- R⃗'y is a description, and PM's lines treat it as the class x̂(xRy): "the use of ✱20·57 will in general be tacit"
  (p. 257). Putting the class for the description is ✱20·57 with ✱20·59, or ✱20·57's lines where the
  expression is not a generic context f{α} (`qdescClsAtCls`, `qdescClsAt`), and the rows list them.

The Dem.s of ✱32·24 and ✱32·3 cite ✱32·23 (sg'R = R⃗). The proofs here, and those of the rows that follow them,
put R⃗ for sg'R by ✱32·21 (R⃗ = sg'R) with ✱21·57's lines, or R⃖ for gs'R by ✱32·211. In ✱32·2, ✱32·201, ✱32·25 and
✱32·251 PM's hint is followed for a predicative A, and a further step passes to a real A; the defining formula of A need
not be extensional in its class argument ([ARCHITECTURE.md](ARCHITECTURE.md)).

✱32·31 to ✱32·35 have `pm_text` `analogue`: PM's note after them refers to ✱32·3 (as corrected, below).

**✱33** (69 propositions; `star33_ledger.json`), as recorded: ✱33 1 / 68 of 69. Many of the extras come
from the two kinds of step named for ✱32: analogues, proved here, of propositions that PM cites by number,
and a class put for a description, x̂{(∃y) . xRy} for D'R (✱33·11) and the classes of ✱33·111 and ✱33·112 for
ᗡ'R and C'R, where a line or hint of PM's treats the description as a class. Among the others, all listed
with their reasons in the ledger, are:
- the factors of ✱33·14 and ✱33·161, and the links of ✱33·24 and ✱33·241, taken by ✱3·26 and ✱3·27;
- a union commuted by ✱22·57, where ✱33·16 has D'R and ᗡ'R in the other order;
- the steps from D'R ∪ ᗡ'R to C'R in an inclusion (✱22·54, ✱22·55), in ✱33·161, ✱33·265 and ✱33·352, and Λ put for
  C'R ∩ C'S in an inclusion (✱22·55), in ✱33·34.

Thirteen rows of ✱33 have `pm_text` `none`: PM prints neither a Dem. nor a hint for them, and says that "the
proofs of propositions concerning ᗡ and C are usually similar to those for D, and are therefore often omitted"
(p. 262); one of the thirteen, ✱33·103, is about F, which that remark does not name. Each follows the proof of
the proposition for D that its note names, and its citations are that proposition's, translated. ✱33·31, ✱33·33,
✱33·351, ✱33·46 and ✱33·48 ("Proof as in ✱33·…") are `analogue`.

✱33·28 is stated for a V̇ that relates things of one type, and says less than the print, which leaves the type of the other terms
open. `check_star33_28_three_types` proves it for three types, given a term of each of the two others.

**✱34** (53 propositions; `star34_ledger.json`), as recorded: ✱34 4 / 49 of 53. Among the extras, all listed with their
reasons in the ledger, are:
- a class put for a description of it, as in ✱32 and ✱33, wherever a line treats D'R, ᗡ'R, C'R or R⃖'x as a class;
- ✱4·36 or ✱4·38 to use ✱34·1, ✱31·11, ✱23·33 or ✱23·34 on a factor of a product, which in some lines stands under
  an apparent variable and in others does not, ✱4·39 to use ✱34·1 on a term of a sum, and ✱4·3 to put the factors
  in the order of the next proposition;
- in the propositions about Cnv', the steps for a description: in ✱34·2, ✱34·202, ✱34·203 and ✱34·63 the proof passes
  from pointwise assertions to an identity, with a change of the description's scope made as in ✱31; in ✱34·7 and ✱34·701
  it puts the converse for Cnv' within identities, joins them and restores the description;
- in ✱34·29 and ✱34·361, ✱34·21: P | R | Q is (P | R) | Q by ✱34·22, while the proposition PM cites last, ✱34·28 in the
  one and ✱34·351 in the other, gives P | (R | Q);
- in place of ✱33·24, lines (1), for D'R, and (2), for ᗡ'R, of its Dem.: both in ✱34·31, (2) in ✱34·35 and (1) in
  ✱34·351. ✱33·24 contains C'R, and so is about a relation whose terms are of one type, which these three do not
  suppose.

✱34·351 ("Proof as in ✱34·35") is `analogue`.

**✱35** (97 propositions; `star35_ledger.json`), as recorded: ✱35 4 / 93 of 97. The four are ✱35·1, ✱35·101, ✱35·102
and ✱35·103. Among the extras, all listed with their reasons in the ledger, are:
- ✱11·11 with ✱21·43 for "⊃ ⊢ . Prop", which PM leaves out from ✱34·3 on (p. 272);
- ✱4·36, ✱4·38 or ✱4·39 to use ✱35·1, ✱35·101, ✱35·102 or ✱35·103 on a factor or a term, and ✱4·3 and ✱4·32 to put the factors in
  the order and the grouping of the next proposition;
- a class put for a description of it, as in ✱32–✱34, wherever a line treats D'R, ᗡ'R or C'R as a class;
- in ✱35·641, ✱35·642 and ✱35·75, the steps of ✱33·241 for D'R and ᗡ'R in its place: ✱33·241 contains C'R, and so is about a
  relation whose terms are of one type, which these three do not suppose;
- in ✱35·93, ✱35·931 and ✱35·932, the lines of ✱14·18 for a description of a class.

✱35·93, ✱35·931 and ✱35·932 have a premise that PM does not print: φ, a function of a class, is extensional. PM treats
this as automatic (✱20·11, p. 200). Without it they are not theorems for every Lean φ, a function of a class's
determining function ([ARCHITECTURE.md](ARCHITECTURE.md)). ✱35·94, ✱35·941 and ✱35·942 are proved without the premise, and so
not by PM's hint, "✱35·93 . Transp" (✱35·931 and ✱35·932 in the other two), which gives them for an extensional φ; that
proof is `check_star35_94_transp`, and likewise for the other two. All six statements quantify over relations whose
terms have one type. C requires this in ✱35·932 and ✱35·942; the other four follow the choice of α ↑ α in ✱35·93's Dem., and
say less than the print, which leaves the type of the other terms open. Four separate theorems prove them for two types,
given a term of the second (`check_star35_93_two_types` and the three after it). Neither form has the other for a case.

The 20 rows with "Similar proof to ✱35·…", "Proof similar to that of ✱35·…" or "Proof as in ✱35·…" are `analogue`. PM
prints neither a proof nor a reference for ✱35·101, ✱35·102, ✱35·103, ✱35·472, ✱35·473 and ✱35·474 (`none`): the first
three follow ✱35·1, ✱35·472 follows ✱35·471, and ✱35·473 and ✱35·474 are made here from ✱35·471 and ✱35·472 by ✱35·21.

**✱36** (23 propositions; `star36_ledger.json`), as recorded: ✱36 6 / 17 of 23. Apart from ✱36·11's, which names the
definition, PM's hints cite one or two propositions of ✱35 or ✱36; ✱36·11, "as it is used in each case, is not referred
to again" (p. 291), and P ⥏ α is α ↿ P ↾ α by definition here. In the six, ✱36·2, ✱36·23, ✱36·241, ✱36·29, ✱36·34 and
✱36·35, the cited proposition gives the statement as it stands. Among the extras elsewhere, all listed with their
reasons in the ledger, are a link taken out of a chain (✱3·26, ✱3·27), a class or a relation put for an identical one,
and the class put for C'P.

**✱37** (132 propositions; `star37_ledger.json`), as recorded: ✱37 6 / 126 of 132. In the six, ✱37·1, ✱37·102, ✱37·104, ✱37·36, ✱37·37
and ✱37·39, what is cited gives the statement as it stands, with a definition in five of them. Among the extras, all
listed with their reasons in the ledger, are:
- the steps that let ✱37·1, ✱37·105, ✱34·1, ✱35·1 and the like be used on a factor or a term inside a line, and that put the
  factors in the order and grouping of the next line;
- a class put for a description of it, as in ✱32–✱35, wherever a line treats D'R, ᗡ'R, C'R, R⃗'y or R⃖'x as a class;
- the steps of an analogue. PM cites ✱21·3, ✱30·3, ✱30·42, ✱33·11, ✱34·42, ✱37·13, ✱37·35, ✱37·353, ✱37·45, ✱37·6 and the propositions after it by
  their own numbers where the relation is R⃗, R⃖ or R_∈, or a real relation of or to a class. Each of these numbers is
  about a relation between terms here, and its analogue is proved in PM/Kinds.lean, PM/MixedRelations.lean or
  PM/Star20.lean. The number is then listed in `cited_unused`, with the analogue named. The analogues of
  ✱37's own propositions take the steps of PM's Dem.s, or shorter ones for ✱37·28, ✱37·35, ✱37·353, ✱37·45 and ✱37·68; that of ✱37·65
  is proved as two implications.

✱37·706, ✱37·707, ✱37·71, ✱37·711, ✱37·712 and ✱37·713 have a premise that PM does not print, that ψ or κ, a function of a class, is
extensional. PM treats this as automatic (✱20·11, p. 200); `clsExpr_ext` proves it for every ψ or κ built by `ClsExpr`, so
the six hold as printed for those functions of classes of terms. Without it they are not theorems for every Lean function
([Conditions that PM does not print](#conditions-that-pm-does-not-print)); [ARCHITECTURE.md](ARCHITECTURE.md) says why.
For κ less is enough, that some predicative function gives it, and `check_star37_71_given` and the three after it
(PM/WiderStatements.lean) prove the four so; the numbered forms follow from them (`qgivenOfClsExt`).

In ✱37·24, ✱37·31, ✱37·34, ✱37·43, ✱37·47, ✱37·5, ✱37·66, ✱37·72 and ✱37·76, among others, a step of the Dem. is made by another proposition than
the one it cites; `cited_unused` names the one and the reason the other. In ✱37·12 the analogue of ✱30·42 is used alone, in
✱37·302 the two halves of ✱32·16 (✱32·14, ✱32·15) for it, and in ✱37·702 and ✱37·703 the analogue of ✱37·63 for ✱37·61.

The nine rows with "Proof as in ✱37·…", ✱37·181, ✱37·431, ✱37·441, ✱37·451, ✱37·721, ✱37·75, ✱37·761, ✱37·771 and ✱37·81, are `analogue`.

**✱38** (13 propositions; `star38_ledger.json`), as recorded: ✱38 0 / 13 of 13. PM calls them "immediate consequences of the
definitions" (p. 312), and the proofs are built from its hints and the one Dem. No row is `pm-lines`: the letters are of any
kind here, and the laws of a kind (PM/Kinds.lean), or for ✱38·12 and ✱38·23 the lines of ✱14·21, are listed as extras. Beside those:
- ✱38·1 and ✱38·101 cite the definition only. The step from it to u = x ♀ y is ✱21·3, used in its analogue for any kinds.
- ✱14·21, ✱30·3, ✱37·1 and ✱37·103 are about terms here, and their analogues for any kinds are used (✱38·11, ✱38·12, ✱38·13,
  ✱38·131, ✱38·23, ✱38·31).
- In ✱38·24 line (2) of the Dem. is followed. Line (1), "✱38·2 . ✱37·29 . Transp", is had from ✱38·131 and ✱10·5.

✱38·1, ✱38·101, ✱38·11, ✱38·12, ✱38·22 and ✱38·23 have a premise that PM does not print, on some of their real letters. These and
the other propositions but ✱38·2 have the condition on ♀, a part of which PM does not print: that x ♀ y = x' ♀ y when x = x',
and the same for y. [Conditions that PM does not print](#conditions-that-pm-does-not-print) says on which letters the
premise is, and for which letters and signs both are proved. ✱38·31 also holds for any operation, without this condition
(`check_star38_31_any_operation`).

**✱40** (63 propositions; `star40_ledger.json`), as recorded: ✱40 1 / 62 of 63. PM gives a Dem. for 41 of them, a bracketed
hint for 17, among them ✱40·36 and ✱40·41 ("[Similar proof]", above), and "Proof as in" an earlier number for five, ✱40·52,
✱40·53, ✱40·64, ✱40·67 and ✱40·681, which are `analogue`. The one `pm-lines` row is ✱40·26. The commonest extras:
- the members of κ are classes of things of any kind here, so a proposition of ✱20, ✱22, ✱24, ✱32, ✱33 or ✱37 that PM cites is
  used as its analogue for any kinds (PM/KindCalculus.lean, PM/KindRelations.lean, PM/Star38.lean, PM/Kinds.lean). The number is
  then in `cited_unused`, with the analogue named, and the propositions that prove the analogue are among the extras;
- the real letters x, α and γ of the Dem.s, which PM makes apparent by ✱10·11·21, are here letters that some predicative
  function gives; that the result holds for any other letter is had from α ∈ κ or x ∈ α, which asserts that one gives it;
- a class put for R'y, R⃗'y, R⃖'x, D'R, ᗡ'R or C'R, as in ✱32–✱37.

Where a proof takes another way than PM's Dem. or hint, its row says so:
- ✱40·27: the two factors of a product are exchanged in two places by the lines of ✱22·51 (`qnullComm`), and the Dem. leaves
  this out.
- ✱40·37: the steps of ✱10·33 and ✱11·26 are made as one, by ✱10·1 under (∃y), and one half of ✱10·37 is used.
- ✱40·41: the step of ✱14·205 is made by ✱13·191. In ✱40·42 two lines are taken as one, and ✱20·42 is not used.
- ✱40·63: the lines of ✱33·41 are taken from ✱33·131, and ✱37·704 is had from ✱37·62 and ✱32·12; ✱40·64 is made in the same way.
  In ✱40·65 the two parts of ✱33·161 stand for ✱33·16, and in ✱40·61 ✱37·45 with ✱32·12 or ✱32·121 for ✱37·73.
- ✱40·682: the step of ✱11·61 is made by ✱10·1 under (∃x) and one half of ✱10·37.
- ✱40·69: the case α = Λ is taken with the hypothesis ∼∃!α, and what the Dem. has from ✱40·6 is had from ✱40·53 and ✱10·53;
  the lines of ✱40·62 are used for the class that is put for C'P.
- ✱40·7: the step of ✱13·19 is had from the fact that a predicative function gives the class ♀y''α. In ✱40·71 ✱38·31 is not
  used, since by the definitions ♀,,y''κ and ♀y'''κ are the same expression.
- ✱40·8: the steps of ✱11·62 and ✱40·13 are made under the hypotheses α ∈ κ, x ∈ α and xRy.

✱40·1, ✱40·62 and ✱40·7 have a condition that PM does not print, or prints in part
([below](#conditions-that-pm-does-not-print)).

**✱41** (43 propositions; `star41_ledger.json`), as recorded: ✱41 1 / 42 of 43. For the 24 from ✱41·1 to ✱41·27 PM prints no
proof, "when they are exactly analogous to those of propositions with the same decimal part in ✱40" (p. 331). They are
`analogue`: each is compared with the Dem. or hint of that proposition of ✱40, with its citations translated from classes to
relations. Of the other 19 PM gives 12 a Dem., two a hint and five "Proof as in" an earlier number of ✱41 (✱41·31, ✱41·341,
✱41·351, ✱41·41, ✱41·44). The one `pm-lines` row is ✱41·26, whose proof uses ✱11·23 and ✱11·55 of ✱40·26's Dem. twice, for y and
for x. The commonest extras are those of ✱40, with one more: in ✱41·15, ✱41·151 and ✱41·27 the lines of ✱40 are taken for y, and x
is brought through by ✱11·2 and ✱10·21.

Three lemmas read a sum or product of R''β for a relation R that belongs to a function:
- `KRel.rsumAt`, with the steps of ✱38·13 and ✱13·195, for the operations of ✱41·34, ✱41·341, ✱41·35 and ✱41·351, whose values
  are relations;
- `KRel.productAt` and `KRel.sumAt`, with ✱40·41 and ✱40·4, for D, ᗡ and C, whose values are classes: the products in ✱41·4,
  ✱41·41 and ✱41·42, and the sums in ✱41·43 and ✱41·44.

Where a proof takes another way than PM's Dem. or hint, its row says so:
- ✱41·342: ✱36·11 and ✱35·21 are used in one, and ✱37·35, which the Dem. does not name, takes the step to the class of the
  relations P ⥏ α.
- ✱41·4, ✱41·41, ✱41·42: the step of ✱11·61 is made by ✱10·1 under (∃y) and one half of ✱10·37.
- ✱41·5: the steps of ✱11·56, ✱11·37 and ✱11·39 are made in one, by ✱10·1 for P and for Q, and that of ✱11·61 by ✱11·1 under
  (∃y) and one half of ✱10·37. In ✱41·51 ✱11·27 is not used.
- ✱41·52: ✱35·1 is used before the hypothesis is made a generality on P, and ✱10·23 and ✱11·62 last.
- ✱41·6: the first line has the lines of ✱40·4, with ✱14·205 for ✱13·195, since P'y is a description.

**✱42** (9 propositions; `star42_ledger.json`), as recorded: ✱42 0 / 9 of 9. PM gives seven a Dem., ✱42·22 a hint, and
✱42·31 "Proof as in" ✱42·3, which is `analogue`. In ✱42·12 and ✱42·13 the first line also needs ✱38·13 with ✱13·195, or
✱37·63, which the Dem.s do not name, and in ✱42·22 the step from F³ to F ❘ F² needs ✱34·21.

**✱43** (37 propositions; `star43_ledger.json`), as recorded: ✱43 0 / 37 of 37. PM says that the propositions are "for the most
part immediate consequences of the definitions, and proofs are therefore usually omitted" (p. 341). It gives six a Dem., nine
a hint and four "Proof as in" an earlier number of ✱43 (✱43·201, ✱43·202, ✱43·421, ✱43·491), which are `analogue`. The other 18
have `none`. Sixteen rows name the proposition whose proof is compared, and ✱43·1 and ✱43·101 are ✱38·1 and ✱38·101 for the
sign ❘. Where a proof takes another way:
- ✱43·201 to ✱43·22: the lines of ✱43·2 are made once (`KRel.prodEq`), for relations A, B and C that belong to functions F, G
  and H, given that some predicative function gives C, and that F(GN) = HN for every N that a predicative function gives.
  ✱43·1 and ✱43·101 are not used directly. Where R ‖ S occurs, in ✱43·202 and ✱43·21 to ✱43·22, ✱43·102 is used (`qrelPar`), and its proof
  uses both. ✱43·31 to ✱43·312 are made once in the same way (`qlimWhole`).
- ✱43·4, ✱43·401: ✱43·11 and ✱43·111 are used where the hint has ✱43·1 and ✱43·101.
- ✱43·43, ✱43·5: ✱34·21 regroups the factors, which PM does not name.

One proposition of ✱41, three of ✱42 and fifteen of ✱43 have a condition that PM does not print
([below](#conditions-that-pm-does-not-print)), and ✱43·491 is stated with β for the printed α ([below](#what-the-proofs-found-in-the-text)).

In ✱50 to ✱52 the letters are of any kind too, and 129 of the 137 rows have extras. The commonest:
- a proposition of ✱13 to ✱43 that PM cites is used as its analogue for any kinds (PM/Kinds.lean, PM/Star38.lean,
  PM/KindCalculus.lean, PM/KindRelations.lean, PM/KindProducts.lean, PM/KindUnits.lean). The number is then in `cited_unused`,
  with the analogue named in the reason, unless the proof uses the numbered proposition too, as that of ✱51·239 does with
  ✱13·195, inside its analogue. The other propositions that prove the analogue count as extras by the rules above;
- a class put for ι'x, D'R, ᗡ'R or C'R, as in ✱32–✱37.

**✱50** (51 propositions; `star50_ledger.json`), as recorded: ✱50 1 / 50 of 51. PM gives 26 of them a Dem., 22 a hint, and
three "Proof as in" an earlier number of ✱50 (✱50·35, ✱50·75, ✱50·761), which are `analogue`. The one `pm-lines` row is
✱50·46. The rows and docstrings describe some of the places where a proof takes another way than PM's Dem. or
hint. Larger departures:
- ✱50·17: line (1) of the Dem., E!!R''α, is not made, since the hypothesis asserts that R'x exists for each x that is used.
- ✱50·34: that Λ and V are members of Cls is had for each by the analogue of ✱20·4, where PM cites ✱20·41 and ✱22·38.
- ✱50·35: that Λ̇ and V̇ are members of Rel is had for each by the analogue of ✱21·4. PM has "Proof as in ✱50·34" and names no
  propositions; those that correspond are ✱21·41 and ✱23·38.
- ✱50·58, ✱50·45: ✱50·2 with ✱50·4, and ✱25·51, are used besides, which PM does not name. ✱50·33 uses ✱33·18 for C'J.
- ✱50·6: the relation is compared between its terms, so that nothing is asked of R, where PM puts R for R ❘ I.
- ✱50·72: the proof goes back to ✱50·62 and ✱50·63, and does not use ✱50·7 and ✱50·71.
- ✱50·76, ✱50·761: ✱50·4 is used where PM has ✱50·73, and ✱43·1 or ✱43·101 for the step of ✱30·36. PM's Dem. takes the value of
  P❘ and R❘ at I. So they are taken here as functions of a relation Q whose two terms are of one kind. The print does not
  ask for this. `check_star50_76_any_type` and `check_star50_761_any_type` (PM/WiderStatements.lean) have a Q that relates
  things of the one kind to things of any other of which there is something.

**✱51** (51 propositions; `star51_ledger.json`), as recorded: ✱51 1 / 50 of 51. PM gives 23 a Dem. and 28 a hint. The one
`pm-lines` row is ✱51·43. ι'x is a description, and most proofs are made for the class that it is, ŷ(y = x), which is then
put for it. So where PM cites ✱51·15 for ι'x, a proof here has the same step for the class. Larger departures:
- ✱51·42: in line (1) the proof takes ŷ(y = x) ⊂ ŷ(y = x) ∪ ẑ(z = y) by ✱22·58, puts the class that ι'z ∪ ι'w is for this
  sum by the hypothesis, and has the membership of x by the class form of ✱51·2. PM uses ✱51·232 for every a and then ✱10·1 at x.
- ✱51·421: ✱51·41 is not used. Equals are put for equals, as in line (1) of its Dem.
- ✱51·51: line (3) is made by ✱14·202, where PM has ✱4·71 and ✱30·31.
- ✱51·511, ✱51·52, ✱51·53, ✱51·58: the proposition that the hint names is not used at the class or description it asks for. The
  steps of its proof are taken there.

**✱52** (35 propositions; `star52_ledger.json`), as recorded: ✱52 6 / 29 of 35. PM gives 19 a Dem. and 16 a hint. The six
`pm-lines` rows are ✱52·15, ✱52·17, ✱52·171, ✱52·173, ✱52·18 and ✱52·43. Larger departures:
- ✱52·12: ✱52·1 and ✱20·15 are used for ✱52·11 and ✱20·3, so that nothing is asked of φ.
- ✱52·2: α = ι'x itself implies that a predicative function gives α (`qeqDescGiven`). PM has this by ✱51·11 and ✱20·54.
- ✱52·22, ✱52·23: the class ŷ(y = x) is shown to belong to 1 (`qunitOne`). So ✱14·28 is not used in the one, nor ✱20·54 in
  the other.
- ✱52·42, ✱52·44, ✱52·45, ✱52·46, ✱52·6, ✱52·7: one lemma, or its form for two classes (`qoneElim`, `qoneElim2`), has the
  steps from what is proved of every unit class to what holds of an α of 1. PM cites for them ✱13·13 with Exp, ✱20·53, ✱13·21,
  ✱10·11·23, ✱11·11·35 and ✱52·1.

Twelve propositions of ✱50, 26 of ✱51 and six of ✱52 have a condition that PM does not print, and the proofs of three of ✱50
and two of ✱52 take a variable that the formula does not show ([below](#conditions-that-pm-does-not-print)).

**✱53** (53 propositions; `star53_ledger.json`), as recorded: ✱53 0 / 53 of 53. PM gives 27 a Dem., 14 a hint, and twelve
"Proof as in" an earlier number of ✱53, which are `analogue`. As in ✱51, a proof is made for the classes that ι'x, D'R and the
like are, which are then put for the descriptions. The analogues that ✱53 and ✱54 use besides are in PM/KindCouples.lean. In
three propositions another way is taken, so that nothing is asked of a letter:
- ✱53·18, ✱53·181: in line (2) PM has α − ι'Λ = α by ✱51·222. Here the two classes are shown to have the same members, by the
  lines of ✱51·211 and ✱24·39, which is enough for their sums.
- ✱53·23: PM goes from κ ⊂ 1 to (∃α) . κ = ι''α by ✱52·31, and then by ✱53·22 and ✱53·222. For each α ∈ 1, Lean derives x ∈ α
  . ≡ . xῐα from ✱52·6 and ✱51·51.

Other larger departures:
- ✱53·22, ✱53·221, ✱53·222: ι''α is written out by ✱40·4, by ✱38·13 and by ✱37·64, which hold for any relation that belongs to a
  function.
- ✱53·6: line (1), R⃗'x = Λ, is derived from R = Λ̇ by comparing the members, where PM has ✱33·15·241 and ✱24·13.
- ✱53·61, ✱53·611: ✱24·411 is used where PM has ✱22·92.
- ✱53·614, ✱53·615: in line (1) PM goes from (α ∪ β) − β to α − β by ✱22·68 and ✱24·21. Here this is ✱22·9, for things of any
  kind. The step of ✱51·36 and ✱22·621 in line (3) is made by ✱51·211 and ✱24·313.
- PM gives two proofs of ✱53·35. `q53_35` follows the first and proves both links of the chain. `check_star53_35_second`
  follows the second, by ✱42·1, as far as the first link, with the classes ŷ(y = κ) and ŷ(y = λ) put for ι'κ and ι'λ. The
  other link is ✱40·171.

**✱54** (32 propositions; `star54_ledger.json`), as recorded: ✱54 2 / 30 of 32. PM gives 18 a Dem. and 14 a hint. The two
`pm-lines` rows are ✱54·21 and ✱54·22, which repeat ✱51·41 and ✱51·43. 0 stands for ι'Λ (✱54·01), and so it is a description,
as it is in PM. Larger departures:
- ✱54·26: ✱13·195 is used twice where PM has ✱13·22.
- ✱54·4: the two cases of line (5) are joined by ✱4·83. The print cites ✱34·8 there ([below](#what-the-proofs-found-in-the-text)).
- ✱54·41, ✱54·42: one lemma (`qtwoElim`) has the steps from every x and y with x ≠ y to an α of 2, for which PM cites ✱13·12,
  ✱11·11·35 and ✱54·101.
- ✱54·56: x, y ∈ α is kept as a factor, where PM goes to ι'x ∪ ι'y ⊂ α and back.

**✱54·43** is the proposition of which PM says: "From this proposition it will follow, when arithmetical addition has been
defined, that 1 + 1 = 2" (p. 379).
- It says that if α has just one member and β has just one member, then α and β have no member in common if and only if α ∪ β has
  just two members.
- It does not say that 1 + 1 = 2. It has no sign for the addition of cardinal numbers, which PM defines in Volume II. The
  proposition "1 + 1 = 2" is ✱110·643, which is not proved here. PM's Dem. of ✱110·643 (Vol II, p. 86) cites ✱54·3, which is
  proved here too, and not ✱54·43.
- The Lean statement is the printed one, and its one assumption is the axiom of reducibility. No condition is asked of α and β,
  since α ∈ 1 and β ∈ 1 assert that predicative functions give them.
- The proof compares with PM's Dem. as follows. For values of the apparent variables x and y, `qcoupleTwo` is ✱54·26 for their
  unit classes, and ✱51·231 completes the equivalence through x ≠ y. The equivalence is then reversed. PM's step by ✱13·12 is
  here the extensionality of the proposition in α and in β. PM takes x and y together, by ✱11·11·35 and ✱11·54. `qoneElim2`
  takes α and β one after the other, each by ✱10·11·23 and ✱52·1.
- `check_star54_43_plain` states it with x, y and z in place of ι, 1 and 2, and `check_star54_43_terms` for classes of terms.

Twenty-eight propositions of ✱53 and fifteen of ✱54 have a condition that PM does not print
([below](#conditions-that-pm-does-not-print)). No proof takes a variable that the formula does not show.

**✱55** (79 propositions; `star55_ledger.json`), as recorded: ✱55 0 / 79 of 79. PM gives 29 a Dem., 39 a hint, and five "Proof
as in" an earlier number of ✱55, which are `analogue`. For six (✱55·121, ✱55·201, ✱55·281, ✱55·283, ✱55·571 and ✱55·581) it prints
nothing, and the row says which proof is followed. x ↓ y stands for ι'x ↑ ι'y (✱55·01) and so has two descriptions. A proof is
made for the relation ŷ(y = x) ↑ ẑ(z = y), which is then put for them. The analogues that ✱55 uses besides are in
PM/KindPairs.lean. Larger departures (the ledger rows describe some smaller ones):
- ✱55·122, ✱55·123: PM has ✱55·11, which has a condition here. The two are had from ✱38·01 and ✱38·02 by the step of ✱21·3, and have
  none.
- ✱55·161: that the two classes are identical is had from their members, where PM has ✱20·15.
- ✱55·2, ✱55·201: PM proves these first, and ✱55·202 from them. Here line (3) of the Dem. of ✱55·202 comes first, and they are had
  from it. That identical x, and identical y, have identical couples is shown for the relations.
- ✱55·17: the steps of ✱55·161 are taken for the class that is printed in ✱55·17.
- ✱55·21: ✱33·43 and ✱24·14 are taken in the place of ✱33·432.
- ✱55·224: ✱3·26 and ✱52·1 are taken in the place of ✱4·71 and ✱52·22.
- ✱55·25, ✱55·251: the first line is had by ✱38·13, for relations that belong to functions, where PM has ✱37·67.
- ✱55·31: line (1) is the first half of ✱55·202, where PM has ✱55·16, ✱55·15 and ✱51·23.
- ✱55·43, line (2): a pair of the one sum is a pair of the other, and is then read by ✱55·4. PM has ✱23·58 and ✱55·3 for this.
- ✱55·431, line (1): PM takes an equivalence for every u and v at x and y, by ✱11·1. Here x and y have the relation that is the
  first sum, so that they have the second, by the extensionality of xRy in R.
- ✱55·44, lines (1) and (2): identical couples have identical sums, by ✱23·551, where PM has ✱55·43.
- ✱55·53: line (1) needs ✱55·134, which PM does not cite. In line (6) R ⪽ J is had by ✱23·44, and in line (9) four terms are put in
  order by ✱23·57 and ✱23·7.
- ✱55·572: ✱34·21 is needed, which PM does not cite.
- ✱55·582, ✱55·583: PM cites ✱55·58 and ✱55·581 for ✱55·582, and has ✱55·583 from ✱55·582 with S̆ for S. ✱55·58 would then have
  the description S̆'y in the place of y. Here the lines of ✱55·572 and ✱55·573 are taken for the relation, with ✱53·31.
- ✱55·62, ✱55·621: line (1) needs, beside ✱55·13, ✱23·34, which PM does not cite. The two together are ✱55·4.
- ✱55·63, ✱55·631: ✱10·23 is used twice where PM has ✱11·35.
- ✱55·632: ✱3·43 is used where PM has ✱4·7.

Forty-six propositions of ✱55 have a condition that PM does not print ([below](#conditions-that-pm-does-not-print)). No proof
takes a variable that the formula does not show.

**✱56** (47 propositions; `star56_ledger.json`), as recorded: ✱56 1 / 46 of 47. PM gives 31 a Dem., 13 a hint, and three "Proof
as in" an earlier number of ✱56, which are `analogue`. The `pm-lines` row is ✱56·37. PM goes from every x ↓ y to every member of
2̇ by ✱56·1, ✱11·11, ✱11·35 and ✱13·12; one lemma has these steps (`qdotElim`), and for two members of 2̇ `qdotElim2` has them. The
analogues that ✱56 uses besides are in PM/KindPairClasses.lean. Larger departures (the ledger rows describe some smaller ones):
- ✱56·104, ✱56·2, ✱56·381, ✱56·39: a proposition is needed that PM does not cite, ✱51·15 in the first, ✱21·43 and ✱14·123 in the
  second, ✱22·56 in the third and ✱52·1 in the fourth.
- ✱56·12: the first line is ✱55·521, where PM has ✱55·3 and ✱50·11.
- ✱56·14, ✱56·141, ✱56·15, ✱56·151: R = z ↓ y is kept, where PM puts what ✱55·16 says of D'R and ᗡ'R for it. That D'R is then ι'z,
  and ᗡ'R is ι'y, is ✱55·15. In ✱56·15, under R = x ↓ y, the denial of R = x ↓ x becomes x ≠ y by ✱55·202, and in ✱56·151, under
  R = y ↓ x, it becomes y ≠ x. PM has ✱4·51, ✱5·61, ✱13·193 and ✱51·23 for this.
- ✱56·18: PM's lines are taken if a predicative function gives x. If none does, all three members are true. The two cases are joined
  by ✱4·83, and so x needs no condition.
- ✱56·22: ✱25·51 is used at Λ̇, where PM has ✱25·53.
- ✱56·29: the first line comes from ✱55·51 with z(x ↓ y)w, where PM has x(z ↓ w)y. By ✱55·31 the two say the same. PM takes the
  implication from left to right to every P and then to every Q, and adds the converse at the end. Here the equivalence is
  proved for two couples first, and then taken to every Q and to every P.

Nine propositions of ✱56 have a condition that PM does not print, and the proofs of two take variables that the formula does not
show ([below](#conditions-that-pm-does-not-print)).

**✱60** (47 propositions; `star60_ledger.json`), as recorded: ✱60 0 / 47 of 47. PM gives 13 a Dem., 33 a hint, and ✱60·56 "Proof as
in ✱60·55", which is `analogue`. Every proof takes steps with Cl or Cl ex as a relation that belongs to a function, which ask for more
than PM cites; so no row is `pm-lines`. What ✱60 and ✱61 share is in PM/KindParts.lean. Larger departures (the ledger rows describe
some smaller ones):
- ✱60·321: PM reads Cl'α = ι'α as an equivalence for every β and takes Λ for β by ✱10·1. Here Λ is taken at once, as a member of the
  two classes.
- ✱60·33: in line (1), at every value of the apparent variable β, ✱24·13 replaces β ⊂ Λ by β = Λ, where PM uses β ∈ ι'Λ. That
  Λ ∩ Cls is Λ is had by ✱20·4.
- ✱60·361: the proof uses ✱24·51, which PM does not cite.
- ✱60·362, ✱60·39: the members of the sums are had by ✱51·232 and ✱22·34.
- ✱60·38: line (2) starts from α ∈ ι'α, where PM has ✱60·361 and ✱51·161. ✱2·77 joins the lines.
- ✱60·45: PM cites ✱22·43, which gives ρ ∩ α ⊂ ρ. The step wants ρ ∩ α ⊂ α, which is had by ✱3·27.
- ✱60·501: ✱4·7 is not needed.
- ✱60·53: ✱40·1 and ✱37·63 are taken in the place of ✱40·41 and ✱60·14.
- ✱60·55, ✱60·56: PM's ✱30·37 with ✱60·14 or ✱60·15 is not used. Identical α have identical classes β̂(β ⊂ α), and in ✱60·56
  identical classes β̂(β ⊂ α . ∃!β). In the other direction α is had back as the sum of its class, by ✱60·5 and ✱60·501
  (`KRel.partEq`).
- ✱60·61: ✱37·63 is taken in the place of ✱37·61 and ✱51·12.
- ✱60·62: the proof uses ✱60·22, which PM does not cite.
- ✱60·7: β ∈ Cl'α asserts at once that some predicative function gives β, so that β ∈ Cls does not wait for β ⊂ α.

Twenty-four propositions of ✱60 have a condition that PM does not print ([below](#conditions-that-pm-does-not-print)). No proof takes a
variable that the formula does not show.

**✱61** (44 propositions; `star61_ledger.json`), as recorded: ✱61 0 / 44 of 44. PM prints no proof in ✱61. It says that the
propositions are the analogues of those of ✱60 with the same decimal part, and that "Proofs are omitted, as they are exactly analogous
to those in ✱60" (p. 412). So 41 rows are `analogue`, each compared with the proof of its number of ✱60, translated. The rows of ✱61·371,
✱61·372 and ✱61·373, which PM says "imperfectly correspond to ✱60·371", are `none`. The proofs follow those of ✱60, departures
included. Larger differences:
- ✱61·371, ✱61·372, ✱61·373: by ✱56·261. In ✱61·373, ✱56·121 first gives R ∈ 2̇ from R ∈ 2ᵣ.
- ✱61·38: line (1) comes from ✱56·262.
- ✱61·391: by ✱56·33.

Twenty-two propositions of ✱61 have a condition that PM does not print ([below](#conditions-that-pm-does-not-print)). No proof takes a
variable that the formula does not show.

**✱62** (28 propositions; `star62_ledger.json`), as recorded: ✱62 0 / 28 of 28. PM gives 21 a Dem. and seven a hint. PM uses one
sign for ∈ as ✱20 defines it and for the relation of ✱62·01, and says that this cannot lead to harmful confusions (p. 414). Lean has a
sign for each, `∈ₖ` and `ϵₖ`.
- **Which is used where.** ∈ between two expressions, as in x ∈ α, α ∈ 1, Λ ∼∈ κ and R'α ∈ α, is that of ✱20, but for the first ∈ of
  ✱62·1; ∈ by itself, as in D'∈, R ⪽ ∈ and ∈'α, is the relation of ✱62·01. The small ∈ of ∈_∈ and P_∈ belongs to the sign R_∈ of
  ✱37·02. PM says that the new meaning may replace the old from here on. `check_star62_new_meaning` proves the seven other
  propositions that have an ∈ between two expressions with the new meaning there too.
- **✱62·1.** It says that the two are equivalent. In 21 of the other 27 proofs it is used in the lines that PM takes without it.
- **∈².** PM calls it "strictly meaningless", because ∈ is not homogeneous: it relates things of one type to things of another. PM
  allows ∈ ❘ ∈ if the referent and the relatum of the second ∈ are each one type above those of the first (p. 416). In Lean the first
  relates things of a kind to classes of them, and the second relates such classes to classes of such classes.

No row is `pm-lines`. Most of the propositions cited are used in their forms for things of any kind, which ask for more than PM cites,
and ✱62·53 and ✱62·54 turn the identity of ✱62·51 by ✱14·131 for things of any kind, which PM does not cite. Larger departures:
- ✱62·4: PM's ✱21·2 would prove it with the new meaning for its x ∈ α (`check_star62_4_hint`). With the old one it is had by ✱62·1 and
  ✱21·13.
- ✱62·24: ✱11·57 is not needed.
- ✱62·33: in the place of ✱62·2 and ✱30·3, the first line uses that β∈⃗α is equivalent to β = x̂(x ∈ α), and that this class is α.
- ✱62·51: the lines are taken for each value b of the apparent variable for which xῐα . ≡_x . x = b. That there is one is E!ῐ'α.

Six propositions of ✱62 have a condition that PM does not print ([below](#conditions-that-pm-does-not-print)). No proof takes a
variable that the formula does not show.

**✱70 and ✱71** (43 and 139 propositions; `star70_ledger.json`, `star71_ledger.json`), as recorded: ✱70 1 / 42 of 43, ✱71 21 / 118 of 139.
In ✱70 PM gives 15 a Dem., nine a hint and 19 a reference such as "As in ✱70·11" (`analogue`). In ✱71 it gives 35 a Dem. and 44 a
hint. For the other 60 it gives neither (`none`), and the proofs here are ours. All but one are about many-one or one-one relations. PM
omits the first since "It is thus only necessary to interchange R and R̆, D and ᗡ, R⃗ and R⃖", and the second where they combine results
of the two sides (p. 446). For a many-one relation we take the result for its converse, which is one-many, or repeat the proof with the
sides exchanged; for a one-one relation we also combine the two sides. The one left over is ✱71·612, whose T is one-many: it is ✱71·61
with Q̆ in the place of Q, and we repeat the lines of ✱71·61. The rows say which proof is repeated or used.

- **One treatment of the two sides.** α → β has a condition on the classes R⃗'y and one on the classes R⃖'x. Each step of ✱70·11 to
  ✱70·18 and of ✱70·43 to ✱70·481 is proved once, for a relation that belongs to a function whose values are classes, and used for both.
- **A chain** α → β = … = …, or p . ≡ . q . ≡ . r, is the product of its links.
- **✱71·25.** The hypothesis is about one-many relations, but the 1910 Dem. takes ✱71·17 to give xRy . xRz . ⊃ . y = z, as ✱71·171
  does for many-one relations. With many-one relations in the hypothesis and ✱71·171 for ✱71·17, its lines prove ✱71·251. The authors'
  list of errata in Volume II corrects them, and the corrected Dem. is the one followed. PM's other Dem., from ✱70·6, is
  `check_star71_25_alternative`. ✱70·6 has α twice, so that its R relates things of one kind; with 1 for α the two 1's of ✱71·25 need
  not be of one kind, and `qprodSided` has a letter for each.
- **✱71·532** has y in both halves, as an argument of R' and of R̆'. Lean has two letters there, and the printed formula is the case in
  which they are one.

The rows that are `pm-lines` are ✱70·5, which is ✱70·22 twice, and 21 of ✱71, each a proposition of ✱70
with 1, or 1 and Cls, for α and β. Larger departures:
- ✱70·2, ✱70·21: from (α ∪ ι'Λ) ∪ ι'Λ = α ∪ ι'Λ and (α − ι'Λ) ∪ ι'Λ = α ∪ ι'Λ (✱22·91), by one lemma. PM has for ✱70·21 the cases
  Λ ∈ α and Λ ∼∈ α.
- ✱70·6: for each y by itself, in the two cases S⃗'y ∈ α and S⃗'y = Λ. PM uses R_∈''(α ∪ ι'Λ).
- ✱71·21: not from ✱71·2, but from `qsidedConv`, the core of ✱70·22: if a predicative function gives R, then
  R̆ ∈ β → α . ≡ . R ∈ α → β.
- ✱71·43, ✱71·45, ✱71·46: from ✱71·31, ✱71·33 and ✱71·17, and not from ✱37·62, ✱37·64 and ✱37·65. So ✱71·45 holds for any ψ.
- ✱71·48: from ✱71·47 with V for β, and not by the two inclusions.
- ✱71·5, ✱71·51: from ✱53·4, and not from ✱51·56 and ✱53·31.
- ✱71·53: by some z with xRz . yRz, where PM has the term R̆'y.

Sixty-nine propositions of ✱70 and ✱71 have a condition that PM does not print ([below](#conditions-that-pm-does-not-print)). No proof
takes a variable that the formula does not show.

**✱72 and ✱73** (114 and 74 propositions; `star72_ledger.json`, `star73_ledger.json`), as recorded: ✱72 0 / 114 of 114,
✱73 3 / 71 of 74. In ✱72 PM gives 43 a Dem., 36 a hint and four "Proof as in" an earlier number (`analogue`). The other 31 are `none`: PM
prints nothing. But for ✱72·72, which is ✱72·71 and ✱72·7 together, each is the like of a proposition before it, with R̆ for R, or
with Cls → 1 or 1 → 1 for 1 → Cls, or both, and the row names that one. In ✱73 PM gives 42 a Dem., 28 a hint and four a reference
(`analogue`).

- **Two lines that need the hypothesis of their proposition.** PM lets "Hp" stand for "the hypothesis of the proposition to be
  proved" (after ✱5·71). Line (4) of the Dem. of ✱72·57 and line (2) of that of ✱72·7 are printed without it, each as an assertion
  of its own. If they are read with only the hypotheses that are printed on them, both are false. Under the hypothesis of the
  proposition both hold, and both Dem.s go through. Whether the omission is a slip or a short way of writing is for
  the reader to judge.
  - ✱72·57, line (4): Q ↾ λ ∈ 1 → Cls . ⊃ . (Q ↾ λ)''(λ ↿ Q̆)''μ = μ ∩ D'Q. ✱72·5, which the line cites, gives μ ∩ D'(Q ↾ λ) for the
    right member. The proposition supposes λ = Q̆''μ, and then μ ∩ D'(Q ↾ λ) and μ ∩ D'Q are one class, since anything in μ that has
    Q to something has Q to a member of λ. Without that supposition the line fails for Q = I, λ = Λ and μ = V
    (`check_star72_57_line_4`, given a thing of the type). The proof here goes another way, member by member.
  - ✱72·7, line (2): y, z ∈ D'R . R⃖'y = R⃖'z . ⊃ . y = z. ✱71·18, which the line cites, has the hypothesis R ∈ 1 → Cls, and so has
    the proposition. Without it the line fails for R = V̇ between classes, since R⃖'y and R⃖'z are then both V, for every y and z
    (`check_star72_7_line_2`, given a thing of the type of their members). The proof here goes by PM's lines, with R ∈ 1 → Cls in
    line (2).
  - A third line, ✱72·243 (2), has "Hp" and does not hold even so, because of a wrong letter
    ([below](#what-the-proofs-found-in-the-text)).
- **✱72·65 and ✱72·66** say `(∃R) . R ∈ Cls → 1 . S = R | R̆`. The type of this R is open in PM. Here R is a relation of things to
  classes of such things, the things being those of the type that S is about, as the R that ✱72·64 gives is.
- **✱73·01** has two descriptions, D⃖'α and ᗡ⃖'β. Each has here the smallest scope. With the largest the class has the same members
  (`check_star73_01_scope`).
- **✱73·8 to ✱73·88**, the Schröder-Bernstein theorem (`q73_88` in [PM/Star73.lean](../PM/Star73.lean)), follow PM's argument. The
  ledger compares the citations, and it and the docstrings describe some differences of steps. In line (3) of ✱73·841, for
  example, that p'κ and ᗡ'R − R̆''p'κ have no common member is had from the two parts of p'κ (✱73·83, ✱22·59), and not by ✱24·492.
  "Hp ✱73·8", PM's own abbreviation, is a definition in Lean (`symHpChains`).

The rows that are `pm-lines` are ✱73·1, ✱73·53 and ✱73·531. Larger departures:
- ✱72·184: by ✱71·172, with no condition on x. PM's hint, by ✱71·57, would assert E!x ↓ y.
- ✱72·243: by one implication, had for R and for R̆, and not by ✱72·242.
- ✱72·48: from the lines of ✱72·44, and not from ✱72·46.
- ✱73·5: lines (4) and (5) with ι'x for α.
- ✱73·14, ✱73·141: by ✱71·55 for each R.
- ✱73·61, ✱73·611: from ✱72·184 and ✱73·26, and not from ✱73·27.

Sixty-four propositions of ✱72 and ✱73 have a condition that PM does not print, or prints only in part
([below](#conditions-that-pm-does-not-print)). No proof of a numbered proposition takes a variable that the formula does not show,
so that none assumes that there is something of a type. The two refutations of lines above do.

**✱74** (86 propositions; `star74_ledger.json`), as recorded: ✱74 5 / 81 of 86. PM gives 26 a Dem., 42 a hint and five a reference to
an earlier proof (`analogue`): ✱74·201, ✱74·301, ✱74·311, ✱74·511 and ✱74·751. The other 13 are `none`: PM prints nothing. Each is the like of
the proposition before it with the two sides of the relation interchanged, and the row says how it is had.

- **A line with real x and z.** In the Dem. of ✱74·84, line (3) starts from an equivalence. Its left member is `β, γ ∈ κ . ⊃_{β,γ} .
  R̆''(β − γ) ∩ R̆''γ = Λ`, and its right member `β, γ ∈ κ . x ∈ β − γ . xRz . ⊃_{β,γ} . ∼(∃y) . y ∈ γ . yRz`. The subscripts are β and
  γ alone, so that the right member is about one x and one z. From left to right the equivalence holds, and the Dem. uses it so, and
  goes through. From right to left it fails for some κ, R, x and z (`check_star74_84_line_3`, given a thing of the type). With x and z
  among the subscripts it would hold both ways. Whether this is a slip or a short way of writing is for the reader to judge. It is among
  the 42 counted [below](#what-the-proofs-found-in-the-text), read as it is printed.
- **Three references** of the Dem.s, and one of a hint, are to another number than the step needs: at ✱74·71, ✱74·8, ✱74·82 and
  ✱74·84 ([below](#what-the-proofs-found-in-the-text)). The proofs here use the numbers that are needed, and the rows say so.
- **✱74·774, line (1),** has R̆ ∈ Cls → 1, by ✱71·166. That is true (`check_star74_774_line_1`), but ✱74·71, by which line (3)
  follows, asks R̆ ∈ 1 → Cls. The proof here has this from R ∈ Cls → 1 by ✱71·211. The rest is PM's.
- **✱74·761** begins with "Hp ✱74·76". The hypothesis of ✱74·76 has three factors, of which the last, Q | P | R = Q | P' | R, is also
  the first member of the equivalence that ✱74·761 asserts. In Lean the hypothesis has the first two alone, as the Dem. of ✱74·77
  uses the proposition. The proposition with all three follows (`check_star74_761_whole_hp`).
- **✱74·25 and ✱74·251** have the factors α ⊂ D'Q and β ⊂ ᗡ'Q, which the proofs here do not use.
- **✱74·16, ✱74·161, ✱74·25, ✱74·251, ✱74·3 and ✱74·301** are had from ✱72·57 for the class that D'Q or ᗡ'Q is, and not from
  ✱74·15 and ✱74·151, which have a condition on Q. So nothing is asked of Q in them.

The rows that are `pm-lines` are ✱74·11, ✱74·12, ✱74·13, ✱74·131 and ✱74·15, which are propositions of ✱71 and ✱72 over again.
Larger departures:
- ✱74·53, ✱74·531: if xSy and xSz, then z = y, by the hypothesis; PM goes by ✱72·241 for (S''β) ↿ S.
- ✱74·6: T̆''T''ν = ν for each ν in λ (✱72·503), and the like for κ. PM goes by ✱72·52 and ✱72·54 for T_∈ limited to Cl'ᗡ'T.
- ✱74·75, ✱74·751, ✱74·773: for each P in λ by itself. PM takes the whole of (❘Q) ↾ λ over to α ↿ Q, and so on.
- ✱74·82, from right to left: at each x, y and z. PM joins (β − γ) ↿ R and γ ↿ R by ✱71·24.

Thirty propositions of ✱74 have a condition that PM does not print ([below](#conditions-that-pm-does-not-print)). No proof of a
numbered proposition takes a variable that the formula does not show.

**✱80** (75 propositions; `star80_ledger.json`), as recorded: ✱80 1 / 74 of 75. PM gives 57 a Dem. and 18 a hint. The row that is `pm-lines`
is ✱80·63. The first proofs of the chapter turn on one class: P_Δ'κ is the class of the relations R for which R ∈ 1 → Cls, R ⪽ P and
ᗡ'R = κ, if predicative functions give P and κ (`qrelSels`). Many of the later proofs use an earlier proposition by its lines, with
P_Δ'κ as that class, and not as it stands; the rows name each. Larger departures:
- ✱80·22: from R ⪽ P one has R ⪽ P ↾ κ (✱80·291), which is Q ↾ κ; PM has an equivalence under ᗡ'R = κ.
- ✱80·28: if Λ̇ were a P-selection from κ, κ would be ᗡ'Λ̇, which is Λ. PM goes by ∃̇!R for each selection R.
- ✱80·33 and ✱80·81: shorter than the Dem.s. ✱80·81 has α = ᗡ'R = β for a common member R, where PM goes by ✱80·8.
- ✱80·35, ✱80·44, ✱80·511 and ✱80·74: at values x and y, where PM has identities by ✱37, ✱53 or ✱35.
- ✱80·46: from the lemma of ✱80·45, and not from ✱80·45, which has two premises. Nothing is asked of P and y.
- ✱80·77: R ∈ P_Δ'κ is had directly from R ⪽ M and ᗡ'R = κ. PM applies ✱80·76 to M ∸ R, and shows that M ∸ (M ∸ R) = R.
- ✱80·83: by what λ P_Δ α says of λ, in the place of ✱80·12 and ✱80·13, so that nothing is asked of P.
- ✱80·84: P_Δ ↾ κ is itself the correlator (✱73·28). PM limits P_Δ to −ι'Λ and uses ✱80·83 and ✱73·22.
- ✱80·91: M is the sum of M ↾ ι'y and M ↾ ι'z, and each of them is a couple. PM goes by ✱71·6.
- ✱80·93 and ✱80·94: from right to left by couples and the lines of ✱80·651, and not by ✱80·69, which has premises. Nothing is asked
  of a letter in ✱80·93.

**✱81** (18 propositions; `star81_ledger.json`), as recorded: ✱81 0 / 18 of 18. PM gives 15 a Dem. and three a hint. Larger departures:
- ✱81·12 and ✱81·13: from the equivalence of yR̆x, y ∈ κ . xPy and y(κ ↿ P̆)x for an x in D'R, at each y. PM goes by ✱71·361.
- ✱81·212: two members of μ ∩ P⃗'y are identical, by ✱71·17 in the place of ✱71·1.
- ✱81·221, the half from right to left: from ✱81·14 alone. PM uses ✱81·22 and ✱81·212.

In ✱81·23 the Dem. is followed with R'y for R⃗'y in line (2) too, as the authors correct it.

**✱82** (32 propositions; `star82_ledger.json`), as recorded: ✱82 0 / 32 of 32. PM gives 19 a Dem. and 13 a hint. Most of the proofs, as in
✱80, use an earlier proposition by its lines, under the hypothesis. Larger departures:
- ✱82·23, ✱82·231, ✱82·24, ✱82·241 and ✱82·41: at couples and their middle terms, where PM has identities of relations.
- ✱82·272, ✱82·291: not from ✱82·27, but by ✱74·3 and the lines of ✱82·26.
- ✱82·32: D'(M | Q ↾ λ) is D'M for each M, so that the two classes of domains are one image. PM shows two inclusions.
- ✱82·33: from ✱82·291 as ✱82·32 is from ✱82·271. PM applies ✱82·32 to some λ for which κ = Q''λ. ✱82·52 has Q̆''κ for the λ of the Dem.
- ✱82·43: from ✱82·42, and from ✱82·27 with T | P for P and Cnv'(Q ↾ λ) for Q. PM uses ✱82·27 for λ ↿ Q̆ first.
- ✱82·53: with ✱81·3 for ✱81·31, each of the two classes of domains being the one that ✱81·3 gives.

**✱83** (54 propositions; `star83_ledger.json`), as recorded: ✱83 7 / 47 of 54. PM gives 23 a Dem. and 31 a hint. The seven rows that are
`pm-lines` are ✱83·1, ✱83·22, ✱83·23, ✱83·25, ✱83·3, ✱83·31 and ✱83·902, each a proposition of ✱80 at ∈. Larger departures:
- ✱83·11, ✱83·14, ✱83·26, ✱83·42, ✱83·71 and ✱83·903: not from the proposition that PM names, but from one of ✱80 or a lemma on κ ⊂ 1.
- ✱83·43 and ✱83·72: ῐ ↾ κ is a selection from κ, and each selection is ῐ ↾ κ. PM has the two from ✱83·42 and ✱83·43.
- ✱83·54: by ✱80·65 with ῐ ↾ λ as a selection from 1 ∩ λ, so that nothing is asked of λ.
- ✱83·55, ✱83·56 and ✱83·57: S and M are limited to κ. PM takes them apart by ✱80·66 and ∸.
- ✱83·64 and ✱83·641: the halves apart, and κ ∩ λ = Λ from ∃!∈_Δ'κ in ✱83·641, where PM takes two cases by ✱53·25.
- ✱83·73: from ✱83·64. PM goes by ✱83·56.
- ✱83·8 and ✱83·81: the class t₁₀'κ is made of a class and its complement, and so has every relation of the type for a member. PM goes by
  propositions of ✱63 and ✱64, which are not proved here.

**✱84** (50 propositions; `star84_ledger.json`), as recorded: ✱84 0 / 50 of 50. PM gives 21 a Dem. and 29 a hint. Larger departures:
- ✱84·135, ✱84·14 and ✱84·43: the halves apart, where PM has a chain of equivalences.
- ✱84·23: two members of ι'α are both α (✱84·11). PM takes it from ✱84·21.
- ✱84·3 and ✱84·41: by the lines of ✱81·1 and ✱81·21, which have a premise on κ. Under the hypothesis κ is given.
- ✱84·5, ✱84·51, ✱84·521 and ✱84·522: at a common member of two classes R⃗'y, by ✱84·14. PM goes by ✱84·11, ✱84·134 and ✱74·62.
- ✱84·55: a common member of P_Δ'α and P_Δ'β has both α and β for its converse domain. PM goes by ✱80·82.

**✱85** (46 propositions; `star85_ledger.json`), as recorded: ✱85 0 / 46 of 46. PM gives 28 a Dem. and 18 a hint. Larger departures:
- ✱85·11: at each class, by the lines of ✱82·23, ✱82·231 and ✱82·2. PM takes it from ✱82·32.
- ✱85·22: the parts of PM's Dem., had at values. That one λ has one M ↾ α is had from the converse domain of a common member.
- ✱85·243 to ✱85·25: at couples of ṡ'D'X and their relata. PM goes by ✱72·32, ✱50·17 and ✱41·44.
- ✱85·31: that M'z = N'z is had by Q ⪽ Q' and Q' ⪽ Q for the two values. ✱85·32, ✱85·33 and ✱85·34 come from it by one lemma.
- ✱85·56: ✱85·55 at P ⊍ Λ̇ and α ∪ Λ, which predicative functions give, so that nothing is asked of P and α.
- ✱85·601: ∈↧ ∈ Cls → 1 is had at α = Λ from ✱24·51. PM goes by ✱73·47.
- ✱85·72: PM's Dem., with (S''λ) ↿ S in lines (3) and (4), as in the statement.

**✱88** (43 propositions; `star88_ledger.json`), as recorded: ✱88 1 / 42 of 43. PM gives 20 a Dem. and 23 a hint. The row that is `pm-lines` is
✱88·3, which is the definition ✱88·03. Larger departures:
- ✱88·25: from ✱88·24 for P ↾ κ. PM goes by ✱85·14, ✱73·36 and ✱88·14.
- ✱88·35: the converse is had from ✱88·34. PM takes ∈ ↾ Cl ex'α for the R of the hypothesis, and then ✱88·33.
- ✱88·45: at a term. If xPα and yPα, then x is in R⃗'y ∪ ι'y and not in R⃗'y, so that x = y. PM shows that α − D'R is ι'x.

**✱90** (43 propositions; `star90_ledger.json`), as recorded: ✱90 2 / 41 of 43. PM gives 30 a Dem. and 12 a hint, and for ✱90·331 it refers to the
proof of ✱90·33. The two rows that are `pm-lines` are ✱90·162 and ✱90·36. Larger departures:
- ✱90·17: if y has R_✱ to z, z is in each hereditary class to which x belongs, since y is. PM takes the one class R⃖_✱'x, by ✱90·163.
- ✱90·172: a hereditary class that has x has y after one step, and so all to which y has R_✱. PM goes by ✱90·151 and ✱90·17.
- ✱90·311: by induction from y back to x. PM has it from ✱90·31 for R̆.
- ✱90·41: at each term. PM goes by ✱37·41 and ✱90·33·331.

**✱91** (113 propositions; `star91_ledger.json`), as recorded: ✱91 3 / 110 of 113. PM gives 46 a Dem. and 52 a hint, refers to an earlier proof for
eight, and gives nothing for seven. The three rows that are `pm-lines` are ✱91·13, ✱91·263 and ✱91·352. Larger departures:
- ✱91·28 and ✱91·58: by induction on P, and not from ✱91·24 or ✱91·55. So nothing is asked of R, though ✱91·24 and ✱91·55 have a premise on it.
- ✱91·33: by one induction, as P commutes with R throughout. PM takes Potid'R for the μ of ✱91·1 for one of the two halves.
- ✱91·341, ✱91·342 and ✱91·43: from the transitivity of R_ts. PM goes by induction on Q, and for ✱91·43 by ✱91·42 and ✱91·343.
- ✱91·51 and ✱91·514: at each couple, for each power. PM has them for the classes, by ✱43·42·421.
- ✱91·521: by induction on P, each step being turned about by ✱91·33. PM takes Cnv''μ for the μ of ✱91·15.
- ✱91·602 and ✱91·71: from R ⪽ R_po ⪽ R_✱. PM goes by propositions that have a premise on R here.

**✱92** (41 propositions; `star92_ledger.json`), as recorded: ✱92 0 / 41 of 41. PM gives 16 a Dem. and eight a hint. It omits the proofs for R ∈ Cls → 1,
"as these are always exactly analogous" (p. 602); 15 rows are `analogue`, and for two PM gives nothing. Larger departures:
- ✱92·142: by induction, as ✱92·14. PM takes the case of I ↾ C'R apart by ✱91·23.
- ✱92·31: at each couple. PM has it for the relations, by ✱41·51 and ✱91·521.
- ✱92·34: the two inclusions apart. PM has a chain of seven identities.

**✱93** (57 propositions; `star93_ledger.json`), as recorded: ✱93 0 / 57 of 57. PM gives 23 a Dem. and 26 a hint. It prints ✱93·5 to ✱93·56 "without proof,
merely for the sake of their intrinsic interest" (p. 616), and gives none for ✱93·381. Most of the proofs use an earlier proposition by a
lemma that says the same of the classes. Larger departures:
- ✱93·103: for the classes, C'P being D'P ∪ ᗡ'P. PM has it by ✱22·9 and ✱93·101.
- ✱93·104: xBR gives x ∈ D'R and x ∼∈ ᗡ'R, and the last steps of R_✱ and of R_po then show that nothing but x leads to x. PM goes
  by ✱90·12, and then by ✱91·504 and ✱91·542.
- ✱93·38: x is in p'ᗡ''Pot'P if it is in C'P and no term of B⃗'P has P_✱ to it. PM goes by ✱93·36.
- ✱93·4: by an induction on the powers in the form of ✱91·17·171, with the lemma of ✱93·31 for the step.
- ✱93·412 and ✱93·42: at a term. For ✱93·412 each power T is M | P, with M in Potid'P; for ✱93·42, if yPx and x is in ᗡ'(T | P), y
  is in ᗡ'T, since P is one-many. PM has a chain of classes, by ✱93·261, ✱40·37 or ✱72·34, ✱43·411 and ✱91·24.

**✱94** (27 propositions; `star94_ledger.json`), as recorded: ✱94 0 / 27 of 27. PM gives 19 a Dem. and seven a hint, and for ✱94·13 it refers to the proof of
✱94·12. Larger departures:
- ✱94·3: that the factor R | R̆ may be left out is had for the classes, and not from ✱72·6.
- ✱94·61 and ✱94·62: a relation that commutes with every power commutes with their sum. PM has each step by ✱43·42·421.

**✱95** (58 propositions; `star95_ledger.json`), as recorded: ✱95 0 / 58 of 58. PM gives 31 a Dem. and 15 a hint, and says of 12 that the proof is like an
earlier one. Larger departures:
- ✱95·42 to ✱95·471, ✱95·51 to ✱95·52, and ✱95·61 to ✱95·71: each step of PM's chain is a lemma for the classes, and the numbered propositions rest on
  these lemmas and not on one another.
- ✱95·211 and ✱95·34: by an induction with I ↾ C'Q on the right only, since predicative functions need not give P. PM has ✱95·21, or ✱95·211.
- ✱95·52: the case R = Λ̇ is not set apart.
- ✱95·7: PM's division of the two classes into two parts each, shown at values, with ✱73·21·71. PM turns both parts about by ✱71·38·381.

**✱96** (82 propositions; `star96_ledger.json`), as recorded: ✱96 0 / 82 of 82. PM gives 51 a Dem. and 28 a hint, refers to the proof of an earlier
proposition for two, and gives nothing for ✱96·501. Larger departures:
- ✱96·11: by an induction on R_✱, R_po being R | R_✱. PM has an induction on the powers.
- ✱96·131, ✱96·151 and ✱96·157: the field is had at once for every relation between R and R_✱. PM goes by ✱96·112 for the first, though its
  hypothesis is not to be had there, and by ✱96·15 and ✱96·156 for the others.
- ✱96·22 and ✱96·23: xRx, or xR_pox, is carried back along R_✱. PM takes a power and ✱92·132.
- ✱96·491: if neither class were null, the junction would have two predecessors in a one-one relation. PM has ✱96·49.
- ✱96·51: the class of the terms of which no ancestor is in α is hereditary. PM has it from ✱96·5·502.

**✱97** (51 propositions; `star97_ledger.json`), as recorded: ✱97 0 / 51 of 51. PM gives 37 a Dem. and 13 a hint, and for ✱97·501 it refers to the proof
of ✱97·5. Larger departures:
- ✱97·231: by ✱52·4 at once, and not from ✱97·23.
- ✱97·31: by ✱80·14, for the converse of the relation of ✱97·3. PM applies ✱85·13 to ✱97·301.
- ✱97·4: D'S is in D'R by ✱91·271, and no term of B⃗'R̆ is in it. PM has S = R | T by ✱91·31, and then ✱37·341·261·29.
- ✱97·44: the two powers are compared by ✱91·73. PM goes by ✱91·45.
- ✱97·56: if xR_pox, then yR_poy for each y of the family, and a term of B⃗'R has no predecessor. PM has ✱96·23 and ✱97·55.
- ✱97·58: the generations are closed along a family by ✱96·25, and so is the rest of the field. PM shows the second part first.

Of the propositions of ✱80, 37 have a condition that PM does not print, of those of ✱81 eight, of those of ✱82 and ✱83 27 each, of those
of ✱84 20, of those of ✱85 27, of those of ✱88 nine, of those of ✱90 15, of those of ✱91 52, of those of ✱93 25, of those of ✱95 11, of those
of ✱96 20 and of those of ✱97 14 ([below](#conditions-that-pm-does-not-print)). No proof of a proposition of ✱80 to ✱97 takes a
variable that the formula does not show.

**Where the print is unclear,** the docstring says so. For example, ✱14·144 and ✱14·145 cite ✱14·111 where
the unmarked form is ✱14·112, and ✱14·272 cites ✱10·414 for a ✱10·271 step. [ARCHITECTURE.md](ARCHITECTURE.md)
lists such places for some files, and [What the proofs found in the text](#what-the-proofs-found-in-the-text)
those of ✱30–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97.

## Conditions that PM does not print

Of the numbered propositions of ✱1–✱43, 49 have in Lean a premise (a condition) that PM does not print, or prints only in
part:

| | On a letter | On the sign ♀ | Both | In all |
|---|---|---|---|---|
| ✱22, ✱23 | 4 | 0 | 0 | 4 |
| ✱30–✱38 | 17 | 12 | 6 | 23 |
| ✱40 | 2 | 1 | 0 | 3 |
| ✱41–✱43 | 19 | 0 | 0 | 19 |
| ✱1–✱43 | 42 | 13 | 6 | 49 |

This is not a correction of PM. PM's letters stand for expressions of its own notation, and PM takes it that such an
expression is extensional: it does not tell apart two ways of determining one class or relation (✱20·11, p. 200; ✱21·11,
p. 213). A letter in a Lean statement may be any Lean function, and some Lean functions do tell them apart.

Of the 137 propositions of ✱50–✱52, 44 have such a premise too. Their table precedes the one for ✱53 and ✱54.

Of the 85 propositions of ✱53 and ✱54, 43 have one. They come after those of ✱50–✱52.

Of the 79 propositions of ✱55, 46 have one. They come after those of ✱53 and ✱54.

Of the 47 propositions of ✱56, nine have one. They come after those of ✱55.

Of the 91 propositions of ✱60 and ✱61, 46 have one. They come after those of ✱56.

Of the 28 propositions of ✱62, six have one. They come after those of ✱60 and ✱61.

Of the 182 propositions of ✱70 and ✱71, 69 have one. They come after those of ✱62.

Of the 188 propositions of ✱72 and ✱73, 64 have one: 63 on a letter, and ✱72·14 on the sign ♀. They come after
those of ✱70 and ✱71.

Of the 86 propositions of ✱74, 30 have one. They come after those of ✱72 and ✱73.

Of the 93 propositions of ✱80 and ✱81, 45 have one. They come after those of ✱74.

Of the 182 propositions of ✱82 to ✱85, 101 have one. They come after those of ✱80 and ✱81.

Of the 522 propositions of ✱88 and ✱90 to ✱97, 146 have one. They come last.

**✱22 and ✱23.** ✱22·94, ✱22·95, ✱23·94 and ✱23·95 have the premise that f, a function of a class or of a relation, is
extensional (`ClsExt`, `RelExt`).

**The letters of ✱30–✱38.** For each of the seventeen a counter-model shows that, with the premise left out, the
statement does not hold for all Lean functions. For the expressions named in the last column the premise is proved, and
the propositions hold as printed, in ✱38 for a sign ♀ that has the condition below.

| Propositions | Premise | Counter-model with the premise left out | Premise proved for |
|---|---|---|---|
| ✱31·51, ✱31·52 | f, a function of a relation, is extensional | `not_qthm_star31_51_without_ext`, `not_qthm_star31_52_without_ext` | every f that `RelExpr` builds (`relExpr_ext`) |
| ✱35·93, ✱35·931, ✱35·932 | φ, a function of a class, is extensional | `not_qthm_star35_93_without_ext` and the two like it | every φ that `ClsExpr` builds (`clsExpr_ext`) |
| ✱37·706, ✱37·707 | ψ, a function of a class, is extensional | `not_qthm_star37_706_without_ext`, `not_qthm_star37_707_without_ext` | every ψ that `ClsExpr` builds (`clsExpr_ext`) |
| ✱37·71, ✱37·711, ✱37·712, ✱37·713 | κ, a class of classes, is extensional; that some φ! gives κ is enough (`check_star37_71_given` and the three like it) | `not_qthm_star37_71_without_ext` and the three like it | every κ that `ClsExpr` builds (`clsExpr_ext`) |
| ✱38·1, ✱38·101, ✱38·11, ✱38·12, ✱38·22, ✱38·23 | some predicative function gives y in ✱38·1, x in ✱38·101, each of x and y in ✱38·11 and ✱38·12, and each of α and y in ✱38·22 and ✱38·23 | `not_qthm_star38_1_without_given` and the five like it | terms, classes of terms and relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`); classes of classes of terms that `ClsExpr` builds, and classes of relations between terms that `RelExpr` builds (`Arg.given_clsExpr`, `Arg.given_relExpr`) |

`ClsExpr` and `RelExpr` generate the expressions of a class of terms and of a relation between terms that PM's notation forms
([PM_CLAIMS.md](PM_CLAIMS.md), D1). The letters of ✱38 may also be of higher types, classes of classes of classes for
example. There the premise follows for a class if its defining expression is extensional (`Arg.given_of_ext`), and for a
relation if its expression is extensional in each argument (`Kind.IsRel.redOf`). That every expression of PM's notation is
extensional at those types is not proved.

**The sign ♀ of ✱38.** Twelve propositions, all of ✱38 but ✱38·2, have the condition. PM requires (x, y) . E!(x ♀ y) throughout the chapter (p. 311). PM defines E! for descriptions
(✱14·02), and the formalization reads PM's condition as (x, y) . E!(ιu)(u = x ♀ y). The Lean condition, `Double`, also asks
that x ♀ y = x' ♀ y when x = x', and the same for y, which PM does not print. PM's condition alone is not enough for all Lean functions: there is one that satisfies it and for which ✱38·101 is not a
theorem (`check_star38_tagged_E`, `not_qthm_star38_101_tagged`). That counter-model is for the part on x; none is given
for the part on y. The whole condition is proved for the eight signs that PM names, at classes of terms and relations
between terms (`Double.inter` to `Double.limFld`), for α ♀,, y where x ♀ y has it (`Double.img`), and for every function of two
classes of terms that `ClsExpr` builds in each argument and whose value is a class of terms (`Double.ofClsExpr`).

**✱40.** Two of its propositions have a condition on a letter, and one on the sign ♀.

| Proposition | Condition | Counter-model with the condition left out | Proved for |
|---|---|---|---|
| ✱40·1 | some predicative function gives x | `not_qthm_star40_1_without_given` | x a term, a class of terms or a relation between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`); x a class of classes of terms that `ClsExpr` builds, or a class of relations between terms that `RelExpr` builds (`Arg.given_clsExpr`, `Arg.given_relExpr`) |
| ✱40·62 | some predicative function gives R | `not_qthm_star40_62_without_given` | R a relation between terms (`Arg.given_rel`) |
| ✱40·7 | `Double`, the condition on ♀ of ✱38; PM prints one part of it, (x, y) . E!(x ♀ y) | `not_qthm_star40_7_tagged`, for PM's part alone | the signs named above for ✱38 |

In ✱40·1 the premise is for the implication from right to left, and the other holds without it (`check_star40_1_half`): when
κ = Λ, x ∈ p'κ asserts that a predicative function gives x (`check_star40_1_given_needed`). In ✱40·62 C'R is a description,
(ιγ)(γCR), and a proposition about it asserts as much of R (`check_star40_62_given_needed`). For classes of classes of terms
and relations between terms both hold as printed (`check_star40_1_terms`, `check_star40_62_terms`). For ✱40·7 the printed part
of `Double` is not needed: it was also proved, outside this repository, from the other two parts alone.

**✱41, ✱42 and ✱43.** The condition of the 19 is that some predicative function gives one real letter or, in ✱41·1, two.

| Proposition | Letter | Counter-model with the condition left out | Proved for |
|---|---|---|---|
| ✱41·1 | x and y | `not_qthm_star41_1_without_given`, for x; `not_qthm_star41_1_without_given_y`, for y | terms, classes of terms, relations between terms |
| ✱42·2, ✱42·21, ✱42·22 | P | `not_qthm_star42_2_without_given` and so on | in ✱42·2, P a relation of relations between terms that `RelExpr` builds in each argument (`Arg.given_relRelExpr`) |
| ✱43·1, ✱43·101, ✱43·102, ✱43·11, ✱43·111, ✱43·112, ✱43·12, ✱43·121, ✱43·122 | Q | `not_qthm_star43_1_without_given` and so on | Q a relation between terms (`Arg.given_rel`) |
| ✱43·31, ✱43·311, ✱43·312 | P | `not_qthm_star43_31_without_given` and so on | P a relation of terms to relations between terms that `RelExpr` builds (`Arg.given_indRelExpr`) |
| ✱43·4, ✱43·401 | P | `not_qthm_star43_4_without_given`, `not_qthm_star43_401_without_given` | P a relation between terms |
| ✱43·34 | R | `not_qthm_star43_34_without_given` | R a relation between terms |

Each of the 19, taken for all its letters, implies its condition: `check_star41_1_given_needed`, at λ = Λ;
`qfieldGiven`, a proposition about C'P asserting that P is so given; `check_star43_1_given_needed` and those after it.
In ✱41·1, ✱43·1, ✱43·101 and ✱43·102 the condition is for the implication from right to left, and in ✱43·31, ✱43·311 and
✱43·312 for the second link of the chain; the rest holds without it (`check_star41_1_half`, `check_star43_1_half`,
`check_star43_31_first_link` and others). For terms, and relations between terms, ✱41·1, ✱43·1 to
✱43·122, ✱43·34, ✱43·4 and ✱43·401 hold as printed (`check_star41_1_terms`, `check_star43_1_terms`).

The letters of ✱40·1, ✱40·62 and the 19 may be of higher types than the last columns name, and those of ✱42·21 and ✱42·22
always are. There the condition follows if the letter is extensional: a class by `Arg.given_of_ext`, a relation, in both its
terms, by `qgivenRel`. That every expression of PM's notation is extensional at those types is not proved.

**✱50, ✱51 and ✱52.** Of their 137 propositions 44 have a condition on a letter: twelve of ✱50, 26 of ✱51 and six of ✱52.
None has a condition on a sign.
- **In 38 it is that some predicative function gives a real letter:** of a class α that (∃φ) . α = ẑ(φ!z), of a relation R that
  (∃φ) . R = x̂ŷφ!(x, y), and of a term x only that (∃y) . x = y. PM proves this of every class (✱20·151: "all classes can be
  obtained from predicative functions", p. 201) and of every relation (✱21·151), and its letters α and R stand for nothing
  else. A Lean letter may be any Lean function of the right type, and of some of these it is not a theorem (`taggedCls`,
  PM/Star50.lean). So these 38 statements ask for it.
- **In six it is that identical z have equivalent φz.** PM proves this of every φ (✱13·12, and ✱20·18 for z a class). A Lean
  function φ of a class need not have the property.

Each letter has a counter-model with its condition left out, for every system on the variables of one model. The last
column has the letters of the lowest types for which the condition is a theorem. Others are named after the table.

| Propositions | Letter | Counter-model with the condition left out | Proved for, at the lowest types |
|---|---|---|---|
| ✱50·11 | x and y | `not_qthm_star50_11_without_given_x`, `not_qthm_star50_11_without_given_y` | terms, classes of terms, relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`) |
| ✱50·14 | y | `not_qthm_star50_14_without_given` | the same |
| ✱50·16, ✱50·17, ✱50·52 | α | `not_qthm_star50_16_without_given` and so on | α a class of terms |
| ✱50·4, ✱50·64, ✱50·65, ✱50·72, ✱50·73 | R | `not_qthm_star50_4_without_given` and so on | R a relation between terms |
| ✱50·76, ✱50·761 | P and R | `not_qthm_star50_76_without_given_P`, `not_qthm_star50_76_without_given_R` and so on | relations between terms |
| ✱51·1, ✱51·11, ✱51·12, ✱51·13, ✱51·14, ✱51·16, ✱51·161, ✱51·21, ✱51·211, ✱51·236, ✱51·24, ✱51·3, ✱51·35, ✱51·36, ✱51·41, ✱51·511 | x | `not_qthm_star51_1_without_given` and so on | terms, classes of terms, relations between terms |
| ✱51·231, ✱51·232 | x and y | `not_qthm_star51_231_without_given_x`, `not_qthm_star51_231_without_given_y` and so on | the same |
| ✱51·22, ✱51·37 | α | `not_qthm_star51_22_without_given`, `not_qthm_star51_37_without_given` | α a class of terms |
| ✱51·222, ✱51·401 | x and α | `not_qthm_star51_222_without_given_x`, `not_qthm_star51_222_without_given_alpha` and so on | x a term and α a class of terms |
| ✱51·234, ✱51·235, ✱51·238, ✱51·239 | φ: identical z have equivalent φz | `not_qthm_star51_234_without_ext` and so on | z a term (`Kind.ext_ind`, ✱13·12) |
| ✱52·22 | x | `not_qthm_star52_22_without_given` | terms, classes of terms, relations between terms |
| ✱52·31 | κ | `not_qthm_star52_31_without_given` | κ a class of classes of terms that `ClsExpr` builds (`Arg.given_clsExpr`) |
| ✱52·4 | α | `not_qthm_star52_4_without_given` | α a class of terms |
| ✱52·7 | α and ξ | `not_qthm_star52_7_without_given_alpha`, `not_qthm_star52_7_without_given_xi` | classes of terms |
| ✱52·601, ✱52·602 | φ in ✱52·601, ψ in ✱52·602: identical x have equivalent φx, ψx | `not_qthm_star52_601_without_ext`, `not_qthm_star52_602_without_ext` | x a term |

So where x, y and z are terms, and the other letters classes of terms or relations between terms, the propositions hold as
printed, ✱52·31 for a κ that `ClsExpr` builds. For the next types the two conditions are proved of what `ClsExpr` and
`RelExpr` build:
- the first for a class of classes of terms and a class of relations between terms (`Arg.given_clsExpr`,
  `Arg.given_relExpr`), and for a relation of the types named above for ✱42·2 and ✱43·31;
- the second for a function φ of a class of terms or of a relation between terms (`Kind.ext_cls` with `clsExpr_ext`,
  `qrel21_18` with `relExpr_ext`).

The letters may be of higher types still. There the first condition follows if the letter is extensional
(`Arg.given_of_ext`, `qgivenRel`). That every expression of PM's notation is extensional at those types is not proved.

The condition on x comes with ι'x, a description: a proposition about it asserts that a predicative function gives x
(`qiotaGiven`). Where the other member of an equivalence asserts as much, as x ∈ α and y = x do, no condition is needed.

**The scope in ✱51·21,** ⊢ . x ∼∈ α − ι'x, decides whether x has the condition. The scope is the whole proposition here, by
PM's convention of the smallest proposition enclosed in dots or brackets. PM reads a ≠ (ιx)(φx) in this way, so that it
asserts E!(ιx)(φx), and gives the narrower scope to ∼{a = (ιx)(φx)} (pp. 74 and 182); ≠ is defined by ∼ as ∼∈ is (✱13·02,
✱20·06). PM keeps R̆'y ∼∈ β and ∼(R̆'y ∈ β) apart in the same way, and goes from one to the other by ✱30·13, given E!R̆'y
(Dem. of ✱96·461, p. 649). With the scope x ∈ α − ι'x, inside the negation, ✱51·21 is proved without a condition
(`check_star51_21_scope`).

Five proofs take a variable, or in ✱50·35 two, that the formula does not show: ✱50·13, ✱50·34, ✱50·35, ✱52·23 and ✱52·24.
Something of the type in question has to exist, as for ✱24·1 and ✱25·1. For classes and relations, ✱50·13 and the first factor
of ✱52·23, ∃!1, are also proved without the variable (`check_star50_13_classes`, `check_star52_23_classes`). The proof of the
second factor, ∃!−1, does not use it: it is by Λ.

**✱53 and ✱54.** Of their 85 propositions 43 have a condition on a letter, 28 of ✱53 and fifteen of ✱54. The conditions are the
two of ✱50 to ✱52.
- **In all 43 some predicative function has to give a real letter,** or each of two or three letters.
- **In seven, ✱54·44 to ✱54·443 and ✱54·45 to ✱54·452, φ has a condition besides:** that it has equivalent values at
  identical pairs, at the pairs that the proposition names (`PairExt`). These are (x, x), (x, y), (y, x) and (y, y), or in
  ✱54·441 to ✱54·443, where z ≠ w, (x, y) and (y, x). PM proves this, for all pairs, of every φ (✱13·12, and ✱20·18 for a
  class).

Each letter has a counter-model with its condition left out, and φ has one for each pair, for every system on the variables
of one model.

| Propositions | Letter | Counter-model with the condition left out | Proved for, at the lowest types |
|---|---|---|---|
| ✱53·01, ✱53·02, ✱53·14, ✱53·15, ✱53·22, ✱53·222, ✱53·231, ✱53·61, ✱53·611 | α | `not_qthm_star53_01_without_given` and so on | α a class of terms (`Arg.given_cls`) |
| ✱53·1, ✱53·11 | α and β | `not_qthm_star53_1_without_given_alpha`, `not_qthm_star53_1_without_given_beta` and so on | classes of terms |
| ✱53·03, ✱53·04, ✱53·16, ✱53·17, ✱53·614, ✱53·615, ✱53·62, ✱53·621 | R | `not_qthm_star53_03_without_given` and so on | R a relation between terms (`Arg.given_rel`) |
| ✱53·12, ✱53·13 | R and S | `not_qthm_star53_12_without_given_R`, `not_qthm_star53_12_without_given_S` and so on | relations between terms |
| ✱53·24, ✱53·33 | κ | `not_qthm_star53_24_without_given`, `not_qthm_star53_33_without_given` | κ a class of classes of terms that `ClsExpr` builds (`Arg.given_clsExpr`) |
| ✱53·34, ✱53·35 | κ and λ | `not_qthm_star53_34_without_given_kappa`, `not_qthm_star53_34_without_given_lambda` and so on | the same |
| ✱53·301 | x | `not_qthm_star53_301_without_given` | terms, classes of terms, relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`) |
| ✱53·221, ✱53·302 | x and y | `not_qthm_star53_221_without_given_x`, `not_qthm_star53_221_without_given_y` and so on | the same |
| ✱54·21 | x | `not_qthm_star54_21_without_given` | the same |
| ✱54·26, ✱54·27, ✱54·46 | x and y | `not_qthm_star54_26_without_given_x`, `not_qthm_star54_26_without_given_y` and so on | the same |
| ✱54·4 | β, x and y | `not_qthm_star54_4_without_given_beta`, `not_qthm_star54_4_without_given_x`, `not_qthm_star54_4_without_given_y` | β a class of terms, x and y terms |
| ✱54·41, ✱54·411 | β | `not_qthm_star54_41_without_given`, `not_qthm_star54_411_without_given` | β a class of terms |
| ✱54·56 | α | `not_qthm_star54_56_without_given` | α a class of terms |
| ✱54·44, ✱54·441, ✱54·442, ✱54·443, ✱54·45, ✱54·451, ✱54·452 | x and y; and φ, at each of the pairs | `not_qthm_star54_44_without_given_x`, `not_qthm_star54_44_without_given_y`, `not_qthm_star54_44_without_pair_xx`, `not_qthm_star54_44_without_pair_xy`, `not_qthm_star54_44_without_pair_yx`, `not_qthm_star54_44_without_pair_yy` and so on | x, y, z and w terms (`Kind.ext_ind` with `PairExt.ofExt` for φ) |

What is said above of the letters of ✱50 to ✱52 at higher types holds of these too. So where the letters are built on terms,
x, y, z and w being terms and R and S relations between terms, every condition is a theorem but those on κ and λ in ✱53·24,
✱53·33, ✱53·34 and ✱53·35, and the other 81 hold as printed. In these four κ and λ are classes of classes even then, and the
four hold for those that `ClsExpr` builds (`Arg.given_clsExpr`). α in ✱53·18 and γ in ✱53·62 and ✱53·621 are classes of
classes too, but have no condition.

A condition is often needed for one half of an equivalence only. In ✱54·26, ⊢ : ι'x ∪ ι'y ∈ 2 . ≡ . x ≠ y, it is the half from
right to left: x ≠ y does not assert that predicative functions give x and y, and ι'x ∪ ι'y ∈ 2 does.

**The scope of the hypothesis in ✱53·612, ✱53·613, ✱53·63 and ✱53·631** decides, as in ✱51·21, whether R has a condition. In
ᗡ'R ≠ V, and in D'R ≠ V, the scope of the description is the whole inequality here, so the hypothesis asserts that a
predicative function gives R, and no condition is asked. With the narrower scope, ∼(ᗡ'R = V) with the description inside the
negation, the four would need the condition on R.

**✱55.** Of its 79 propositions 46 have a condition.
- **In 44 some predicative function has to give a real letter,** or each of two to five letters.
- **In two, ✱55·41 and ✱55·42, the condition is on φ:** if a = x and b = y, then φ(a, b) and φ(x, y) are equivalent, and the
  like at z and w (`PairExt`). Here a and b are values of the apparent variables, `Arg.app k ξ` and `Arg.app l η`: for a class
  that is ẑ(ξ!z), and for a term the term itself. PM proves the like of every φ (✱13·12, and ✱20·18 for a class). If predicative
  functions give x and y, and x and y are put for z and w, then ✱55·41, taken for every R, gives one half of this, that φ(x, y)
  implies φ(a, b), and ✱55·42 gives the other (`check_star55_41_needed`, `check_star55_42_needed`). For ✱55·41 alone the one
  half is enough where x, y, z and w are terms or are written with predicative functions themselves, as ẑ(φ!z) for a class
  (`check_star55_41_half`). It is not enough for every x, y, z and w that predicative functions give
  (`not_qthm_star55_41_with_half`). The letters have no condition there.

Each letter has a counter-model with its condition left out, and φ has one for each of the two pairs, for every system on the
variables of one model.

| Propositions | Letter | Counter-model with the condition left out | Proved for, at the lowest types |
|---|---|---|---|
| ✱55·1, ✱55·11, ✱55·12, ✱55·121, ✱55·132, ✱55·134, ✱55·14, ✱55·15, ✱55·161, ✱55·17, ✱55·224, ✱55·43, ✱55·521, ✱55·57, ✱55·571, ✱55·572, ✱55·573 | x and y | `not_qthm_star55_1_without_given_x`, `not_qthm_star55_1_without_given_y` and so on | terms, classes of terms, relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`) |
| ✱55·2, ✱55·21, ✱55·24, ✱55·241, ✱55·25, ✱55·251, ✱55·26, ✱55·261, ✱55·28, ✱55·281, ✱55·282, ✱55·283, ✱55·29, ✱55·291, ✱55·581 | x | `not_qthm_star55_2_without_given` and so on | the same |
| ✱55·201 | z | `not_qthm_star55_201_without_given` | the same |
| ✱55·58 | y | `not_qthm_star55_58_without_given` | the same |
| ✱55·6 | z and w | `not_qthm_star55_6_without_given_z`, `not_qthm_star55_6_without_given_w` | the same |
| ✱55·32, ✱55·4, ✱55·52 | x, y, z and w | `not_qthm_star55_32_without_given_x` and so on | the same |
| ✱55·262 | x, y, α and β | `not_qthm_star55_262_without_given_x`, `not_qthm_star55_262_without_given_alpha` and so on | x and y terms, α and β classes of terms |
| ✱55·35 | R | `not_qthm_star55_35_without_given` | R a relation between terms |
| ✱55·341 | R, x and y | `not_qthm_star55_341_without_given_R` and so on | R a relation between terms, x and y terms |
| ✱55·5 | R, x, y, z and w | `not_qthm_star55_5_without_given_R` and so on | R a relation between terms, x, y, z and w terms |
| ✱55·63 | P and R | `not_qthm_star55_63_without_given_P`, `not_qthm_star55_63_without_given_R` | relations between terms |
| ✱55·631 | Q and S | `not_qthm_star55_631_without_given_Q`, `not_qthm_star55_631_without_given_S` | relations between terms |
| ✱55·41, ✱55·42 | φ, at x and y and at z and w | `not_qthm_star55_41_without_ext_first`, `not_qthm_star55_41_without_ext_second` and so on | φ of two terms (`check_star55_41_terms`) |

What is said above of the letters of ✱50 to ✱52 at higher types holds of these too. Where x, y, z and w are terms, α and β classes
of terms, and P, Q, R and S relations between terms, every condition is a theorem, and all 79 hold as printed, ✱55·281 and ✱55·35
as corrected.

The other 33 have no condition. In most of them each member of an equivalence, or the hypothesis, asserts that predicative
functions give the letters: z(x ↓ y)w does, and so does z = x . w = y (✱55·13). In ✱55·22, ✱55·221, ✱55·23, ✱55·231, ✱55·233, ✱55·27
and ✱55·292 two classes or relations are identical even if no predicative function gives x.

**The scope of x ↓ y** decides, as that of ι'x does, which letters have a condition. x ↓ y has at each place where it is printed
the scope that ι'x ↑ ι'y would have there, the smallest printed proposition around it. PM states this convention for
descriptions (pp. 74, 181 and 182) and for R'x (p. 246), not for ↓ by name; by ✱55·01 x ↓ y has the two descriptions ι'x and
ι'y.
- **With the whole proposition as the scope,** more letters would need the condition. A couple then asserts that predicative
  functions give its two letters, whatever is said of it (`qcoupleGiven`). For ✱55·13 this is proved in both directions: with
  that scope it holds if and only if predicative functions give x and y (`check_star55_13_scope`). So 21 of the 33 would need
  the condition, on the letters of the couples that they print: ✱55·122, ✱55·123, ✱55·13, ✱55·16, ✱55·202, ✱55·3, ✱55·31,
  ✱55·33, ✱55·34, ✱55·36, ✱55·37, ✱55·431, ✱55·44, ✱55·51, ✱55·53, ✱55·54, ✱55·582, ✱55·583, ✱55·61, ✱55·62 and ✱55·621. The
  other twelve print no couple of real letters. The couples of descriptions in ✱55·582, ✱55·583 and ✱55·61, such as (R'x) ↓
  (S̆'y), are left in the consequent in this count. With the whole proposition as their scope too, the proposition would assert
  that the descriptions exist, whether or not its hypothesis holds.
- **With a narrower scope** a condition can fall away. If x ↓ y ⪽ J is read as z(x ↓ y)w . ⊃ . zJw for every z and w, with the
  scope z(x ↓ y)w, then ✱55·521 needs none (`check_star55_521_scope`). For which others a condition would fall away has not been
  worked out.

**✱56.** Of its 47 propositions nine have a condition. In all nine it is that some predicative function gives a real letter, or
each of two letters. Each letter has a counter-model with its condition left out, for every system on the variables of one model.

| Propositions | Letter | Counter-model with the condition left out | Proved for, at the lowest types |
|---|---|---|---|
| ✱56·14, ✱56·141, ✱56·15, ✱56·151 | x | `not_qthm_star56_14_without_given` and so on | terms, classes of terms, relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`) |
| ✱56·16, ✱56·17 | x and y | `not_qthm_star56_16_without_given_x`, `not_qthm_star56_16_without_given_y` and so on | the same |
| ✱56·26, ✱56·33 | R | `not_qthm_star56_26_without_given`, `not_qthm_star56_33_without_given` | R a relation between terms |
| ✱56·261 | S (`T` in Lean) | `not_qthm_star56_261_without_given` | S a relation between terms |

In four of the nine the condition is for one part of the proposition: for x ≠ y . ⊃ . y ↓ x ∈ 2ᵣ in the second link of ✱56·17, for
the implication from right to left in ✱56·26, and for that from left to right, under the hypothesis, in ✱56·261 and ✱56·33. That
x ↓ y ∈ 2ᵣ and y ↓ x ∈ 2ᵣ are equivalent, the first link of ✱56·17, is proved for all x and y (`check_star56_17_first_link`). For
given letters less is enough in two of the four: in ✱56·261, that R ∈ 2̇ implies that some predicative function gives S
(`check_star56_261_less`), and in ✱56·33, that P, Q ∈ 2̇ implies that some predicative function gives R
(`check_star56_33_less`). What is said above of the letters of ✱50 to ✱52 at higher types holds of these too. Where x and y are
terms, and R and S relations between terms, every condition is a theorem.

The other 38 have no condition. In most of them each member of an equivalence, or the hypothesis, asserts that predicative
functions give the letters, as R ∈ 2̇ and R = x ↓ y do. ✱56·18 is different: x ∼∈ α does not assert that a predicative function
gives x. If none does, all three members are true.

The proofs of ✱56·24 and ✱56·25 take two variables that the formula does not show, one of type `V k.ty` and one of type `V l.ty`,
which give an x and a y for x ↓ y. They are for ∃!2̇, for which we need a couple. For relations between individuals,
no system on `emptyModel.den` proves ∃!2̇, the first conjunct of ✱56·24 (`not_qthm_star56_24_no_individuals`). `emptyModel` is a
model without individuals (PM/Models/Finite.lean). ∃!−2̇ is proved by Λ̇ without the
variables. For relations between classes or relations ∃!2̇ is also proved without them (`check_star56_24_classes`).

**✱60 and ✱61.** Of the 47 propositions of ✱60, 24 have a condition, and of the 44 of ✱61, 22. In all 46 it is that some predicative
function gives a real letter, or each of two to four letters. Each letter has a counter-model with its condition left out, for every
system on the variables of one model: 28 for ✱60 and 29 for ✱61.

| Propositions | Letter | Counter-model with the condition left out | Proved for, at the lowest types |
|---|---|---|---|
| ✱60·1, ✱60·11, ✱60·12, ✱60·13, ✱60·14, ✱60·15, ✱60·24, ✱60·3, ✱60·31, ✱60·34, ✱60·5, ✱60·501, ✱60·51, ✱60·61, ✱60·7 | α | `not_qthm_star60_1_without_given` and so on | classes of terms (`Arg.given_cls`) |
| ✱60·2, ✱60·45 | α and β | `not_qthm_star60_2_without_given_alpha`, `not_qthm_star60_2_without_given_beta` and so on | the same |
| ✱60·4 | γ | `not_qthm_star60_4_without_given` | the same |
| ✱60·43 | β and γ | `not_qthm_star60_43_without_given_beta`, `not_qthm_star60_43_without_given_gamma` | the same |
| ✱60·52, ✱60·53 | β | `not_qthm_star60_52_without_given`, `not_qthm_star60_53_without_given` | the same |
| ✱60·362, ✱60·37 | x | `not_qthm_star60_362_without_given`, `not_qthm_star60_37_without_given` | terms, classes of terms, relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`) |
| ✱60·39 | x and y | `not_qthm_star60_39_without_given_x`, `not_qthm_star60_39_without_given_y` | the same |
| ✱61·1, ✱61·11, ✱61·12, ✱61·13, ✱61·14, ✱61·15, ✱61·24, ✱61·3, ✱61·31, ✱61·34, ✱61·5, ✱61·501, ✱61·51, ✱61·7 | P | `not_qthm_star61_1_without_given` and so on | relations between terms (`Arg.given_rel`) |
| ✱61·2 | P and R | `not_qthm_star61_2_without_given_P`, `not_qthm_star61_2_without_given_R` | the same |
| ✱61·4 | R | `not_qthm_star61_4_without_given` | the same |
| ✱61·43 | Q and R | `not_qthm_star61_43_without_given_Q`, `not_qthm_star61_43_without_given_R` | the same |
| ✱61·52, ✱61·53 | Q | `not_qthm_star61_52_without_given`, `not_qthm_star61_53_without_given` | the same |
| ✱61·362, ✱61·37 | x and y | `not_qthm_star61_362_without_given_x`, `not_qthm_star61_362_without_given_y` and so on | terms, classes of terms, relations between terms |
| ✱61·39 | x, y, z and w | `not_qthm_star61_39_without_given_x` and so on | the same |

In ✱60·1, ✱60·11, ✱60·2, ✱60·43, ✱60·45, ✱60·52 and ✱60·53, and in ✱61·1, ✱61·11, ✱61·2, ✱61·43, ✱61·52 and ✱61·53, the condition is
for one of the two implications of the equivalence. The other holds for all letters (`check_star60_halves`, `check_star61_halves`).

For fixed letters it is enough in these thirteen, and in ✱60·4 and ✱61·4, that one side of the proposition imply the condition: the
right member in ·1, ·11, ·2 and ·43 of both chapters, the left member in ·52 and ·53 of both and in ✱60·45, and the whole hypothesis in
✱60·4 and ✱61·4 (`check_star60_1_less`, `check_star61_1_less` and those after them).

What is said above of the letters of ✱50 to ✱52 at higher types holds of these too. Where the letters are terms, classes of terms and
relations between terms, every condition is a theorem (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`; `check_star60_terms` and
`check_star61_terms` put it in for eleven of the 46 propositions).

The other 45 have no condition. In most of them each member of an equivalence, or the hypothesis, asserts that predicative functions
give the letters, as β ∈ Cl'α does of both.

**✱62.** Six of the 28 propositions have a condition, that some predicative function gives one real letter. Each has a counter-model
with the condition left out, for every system on the variables of one model.

| Proposition | Letter | Counter-model with the condition left out | Proved for |
|---|---|---|---|
| ✱62·2 | α | `not_qthm_star62_2_without_given` | classes of terms (`Arg.given_cls`) |
| ✱62·21 | x | `not_qthm_star62_21_without_given` | terms, classes of terms, relations between terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`) |
| ✱62·26 | R | `not_qthm_star62_26_without_given` | relations between terms (`Arg.given_rel`) |
| ✱62·31, ✱62·42 | κ | `not_qthm_star62_31_without_given`, `not_qthm_star62_42_without_given` | classes of classes of terms that `ClsExpr` builds (`Arg.given_clsExpr`), and any κ that is extensional (`Arg.given_of_ext`) |
| ✱62·45 | R | `not_qthm_star62_45_without_given` | relations of terms to classes of terms that are extensional in both (`qgivenRel`) |

In ✱62·45 the condition is for the implication from right to left. The other holds for any R (`check_star62_45_half`). For a fixed κ
it is enough in ✱62·42 that Λ ∼∈ κ imply the condition, and for a fixed R in ✱62·45 that the right member imply it
(`check_star62_42_less`, `check_star62_45_less`). `check_star62_terms` has ✱62·2 for every class of terms, ✱62·21 for every term and
✱62·26 for every relation between terms, without a condition.

**✱70 and ✱71.** 21 of the 43 propositions of ✱70 and 48 of the 139 of ✱71 have a condition on one real letter: that some predicative
function gives a relation or a class, or that identical things have equivalent ψ. Each has a counter-model with the condition left out,
for every system on the variables of one model. Its name is `not_qthm_star71_17_without_given` and so on, with the number of the
proposition, or `not_qthm_star71_32_without_ext` for a condition on ψ.

| Proposition | Letter | What fails without the condition | Proved for |
|---|---|---|---|
| ✱70·11, ✱70·12, ✱70·13, ✱70·14, ✱70·15, ✱70·16, ✱70·17, ✱70·171, ✱70·18, ✱70·43, ✱70·431, ✱70·44, ✱70·441, ✱70·45, ✱70·451, ✱70·46, ✱70·461, ✱70·47, ✱70·471, ✱70·48, ✱70·481 | R | R ∈ α → β asserts that a predicative function gives R. If none does, the other member holds, under the hypotheses of the three that have one: Λ ∈ α in ✱70·17, Λ ∈ β in ✱70·171, both in ✱70·18 | relations between terms (`Arg.given_rel`) |
| ✱71·11, ✱71·111, ✱71·112, ✱71·12, ✱71·121, ✱71·122, ✱71·13, ✱71·131, ✱71·132, ✱71·14, ✱71·141, ✱71·142, ✱71·15, ✱71·151, ✱71·152, ✱71·163, ✱71·164, ✱71·165, ✱71·17, ✱71·171, ✱71·172, ✱71·18, ✱71·181, ✱71·182, ✱71·21, ✱71·211, ✱71·212 | R | the same | relations between terms |
| ✱71·571, ✱71·58, ✱71·59 | R | β ⊂ ᗡ'R asserts that a predicative function gives R; the other member holds for β = Λ | relations between terms |
| ✱71·22, ✱71·221, ✱71·222, ✱71·35, ✱71·351, ✱71·352 | S | Take Λ̇ for R, and an S that no predicative function gives. Then S ⪽ R holds, but S ∈ 1 → Cls, S ∈ Cls → 1 and S ∈ 1 → 1 (✱71·22 to ✱71·222) assert that one gives S. In the other three the conditions on R'y and S'y, or on R̆'x and S̆'x, hold since there is no such y or x, but R = S asserts that one gives S | relations between terms |
| ✱71·46, ✱71·47, ✱71·49, ✱71·491 | α | Take Λ̇ for R, and an α that no predicative function gives. It has no members, so α ⊂ R''β, α ⊂ ᗡ'R (✱71·49) and α ⊂ D'R (✱71·491) hold. But that α is an image (✱71·46, ✱71·47), or that Cl'α has a property (✱71·49, ✱71·491), asserts that one gives α | classes of terms (`Arg.given_cls`) |
| ✱71·461, ✱71·471 | β | the same: β ⊂ R̆''α holds, but β is not identical with an image under R̆ | classes of terms |
| ✱71·32, ✱71·321, ✱71·33, ✱71·331, ✱71·44, ✱71·441 | ψ | for R = I, identical things would have equivalent ψ | functions of terms (✱13·12) |

R ∈ 1 → Cls, y ∈ ᗡ'R and E!R'y each assert that a predicative function gives R. So nothing is asked of R in a proposition whose
hypothesis implies one of them, or in an equivalence each member of which does. ✱71·166, with the hypothesis (y) . E!R'y, and
✱71·57 are among these. It is not enough that one of the three occurs in each member. In ✱71·163,
R ∈ 1 → Cls . ≡ : y ∈ ᗡ'R . ≡_y . E!R'y, the second member says only that y ∈ ᗡ'R and E!R'y are true of the same y. If no
predicative function gives R, neither is true of any y, and so the second member holds and the first does not.

Where R and S relate terms, that is, individuals or functions, and the classes and functions are of terms, all 69 conditions are
theorems, and none of the 182 propositions needs an added premise. As examples, `check_star70_terms` has ✱70·11 and
✱70·13 without the condition, for a relation between terms, and `check_star71_terms` has ✱71·17, ✱71·33 and ✱71·46, for a relation
between terms, any function of a term, and classes of terms.

**✱72 and ✱73.** 22 of the 114 propositions of ✱72 and 41 of the 74 of ✱73 have a condition on a letter, on 29 and 46 letters: that
some predicative function gives a term, a class or a relation, or, in ✱72·242 and ✱72·243, that identical things have equivalent φ
and equivalent ψ. For each letter there is a counter-model, for every system on the variables of one model. Its name is
`not_qthm_star72_502_without_given` and so on, with the letter at the end where there are two
(`not_qthm_star72_44_without_given_α`), or `not_qthm_star72_242_without_ext_φ` for a condition on φ.

What a counter-model states is that the proposition, without the conditions on any of its letters, is not a theorem for all Lean
functions in their place. Its proof gives the letter in the name a value that does not meet the condition. Where two letters have
one, the proof gives the other letter a value that does, but not in ✱72·242: there both proofs take one function, which is not
extensional, for φ and for ψ, and each uses one of the two parts of the conclusion.

✱72·14, x ♀, ♀ x ∈ 1 → Cls, has the condition on ♀ of ✱38, `Double`, of which PM prints one part. PM's part alone is not enough for
every Lean function (`not_qthm_star72_14_tagged`): the sign ♀ of that counter-model gives different values for identical x. Nothing
is shown there of the like part on y. The whole condition is proved for the signs named above for ✱38.

In 54 of these 63 propositions each letter with a condition can stand for a term, a function of a term, a class of terms or a
relation between terms. When it does, the condition is a theorem, and the proposition holds without it, ✱73·511 with the
authors' correction. In the other nine the letter stands for a class of classes or of relations at every type: ✱72·504, ✱73·4,
✱73·42, ✱73·52, ✱73·521, ✱73·53, ✱73·531, ✱73·62 and ✱73·621. There the condition is proved for the classes that `ClsExpr` or
`RelExpr` builds, if their members are classes of terms or relations between terms.

With the 69 of ✱70 and ✱71, 132 of the 370 propositions of ✱70 to ✱73 have a condition on a letter, on 144 letters: 123 of the
first sort, and these nine.

In the table, "asserts it" is short for "implies that a predicative function gives the letter".

| Proposition | Letter | What fails without the condition | Proved for |
|---|---|---|---|
| ✱72·182, ✱73·43 | x, y | the proposition is about x ↓ y and asserts it of both | terms (`Arg.given_ind`) |
| ✱72·185 | x | if no predicative function gives x, (↓ x)''β is Λ for every β | terms |
| ✱72·242, ✱72·243 | φ, ψ | for R = I, identical things would have equivalent φ, or equivalent ψ | functions of terms (✱13·12) |
| ✱72·44, ✱72·441 | α, β | for R = Λ̇ and Λ for the other letter, the hypothesis holds if none gives the letter, and α = β asserts it | classes of terms (`Arg.given_cls`) |
| ✱72·52, ✱72·53 | α, β | for R = Λ̇: if none gives α, α ⊂ D'R holds and β = R̆''α for some β, and α = R''β asserts it of α; the like of β, with the sides exchanged | classes of terms |
| ✱72·502, ✱72·503, ✱72·51 | α | for R = Λ̇ the hypothesis holds if none gives α (in ✱72·51 for β = R̆''α), and the conclusion asserts it | classes of terms |
| ✱72·511 | β | the same of β, for α = R''β | classes of terms |
| ✱72·504 | λ | for R = Λ̇, λ ⊂ D'R_∈ holds if none gives λ, and the conclusion asserts it | classes that `ClsExpr` builds (`Arg.given_clsExpr`) |
| ✱72·49, ✱72·491 | P, Q | ✱72·49 for Q = Λ̇: the right member asserts it of P, and the left holds; ✱72·491 for P = Λ̇: the same of Q | relations between terms (`Arg.given_rel`) |
| ✱72·57 | Q | the conclusion asserts it; if none gives Q, Q ↾ λ holds between no two things, and the hypothesis holds for λ = Q̆''μ | relations between terms |
| ✱72·91, ✱72·911, ✱72·92, ✱72·921 | S | for R = Λ̇ the hypothesis holds if none gives S, and the conclusion asserts it | relations between terms |
| ✱72·93, ✱72·931 | R | the left member asserts it; the right holds if none gives R | relations between terms |
| ✱73·11, ✱73·131, ✱73·141 | α | α sm β asserts it; for β = Λ̇̆''α the right member holds, with Λ̇ for R, if none gives α | classes of terms |
| ✱73·12, ✱73·13, ✱73·14, ✱73·15 | β | the same of β, for α = Λ̇''β | classes of terms |
| ✱73·142 | R, β | β ⊂ ᗡ'R asserts it of R, and R ↾ β ∈ α s̄m̄ β of β; the other member holds for β = Λ, or for R = Λ̇ | relations between terms; classes of terms |
| ✱73·21, ✱73·231, ✱73·241, ✱73·51, ✱73·511 | α | the conclusion asserts it; the hypothesis holds for R = Λ̇ if none gives α | classes of terms |
| ✱73·22, ✱73·23, ✱73·24, ✱73·28 | β | the same of β | classes of terms |
| ✱73·25, ✱73·26, ✱73·27 | β | the same for R = I | classes of terms |
| ✱73·52, ✱73·53; ✱73·521, ✱73·531 | α; β | the same, for R = Λ̇ | classes that `ClsExpr` builds |
| ✱73·3, ✱73·41 | α | α sm α, or ι''α sm α, asserts it | classes of terms |
| ✱73·4 | λ | Cnv''λ sm λ asserts it | classes of relations that `RelExpr` builds (`Arg.given_relExpr`) |
| ✱73·42 | α | α sm ῐ''α asserts it; α ⊂ 1 holds if none gives α | classes that `ClsExpr` builds |
| ✱73·301 | R | the left member asserts it; R̆ ∈ Λ s̄m̄ Λ holds if none gives R | relations between terms |
| ✱73·45 | x | the proposition is about ι'x | terms |
| ✱73·61, ✱73·611 | x, α | x ↓''α sm α (✱73·61) and ↓ x''α sm α (✱73·611) assert it of α; if none gives x, x ↓''V and ↓ x''V are Λ, which is not similar to V | terms; classes of terms |
| ✱73·62, ✱73·621 | λ | the conclusion asserts it; the hypothesis, λ ⊂ D'x ↓ (✱73·62) or λ ⊂ D'↓ x (✱73·621), holds if none gives λ | classes of relations that `RelExpr` builds |
| ✱73·72 | α, β | for x = y = Λ and β = Λ the hypothesis holds if none gives α, and α sm β asserts it; the same of β, for α = Λ | classes of terms |
| ✱73·812, ✱73·82 | x | for R = Λ̇, β = Λ and the κ that they determine, the hypothesis holds if none gives x, and the conclusion, which is about ι'x, asserts it | terms |
| ✱73·84, ✱73·841, ✱73·85 | β | for R = Λ̇ (in the first two with the κ that is determined) the hypothesis holds if none gives β, and the conclusion asserts it | classes of terms |

R ∈ α s̄m̄ β and α sm β each assert that predicative functions give α and β. So nothing is asked of α or β in ✱73·31, ✱73·32,
✱73·36, ✱73·37, ✱73·7, ✱73·71 or ✱73·88, whose hypotheses have it or whose members both do. ✱73·72 has α ∪ ι'x sm β ∪ ι'y instead,
which asserts it of the sums alone.

`check_star72_terms` has the first part of ✱72·242, ✱72·44 and ✱72·92 without the conditions, for relations between terms, any
function of a term and classes of terms, and `check_star73_terms` has ✱73·12 and the first part of ✱73·61 for classes of terms. The
latter begins with what α sm β comes to for them, with no sign defined from ✱30 on: some R has `xRz . yRz . ⊃ . x = y` and `xRy .
xRz . ⊃ . y = z` for all x, y and z, x ∈ α exactly if xRy for some y, and y ∈ β exactly if xRy for some x.

**✱74.** 30 of the 86 propositions have a condition on a letter, on 35 letters in all: that some predicative function gives a class
or a relation. For each letter there is a counter-model, for every system on the variables of one model, named as those of ✱72 and
✱73 are (`not_qthm_star74_11_without_given`, `not_qthm_star74_26_without_given_α`; λ is `lambda` in the names). It states that the
proposition, without the condition on that letter, is not a theorem for all Lean functions in its place. Where two letters have one
(✱74·26, ✱74·27, ✱74·271, ✱74·6 and ✱74·61), the counter-model for the one keeps the condition on the other, and is for every
system on those variables with ✱12·1 and ✱12·11.

Where the letters stand for classes of terms and relations between terms, each condition is a theorem, and the proposition holds as
printed. In 14 a letter stands for a class of classes or of relations at every type: ✱74·6 and ✱74·61, and the twelve from ✱74·72 to
✱74·775 that have a condition. There the condition is proved for the classes that `ClsExpr` or `RelExpr` builds, if their members are
classes of terms or relations between terms.

| Proposition | Letter | What fails without the condition | Proved for |
|---|---|---|---|
| ✱74·11, ✱74·12 | R | the left member asserts it; for β = Λ the right holds | relations between terms |
| ✱74·15, ✱74·151 | Q | the conclusion asserts it; if none gives Q, Q ↾ λ and κ ↿ Q hold between no two things, and the hypothesis holds for λ = Q̆''κ (✱74·15) or κ = Q''λ (✱74·151) | relations between terms |
| ✱74·16, ✱74·17 | κ | for Q = Λ̇, and in ✱74·16 for λ = Q̆''κ, the hypothesis holds if none gives κ, and the conclusion asserts it | classes of terms |
| ✱74·161, ✱74·171 | λ | the same of λ, in ✱74·161 for κ = Q''λ | classes of terms |
| ✱74·26 | α, β | for Q = Λ̇: with β = Q̆''α the left member holds if none gives α, and the right asserts it; the like of β, with the sides exchanged | classes of terms |
| ✱74·27, ✱74·271 | Q | for β = Λ (✱74·27) or α = Λ (✱74·271) the left member holds, and the right asserts it | relations between terms |
| ✱74·27; ✱74·271 | β; α | for Q = Λ̇ the right member holds if none gives the letter, and the left asserts it | classes of terms |
| ✱74·31, ✱74·311 | Q | for β = Λ (✱74·31) or α = Λ (✱74·311) the hypothesis holds, and the conclusion asserts it | relations between terms |
| ✱74·4 | P | for Q = Λ̇ and λ = Λ the left member holds, and the right, which is about ᗡ'P, asserts it | relations between terms |
| ✱74·43, ✱74·44 | Q | for P = Λ̇ and λ = Λ the hypothesis holds, and the conclusion, which is about ᗡ'Q, asserts it | relations between terms |
| ✱74·6, ✱74·61 | κ, λ | for T = Λ̇: with λ = (T̆)_∈''κ what is said of λ holds if none gives κ, and κ = T_∈''λ asserts it; the like of λ, with the sides exchanged | classes that `ClsExpr` builds |
| ✱74·72, ✱74·721, ✱74·73, ✱74·731, ✱74·74, ✱74·741, ✱74·75, ✱74·751, ✱74·77, ✱74·771, ✱74·773, ✱74·775 | λ | for Q = I, R = I, α = V and β = V the hypothesis holds if none gives λ, and the conclusion, in which λ is the converse domain of the correlator, asserts it | classes of relations that `RelExpr` builds |

✱74·772 is ✱74·771 for V, which some predicative function gives. `check_star74_terms` has ✱74·26 and ✱74·4 without the conditions,
for relations between terms and classes of terms.

**✱80 and ✱81.** 37 of the 75 propositions of ✱80 have a condition on a letter, on 69 letters in all, and eight of the 18 of ✱81, on
18 letters: that some predicative function gives a class, a relation or a term. P_Δ'κ is a description, and a proposition about it
asserts that predicative functions give P and κ. So nothing is asked of P and κ where P_Δ'κ stands in the hypothesis. In the other 48
propositions nothing is asked of any letter. For each of the 87 letters there is a counter-model, for every system on the variables of
one model, named as those of ✱72 to ✱74 are (`not_qthm_star80_14_without_given`, `not_qthm_star80_11_without_given_κ`; λ is `lambda`
in the names). It states that the proposition, without the conditions on any of its letters, is not a theorem for all Lean functions
in their place. In each the values that the proof gives to the other letters meet their conditions, so that each condition is needed.

Where the letters stand for terms, classes of terms and relations between terms, each condition is a theorem and can be left out.
In ✱80·84 κ is a class of classes at every type. There the condition is proved for the classes that `ClsExpr` builds, if their
members are classes of terms.

| Proposition | Letter | What fails without the condition |
|---|---|---|
| ✱80·11, ✱80·12, ✱80·23 | P, κ | the proposition is about P_Δ'κ and has no hypothesis, and so asserts it of P (at κ = Λ) and of κ (at P = Λ̇) |
| ✱80·14, ✱80·26 | P | in ✱80·14, for R = Λ̇ and κ = Λ, the right member holds, and the left asserts it; ✱80·26 is about P_Δ'Λ |
| ✱80·15, ✱80·17, ✱80·22 | P, Q, κ | with Λ̇ for the other relations, and κ = Λ for P and Q, the hypothesis holds, or holds if none gives the letter, and the consequent asserts it |
| ✱80·16 | Q | for P = R = Λ̇ and κ = Λ the hypothesis holds, and the consequent asserts it |
| ✱80·21 | P | if none gives P, κ ⊂ ᗡ'P holds for no κ, and so the hypothesis holds, and the consequent asserts it |
| ✱80·24 | κ | for P = Λ̇ and Q = P ↾ κ the hypothesis holds if none gives κ, and the consequent asserts it |
| ✱80·28 | P | for κ = V the hypothesis holds, and the consequent asserts it |
| ✱80·45 | P, y | the proposition is about P_Δ'ι'y and has no hypothesis, and so asserts it of P (at y = Λ) and of y (at P = Λ̇) |
| ✱80·52, ✱80·53, ✱80·54, ✱80·62, ✱80·621, ✱80·63, ✱80·64, ✱80·66, ✱80·67, ✱80·69, ✱80·7, ✱80·731, ✱80·75; ✱80·72 | κ, λ | with Λ for the other class, κ ∪ λ = Λ if none gives the letter; so with Λ̇ for the relations (in ✱80·731 for P, with Q = P ↾ κ and R = P ↾ λ) the hypothesis, or one member of the equivalence, holds, and the rest asserts it |
| ✱80·6, ✱80·761 | λ | for κ = Λ and with Λ̇ for the relations the hypothesis holds if none gives λ, and the consequent asserts it |
| ✱80·71, ✱80·72 | M | for P = Q = Λ̇ and κ = λ = Λ, M ∸ Q and M ∸ P are Λ̇ if none gives M, and so selections; that M is one asserts it |
| ✱80·73 | P | for κ = λ = Λ, Q = P ↾ κ and R = P ↾ λ the hypothesis holds, and the consequent asserts it |
| ✱80·77, ✱80·771 | R, κ | with Λ and Λ̇ for the other letters the hypothesis holds if none gives the letter, and the consequent asserts it |
| ✱80·82 | P; α, β | for α = Λ and β = V the hypothesis holds, and the consequent asserts it of P; for P = Λ̇ and Λ for the other class α ≠ β holds if none gives the letter, and the consequent asserts it |
| ✱80·84 | P, κ | for κ = ι'Λ (for the letter P) or P = Λ̇ (for κ), P_Δ''κ has no member if none gives the letter, and so the hypothesis holds; the consequent P_Δ''κ sm κ asserts it |
| ✱80·92 | P; y, z | for y = Λ and z = V the hypothesis holds, and the consequent asserts it of P; for P = Λ̇ and Λ for the other letter y ≠ z holds if none gives the letter, and the consequent asserts it |
| ✱80·94 | β | for P = Λ ↓ Λ and z = Λ, β ∪ ι'z = ι'z if none gives β, and the left member holds; the right asserts it |
| ✱81·1, ✱81·21, ✱81·211, ✱81·22, ✱81·221, ✱81·3 | P, κ | for κ = Λ (for the letter P) or P = Λ̇ (for κ), and in ✱81·3 for λ = P⃗''κ, the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts it |
| ✱81·212 | P, κ, μ | with Λ and Λ̇ for the other letters the hypothesis holds, in the cases of κ and μ if none gives the letter, and the consequent asserts it |
| ✱81·31 | P, Q, κ | with Λ̇ for the other relations, and κ = Λ for P and Q, the hypothesis holds, and the consequent asserts it |

For relations between terms and classes of terms, `check_star80_terms` has ✱80·12, ✱80·14 and ✱80·53 without the conditions, and
✱80·84 with the one on κ, and `check_star81_terms` has ✱81·21 and ✱81·22 without them.

**✱82 to ✱85.** 27 of the 32 propositions of ✱82 have a condition on a letter, on 44 letters in all; 27 of the 54 of ✱83, on 34; 20 of
the 50 of ✱84, on 28; and 27 of the 46 of ✱85, on 38: that some predicative function gives a class, a relation or a term. So 101 of the
182 have one. In the other 81 nothing is asked of any letter. For each of the 144 letters there is a counter-model, for every system on the
variables of one model, named as those of ✱80 are. It states the same of the proposition as those do, and in each the values that the
proof gives to the other letters meet their conditions, so that each condition is needed.

Where the letters stand for terms, classes of terms and relations between terms, each condition is a theorem and can be left out. In 47 of
the 101 a letter is a class of classes at every type (κ and λ in ✱83; κ, λ, γ and δ in ✱84; κ, and the λ of ✱85·45 and ✱85·7 to ✱85·71, in
✱85). There the condition is proved for the classes that `ClsExpr` builds, if their members are classes of terms. In ✱83·27, ✱83·271 and
✱85·11 a letter is a relation of things to classes at every type.

| Proposition | Letter | What fails without the condition |
|---|---|---|
| ✱82·23, ✱82·231, ✱82·24, ✱82·25, ✱82·251, ✱82·26, ✱82·261, ✱82·27, ✱82·271, ✱82·272, ✱82·28, ✱82·29, ✱82·291, ✱82·32, ✱82·33, ✱82·45, ✱82·5, ✱82·51, ✱82·52 | P | for Q = R = Λ̇, κ = λ = Λ the hypothesis holds, and in ✱82·26, ✱82·261 and ✱82·28 the left member of the equivalence too; the rest, which is about P_Δ'κ or P_Δ'Q''λ, asserts it |
| ✱82·4, ✱82·41, ✱82·411, ✱82·42, ✱82·43 | P | for T = Λ̇ and λ = Λ, and Λ and Λ̇ for the other letters, the hypothesis holds, in ✱82·41 that of the first factor; the consequent, which is about P_Δ'λ, asserts it |
| ✱82·53 | P, R | for Λ̇ in the place of the other relations and κ = Λ the hypothesis holds; the consequent, which is about P_Δ'κ and R_Δ'κ, asserts it |
| ✱82·24, ✱82·25, ✱82·26, ✱82·27 | κ | for P = Q = R = Λ̇ and λ = Λ the hypothesis holds if none gives κ; the rest asserts it |
| ✱82·21, ✱82·221, ✱82·261, ✱82·271, ✱82·28, ✱82·29, ✱82·32, ✱82·4, ✱82·411, ✱82·42, ✱82·43, ✱82·45, ✱82·5, ✱82·51 | λ | for Λ̇ in the place of the relations and κ = Λ the hypothesis holds if none gives λ; the rest, which is about a selection from λ, asserts it |
| ✱83·27, ✱83·271 | R | the right member of the equivalence holds if none gives R; the left asserts it |
| ✱83·4, ✱83·41, ✱83·7, ✱83·71, ✱84·23 | α | the proposition is about ι'α and has no hypothesis, and so asserts it |
| ✱83·12, ✱83·58, ✱83·8, ✱83·81, ✱85·61 | κ | the proposition is about ∈_Δ'κ and has no hypothesis, and so asserts it |
| ✱83·13, ✱83·43, ✱83·44, ✱83·72 | κ | the hypothesis, in ✱83·13 for Q = Λ̇, holds if none gives κ; the consequent, which is about ∈_Δ'κ, asserts it |
| ✱83·3, ✱83·31, ✱83·63, ✱83·64, ✱83·641, ✱83·65, ✱83·902 | κ, λ | with Λ for the other class, and Λ and Λ̇ for the remaining letters, the hypothesis, or one member of the equivalence, holds if none gives the letter; the rest, which is about a selection from it, asserts it |
| ✱83·55, ✱83·56, ✱83·57, ✱83·73, ✱83·74, ✱85·45 | κ | for λ = Λ the hypothesis holds if none gives κ; in ✱83·56 and ✱83·73 the class on the left has then the member Λ̇ or Λ, and to be a member of the class on the right asserts it; in the others the consequent is about ∈_Δ'κ |
| ✱83·904, ✱84·61 | κ | κ ∪ ι'β = ι'β if none gives κ, and so, for β = V in ✱83·904 and β = Λ in ✱84·61, the left member holds; the right asserts it |
| ✱84·1, ✱84·11, ✱84·12, ✱84·121, ✱84·131, ✱84·132, ✱84·133, ✱84·134, ✱84·135, ✱84·14, ✱84·59, ✱84·6 | κ | the member of the equivalence that says what holds of the members of κ is true if none gives κ, with Λ for the other letters; the other member, κ ∈ Cls² excl or the like, asserts it |
| ✱84·242, ✱84·411 | κ | the hypothesis holds if none gives κ; the consequent asserts it |
| ✱84·12, ✱84·121, ✱84·28 | γ; δ | for κ = Λ the right member, or the hypothesis, holds; the rest, which is about Cl excl'γ or Cl excl'δ, asserts it |
| ✱84·25, ✱84·26, ✱84·28, ✱84·59, ✱84·6 | λ | with Λ for the other letters the hypothesis, or one member, holds if none gives λ; the rest, which has λ ∈ Cls² excl or the like, asserts it |
| ✱84·411 | μ | for κ = Λ the hypothesis holds if none gives μ; that μ is a member of a class asserts it |
| ✱84·61 | β | for κ = Λ the right member holds if none gives β; the left, which is about ι'β, asserts it |
| ✱84·62 | α, β | with Λ for the other class the hypothesis and the right member hold if none gives the letter; the left, which is about ι'α and ι'β, asserts it |
| ✱85·11, ✱85·24, ✱85·25, ✱85·26, ✱85·27, ✱85·43, ✱85·51, ✱85·53, ✱85·54, ✱85·55 | P | with Λ for the class (in ✱85·51 for x), and Λ̇ for the other relations, the hypothesis holds, or there is none; the rest, which is about a P-selection, asserts it |
| ✱85·241, ✱85·41 | P | for κ = V (✱85·241) and κ = ι'Λ ∪ ι'V (✱85·41) the hypothesis holds; the consequent, which is about P_Δ'Λ, asserts it |
| ✱85·245, ✱85·52 | P | P_Δ''κ has no member if none gives P; so for κ = V and X = Λ̇ the hypothesis of ✱85·245 holds and ᗡ'ṡ'D'X = s'κ is false; and in ✱85·52, for α = V, P_Δ''ι''α is null and P↧''α is not |
| ✱85·1, ✱85·112, ✱85·12, ✱85·14 | Q, λ | for λ = Λ (for the letter Q) or Q = Λ̇ (for λ) the hypothesis holds; the consequent, which is about Q_Δ'λ, asserts it |
| ✱85·51 | x | for P = Λ̇ the proposition, which is about P_Δ'ι'x and has no hypothesis, asserts it |
| ✱85·53, ✱85·54, ✱85·55, ✱85·601, ✱85·63 | α | for P = Λ̇ or κ = Λ the proposition, which is about P_Δ'α, ∈ ↧ α or Cl ex'α and has no hypothesis, asserts it |
| ✱85·601, ✱85·62 | κ | in ✱85·601 a factor says that κ is similar to a class; in ✱85·62 the right member holds if none gives κ, and the left asserts it |
| ✱85·11, ✱85·45, ✱85·7, ✱85·701, ✱85·702, ✱85·71 | λ | with Λ and Λ̇ for the other letters the hypothesis holds if none gives λ; the consequent, which is about a selection from λ, asserts it |

For relations between terms and classes of terms, `check_star82_terms` has ✱82·27, ✱82·45 and ✱82·5 without the conditions,
`check_star83_terms` ✱83·4, ✱83·41 and ✱83·7, `check_star84_terms` ✱84·23 and ✱84·62, and `check_star85_terms` ✱85·14, ✱85·27, ✱85·43 and
✱85·54.

**✱88 and ✱90 to ✱97.** 146 of the 522 propositions have a condition, seven of the 522 being without a number in PM (two after ✱95·71, two
after ✱96·47 and three after ✱96·492; they have no row in the ledgers, and the statement mutants do not include them): 9 of ✱88, 15 of ✱90, 52
of ✱91, 25 of ✱93, 11 of ✱95, 20 of ✱96 and 14 of ✱97. ✱92 and ✱94 have none. On 158 letters the condition is that some predicative function
gives a class, a relation or a term. On eight it is that identical things have equivalent φ: in ✱90·112, ✱91·17, ✱91·171, ✱91·371, ✱91·373,
✱95·11, ✱95·12 and ✱95·14, which are forms of induction. For each of the 166 letters there is a counter-model, for every system on the
variables of one model, named as those of ✱80 are, with `_without_ext` for a condition on φ. It states the same of the proposition as those do.
In each the values that the proof gives to the other letters meet their conditions, so that each condition is needed. In ✱91·521 and ✱91·522
the value of P is made from R; it is a converse, and some predicative function gives every converse. (The counter-models themselves drop all
the conditions of a proposition together, but that those for φ in ✱91·371 and ✱91·373 keep the one on R.)

Where the letters stand for terms, classes of terms and relations between terms, each condition that a predicative function gives the letter is a
theorem and can be left out. In ✱88·22, ✱88·411, ✱88·42, ✱88·441 and ✱88·53 the letter is a class of classes at every type.

| Proposition | Letter | What fails without the condition |
|---|---|---|
| ✱88·11 | λ | for P = Λ̇ the hypothesis holds if none gives λ; the consequent, which is about P_Δ'λ, asserts it |
| ✱88·12 | P | the left member asserts it; the right holds if none gives P |
| ✱88·14, ✱88·15 | κ | P ↾ κ is null if none gives κ, for P = Λ̇ in ✱88·14 and P = V̇ in ✱88·15; then P_Δ'κ would exist, which asserts it |
| ✱88·22 | λ | for κ = Λ the hypothesis holds if none gives λ; the consequent asserts it |
| ✱88·411 | κ | the proposition says that κ is a member of a class, and so asserts it |
| ✱88·42 | κ | for α = V the right member holds if none gives κ; the left asserts it |
| ✱88·441, ✱88·53 | κ | the hypothesis holds if none gives κ; the consequent asserts it |
| ✱90·14, ✱90·15, ✱90·31, ✱90·311, ✱90·33, ✱90·331, ✱91·303, ✱91·35, ✱91·504, ✱91·54, ✱91·543, ✱91·544, ✱91·7, ✱91·75, ✱96·142, ✱96·143, ✱97·11, ✱97·12 | R | the proposition is about C'R, D'R or ᗡ'R, and so asserts it |
| ✱90·41, ✱93·111, ✱93·113, ✱93·116, ✱93·117, ✱93·118, ✱93·12, ✱93·13, ✱93·131, ✱93·132, ✱93·221, ✱93·271, ✱93·272, ✱93·273, ✱93·274 | P | the same: it is about C'P or ᗡ'P |
| ✱90·21 | R | for α = Λ the right member of the first equivalence holds; the left, which is about C'R, asserts it |
| ✱90·23 | R, α | for α = Λ the right member holds if none gives R, and the left asserts it; for R = Λ̇ the left holds if none gives α, and the right asserts it |
| ✱90·102, ✱90·11 | y | one member holds if none gives y, for R = Λ̇ in ✱90·102 and R = I in ✱90·11; the other asserts it |
| ✱90·102 | x | for R = Λ̇ the left member holds if none gives x; the right asserts it |
| ✱90·351, ✱90·36, ✱91·62 | x | R⃖'x does not exist if none gives x, and so the hypothesis, or the right member, holds; the rest asserts it |
| ✱90·163, ✱91·74, ✱96·102, ✱96·13, ✱96·15, ✱96·152, ✱96·153, ✱96·154, ✱96·155, ✱96·156, ✱96·16 | x | the proposition is about R⃖_✱'x or R⃖_po'x, and so asserts it |
| ✱91·231, ✱91·24, ✱91·263, ✱91·264, ✱91·281, ✱91·283, ✱91·304, ✱91·31, ✱91·331, ✱91·351, ✱91·352, ✱91·41, ✱91·411, ✱91·42, ✱91·421, ✱91·23, ✱91·302, ✱91·33, ✱91·513, ✱91·55 | R | the proposition is about Pot'R or Potid'R, and so asserts it |
| ✱93·261, ✱93·275, ✱93·412, ✱93·431, ✱93·55 | P | the same: it is about Pot'P |
| ✱91·22, ✱91·221, ✱91·251, ✱91·26, ✱91·261 | Q | the proposition is about a description with Q for its argument, and so asserts it |
| ✱91·25, ✱91·42, ✱91·421 | P | the same of P |
| ✱91·1, ✱91·11, ✱91·204, ✱91·205, ✱91·212, ✱91·213 | Q | the right member holds if none gives Q, in the last four for R = Λ̇; the left asserts it |
| ✱91·13, ✱91·15, ✱91·16 | R | the right member holds if none gives R; the left, which is about Pot'R or Potid'R, asserts it |
| ✱91·371, ✱91·373 | R | the left member holds if none gives R, in ✱91·371 for a φ that is always true; the right asserts it |
| ✱91·242 | P | for Q = R = Λ̇ the hypothesis holds; the consequent, which is about a description with P for its argument, asserts it |
| ✱91·521, ✱91·522 | R, P | the right member holds if none gives the letter, for P̆ = I ↾ C'R̆ or P = Cnv'R̆ (for the letter R) and R = Λ̇ (for P); the left asserts it |
| ✱90·112 | φ | for R = V̇, identical things would have equivalent φ |
| ✱91·17, ✱91·171, ✱91·371, ✱91·373 | φ | for R = Λ̇, identical relations would have equivalent φ |
| ✱93·101, ✱93·103, ✱93·112, ✱93·22, ✱93·23 | P | the proposition is about B⃗'P, and so asserts it |
| ✱97·3, ✱97·301, ✱97·31, ✱97·32 | R | the same: it is about B⃗'R |
| ✱93·111, ✱93·113, ✱93·116, ✱93·118 | α | the proposition is about min⃗_P'α or max⃗_P'α, and so asserts it |
| ✱93·132 | T | the proposition is about ᗡ'T, and so asserts it |
| ✱93·31 | T | for P = Λ̇ the hypothesis holds; the consequent, which is about ᗡ'T, asserts it |
| ✱95·1 | R | the right member holds if none gives R; the left, which is about (P ✱ Q)'R, asserts it |
| ✱95·13, ✱95·131 | R | the proposition is about (P ✱ Q)'R, and so asserts it |
| ✱95·21, ✱95·211, ✱95·221 | P | for Λ̇ in the place of the other letters, but in ✱95·21 not of Q and in ✱95·221 not of R, the hypothesis holds; the consequent, which is about Pot'P, asserts it |
| ✱95·21, ✱95·212, ✱95·222 | Q | the same of Q and Pot'Q |
| ✱95·221, ✱95·222 | R | for S or T and one of P and Q null the hypothesis holds; the consequent, which is about (P ✱ Q)'R, asserts it |
| ✱95·11, ✱95·12, ✱95·14 | φ | for P = Q = Λ̇, identical relations would have equivalent φ |
| ✱96·15, ✱96·155, ✱96·156 | R | the proposition is about D'R, and so asserts it |
| ✱96·104, ✱96·158, ✱96·2, ✱96·22, ✱96·351, ✱96·352, ✱96·451, the third after ✱96·492 | x | for R = Λ̇ the hypothesis, or one member, holds; the rest, which is about R⃖_✱'x, asserts it |
| ✱96·51 | α | for R = Λ̇ the hypothesis holds if none gives α; the consequent, α = Λ, asserts it |
| ✱97·13, ✱97·17 | x | the proposition is about R⃡_✱'x, and so asserts it |
| ✱97·18 | R, x | the proposition is about R⃡'x, and so asserts it of both |
| ✱97·23, ✱97·231, ✱97·24, ✱97·241, ✱97·242 | R | one member holds if none gives R, since then no x is in C'R; another, which is about C'R, asserts it |

For relations between terms, terms and classes of terms, `check_star88_terms` has ✱88·11, ✱88·12, ✱88·14 and ✱88·15 without the conditions,
`check_star90_terms` ✱90·11, ✱90·14, ✱90·163 and ✱90·23, `check_star91_terms` ✱91·25, ✱91·42, ✱91·54 and ✱91·62, `check_star93_terms` ✱93·132,
✱93·22 and ✱93·274, `check_star95_terms` ✱95·1, ✱95·21 and ✱95·221, and `check_star96_terms` and `check_star97_terms` three each.

## Reducibility

Of the 172 formalized ✱13, ✱14, ✱20 and ✱21 propositions (counting one variant of ✱14·21), 133 depend on
✱12·1 or ✱12·11.
- Fifteen cite ✱12·1 or ✱12·11 directly, as PM's proofs do: ✱13·101, ✱14·17, ✱14·171, ✱20·112, ✱20·12,
  ✱20·13, ✱20·151, ✱20·19, ✱20·3, ✱20·703, ✱21·112, ✱21·12, ✱21·13, ✱21·151, ✱21·3.
- ✱20·701 uses ✱12·11, as its hint says, and so does ✱20·702, whose hint is "Proof as in ✱20·701";
  ✱21·701–✱21·705 use it as their analogues
  ✱20·701–✱20·703 do; ✱21·19 takes ✱12·11 (`qred2rel`) at the steps where ✱20·19 takes ✱12·1 (`qred1cls`).
- The class analogues of ✱10·1 and ✱10·24 (✱20·25, ✱20·4, ✱20·53, ✱20·54) also use ✱12·1, and
  their analogues for relations (✱21·4, ✱21·53, ✱21·54) ✱12·11.
- The others depend on it through these and ✱13·101.

Of ✱25's 70 propositions, 68 take `[Reducibility S]`, as ✱24's do; the two that do not are ✱25·5 and
✱25·58.

Of ✱23's 72 propositions, 66 take `[Reducibility S]`, through ✱21 (✱21·3 reads xRy, ✱21·43 and ✱21·15
relate identity and formal equivalence); the six that do not are ✱23·1, ✱23·4, ✱23·42, ✱23·44, ✱23·441 and
✱23·46.

Which theorem needs which rule is in [VERIFICATION.md](VERIFICATION.md).

## What the proofs found in the text

The notes below record differences from the print, slips of the print, and earlier corrections where known. Many turned up in
following PM's lines. The reused letter in ✱10·23 was identified by Neo-Principia's audit, and the two points at ✱35·89 were found
earlier by comparison ([below](#found-in-the-text-by-comparison-not-by-a-proof)). The errata themselves are kept in the [text
audit](https://github.com/willmcginnis/principia-mathematica-text-audit).

**False formulas in the print.** We count 42 propositions of Volume I in the 1910 print. On the readings and hypotheses given below, 23
statements are false, and 17 other demonstrations contain a false line. At ✱34·6 a step fails, taken alone. At ✱34·12 the braces lack z,
and the equality fails if it is read as constant in z. Lean gives counterexamples under these readings and hypotheses. The line of
✱20·703 is false if two different predicative functions can have one extension, and that of ✱14·111 if there are two different terms.
✱74·511 is false where the types on the two sides are one, and without meaning where they are not. ✱95·42 to ✱95·45 and ✱95·62 can fail
only if some type is infinite, which PM does not assert.

The rule: a formula is counted that has a meaning and, as we read it, is false as it is printed. Not counted are a line that wants only
"Hp" or a dot, a formula without meaning, and ✱95·46, whose hypothesis cannot be met, with the four propositions that share it. ✱63 to ✱65
were not examined. A language model's list was the lead; the page images decided. We do not claim that the list is complete.

| Who corrects it | Propositions |
|---|---|
| the authors' errata: 12 | ✱23·81, ✱25·37, ✱25·412, ✱34·6, ✱35·89, ✱40·69, ✱60·53, ✱71·25, ✱73·511, ✱91·33, ✱93·36, ✱95·21 |
| the second edition: 15 more | ✱43·491, ✱74·511, ✱82·23, ✱82·231, ✱93·132, ✱95·37, ✱95·411, ✱95·42, ✱95·43, ✱95·431, ✱95·44, ✱95·45, ✱95·62, ✱95·7, ✱97·402 |
| struck out in the second edition: 1 | the second proposition after ✱96·492 |
| neither: 13 | ✱20·703, ✱32·24, ✱34·12, ✱34·36, ✱37·68, ✱54·41, ✱72·243, ✱74·84, ✱82·41, ✱82·411, ✱85·72, ✱95·302, ✱97·231 |
| the errata, but the second edition puts the change in the wrong place: 1 | ✱14·111 |

Linsky (2011, pp. 25 and 26) lists eleven of the fifteen further corrections, and the deletion, among the suggestions of Alfred
Boskovitz's letter of 1923. ✱95·411 stands there under the number ✱95·41. Three more, ✱95·431, ✱95·44 and ✱95·45, take over the
hypothesis of ✱95·43. ✱93·132 he lists apart, among other differences of the two editions (p. 28). All 42 propositions are proved
here, as printed or as corrected, some with further premises. The printed forms are refuted in PM/AsPrinted.lean (19),
PM/AsPrinted90.lean (6), and at the ends of PM/Star74.lean (✱74·84), PM/Star82.lean, PM/Star85.lean, and PM/Star93.lean to
PM/Star97.lean.

- **✱1·4.** Gutenberg #78050 has `p ∨ q . ⊃ . p ∨ p`; the 1910 print has `q ∨ p`. The transcribed form
  is not a theorem: it is false when p is false and q is true, and the system is sound
  (`PM/Star2.lean`, `star1_4_variant_not_a_theorem`). This rests on a checked countervaluation, not on a
  failed proof attempt. It is on the text audit's Vol I list, confirmed by its human check.
- **✱4·42** (p. 124). The print cites `⊢ . ✱3·26 .` on line (2); the ebook omits it, so ✱3·26 is PM's
  citation here, not an extra (`replay2_ledger.json`). The text audit's human check confirmed this
  transcription error; it is in its errata list for Vol I, §4.
- **✱24** (pp. 229–240), checked against the 1910 scan item by item. The statements follow the print where
  the transcription differs: ✱24·21 and ✱24·311 (`= Λ`; as transcribed, `= V`, ✱24·21 is false in any non-empty type), ✱24·41 and
  ✱24·411 (a bracket), ✱24·45 (`β ⊂ γ . γ ⊂ −α`), ✱24·55, ✱24·58 and ✱24·6 (`α ⊂ β`; the transcription's
  `α ⊃ β` between classes is not a formula), all on the text audit's Vol I list; and ✱24·431,
  where the transcription has (α ∩ γ) for what we read in the scan as (α ∩ β) (false as transcribed; the
  text audit's human check could not confirm the reading, so it is held there and not in its report).
  ✱24·51 (`⊢ : ∼∃!α . ≡ . α = Λ`, p. 239) is in the transcription with its Dem., its label mistyped
  `*24*51`. `scripts/parse_vol1.py` does not read that label, so `data/vol1.jsonl` has no row for it and gives
  its Dem. to ✱24·5; `scripts/vol1_items.py` adds it, and it is proved here and counted. Where a Dem. line is
  transcribed differently, the proofs follow the print, and the docstring says so.
- **✱24·141** (p. 232), in the print itself: the statement is `V ⊂ α . ≡ . V = α`, the Dem.'s last line
  α = V; ✱20·21 joins them.
- **✱22·84, ✱22·85** (p. 224). Gutenberg #78050 has `−α ∨ −β`, the sign of disjunction between two
  classes, where ✱22·03's sum of classes `−α ∪ −β` is the only reading that is a formula; ✱22·86 and
  ✱22·87 on the same page have ∪. Checked against the scan: the 1910 print itself has the
  pointed ∨ in both, distinct from the rounded ∪ of ✱22·86 and ✱22·87, so the transcription follows the
  print and this is a slip of the print, not of the transcription. The statements are formalized with ∪
  (`PM/Star22.lean`), a repair recorded in their docstrings and ledger rows: a disjunction of two classes
  is not a formula. We found no published erratum for them. The second edition prints the same: ∨ in ✱22·84 and ✱22·85, ∪ in
  ✱22·86 and ✱22·87 (p. 211 of the 1963 impression described below).
- **Apparent slips in the 1910 print itself** (the ebook follows the print):
  - ✱4·32 (p. 123): line (1) cites ✱4·12 for a step that is in fact ✱2·03 taken both ways. Awaiting a
    human check. The second edition prints the same line (p. 118).
  - ✱4·43 (p. 125): ✱2·65 (∼p/p) yields ∼(∼p), but the line prints p. PM drops the double negation
    without citing ✱2·14. Awaiting a human check. The second edition prints the same (p. 119).
  - ✱10·27 (p. 150): the print cites ✱10·1 for the step that turns y into an apparent variable, which is
    ✱10·11. This is possibly a citation slip. The second edition cites ✱10·1 there too (p. 144).

  No published erratum touches pp. 123–125. The second edition was checked in a 1963 Cambridge University
  Press impression of Vol. I (text of 1925; its printing history reads "Second Edition 1927"): it prints
  all three places as the 1910 print does, and has no list of errata.
- **✱10·23** (p. 148), PM's second proof, which `q10_23` follows: a letter used twice, which we read as
  correct and not as a slip. Our proof did not find it, since it does not write the line out; Neo-Principia's
  audit, Chapter 10
  ([Neo-Principia@752b04e docs/5_audit.md:77](https://github.com/MudroadWhite/Neo-Principia/blob/752b04e18a9f1106b7088f6bdd05932a1876f8b5/docs/5_audit.md#L77)),
  notes the reused letter. The line cited [✱10·11] is printed
  `⊃ ⊢ :. (x) :. (∃x) . φx . ⊃ . p : ⊃ : φx . ⊃ . p :.` (read on the 1910 scan, DjVu page 170, by an AI model),
  with x both the variable that ✱10·11 makes apparent and the apparent variable of (∃x) . φx. As we read it,
  that is correct as printed: (∃x) . φx has no real x, so the outer (x) binds only the x of φx . ⊃ . p, and the
  line before already has a real x beside (∃x) . φx. The transcription follows the print. `q10_23` takes
  the [✱10·11] and [✱10·21] steps between (1) and (2) as one (`q10_11_21`), so the line is not written
  out in Lean, whose binders keep the two variables apart. The published erratum to ✱10·23 corrects its
  enunciation in the summary on p. 144, not this proof.
- **✱14·111** (p. 184), the last line of the Dem. The print has `φx . ≡ₓ . x = c : ψx . ≡ₓ . x = c`, with x = c twice, and the
  line is false so: for two different terms p and q, take x = p for φx, x = q for ψx, and `b = p . c = q` for f(b, c)
  (`check_star14_111_last_line`). The first x = c of the line must be x = b. The "Additional Errata to Volume I" (Vol II, 1912, p.
  [viii]) say: last line of Dem., for second "x = c" read "x = b". Counted from the beginning of the Dem. that is the right place.
  Counted within the line it is not, and the second edition (1925, p. 176) changes it there, which leaves the line false
  (`check_star14_111_second_edition`). `q14_111` has x = b in the first. Landini ("Typos of *Principia Mathematica*", *History and
  Philosophy of Logic* 34, 2013, pp. 7 to 10 of the article) holds that ✱14·21 has false instances in PM's own language, and
  ✱14·18 and ✱14·22 where contexts that are not truth-functional are allowed, for want of a mark of scope. That is another matter
  than a misprint, and is not treated here.
- **✱20·703** (p. 208), line (2) of the Dem. The print has g!{φ!ẑ, ψ!ẑ} on the right, functions where the statement and line (3)
  have the classes ẑ(φ!z) and ẑ(ψ!z). So printed, the line fails for some f and g, if there are two different predicative
  functions with the same extension (`check_star20_703_line_2`). The witness in Lean is `u = φ` for f(u, v), and `u = φ . v = φ`,
  which has both arguments, serves as well: at χ and φ the classes have it through φ and φ, and g! has not. With the classes the
  line holds (`check_star20_703_line_2_mended`). The second edition prints it as here (1925, p. 198), and we found no published
  erratum for it.
- **✱20·111** (p. 200), line (1) of the Dem.: the print has ẑ(φ!x) twice, for ẑ(φ!z). The second edition has the same (1925, p. 191).
- **✱21·111** (p. 213), the hypothesis: the print has g{φ!(x, y)}, without the circumflexes that f{φ!(x̂, ŷ)} has. The argument of g is a
  function, and φ!(x, y) is none, so that the formula has no meaning. g{φ!(x̂, ŷ)} is read. The second edition has the same
  (1925, p. 202), and we found no published erratum for it.
- **✱23·02** (p. 226). The print has `R ∩̇ S = x̂ŷ(xRy . xSy)`; Gutenberg #78050 drops the R. The print is
  followed (`QF.relInter`, PM/Star23.lean). It is on the text audit's Vol I list, checked against
  the scan.
- **✱23·81** (p. 228), checked against the scan: the 1910 print has
  `R ⪽ S . ≡ . ∸R ⪽ ∸S`, which is false (it fails for Λ̇ and V̇: `check_star23_81_as_printed`). The ebook applies
  a correction, `R ⪽ S . ≡ . ∸S ⪽ ∸R`, the analogue of ✱22·81, and that is the statement proved. The
  correction was published by Whitehead and Russell in Vol II and is applied in the Gutenberg
  transcription: Whitehead and Russell's own "Additional Errata to Volume I", printed in Vol II (1912),
  p. [viii], change `∸R ⪽ ∸S` to `∸S ⪽ ∸R` at ✱23·81 (p. 228), and `zRw` to `zSw` at ✱25·37 and `R` to
  `S` at ✱25·412 (both p. 242; see ✱25 below). How this was checked: an AI model compared
  these three entries in the Gutenberg transcription of Vol II (#78255) with the Wikimedia Commons DjVu
  scan of Vol II ("Russell, Whitehead - Principia Mathematica, vol. II, 1912.djvu"), DjVu page 14, which
  Gutenberg labels viii. That page of the Vol II scan carries no printed page number, at head or foot; it
  follows p. vii (DjVu page 13), and the next printed number, x, is on DjVu page 16. The Errata page bound
  into the 1910 print of Vol I (the Vol I scan, DjVu page 15) has no entry for p. 228; the Vol I ebook's
  Transcriber's Note says "All items in the Errata, from all three volumes, have been added and corrected
  accordingly." The second edition has the corrected form (1925, p. 214).
- **✱23·45** (p. 227). The print has `R ⪽ S . R ⪽ T . ⊃ . R ⪽ S ∩̇ T`, an implication, where its analogue
  ✱22·45 (p. 221) has ≡. Checked against the scan; the ebook follows the print, so this is not
  a transcription error. The statement follows the print (`q23_45`). The equivalence is proved as a variant,
  `q23_45_iff` (not exported, and not counted among the assertions of PROGRESS.md), because ✱23·74's proof
  uses it, as ✱22·74's uses ✱22·45; the implication is its ⊃ half.
- **✱25** (pp. 241–243), checked against the 1910 scan item by item, and each statement against its ✱24
  analogue. The transcription leaves out none of the 70 propositions. The statements follow the print at
  ✱25·47 (the transcription's brackets `(P ∩̇ Q)` are not printed; no change to the statement) and ✱25·56
  (`∃̇!(R ⊍ S)`, bracketed), both on the text audit's Vol I list. At ✱25·37 and ✱25·412
  (p. 242) the 1910 print has `xRy . zRw` and the hypothesis `R ⪽ Q`, and both propositions are false so
  (✱25·37 fails for R = V̇ and S = Λ̇, `check_star25_37_as_printed`; ✱25·412 fails for Q = R = Λ̇ and
  P = S = V̇, `check_star25_412_as_printed`, its printed hypothesis not mentioning the S of its
  conclusion). The ebook applies corrections, `xRy . zSw` and `S ⪽ Q`, the
  analogues of ✱24·37 and ✱24·412, and those are the statements proved, as at ✱23·81. As there, the
  corrections were published by Whitehead and Russell in Vol II and are applied in the Gutenberg
  transcription: Whitehead and Russell's own "Additional Errata to Volume I", printed in Vol II (1912),
  p. [viii], change `zRw` to `zSw` at ✱25·37 and `R` to `S` at ✱25·412 (both p. 242; checked as described
  at ✱23·81). The Errata page bound into the 1910 print has no entry for p. 242. The second edition has both
  corrected (1925, p. 229). ✱25·313 is printed
  `R ∩̇ S = Λ̇ . ≡ . R ∸ S = R`, the identity turned from ✱24·313's α = α − β; it is formalized as printed.
- **✱30** (pp. 245–250), each numbered statement checked against the 1910 scan. The transcription has ∃!R'y
  for the print's E!R'y at ✱30·12, ✱30·13, ✱30·14, ✱30·141, ✱30·142 and ✱30·18 (p. 248), and in the summary at
  ✱30·18, ✱30·37, ✱30·4 (p. 247) and ✱30·41 (p. 248). ∃! is defined for classes (✱24·03) and E! for
  descriptions (✱14·02); the statements follow the print. All ten places are on the text audit's Vol I
  list. The page with the "Additional Errata" in Vol II has no entry for pp. 245–250. The Dem.s:
  - ✱30·41 (p. 250), in the print itself: the second line cites ✱14·13·142 for (y) . R'y = S'y . ⊃ :
    (x, y) : x = R'y . ≡ . x = S'y. ✱14·142 gives one half; for the other the proof here turns R'y = S'y by
    ✱14·131, since ✱14·13 is about an identity with one description. The line for (3) cites ✱10·35, which is
    about (∃x); the proof here uses ✱10·11·21·27.
- **✱31** (pp. 251–254), each numbered statement checked against the 1910 scan; no difference between the
  transcription and the print was found in the statements. Two Dem.s cite a number that is not the step
  taken:
  - ✱31·16 (p. 253): the print cites ✱21·35 on the 2nd and 4th lines, and has no ✱21·35. Whitehead and
    Russell's own "Additional Errata to Volume I", printed in Vol II (1912), p. [viii], correct both to
    ✱23·35, and the ledger row takes ✱23·35 as PM's citation. The transcription applies the correction on the
    2nd line and not on the 4th, and does not show the print's curly brackets in ∼{x(Cnv'P)y} and
    x{∸(Cnv'P)}y.
  - ✱31·14 (p. 252): the print cites ✱21·33 on the 2nd and 4th lines, where the step is ✱23·33
    (x(R ∩̇ S)y . ≡ . xRy . xSy; ✱21·33 is another proposition). Neither the Errata page bound into Vol I nor the
    list in Vol II has an entry for it, and the transcription follows the print. Awaiting a human check.

In ✱32 to ✱38 two statements have another letter than the print: ✱34·12 has S⃗'z for the print's S⃗'x, and ✱35·89 has α ↑ γ for
its β ↑ γ, by the authors' published correction. Λ is read as Λ̇, and V as V̇, where a relation is meant, and ✱35·832, printed
without the sign ⊢, is taken as an assertion. The notes in full:

<details><summary>Print and transcription differences in ✱32–✱38</summary>

- **✱32** (pp. 255–259), each numbered statement checked against the 1910 scan. The transcription has R⃖'x ∩ R⃖'x
  for the print's R⃖'x ∩ S⃖'x in ✱32·31 and R⃖'x ∪ R⃖'x for R⃖'x ∪ S⃖'x in ✱32·33 (p. 259), and it loses the curly
  brackets of {sg'(R ∩̇ S)}'y in ✱32·3 (p. 259). The statements follow the print. In the print itself:
  - after ✱32·35 (p. 259), "The proofs of the above propositions are similar to that of ✱32·2" is corrected to
    ✱32·3 by Whitehead and Russell's "Additional Errata to Volume I" (Vol II, 1912, p. [viii]); the transcription
    applies the correction, and the rows take ✱32·3 as the reference.
  - ✱32·24 (p. 258): the lines of the Dem. that cite ✱32·101 and ✱32·211 have αR⃖x and α(gs'R)x, where the variable is the y of
    the two lines before (x is apparent in x̂(yRx)). With x the step that cites ✱32·101 fails, and so does the equivalence of the
    third member of (1) and the last: take I for R, Λ for x, V for y and ι'V for α (`check_star32_24_line_1`). The final step,
    which cites ✱32·211, holds. The second edition prints them in the same way (1925, p. 245). Neither that list nor the Errata
    page bound into Vol I has an entry for it, and the transcription follows the print. Awaiting a human check.
  - ✱32·41 (p. 259): the Dem. cites ✱32·18·181 for R⃗'y = S⃗'y; the proof here uses ✱32·18 alone, ✱32·181 being about R⃖.
- **✱33** (pp. 260–268), each numbered statement checked against the 1910 scan. The transcription has β̂ for the
  print's second β in ✱33·02 (p. 262), and leaves out "α =" in the second members of ✱33·61 and ✱33·62 (p. 268; both
  are on the text audit's Vol I list). In the Dem. of ✱33·45 (p. 268) it has ᗡ'R ⊂ ᗡ'S for the print's ᗡ'R ∪ ᗡ'S.
  The statements follow the print. In the print itself:
  - ✱33·16 (p. 263) cites ✱20·34 and ✱33·26 (p. 265) cites ✱21·34; the "Additional Errata" correct them to ✱22·34
    and ✱23·34, the transcription applies both, and the rows take the corrected numbers as PM's citations.
  - ✱33·28 (p. 265) has D'V and C'V, ✱33·29 (p. 266) D'Λ and ᗡ'Λ, and ✱33·32 (p. 266), with the last line of its Dem.,
    R ∩̇ S = Λ, each without the dot of V̇ or Λ̇. D' takes a relation, and V and Λ are classes, so the statements here
    have V̇ and Λ̇. The Errata page bound into Vol I corrects Λ to Λ̇ on p. 218 and says that "owing to brittleness
    of the type, the same error is liable to occur elsewhere". Neither it nor the "Additional Errata" has an
    entry for these places, and the transcription follows the print. The second edition has the dots at all of them (1925, pp. 252
    and 253). Awaiting a human check.
  - Citations that are not the step taken here, for which neither the Errata page of Vol I nor the "Additional
    Errata" has an entry: ✱33·125 (p. 263) cites ✱32·123, a number ✱32 does not have (✱33·122 is used); ✱33·25
    (p. 264) cites ✱21·33 twice, where ✱23·33 and ✱22·33 are used; ✱33·263 (p. 265) cites ✱23·1 on its last
    line, where ✱22·1 is used; and ✱33·24 (p. 264) cites ✱11·2, about (x, y), for a step on (∃x, y), which is
    ✱11·23. The transcription follows the print in all four. Awaiting a human check.
- **✱34** (pp. 269–277), each of the 57 numbered items and each Dem. line read on the 1910 scan. In the statements the
  transcription drops the bar of P | Q in ✱34·34 (p. 273) and the inverted comma of Cnv' in ✱34·7 and ✱34·701 (p. 276; both
  are on the text audit's Vol I list); the statements follow the print. In the Dem.s it has ✱34·11 for the print's ✱31·11
  on the third line of ✱34·2 (p. 270), and drops the asterisk of ✱34·1 on the first line of ✱34·23 (p. 271), both bars in
  line (2) of ✱34·34, and two inverted commas on the first line of ✱34·7. It puts ✱34·5 on p. 275; in the print it stands
  at the foot of p. 274. In the print itself:
  - ✱34·6 (p. 275) has `(∃z) . xRz . zSy : (∃z) . xSz . zSy` on the fourth line of the Dem. The "Additional Errata" read R for its
    first S: `(∃z) . xRz . zRy`. The transcription applies the correction, and the proof follows it. As it is printed, the line is
    true, since it follows from the one before, but it does not give the next one, xR²y . xS²y (`check_star34_6_fourth_line`). The
    second edition has the correction (1925, p. 262).
  - ✱34·12 (p. 270) has S⃗'x where ✱34·11, which its hint cites, has S⃗'z, so that the braces after x̂ẑ do not contain z. PM's
    "φ(x, y)" is a proposition that contains both variables (✱11, p. 157), and ✱21·01 (p. 211) puts such a one after x̂ŷ. The
    statement here has S⃗'z. Read as constant in z, the printed equality is false: take Λ ↓ Λ for R and Λ ↓ V for S
    (`check_star34_12_as_printed`). The second edition prints it in the same way (1925, p. 257).
  - ✱34·301, ✱34·32 (twice) and the last line of the Dem. of ✱34·302 (all p. 272) have Λ without the dot of Λ̇ for the null
    relation; the statements here have Λ̇. What the Errata page bound into Vol I says of Λ and Λ̇, quoted at ✱33 above,
    bears on these too. The second edition has Λ̇ in all of them (1925, p. 259).
  - ✱34·36 (p. 273): line (2) of the Dem. ends `z ∈ ᗡ'P`, where the statement has ᗡ'Q; the proof here gives ᗡ'Q. With ᗡ'P the line is
    false: take Λ ↓ Λ for P, Λ ↓ V for Q and V for z (`check_star34_36_line_2`). The second edition prints it in the same way (1925,
    p. 260).
  - Citations: ✱34·34 (p. 273) cites ✱11·2 . ✱10·1·41 on its second line, where ✱10·41 is about (x) . φx . ∨ . (x) . ψx and the step
    is on a product (the proof here uses ✱10·14); ✱34·37 (p. 274) cites ✱33·161, D'R ⊂ C'R . ᗡ'R ⊂ C'R, where the proof here uses
    ✱33·16; ✱34·51 (p. 275) cites ✱11·2, about (x, y), for a step on (∃w, z), which is ✱11·23.

  The transcription follows the print at ✱34·12, ✱34·301, ✱34·302, ✱34·32 and ✱34·36 and in the three citations. Neither the
  Errata page nor the "Additional Errata" in Vol II has an entry for p. 270, 272, 273 or 274, or for ✱34·51. Awaiting a human
  check.
- **✱35** (pp. 278–290), each of the 105 numbered items and each Dem. line read on the 1910 scan. In the statements the
  transcription has a round bracket too many in the fifth member of ✱35·26 (p. 282), and in the summary (p. 278) ↾ for ↿ in
  ✱35·01, which it has rightly on p. 280; the statements follow the print. In the Dem.s it loses the curly brackets of
  x{∸(α ↑ β)}y on the first line of ✱35·831 (p. 287), and the brackets of ∼(∃!β) on the last line of ✱35·89 (p. 289). In the print
  itself:
  - ✱35·89 (p. 289) has (β ↑ γ) for the second member of its first identity. The "Additional Errata" read α ↑ γ. The
    transcription applies the correction, and the statement here has it. As it is printed, the first identity is false for α = Λ and
    β = γ = V (`check_star35_89_as_printed`). The second edition has the correction (1925, p. 275).
  - ✱35·9 (p. 289): (1) of the Dem. has D'(α ↑ α) = α twice, where ✱35·86, which it cites, gives ᗡ'(α ↑ α) = α; so has the
    transcription. The second edition has ᗡ'(α ↑ α) for the second (1925, p. 275).
  - ✱35·832 (p. 288) has no sign of assertion; it is asserted here, and its hint is followed. The second edition has the sign
    (1925, p. 274).
  - A citation: ✱35·881 (p. 288) cites ✱4·73, q . ⊃ : p . ≡ . p . q, for the step from xRz . ⊃ . z ∈ α to xRz . ≡ . xRz . z ∈ α, which is
    ✱4·71. The transcription follows the print.
  - Dots: in ✱35·22's Dem. (p. 281) the line of ✱10·35 ends in one dot where the two lines above it have a colon, and
    ✱35·892 (p. 289) has a colon after its sign of assertion where a bare identity has a dot. The transcription follows
    the print, and the statements are not affected.

  Neither the Errata page nor the "Additional Errata" in Vol II has an entry for the last four. Awaiting a human check.
- **✱36** (pp. 291–292), each of the 24 numbered items and each Dem. line read on the 1910 scan. The transcription has the sign
  ⥏ for the print's ⪽ in ✱36·22, ✱36·24, ✱36·241 (twice) and ✱36·35, and an italic a for α in the conclusion of ✱36·31 (all p. 292);
  the statements follow the print. ✱36·34 prints "Cnv'P ⥏ α" without brackets; it is read as Cnv'(P ⥏ α), which is what ✱35·53,
  its hint, is about, and the other reading, (Cnv'P) ⥏ α, is proved too. ✱36·27 has a colon after its sign of assertion where
  ✱36·28 has a dot; the statement is not affected. Awaiting a human check.
- **✱37** (pp. 293–310), each of the 138 numbered items and each Dem. line read on the 1910 scan. In the statements the
  transcription has a Latin a for the first α of ✱37·202 (p. 298), R̆'Λ for R̆''Λ in the second part of ✱37·29 (p. 301), "(" too many
  before Q̆ in ✱37·311 (p. 301; the print has (Q̆)_∈), no curly brackets round Cnv'(P | Q) in ✱37·341 (p. 302), and "(" missing
  before ∃y in ✱37·79 (p. 310). It has an italic D in ✱37·23 (p. 299). The statements follow the print. In the Dem.s it has:
  - "x ∈ αP''α" for the print's "x ∈ P''α" on the last line of ✱37·2 (p. 298); (∃x, β) for (∃y, β) on the line of ✱11·23 of ✱37·24 (p. 299);
    a space for ∼ in line (2) of ✱37·29 (p. 301); R''R''β for R̆''R''β in line (1) of ✱37·501 (p. 305); (∃y) for (∃γ) in line (2) of ✱37·66
    (p. 307); and a Latin a for α on the first line of ✱37·76 (p. 310);
  - no curly brackets round x̂'s condition in ✱37·231 (p. 299) and ✱37·601 (p. 306), a centred dot for a full stop in ✱37·32 (p. 301),
    and an italic E in E! in ✱37·601, ✱37·61 and ✱37·67 (pp. 306, 308).

  Its marks for two pages stand too early: "[Pg 295]" before a paragraph that ends p. 294, and "[Pg 299]" before a sentence at
  the foot of p. 298. In the print itself:
  - ✱37·354 (p. 303) has "⊢ ." where ✱37·353 and ✱37·355, of the same form, have "⊢ :". The statement is not affected.
  - ✱37·38 (p. 303) has the arrow over R only, with ² after it. It is read as the arrow of R², (R²)⃗'x = R''R⃗'x, which is what
    its hint, ✱37·3, gives; (R⃗)² is not significant, since R⃗ relates classes to terms.
  - ✱37·67 (p. 308): line (3) of the Dem. has x = (R | S)'γ and x = R'S'γ, where z ∈ γ and the statement has x = R'S'z. With
    γ the line has no meaning: S would relate things both to γ and to its members, which the theory of types forbids.
  - ✱37·68 (p. 308): the last line of the Dem. has R''z, where the statement has R''γ. That z is outside the scope of (∃z), and so
    real. Taken as R'' asks, for a class, it makes the line false: take I for P, Q and R, ι'Λ for γ, and Λ for z
    (`check_star37_68_last_line`). If it stood for a member of γ, the line would have no meaning.

  The transcription follows the print in these four, and neither the Errata page of Vol I nor the lists in Vol II and Vol III
  have an entry for pp. 293–310. In a scan of the second edition (1925, pp. 281–295) every numbered statement of ✱37 has been
  compared with the 1910 print: ✱37·354 has "⊢ :", the two slips in the Dem.s remain, and no statement is changed on
  purpose; the last ∃! of ✱37·264 appears there as E!, in a scan of low resolution. Awaiting a human check.
- **✱38** (pp. 311–313), each of the 16 numbered items and the Dem. of ✱38·24 read on the 1910 scan. On p. 313 the transcription
  has "=" for the print's ≡ in ✱38·131, and in ✱38·3 "γ = α ♀,, γ" for "γ = α ♀,, y" and "γ ∈ β" for the second "y ∈ β". The
  statements follow the print. No misprint of the print was found. Neither the Errata page of Vol I nor the lists in Vol II and
  Vol III have an entry for these pages, and in the scan of the second edition (1925, pp. 297–298) no numbered item of ✱38 is
  changed. PM uses "E!(x ♀ y)" (p. 311) without a definition: E! is defined for descriptions (✱14·02). Landini calls it
  ungrammatical for that reason ("A Note on
  Principia's ✱38 on Operations", *Russell* 41, no. 2, [doi 10.15173/russell.v41i2.5046](https://doi.org/10.15173/russell.v41i2.5046))
  and quotes a letter to Russell in which Whitehead notes "that E!(x♀y) is not defined anywhere" and is "inclined to leave it".
  It is read here as E!(ιu)(u = x ♀ y). Awaiting a human check.

</details>

In ✱40 one statement has another sign than the print: ✱40·18, which the authors corrected.

<details><summary>Print and transcription differences in ✱40</summary>

- **✱40** (pp. 320–330), each of the 65 numbered items and each Dem. read on the 1910 scan, and the summary (pp.
  319–320), whose statements are those of the chapter. In the print itself:
  - ✱40·18 (p. 322) has ≡ between two classes. Whitehead and Russell's "Additional Errata to Volume I" (Vol II) correct it to
    =, and the statement has =.
  - ✱40·27 (p. 324): the fourth line of the Dem. cites ✱40·1, where the step is ✱40·11. None of the published lists has an entry
    for it. The statement is not affected.
  - ✱40·69 (p. 329): in the Dem. the arrow over P is → for ← in line (1), at the last P, and in line (2), at both. The
    "Additional Errata" correct the three. Line (1) is false as it is printed: take Λ ↓ V for P and ι'Λ for α
    (`check_star40_69_line_1`).

  In statements the transcription differs from the print in these places, and the statements here follow the print:
  "⊢ : = V" for "⊢ : V" in ✱40·221; :: for : in ✱40·22; no s in the conclusion of ✱40·24; a Latin a for the α under the circumflex
  in ✱40·25; a bar for the sign of the converse in ✱40·52 and ✱40·61; an arrow over the P of C'P and twice → for ← in ✱40·69; no y
  in the last member of ✱40·71; and fewer dots in ✱40·41 to ✱40·451, ✱40·66, ✱40·67 and ✱40·81. It has the paragraph "Observe that
  the hypothesis ∃!κ …" twice, after ✱40·221 and after ✱40·23, and the print once, after ✱40·23. In the Dem.s it has ⊂ for ⊃ in
  ✱40·12, y ∈ λ for γ ∈ λ in ✱40·18, γ ∈ γ for x ∈ γ in ✱40·25 and ∨ for Λ in the last line of ✱40·27; ∪ for ∩ in the last bracket of line (2) of ✱40·32,
  which makes the line false; C for the ʻ in the first line of ✱40·451; ∃! P for ∃̇! P in lines (1), (3) and (4) of ✱40·69, and ←
  for the print's last → in its line (2); no commas under ♀ in the first formula of ✱40·7; and fewer dots in some lines, as in
  ✱40·682. In the remarks on p. 329 it
  has P for the print's R. In a scan of the second edition (1925, pp. 304–314) ✱40·18 has = and the arrows of ✱40·69 are
  corrected, the citation of ✱40·1 in ✱40·27 remains, and no other numbered statement of ✱40 is changed. Awaiting a human
  check.

</details>

In ✱41 to ✱43 one statement has another letter than the print. At ✱43·491 we use the second edition's β for the α of 1910, a
correction that Alfred Boskovitz suggested. The printed statement is refuted in Lean.

<details><summary>Print and transcription differences in ✱41 to ✱43</summary>

- **✱41, ✱42, ✱43** (pp. 331–342), each of the 92 numbered items and each Dem. read on the 1910 scan. In the print itself:
  - **✱43·491** (p. 342) is printed "⊢ : s'ᗡ''λ ⊂ β . ⊃ . (❘R) ↾ λ = {❘(α ↿ R)} ↾ λ", where the second edition has β ↿ R (1925, p.
    326). The hypothesis does not have α. The printed statement is refuted in Lean, for classes and relations of individuals and
    for every system on the variables of one model (`not_qthm_star43_491_printed`, `tagModel.den`): with α = Λ, β = V, R = V̇ and
    λ = V it gives V̇ ❘ V̇ = V̇ ❘ (Λ ↿ V̇), of which the first holds between any two individuals and the second between none. One
    case of its negation is also proved, from the axiom of reducibility: R is Λ ↓ Λ, λ has this R alone, α = Λ and β = V
    (`check_star43_491_as_printed`). With β it follows from ✱43·481, as "Proof as in ✱43·49" asks, and that is the statement here.
    PM uses it so: the Dem. of ✱74·75 (p. 496) has s'ᗡ''λ ⊂ α among its hypotheses and takes (❘Q) ↾ λ = {❘(α ↿ Q)} ↾ λ from
    ✱43·491, with one class in both places. We found no entry for it in the authors' errata lists. Linsky (*The Evolution of
    Principia Mathematica*, 2011, pp. 25 and 27) has the change among those that A. Boskovitz suggested to Russell, and in a short
    list in Russell's hand. Both readings of the print were made by an AI model on page images, and await a person's check.
  - ✱41·35 (p. 333): the last line of the Dem. has = for ≡. ✱41·5 (p. 334): the third line of the Dem. opens "(∃y" and does not
    close the bracket. The statements are not affected, and the published lists have no entry for either.

  In statements the transcription differs from the print in these places, and the statements here follow the print: | for ‖ in
  the first member of ✱43·21, and no inverted comma after the first ṡ of ✱41·34 (both, and ✱35·45 below, are on the text
  audit's Vol I list); and the arrow over F alone in F²⃗ and F³⃗ (✱42·2, ✱42·21, ✱42·22). It has the α of ✱43·491. In the Dem.s and
  in type it has ✱35·45 for ✱35·452 in ✱43·31, an italic D in the hypothesis of ✱43·51, and "✱41.·11" for the print's "✱41.11" in
  ✱41·6. In the scan of the second edition (1925, pp. 315–326) the two Dem.s of ✱41 are corrected, and no numbered statement
  but ✱43·491 is changed (✱41·5 loses its round brackets, with the same meaning). Awaiting a human check.

</details>

In ✱50 to ✱52 every formula is the printed one. Some have a premise, or are given a variable, that PM does not print
([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱50 to ✱52</summary>

- **✱50, ✱51, ✱52** (pp. 350–367), each of the 141 numbered items and each Dem. read on the 1910 scan. In the print itself:
  - ✱50·54 (p. 354): the second line of the Dem. cites ✱35·12, a law for ∩̇, where the step is that of ✱35·26, the law for the
    relative product. ✱50·56 (p. 354): the third line of the Dem. has ∃̇ without the sign !. The statements are not affected. Both
    are so in the second edition (1925, p. 338).
  - The number of ✱52·46 has no star (p. 366). The second edition has it (1925, p. 350).
  - The published lists of the authors have no entry for these pages.

  In statements the transcription differs from the print in these places, and the statements here follow the print: ∃! for
  E! in ✱50·15, a bracket too many in ✱50·43, ‖ for ❘ in ✱50·72 and ✱50·73, E as a subscript in ✱51·12, ⊃ for ⊂ in ✱51·2,
  ✱51·25, ✱52·3 and ✱52·31, no braces in ✱51·59, no "1 =" in ✱52·01, no dot after (∃y) in ✱52·181, and Λ for V in the second
  part of ✱52·24. In the Dem.s and hints it has, among others, ✱22·33·5 for ✱22·33·35 in ✱51·21, ✱3·191 for ✱13·191 in
  ✱51·231, ✱52·5 for ✱52·15 in ✱52·173, ✱2·35 for ✱22·35 in ✱52·23 and 2✱4·51 for ✱24·51 in ✱52·4. In the scan of the second
  edition (1925, pp. 333–351) no numbered statement is changed. Awaiting a human check.

</details>

In ✱53 and ✱54 every formula is the printed one. Some have a premise that PM does not print
([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱53 and ✱54</summary>

- **✱53, ✱54** (pp. 368–382), each of the 87 numbered items and each Dem. read on the 1910 scan. The comparison found five
  slips in the print itself, all in three demonstrations in ✱54:
  - ✱54·4 (p. 378): line (5) cites ✱34·8, a proposition on relations with R = R̆ and R² ⪽ R. The step is ✱3·48, which line (4)
    cites.
  - ✱54·41 (p. 378): "11·11·35" has no star. Line (3) has "β ⊂ α : β = Λ" where the assertion before it has "β ⊂ α . ⊃ : β = Λ",
    and it begins "⊢ :." where the two before it, with the same ":." after their first ⊃, begin "⊢ ::". With "⊢ ::" for its "⊢
    :.", line (3) as printed makes β ⊂ α a factor of what follows from "α is a couple", and it is false: take a class of two
    things for α, and ι'z for β, where z is a third (`check_star54_41_line_3`). With "⊃ :" it holds
    (`check_star54_41_line_3_mended`).
  - ✱54·441 (p. 379): "[✱13·15" has no closing bracket.
  - The second edition has all but the last as they are here (1925, p. 361), and it has the bracket (p. 362).

  In statements the transcription differs from the print in these places, and the statements here follow the print: ι' twice in
  ✱53·04, the word "cap" for the sign ∩̇ in ✱53·16, ⊂ for the first ⊃ in ✱53·25, → for the second arrow in ✱53·6, ᗡ'R for D'R in the
  conclusion of ✱53·613, no braces in ✱54·55, and in ✱54·6 the inverted comma of R'y for the accent of x' and y'. In the Dem.s and
  hints it has, among others, ῐ''ι'α for ῐ''ι''α in ✱53·222, x ∈ α ⊃ x . for x ∈ α . ⊃ₓ . in ✱53·231, ι'λ for s'λ in ✱53·35,
  ✱54·02 for ✱54·102 in ✱54·411, ι for a ∨ in ✱54·42, "13.12" in ✱54·43 and λ for Λ in ✱54·5. In the scan of the second edition (1925, pp. 352–365) no numbered statement is changed. The authors' published lists
  have one entry for these pages, on a reference in the remark after ✱54·6 (p. 382). Awaiting a human check.

</details>

In ✱55 every formula is the printed one, but for two misprints. In ✱55·281 the authors' correction is followed, and in ✱55·35 Λ̇
stands for the printed Λ. Some have a premise that PM does not print ([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱55</summary>

- **✱55** (pp. 383–394), each of the 81 numbered items and each Dem. read on the 1910 scan. The comparison found nine slips in
  the print itself, of which the first five are in statements:
  - ✱55·281 (p. 388): "=" for the second "≡ .". The authors' list of errata corrects it.
  - ✱55·35 (p. 389): "R ∩̇ x ↓ y = Λ", where the Dem. has Λ̇.
  - ✱55·262, ✱55·28 and ✱55·281 (p. 388): "⊢ ." at the beginning, where "⊢ :" is wanted.
  - ✱55·224 (p. 387), Dem.: ↑ for ↓ twice in the first line. The authors' list of errata corrects it.
  - ✱55·341 (p. 389), Dem.: "R = Λ" for "R = Λ̇" in the second line.
  - ✱55·5 (p. 391), Dem.: Λ for Λ̇ in line (2) and in the line before it.
  - ✱55·42 (p. 390), Dem., line [✱4·4]: "(∃a, b) : a = x . b = y . φ(a, b) : ∨ : a = z . b = w . φ(a, b)". By the rule for dots
    (p. 10) the scope of (∃a, b) ends at ": ∨ :", so that a and b would be free in the second term. "(∃a, b) :." is wanted, as in
    the line before. By the strict rule for dots the line is false for some values for which the line before it and the line after
    it are true (`check_star55_42_line_of_star4_4`). It wants no more than a dot, and is not among the 42 counted at the head of
    this section. With "(∃a, b) :." it is equivalent to both (`check_star55_42_line_of_star4_4_mended`).
  - The second edition has the others right (1925, pp. 369–374) and keeps the last (p. 372).

  In statements the transcription differs from the print in these places, and the statements here follow the print: "↓ι'x" for
  ↓y'x in ✱55·11, "x↓y'x" for ↓y'x in ✱55·121, R̆ for R̂ in ✱55·22 and ✱55·221, no braces after R̂ in ✱55·23 and ✱55·231, ⊍ for
  ∩̇ in ✱55·3, and no braces in ✱55·4. In ✱55·281, and in the Dem. of ✱55·224, it has the authors' corrections. In the Dem.s and
  hints it has no second ⊢ in the first line of ✱55·341, a stray "&" in line (6) of ✱55·53 and a ∪ for ⊃ in line (7), "✱55·6"
  for ✱55·62 in ✱55·621, and no braces in ✱55·36 and ✱55·632. Its marks for pp. 391 and 393 stand before the Dem.s of ✱55·431
  and ✱55·54, which begin on pp. 390 and 392. In the scan of the second edition (1925, pp. 368–376) no other numbered statement
  is changed, but for round brackets in ✱55·1; in ✱55·42 (p. 372) the scan is not clear at one dot. Awaiting a human check.

</details>

In ✱56 every formula is the printed one, but for two misprints: in ✱56·121 ⊂ stands for the printed ⪽, and in ✱56·261 Λ̇ for the
printed Λ. Some have a premise that PM does not print ([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱56</summary>

- **✱56** (pp. 395–403), each of the 50 numbered items and each Dem. read on the 1910 scan. The comparison found five slips in
  the print itself, of which the first two are in statements:
  - ✱56·121 (p. 397): "2ᵣ ⪽ 2̇", with the sign for relations, where 2ᵣ and 2̇ are classes and ⊂ is wanted. The second edition has
    it too (1925, p. 379).
  - ✱56·261 (p. 400): "S = Λ", where S is a relation. The Dem. has Λ̇, and so has the second edition (1925, p. 381).
  - ✱56·13 (p. 397), Dem.: line (1) begins with "⊢ :", where "⊢ :." is wanted.
  - ✱56·26 (p. 399), Dem.: line (1) has ". ∨ ." after an implication, where ": ∨ :" is wanted.
  - ✱56·261 (p. 400), Dem.: line (1) has no dot before its first ⊃.
  - The second edition has the last three as they are here (1925, pp. 379 and 381).
  - The published lists of the authors have no entry for these pages.

  In the numbered items the transcription's statements agree with the print. In the summary (p. 395) it has the formula of ✱56·13
  under the number ✱56·113, where the print has 2ᵣ = 2̇ ∩ C̆''2. In the Dem.s and hints it has no dot after ⊢ in ✱56·17, an italic
  D twice in the first line of ✱56·19, "✱56✱19" for ✱56·19 in ✱56·191, and "✱56.1" for ✱56·1 in ✱56·27. Its mark for p. 400
  stands before the Dem. of ✱56·26, whose first five lines are on p. 399. In the scan of the second edition (1925, pp. 377–385)
  no other numbered statement is changed. Awaiting a human check.

</details>

In ✱60 and ✱61 every formula is the printed one, but for the dots after ⊢ in ✱61·55 and ✱61·56, which are read as "⊢ :". Some have a
premise that PM does not print ([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱60 and ✱61</summary>

- **✱60 and ✱61** (pp. 406–413), each of the 51 and 48 numbered items and each Dem. read on the 1910 scan. The comparison found three
  slips in the print itself, of which the last two are in statements:
  - ✱60·53 (p. 410), Dem., last line: "γ ∈ p'Cl''κ", where β is wanted. With γ, which is real there, the line is false: take
    Λ for β, ι'Λ for κ and V for γ (`check_star60_53_last_line`). Whitehead and Russell's "Additional Errata to Volume I"
    (Vol II, 1912, p. [viii]) correct it, and the second edition has β (1925, p. 392).
  - ✱61·55 and ✱61·56 (p. 413) begin with "⊢ .", where "⊢ :" is wanted, since ". ≡ ." comes after. The second edition keeps them (1925,
    p. 394), and the published lists of the authors have no entry for them.

  In statements the transcription differs from the print in these places, and the statements here follow the print: "∃!" for the E! of
  ✱60·14, ✱60·15, ✱61·14 and ✱61·15; the statement of ✱60·371 in the place of that of ✱60·38; "Λ̇ ∈ Rl'P" for the ∃!Rl'P of ✱61·31; and
  2 for the 2̇ of ✱61·391. In the Dem.s it has "∃." for "≡." in the line of ✱60·38 that cites ✱60·21 and ✱10·1, "✱2·621·68" for
  ✱22·621·68 in ✱60·45, and "✱40·1" for ✱40·11 in ✱60·5; in ✱60·53 it has the authors' correction. In the summary on p. 406 it has lost
  the braces of ✱60·01, which it has on p. 407. It puts the beginning of p. 411 before the remark on ✱60·61, which is printed on p. 410.
  In the scan of the second edition (1925, pp. 389–394) no numbered statement is changed. Awaiting a human check.

</details>

In ✱62 every formula is the printed one. Six have a premise that PM does not print ([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱62</summary>

- **✱62** (pp. 414–418), each of the 29 numbered items and each Dem. read on the 1910 scan. The comparison found two slips in the
  print itself, both in the dots at the end of a line of a Dem. The second edition has both (1925, pp. 396 and 399), and the published
  lists of the authors have no entry for them:
  - ✱62·22 (p. 415), Dem.: the third line begins with "⊢ ." and ends with ":". "." is wanted, as in the first line.
  - ✱62·55 (p. 418), Dem.: the last line has ":" after ∈ ↾ κ = ῐ ↾ κ. ":." is wanted, since the proof begins with "⊢ :. Hp . ⊃ :".

  The numbered statements of the transcription agree with the print. In the summary (p. 414) it has an accented epsilon in three
  places for the ∈′ that PM uses there for the new meaning, and a full stop for the raised point in the numbers ✱62·2, ✱62·231, ✱62·26,
  ✱62·3 and ✱62·42. On the same page it has ϵ in some places and ∈ in others for the one sign ∈ of the print. In the Dem. of
  ✱62·34 it has lost the braces of x̂{x(P ❘ ∈)β}. Its mark for p. 418 stands before the remark on ✱62·45, which is printed on p. 417. In
  the scan of the second edition (1925, pp. 395–399) no numbered statement is changed. Awaiting a human check.

</details>

In ✱70 and ✱71 two formulas are not the printed ones. In ✱70·3 the dots after ⊢ are corrected. ✱71·532 has two letters, y and y′, where
PM prints y twice, so that it says more: with one kind for both and y for y′ it is PM's formula. Sixty-nine propositions have a premise
that PM does not print ([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱70 and ✱71</summary>

- **✱70 and ✱71** (pp. 439–461), each of the 44 and 139 numbered items and each Dem. read on the 1910 scan. The comparison found five
  slips in the print itself. The authors' "Additional Errata to Volume I" (Vol II, 1912, p. [viii]) correct the fourth, and the second
  edition has that correction (1925, p. 433) and keeps the others (pp. 422, 428 and 431). The published lists have no entry for them:
  - ✱70·21 (p. 441), Dem., line (2): "(β − ι'Λ) ∪ β = β", where ι'Λ is wanted for the second β.
  - ✱70·3 (p. 442) begins with "⊢ .", where "⊢ :" is wanted, since ". ⊃ ." comes after.
  - ✱71·19 (p. 451), Dem., lines (1) and (2): "⊢ ." for "⊢ :", since ". ≡ ." comes after.
  - ✱71·25 (p. 453), Dem.: under a hypothesis about one-many relations it has lines that prove ✱71·251 if the hypothesis is
    many-one and ✱71·171 stands for ✱71·17. Under the one-many hypothesis its first line and its line (2) are false: take Λ ↓ Λ ⊍
    Λ ↓ V for R and for S (`check_star71_25_first_line`, `check_star71_25_line_2`).
  - ✱71·25, where the summary quotes it (p. 448): "⊢ ." for "⊢ :". On p. 453 it has "⊢ :".

  In ✱70·53 (p. 443) line (1) of the Dem. cites ✱70·5·51 for what ✱70·51 and ✱70·52 give at once.

  In statements the transcription differs from the print in these places, and the statements here follow the print: R̆ for R̂ in ✱70·01,
  ✱71·01, ✱71·02 and ✱71·03; λ for Λ in ✱70·461 and ✱70·54; R⃗ for R⃖ in ✱70·481; the first letter of α → Cls behind the arrow in ✱70·5 and
  ✱70·51; ⊃ for ⊂ in ✱70·6; γ left out in ✱70·62; and the braces lost in ✱71·41. In the Dem. of ✱70·22 it leaves out V in nine places and has
  gs for sg in two; in that of ✱70·3 the first line is garbled; in that of ✱70·51 it has ∈ twice over in two places; and in that of
  ✱70·6 it has ⊃ for ⊂ in four places and ⊃⊢ twice over. In that of ✱71·25 it has the authors' correction, but "vRv" for vRz. It
  has a full stop for the raised point in the numbers ✱71·23, ✱71·28 and ✱71·166. In the scan of the second edition (1925, pp.
  420–440) no numbered statement is changed. Awaiting a human check.

</details>

In ✱72 and ✱73 two statements have another letter than the print. ✱72·23 has z for the print's γ in R'S'γ, by a correction of our
own, and ✱73·511 has α for its first β, by the authors' published correction. In ✱72·132 the dots after ⊢ are corrected. Three say
more in Lean than in the print: ✱72·14 and ✱72·184 have two letters for one printed x, and ✱72·242 has two for z and two for φ. With
one letter for the two they are the printed formulas. Sixty-four have a premise that PM does not print, or prints only in part
([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱72 and ✱73</summary>

- **✱72 and ✱73** (pp. 462–489), each of the 114 and 76 numbered items and each Dem. read on the 1910 scan. The comparison found 14
  slips in the print itself. A place is counted where a sign, a letter, a number or a dot is missing or is not the one that is
  wanted. The two lines that hold only under the hypothesis of their proposition, and do not print it, are not counted; they come
  after the list. The authors correct four of the 14: the Errata page of Volume I the reference before ✱73·8, and the "Additional
  Errata to Volume I" (Vol II, 1912, p. [viii]) those of ✱72·16, ✱73·44 and ✱73·511. We found no entry for the others:
  - ✱72·132 (p. 464) begins with "⊢ :", where "⊢ ." is wanted, since no other dots come after.
  - ✱72·16 (p. 465), Dem.: "κ ∈ α" for "x ∈ α" in the first line.
  - ✱72·23 (p. 466): x = R'S'γ for x = R'S'z in the statement, and in the Dem. (R | S)'γ and R'S'γ for (R | S)'z and R'S'z. With γ,
    the apparent variable z stands in z ∈ γ alone, and S relates things both to γ and to its members, which the theory of types
    forbids. ✱71·4 and ✱72·2, which PM cites, give z.
  - ✱72·243 (p. 467), Dem., line (2): ψ(R'w) for φ(R'w), which the statement has. As printed the line has φ in its consequent
    alone, and does not hold for every φ and ψ, though it has "Hp": take I for R, for ψ a function that nothing satisfies, and for
    φ one that everything satisfies (`check_star72_243_line_2`). With φ the line holds under the premises of `q72_243`, that
    identical things have equivalent φ, and equivalent ψ.
  - ✱72·4 (p. 469), Dem.: "≡ R'y ∈ α ∩ β", with no dot after ≡.
  - ✱72·43 (p. 470), Dem.: the first line has no ⊢ before Hp.
  - ✱72·47 (p. 470), Dem.: the last line has ":" after ⊂ α, where ":." is wanted, since it begins with "⊢ :.".
  - ✱73·2 (p. 480), Dem.: "⊃ . D'R̆ sm ᗡ'R̆" has no dot at its end, though the next line goes on with ⊃.
  - ✱73·44 (p. 483), Dem.: "β = ι'y" for "β = ι'x" in the first line.
  - ✱73·48 (p. 484): the hint cites ✱73·46, Λ sm Λ, where ✱73·47, β sm Λ . ≡ . β = Λ, is what is needed.
  - ✱73·511 (p. 485): "β ⊂ ᗡ'R" for "α ⊂ ᗡ'R". As printed the proposition is false: with Λ̇ for R and Λ for β the hypothesis holds
    whatever α is, and R⃗''α is ι'Λ for α = ι'Λ ∪ ι'V, which has two members (`check_star73_511_as_printed`).
  - ✱73·71 (p. 486): the hint is "[73·701·04]", without ✱.
  - Before ✱73·8 (p. 487) PM refers for an explanation to the summary of ✱95. It is in the summary of ✱94.
  - ✱73·86 (p. 489), Dem., line (2): "⊢ :" for "⊢ .".

  The two lines that need the hypothesis of their proposition and do not print it ([above](#by-chapter)) are ✱72·57 (p. 472), Dem.,
  line (4), and ✱72·7 (p. 474), Dem., line (2).

  In the scan of the second edition (1925, pp. 441–467) ✱72·16, ✱72·4, ✱73·44, ✱73·511, ✱73·71 and the reference to ✱94 are
  corrected. The others, and the two lines, are as they were. Of the numbered formulas ✱73·511 is corrected; ✱73·01 has brackets
  round 1 → 1, which is how the definition is read here, and ✱73·241 has them round R̆''α; and in this scan ✱72·921 has lost the dot
  before ⊃. We found no other difference in the numbered formulas.

  **The search for lines that need a hypothesis they do not print.** The two lines came up one at a time, so each line of the 85
  Dem.s was read once more on the page images for this alone, by an AI model: does what the line prints before ⊃ suffice for what it
  prints after? "Hp" was taken for the whole hypothesis of the proposition. The lines about particular values of R, S, α, β and so
  on were then tried by a program, not kept here, at every such value with two things of each type, and at random ones with three.
  Reading and program found the same three lines that do not hold as they are printed: the two, and, by its wrong letter, ✱72·243
  (2). In none of the others was a hypothesis found missing. The search is no proof that none is: lines about signs such as sg, ι
  and x ↓ y were read and not tried.

  In statements the transcription differs from the print in these places, and the statements here follow the print: ✱72·25, which
  has lost several signs; ∈ · ᗡ for ∈ | ᗡ in ✱72·27; ᗡ'S' for ᗡ'S in ✱72·61; Cls'D'R for Cl'D'R in ✱73·52; a bracket too many in
  ✱73·8; and no ⊂ in ✱73·801. It has the authors' four corrections, the ✱ of ✱73·71's hint, and the dot after ≡ that the print lacks
  in the Dem. of ✱72·4. Elsewhere it has ✱72✱32 for the number ✱72·32, ✱72·62 for ✱73·62 in the note after ✱72·8, ✱73·030 for ✱73·03
  in the Dem. of ✱73·701, "Such relation" for "Such a relation" (p. 477), and a full stop for the raised point in ✱50·2 in the Dem.
  of ✱72·17. Awaiting a human check.

</details>

In ✱74 one statement differs from the print. ✱74·511 has β ↿ P̆ for P̆ ↾ β, in both places, as the second edition has. ✱74·761 says
more in Lean than in the print, as its "Hp" is read ([above](#by-chapter)). Thirty have a premise that PM does not print
([above](#conditions-that-pm-does-not-print)).

<details><summary>Print and transcription differences in ✱74</summary>

- **✱74** (pp. 490–499), each of the 86 numbered items and each Dem. read on the 1910 scan. The comparison found ten slips in the
  print itself, counted as for ✱72 and ✱73: one in a statement, one in a hint and eight in the Dem.s. The equivalence with real x
  and z in the Dem. of ✱74·84 ([above](#by-chapter)) is not counted. In the authors' lists of errata we found no entry for any of
  the ten:
  - ✱74·511 (p. 494): "P̆ ↾ β" for "β ↿ P̆", twice. The hypothesis has P⃖'x ⊂ β, which makes β a class of things of the type of
    the domain of P̆. In P̆ ↾ β it would be one of things of the type of x. The printed form is false where the types on the two
    sides are one, and without meaning where they are not. For the first, let P be x ↓ y with x ≠ y, and β be ι'y. Then P⃖'x ⊂ β
    and P̆'x is y, but P̆ ↾ β relates nothing to x (`check_star74_511_as_printed`). Linsky (2011, p. 25) has the change of the
    second edition among those that Boskovitz suggested.
  - ✱74·71 (p. 496): the hint cites ✱34·28, R = R' . ⊃ . P | R = P | R', where ✱34·27, R = R' . ⊃ . R | P = R' | P, is what is
    needed. The Dem. of ✱74·7, just before it, cites ✱34·27 for such a step.
  - ✱74·774 (p. 497), Dem., line (1): "R̆ ∈ Cls → 1", by ✱71·166. It is true, but line (3) needs R̆ ∈ 1 → Cls, by ✱71·211.
  - ✱74·8 (p. 498), Dem.: the first line begins with "⊢ :", where "⊢ :." is wanted, since ". ≡ :" and ": ≡ :" stand within what is
    asserted.
  - ✱74·8 (p. 498), Dem.: the second line refers to ✱10·41, which is about (x) . φx . ∨ . (x) . ψx. The step is from a sum in the
    hypothesis to the product of two implications, by ✱4·77 and ✱10·22.
  - ✱74·82 (p. 498), Dem., the step to z ∈ R̆''(β − γ) in line (1): ✱10·28, which puts (∃x) on both sides, for ✱10·23. Here x is
    not in the consequent, and for the like step in ✱74·84 PM cites ✱10·23.
  - ✱74·82 (p. 498), Dem., line (4): "ᗡ'(β − γ) ↿ R" for "ᗡ'{(β − γ) ↿ R}". In ᗡ'(γ ↿ R), in the same line, the brackets are there.
  - ✱74·84 (p. 499), Dem., the line after (3): "↿R''κ ∈ 1 → Cls" for "↿R''κ ⊂ 1 → Cls", which the statement has.
  - ✱74·84 (p. 499), Dem., line (4): ✱37·1, which is about R''β, for ✱35·1, which is about α ↿ R. The step is to x{(s'κ) ↿ R}z,
    and for x(γ ↿ R)z, three lines before, PM cites ✱35·1.
  - ✱74·84 (p. 499), Dem., line (4): "s'κ ↿ R" for "(s'κ) ↿ R", which the statement and the line before have.

  In the scan of the second edition (1925) the places of these slips were read, on pp. 472, 473 and 475 to 477. ✱74·511 is
  corrected, and so is ⊂ in ✱74·84. The other eight, and the equivalence with real x and z, are as they were. The numbered formulas
  of ✱74 have not all been compared with that edition.

  The lines of the 26 Dem.s were read for a hypothesis that is needed and not printed, on the page images, by an AI model, as for ✱72
  and ✱73. None was found beside the equivalence in ✱74·84. They have not been tried by a program.

  In statements and hints the transcription differs from the print in these places, and the statements here follow the print: ✱74·7
  has P‘ for P' twice, and once more in its Dem.; ✱74·251 has a second ✱ in its hint; and the curly brackets of ✱74·775 do not show.
  Elsewhere one pair of curly brackets does not show in the Dem. of ✱74·53, and a bracket too many stands in its next line; and a full
  stop is put for the raised point in the number ✱74·15, and in ✱37·1 in the Dem. of ✱74·52. The transcription has the ten slips of
  the print too. Awaiting a human check.

</details>

In ✱80 every statement is as in the print. In ✱81 one differs: ✱81·23 has ι'R'y for ι'R⃗'y, as the authors correct it. Of the 93,
45 have a premise that PM does not print ([above](#conditions-that-pm-does-not-print)).

The factor y ∈ κ in the hypothesis of ✱80·4 is not needed: it follows from R ∈ P_Δ'κ and xRy (`check_star80_4_without_factor`).

<details><summary>Print and transcription differences in ✱80 and ✱81</summary>

- **✱80** (pp. 506–518), each of the 76 numbered items and each Dem. read on the 1910 scan. The comparison found four slips in the
  print itself, all in the dots, or the sign ⊢, of two Dem.s. In the authors' lists of errata we found no entry for any of them:
  - ✱80·53 (p. 512), Dem., lines (1) and (2): "⊢ ." is wanted at the beginning, before the number of the proposition used, as in
    other lines of the kind.
  - ✱80·53 (p. 512), Dem., line (3): "Hp . ⊃ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ ." for "Hp . ⊃ : M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ .", as line (4) has
    it.
  - ✱80·66 (p. 513), Dem., the line before line (4): ":" is wanted at the end, as in the like lines of ✱80·53 and ✱80·54.

  The summary of the chapter (p. 505) explains ✱80·41 for a y "where y ∈ ᗡ'P". The proposition has y ∈ κ. If there is a P-selection R
  from κ, κ is contained in ᗡ'P (✱80·2).
- **✱81** (pp. 519–523), each of the 18 numbered items and each Dem. read on the 1910 scan. ✱81·23 has ι'R⃗'y for ι'R'y in the
  statement and in line (2) of its Dem. (p. 522), and the authors correct both ([below](#found-in-the-text-by-comparison-not-by-a-proof)). No
  other slip was found.

  The lines of the 57 Dem.s of ✱80 and the 15 of ✱81 were read for a line that is false and for a hypothesis that is needed and not
  printed, on the page images, by an AI model, as for ✱72 to ✱74. None was found beside line (2) of ✱81·23. They have not been tried by
  a program. In the scan of the second edition (1925) the places of the slips were read. ✱81·23 is corrected there (p. 499), and
  ✱80·66 has the ":" (p. 491). ✱80·53 is as it was (p. 489). The other formulas of ✱80 and ✱81 have not been compared with that edition.

  The transcription differs from the print in these places, and the statements here follow the print: ✱80·13 has λ P_Δ'κ for λ P_Δ κ;
  ✱80·291 begins with "⊢ :." for "⊢ :"; the Dem. of ✱80·91 has Q̆ for Q̂, twice; that of ✱81·11 has ✱3·11 for ✱31·11; and that of
  ✱81·26 has (2) for (3) as the number of a line. In the Dem.s of ✱80·74 (the line that cites ✱35·31) and ✱80·83 (before β) a pair of
  curly brackets does not show. In that of ✱80·34 a full stop is put for the raised point in ✱80·14, in that of ✱80·511 a dot
  stands after "(1)" in line (2), and the paragraph before ✱80·92 has 80·9·91 for ✱80·9·91. In ✱81·23 the transcription has the authors' correction in the Dem. and not in
  the statement. Awaiting a human check.

</details>

In ✱82 to ✱85 six statements differ from the print. Five of the propositions, as we read them, are false as printed, and the sixth has no meaning. The
second edition (1925) corrects three of the six. For each of the five the negation of one case of the printed form is proved here, from
the axiom of reducibility. In the authors' lists of errata we found no entry for any of the six.

| Proposition | The 1910 print | Stated here | Second edition | The printed form refuted |
|---|---|---|---|---|
| ✱82·23 (p. 525) | Q ↾ λ ∈ Cls → 1 | Q ↾ λ ∈ 1 → 1 | corrected, p. 502 | `check_star82_23_as_printed` |
| ✱82·231 (p. 526) | Q ↾ λ ∈ Cls → 1 | Q ↾ λ ∈ 1 → 1 | corrected, p. 502 | `check_star82_231_as_printed` |
| ✱82·41 (p. 528) | T ∈ Cls → 1, for both factors | T ∈ Cls → 1 for the first factor, T ∈ 1 → 1 for the second | as in 1910, p. 505 | `check_star82_41_as_printed` |
| ✱82·411 (p. 529) | T ∈ Cls → 1 | T ∈ 1 → 1 | as in 1910, p. 505 | `check_star82_411_as_printed` |
| ✱85·72 (p. 559) | (S''β) ↿ S ∈ 1 → 1 | (S''λ) ↿ S ∈ 1 → 1 | as in 1910, p. 534 | `check_star85_72_as_printed` |
| ✱84·422 (p. 546) | μ ∈ D''∈_Δ'α at the end | μ ∈ D''∈_Δ'κ | corrected, p. 522 | none: α is a member of κ, and so ∈_Δ'α is of too low a type |

- **✱82·23 and ✱82·231.** Take λ = ι'Λ, the couples Λ ↓ Λ and V ↓ Λ for Q, and Λ ↓ Λ for P and for R. Then Q ↾ λ ∈ Cls → 1 and R ∈
  (P | Q)_Δ'λ. But R | Q̆ has the couple Λ ↓ V, which P has not. So R | Q̆ is no selection. The Dem. of ✱82·23 uses ✱71·25, which
  needs Cls → 1, and also ✱72·59, which needs 1 → Cls. The second factor of ✱82·231 holds as printed. The note after ✱85·13 (p. 552)
  says that ✱82·231 requires as to Q⃗ only Q⃗ ↾ λ ∈ Cls → 1. That is right for Q⃗, which is itself in 1 → Cls. For Q in general
  the weaker hypothesis does not suffice in ✱82·231. The note is gone in the second edition (p. 527). Linsky (2011, pp. 25 and 26)
  has both changes, that of the note, and that of ✱84·422 among those that Boskovitz suggested. He says that there were over 162
  suggestions, of which 44 were adopted, lists the adopted ones, whose identification he credits to Seyed Mousavian (n. 16), and
  prints some of the rejected. We have not seen Boskovitz's full letter, and do not know whether ✱82·41, ✱82·411, ✱85·72 or others
  of our list are in it.
- **✱82·41 and ✱82·411.** Take that Q for T, and Λ ↓ Λ for P and for M. Then M ∈ (T | P)_Δ'λ, but T | T̆ | M is T and not M. The first factor
  of ✱82·41, T̆ | M ∈ P_Δ'λ, holds as printed, and no line of the Dem. is about the second.
- **✱85·72.** The β of the first factor is not the β bound after it. Take Λ for it, and an S that has one class to two terms. Lines (3) and (4)
  of the Dem. fail too. They cite ✱74·53 and ✱74·171, which need (S''λ) ↿ S ∈ 1 → 1. In Vol. II (p. 94) ✱111·3 has that for the S to which it
  applies ✱85·72.

PM uses the first four at ✱82·24, ✱82·241, ✱82·251, ✱82·42 and ✱85·13, where the hypothesis is 1 → 1.

101 of the 182 have a premise that PM does not print ([above](#conditions-that-pm-does-not-print)). In ✱83·54, ✱83·56, ✱83·57 and ✱83·73 the
factor κ ∩ λ = Λ of the hypothesis is not needed (`check_star83_54_without_factor` and the three like it): where κ and λ have a common
member, it is a unit class, and there is but one choice from it.

The factors P ↾ κ ∈ Cls → 1 and R ↾ κ ∈ Cls → 1 of ✱82·53 are both needed, if there is an infinite class, which PM does not assert. This is
argued here, and not proved in Lean. Let κ be the class of the finite numbers and Q the relation of identity. Let R⃗'n be the class of 2n and 2n +
1, let P⃗'0 be R⃗'0, and let P⃗'(n + 1) be R⃗'n. Then P⃗''κ = R⃗''κ, and all of the hypothesis holds but for the factor on P. A P-selection may
take 0 for the argument 0 and 1 for the argument 1. Its domain has two members of R⃗'0, and the domain of an R-selection has one, so that
D''P_Δ'κ is not D''R_Δ'κ. With P and R exchanged the factor on R fails. With a finite κ there is no such case.

<details><summary>Print and transcription differences in ✱82 to ✱85</summary>

- **The print** (pp. 524–560), each of the 186 numbered items and each Dem. read on the 1910 scan. Beside the six statements above and the
  two lines of ✱85·72, two lines of the Dem.s are not as is wanted. We found no published erratum for them:
  - ✱82·43 (p. 529), Dem., line (2): the sign | before (λ ↿ Q̆)''P_Δ'λ is missing. The space for it is there. The scan of the second edition
    has the same gap (p. 506).
  - ✱83·74 (p. 539), Dem., the line before line (2): "μ, ν ∈ ∈_Δ'κ" for "μ, ν ∈ D''∈_Δ'κ", as the second edition has it (p. 515).

  The Dem. of ✱82·45 (p. 529) has ᗡ'R ⊂ D'Q for the use of ✱74·72, which asks for ᗡ'R ⊂ D'(Q ↾ λ). Both hold there.

  Two sentences of the summary of Section D are not true as they stand. The first (p. 502, and p. 480 of the second edition) says that
  D''P_Δ'κ = D''∈_Δ'P⃗''κ if P⃗''κ is a class of mutually exclusive classes. ✱85·1 has the condition that is needed, P ↾ κ ∈ Cls → 1. If
  two terms of κ have the same referents, P⃗''κ has one member for the two. The second (p. 504) says that D ↾ P_Δ'κ is a one-one
  relation when κ ∈ Cls² excl. That is true for P = ∈, of which ✱84·41 says it.
- **The Dem.s** of the four chapters were read once more for a line that is false and for a hypothesis that is needed and not printed, by
  an AI model, as for ✱72 to ✱74. None was found beside those named here. The lines were not tried by a program. In the scan of the
  second edition the places named here were read, and the other formulas of these chapters have not been compared with it.
- **The transcription** differs from the print in these places, and the statements here follow the print:
  - ✱82: the Dem. of ✱82·21 has no ✱ before 35·441, and the paragraph before ✱82·4 has ✱83·43 for ✱82·43.
  - ✱83: in ✱83·8 a dot too many after ⊂; in the summary a ✱ too many before ·58; line (3) of ✱83·42 has no ι before the inverted
    commas; in the Dem. of ✱83·52 a pair of curly brackets does not show; ✱83·74 has u for ν in two lines; and after ✱83·904 it has
    "leads" for "lead".
  - ✱84: "Cls² excl" for "Cls ex² excl" in ✱84·03, ✱84·13, ✱84·131 to ✱84·135, ✱84·35, ✱84·5 (with its Dem. and, twice, the remark after it) and
    ✱84·52.
  - ✱85: s̆ for ṡ in the summary (✱85·53, ✱85·61) and through ✱85·81; an inverted comma lost after ṡ in ✱85·245 and ✱85·33; a pair of curly
    brackets that does not show in line (5) of ✱85·22 and in two lines of ✱85·81; ⊃ before ⊢ in line (4) of ✱85·31; a bracket too many
    in line (3) of ✱85·45; ✱85·51 without its last x; and in the Dem. of ✱85·81 ∃! for E!, twice, ↾ for ⪽, and M̆ for M̂.

  Awaiting a human check.

</details>

In ✱88 and ✱90 to ✱92 no formula is corrected. In ✱88·33 to ✱88·39 the two halves of the equivalence are stated apart, each with the types that it
needs. In ✱93 to ✱97 we count thirteen corrections of statements. Eleven of those thirteen statements, as we read them, are false as printed. ✱93·31
has no meaning, and the hypothesis of ✱95·46 cannot be met. Four further statements, ✱95·47, ✱95·471, ✱95·51 and ✱95·511, inherit the corrected
hypothesis of ✱95·46. The second edition (1925) corrects twelve of the thirteen, and strikes the other one out. Linsky (2011, p. 26) lists the changes
of ✱95·37, ✱95·411 (under ✱95·41), ✱95·42, ✱95·43, ✱95·46, ✱95·62 and ✱97·402, and the striking out, among Boskovitz's suggestions, and those of
✱93·132 and ✱93·31 among other differences of the two editions (p. 28). In the authors' lists of errata we found no entry for any of the thirteen.

| Proposition | The 1910 print | Stated here | Second edition | The printed form refuted |
|---|---|---|---|---|
| ✱93·132 (p. 611) | min⃗_P'ᗡ'T is ᗡ'T − ᗡ'(T \| P) | with the factor C'P | corrected, p. 582 | `check_star93_132_as_printed` |
| ✱93·31 (p. 613) | min⃗_P'(T \| P) | min⃗_P'ᗡ'(T \| P) | corrected, p. 585 | none: min⃗_P' asks for a class |
| ✱95·37 (p. 631) | no condition ∃̇!R | with ∃̇!R | corrected, p. 600 | `check_star95_37_as_printed` |
| ✱95·411 (p. 632) | Hp ✱95·41 only | with D'R ⊂ C'P and ᗡ'R ⊂ C'Q | corrected, p. 601 | `check_star95_411_as_printed` |
| ✱95·42 (p. 632) | Hp ✱95·41 | Hp ✱95·411 | corrected, p. 601 | `check_star95_42_to_45_as_printed` |
| ✱95·43 (p. 632) | Hp ✱95·41 . Hp ✱95·382 | Hp ✱95·411 . Hp ✱95·382 | corrected, p. 602 | `check_star95_42_to_45_as_printed` |
| ✱95·431, ✱95·44, ✱95·45 | Hp ✱95·43 as printed | Hp ✱95·43 as mended | corrected with ✱95·43 | `check_star95_42_to_45_as_printed` |
| ✱95·46 (p. 633), and by "Hp ✱95·46" ✱95·47, ✱95·471, ✱95·51, ✱95·511 | B⃗'Q̆ | B⃗'Q | corrected, p. 603 | none: with B⃗'Q̆ the hypothesis is never met |
| ✱95·62 (p. 635) | gen'P | gen'P̆ | corrected, p. 605 | `check_star95_62_as_printed` |
| the second after ✱96·492 (p. 652) | (I_R'x) ↿ R_po | (I_R'x) ↿ I | struck out, p. 621 | `check_star96_492_b_as_printed` |
| ✱97·402 (p. 662) | no condition x ∈ D'R | with x ∈ D'R | corrected, p. 631 | `check_star97_402_as_printed` |

- **✱93·132.** For P = Λ̇ and T = I the left side is null and the right side is V.
- **✱95·37.** For R = Λ̇ the products S | R | T and S' | R | T' are both null, whatever S and S' are.
- **✱95·411.** For P = Q = Λ̇ the member R of (P ✱ Q)'R would be Λ̇.
- **✱95·42, ✱95·43, ✱95·431, ✱95·44, ✱95·45 and ✱95·62.** These fail only where some type is infinite, which PM does not assert. In a finite type D'P
  ⊂ ᗡ'P and P ∈ Cls → 1 make D'P and ᗡ'P one, so that B⃗'P̆ is null. The two check theorems say: if there is a relation P in Cls → 1 (for ✱95·62, in 1
  → 1) with D'P ⊂ ᗡ'P and a member of B⃗'P̆, the printed forms are false. The first asks also for two different things of the type of Q, such as Λ and
  V, and for its letters to be given. The relation of n + 1 to n among the finite numbers is such a P. That there is one is not proved here.
- **The second proposition after ✱96·492.** It fails for a cycle of two terms. The mended form is ours. The summary of ✱96 has it as a
  formula, for the terms from the junction on (p. 637).
- **✱97·402.** It fails for every x outside D'R, as for R = Λ̇.

146 of the 522 have a premise that PM does not print ([above](#conditions-that-pm-does-not-print)). ✱92·144 to ✱92·147 hold without the first factor
of their hypotheses, which the second edition drops (p. 575), and ✱92·13 and ✱92·131 hold for every T, not only for T ∈ Potid'R
(`check_star92_144_without_factor` and the five like it).

<details><summary>Print and transcription differences in ✱88 and ✱90 to ✱97</summary>

- **The print** (pp. 561–568 and 576–666), each numbered item and each Dem. read on the 1910 scan. The table lists seven demonstrations with a false
  line, as we read them, beside those of the propositions that are false. Six enter the count at the head of this section. Line (2) of ✱96·33 needs
  only "Hp". Line (5) of ✱95·7 is true when it has a meaning, but does not give what the Dem. needs, that two other classes have no common member.

  | Place | Printed | Wanted | Corrected | Refuted |
  |---|---|---|---|---|
  | ✱91·33 (1), p. 592 | Potid'P | Potid'R | by the authors' errata | `check_star91_33_line_1` |
  | ✱93·36, from the third line on, p. 614 | R | P | by the authors' errata | the last link, `check_star93_36_last_link`; and the first and last member are not equivalent, `check_star93_36_last_line` |
  | ✱95·21 (2), p. 628 | S' \| R \| Q' | S' \| R \| T' | by the authors' errata | `check_star95_21_line_2` |
  | ✱95·302 (1), p. 629, and so ✱95·303 | T ∈ Potid'Q . ⊃ . ᗡ'(R \| T) ⊂ ᗡ'Q | Hp . ⊃ : T ∈ Potid'Q . ⊃ . ᗡ'(R \| T) ⊂ D'Q | not in 1925 | `check_star95_302_line_1`, under Hp |
  | ✱95·7 (4), p. 636 | ᗡ'S − ᗡ'R | D'S − ᗡ'R | in 1925, p. 606 | `check_star95_7_line_4` |
  | ✱96·33 (2), p. 645 | no Hp | Hp | not in 1925, p. 614 | not in Lean: R = x ↓ y |
  | ✱97·231 (1), p. 659 | a real x | (x) | not in 1925, p. 627 | `check_star97_231_line_1` |

  Next, slips of a sign, and then wrong references. A reference in the second table does not give the step, but the line is true.

  | Place | Printed | Wanted | Second edition |
  |---|---|---|---|
  | ✱91·242 (2), p. 590 | R_ts'P, once | R⃗_ts'P | corrected, p. 562 |
  | ✱91·521 (5), p. 596 | S \| R ∈ μ | R \| S ∈ μ | corrected, p. 568 |
  | ✱92·32 (4), p. 606 | ∪, once | ⊍ | corrected, p. 577 |
  | ✱96·31, p. 644 | the number ✱95·31 | ✱96·31 | corrected, p. 614 |
  | before ✱97·3, p. 660 | D''R⃖_✱''B⃗'R | D''∈_Δ'R⃖_✱''B⃗'R | corrected, p. 628 |
  | ✱97·58, last two formulas, p. 666 | R⃡_✱''s'gen'R | s'R⃡_✱''s'gen'R | corrected, p. 634 |

  | Place | Reference printed | Wanted | Second edition |
  |---|---|---|---|
  | ✱90·17 (2), p. 580 | R⃖'x for μ | R⃖_✱'x | as in 1910, p. 553 |
  | ✱91·31, p. 592 | ✱91·301 | ✱91·302 | as in 1910, p. 564 |
  | ✱91·43, p. 593 | ✱43·101 | ✱43·1 | corrected, p. 566 |
  | ✱91·73 (2), p. 599 | ✱91·504 | ✱91·27 | corrected, p. 571 |
  | ✱92·14, p. 603, and ✱97·5, p. 665 | ✱91·171 | ✱91·373 | as in 1910, pp. 574, 633 |
  | ✱92·144 (4), p. 603 | ✱23·42 | ✱22·42 | as in 1910, p. 575 |
  | ✱94·2 (3), p. 620, and ✱94·201, p. 621 | the substitutions under ✱91·171 use S, or P, in two senses | one sense | as in 1910, pp. 591, 592 |
  | ✱95·1, p. 627 | ✱90·111 | ✱90·11 | corrected, p. 597 |
  | ✱95·47 (1), p. 633 | ✱91·45 | ✱91·46 | corrected, p. 603 |
  | ✱96·131, p. 641 | ✱96·112, which needs R⃖_✱'x ⊂ D'R | ✱96·13, ✱96·151 and ✱91·54 | as in 1910, p. 611 |
  | ✱96·474, p. 650, twice | ✱93·11 | ✱93·115 | as in 1910, p. 620 |
  | ✱97·37 (1), p. 662 | ✱92·14 | ✱92·142 | as in 1910, p. 630 |
  | ✱97·42 (1), p. 663 | ✱37·6 | ✱71·401 with ✱92·101 | as in 1910, p. 631 |

  The sentence of the summary of ✱94 that introduces ✱94·4 to ✱94·54 (p. 617) has p'ᗡ''(R | S) and p'ᗡ''(S | R), without the Pot' that the
  formulas after it have. Three sentences of the summaries are not true as they stand, in both editions. The summary of ✱96 (p. 637) says that
  (R⃖_✱'x) ↿ R_✱ is {(R⃖_✱'x) ↿ R}_✱. That needs x ∈ D'R, as ✱96·131 has it. What it says of the junction y needs ∼(yR_✱z) in the first of its
  two parts. And the summary of ✱97 (p. 655) has gen'R in two places for the gen'R − ι'Λ of ✱97·47.
- **The Dem.s** of the nine chapters were read for a line that is false and for a hypothesis that is needed and not printed, on the page images, by an
  AI model, as for ✱82 to ✱85. None was found beside those named here. The lines were not tried by a program.
- **The transcription** differs from the print in these places, and the statements here follow the print:
  - ✱88: "Cls² excl" for "Cls ex² excl" in ✱88·3 to ✱88·35, a last line too many after the Dem.s of ✱88·12 and ✱88·14, and
    Λ ∈ κ for Λ ∼∈ κ in ✱88·37 where the summary quotes it (p. 562), which turns the proposition round.
  - ✱91: in ✱91·6 line (2) has lost an S; in the Dem. of ✱91·271 ✱91·17 stands for ✱91·171. The transcription applies
    the authors' corrections at ✱91·33 (1) and ✱95·21 (2). At ✱93·36 it changes R to P, but not in xR_✱y.
  - ✱92: P | Q ∈ Potid'R for P, Q ∈ Potid'R in ✱92·191.
  - ✱93: ✱93·12 and ✱93·2 have the numbers ✱92·12 and ✱92·2; the Dem. of ✱93·27 has lost a ∼; ✱93·4 has p for P six times.
  - ✱94: T for T' in lines (2) and (3) of the Dem. of ✱94·12, and in the summary D'S for D'R.
  - ✱96: line (3) of ✱96·25 has lost a ∼, and line (2) of ✱96·51 has one too many; the summary has ∪ for ∩, ⊃ for ⊂ and "po" for Λ, once each.
  - ✱97: "Cls² excl" for "Cls ex² excl" in ✱97·16, a ∼ too many in ✱97·41, and Potid for Pot in ✱97·43.

  Signs of assertion lost or doubled, brackets that do not show, and wrong references of the transcription are left out here.

  Awaiting a human check.

</details>

## Found in the text by comparison, not by a proof

The points below were not found by a proof. ✱35·89 and ✱81·23 are formalized here, and the points on them are
also among the notes on ✱35 and ✱81 above. They came out of comparing the Gutenberg transcription (#78050)
with Linsky's list of changes made in the second edition (B. Linsky, *The Evolution of Principia Mathematica*,
2011, p. 28; he credits the comparison of the editions to Shaheen Islam, n. 18), and reading each place in the
1910 print. How this was checked: an AI model read each place on the page images of the Wikimedia Commons scan
"Russell, Whitehead - Principia Mathematica, vol. I, 1910.djvu" (DjVu page = printed page + 22), and the
corrections on the page image of the Vol II errata described at ✱23·81 above (DjVu page 14 of the Vol II
scan). The Vol I scan is of one copy, from the University of Michigan library (title page 1910), in which a
reader has written by hand (on p. 14, "states" is struck through); the readings below are of the print, not of
the handwriting. The second edition's readings of ✱35·89 and ✱81·23 are as Linsky gives them, and were also
read in a scan (1925, pp. 275 and 499).

- **✱35·89** (p. 289, DjVu page 311), the enunciation. The 1910 print has
  `⊢ : ∃ ! β . ⊃ . (α ↑ β) | (β ↑ γ) = (β ↑ γ) : ∼∃ ! β . ⊃ . (α ↑ β) | (β ↑ γ) = Λ̇`. The transcription
  has `= (α ↑ γ)` for `= (β ↑ γ)`, the reading Linsky gives for the second edition. Here the transcription
  applies a published correction. The "Additional Errata to Volume I" in Vol II, p. [viii], read: p. 289,
  1st line, *for* "= β ↑ γ" *read* "= α ↑ γ." The corrected form is the one the Dem. proves: its line (1)
  ends `x(α ↑ γ)z`. `data/vol1.jsonl` takes the enunciation from the transcription, so it has `(α ↑ γ)`.
- **✱35·89**, the last line of the Dem. The print has `∼(∃ ! β) . ⊃ : ∼[x {(α ↑ β) | (β ↑ γ)} z]`; the
  transcription has `∼∃!β`, without the brackets. Neither the Errata page bound into Vol I (DjVu page 15) nor
  the Vol II list has an entry for p. 289's Dem. (Vol III, p. x, has one further erratum to Vol I, for p.
  574), and Linsky's list on p. 28 gives no change to this line, so this is a difference of the transcription
  from the print. The enunciation on the same page prints the same hypothesis without brackets, `∼∃ ! β`.
  Landini (2013, p. 14 of the article) points out the brackets as a typo in the proof, and finds them of no
  effect on the scope. The second edition has them too (1925, p. 275).
- **✱81·23** (p. 522, DjVu page 544). The 1910 print has `ι'R⃗'y`, with an arrow over R, both in the
  enunciation (`… ⊃ . D'R − P⃗'y = D'R − ι'R⃗'y`) and in line (2) of the Dem. The Vol II list corrects both:
  p. 522, in ✱81·23, enunciation and 2nd line of *Dem.*, *for* "R⃗" *read* "R." The transcription applies
  the correction in line (2), `ι'R'y`, but not in the enunciation, which keeps `ι'R⃗'y`, although its
  Transcriber's Note says "All items in the Errata, from all three volumes, have been added and corrected
  accordingly." Linsky gives `ι'R'y` in both places as the second edition's reading. `data/vol1.jsonl` takes
  the enunciation from the transcription, so it has the uncorrected `ι'R⃗'y`.
