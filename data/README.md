# Data

| File | What it is | Made by |
|---|---|---|
| `vol1.jsonl` | PM Vol I parsed from Project Gutenberg eBook #78050: one record for each distinct label the parser keeps, 3,449 in all | `scripts/parse_vol1.py` |
| `vol1_items.json` | Vol I's 3,454 numbered items with range, chapter, page and category: the denominators | `scripts/vol1_items.py` |
| `vol2_labels.json` | the distinct ✱100–✱234 labels printed in bold in Project Gutenberg eBook #78255 (Vol II): an upper bound | `scripts/progress.py --vol2-html` |
| `replay_ledger.json` | ✱2–✱5, first ledger: all 188 propositions | by hand, with the proofs |
| `replay2_ledger.json` | ✱2–✱5, second ledger: the 85 proofs of `PM/Replay2.lean` | by hand, with the proofs |
| `star11_ledger.json`, `star12_ledger.json`, `star13_ledger.json`, `star14_ledger.json`, `star20_ledger.json`, `star21_ledger.json`, `star22_ledger.json`, `star23_ledger.json`, `star24_ledger.json`, `star25_ledger.json`, `star30_ledger.json`, `star31_ledger.json`, `star32_ledger.json`, `star33_ledger.json`, `star34_ledger.json`, `star35_ledger.json`, `star36_ledger.json`, `star37_ledger.json`, `star38_ledger.json`, `star40_ledger.json`, `star41_ledger.json`, `star42_ledger.json`, `star43_ledger.json`, `star50_ledger.json`, `star51_ledger.json`, `star52_ledger.json`, `star53_ledger.json`, `star54_ledger.json`, `star55_ledger.json`, `star56_ledger.json`, `star60_ledger.json`, `star61_ledger.json`, `star62_ledger.json`, `star70_ledger.json`, `star71_ledger.json`, `star72_ledger.json`, `star73_ledger.json`, `star74_ledger.json`, `star80_ledger.json`, `star81_ledger.json`, `star82_ledger.json`, `star83_ledger.json`, `star84_ledger.json`, `star85_ledger.json`, `star88_ledger.json`, `star90_ledger.json`, `star91_ledger.json`, `star92_ledger.json`, `star93_ledger.json`, `star94_ledger.json`, `star95_ledger.json`, `star96_ledger.json`, `star97_ledger.json` | one row per numbered proposition, primitive proposition or rule formalized in that chapter (definitions have no row) | by hand, with the proofs |
| `progress.json` | the progress record at one commit, which it names: Vol I by range and chapter (with, per chapter, whether it is counted by ✱10's method and where it is formalized by its own method), Vols II and III, the milestones in PM's text, the checks' unit, what the standing checks cover, counted from the files they read, and ✱9 by its own method (not counted in the tables: what each reading derives, from `star9f_ledger.json` and docs/STAR9_READINGS.md: `derived` and `not_derived` refer to proofs along PM's lines, `derived_without_rule` counts numbered ✱9 propositions with at least one proof that uses no exchange rule); nothing is entered by hand ([docs/PROGRESS.md](../docs/PROGRESS.md)) | `scripts/progress.py --update` (`--check` fails if it is not what git gives) |
| `progress_history.json` | Vol I's progress at each dated release of `CHANGELOG.md`, measured from git at a commit chosen by rule and then stored and kept, or the reason a release cannot be measured; with a `"renamed"` table of release headings corrected after they were stored ([docs/HISTORY.md](../docs/HISTORY.md)) | `scripts/progress.py --update` (the same check) |
| `roadmap.json` | the roadmap: groups, subgroups and tasks, each with status, size, dependencies, order, prior work and the rows of `docs/PM_CLAIMS.md` it checks, and the repositories whose source the prior work was read in, each at a full commit; and the plans for checks listed on another repository's board (`tracked_elsewhere`: what the board has, its address, and what this repository has done of them); the companion repositories (`companions`), whose line on the README is generated from it ([docs/ROADMAP.md](../docs/ROADMAP.md)) | by hand; drawn and listed by `scripts/roadmap_chart.py`, its milestones drawn by `scripts/render.py` |
| `star9f_ledger.json` | ✱9 by its own method (PM/Found9): one row per ✱9 number, and for ✱10·01 (for an elementary φ), ✱10·1, ✱10·11 and ✱10·12 (for an elementary p), proved by ✱9's method ([docs/STAR9_FOUNDATION.md](../docs/STAR9_FOUNDATION.md)) | by hand, with the proofs |
| `export_names.json` | the export name of every PM proposition the repository states (✱30–✱97 excepted, which have none yet), with its PM number, PM's name, slot, reading, the digests of its statement and of the definitions it uses, a descriptor for titles and search, and its source ([docs/NAMING.md](../docs/NAMING.md)) | `scripts/export_names.py` |
| `export_names.lock` | export names that have been released, each with its Lean declaration, reading and digests; rows are only added; the 196 names of release 1.0.0 (✱1–✱5 and three results about the system), whose Merkle root `scripts/export_names.py --root` prints ([docs/VERSIONING.md](../docs/VERSIONING.md)) | `scripts/export_names.py --write-lock --chapters 1-5`, at a release |
| `significance_remarks.json` | for the table of [docs/SIGNIFICANCE_63_65.md](../docs/SIGNIFICANCE_63_65.md): what PM prints about the types in a proposition or definition of ✱63 to ✱65, with the page | by hand |
| `statements.tsv` | the name, kind, digest and signature of every theorem written in the source of the built libraries, and of the definitions their statements use, sorted by name; some definitions are written out in the theorems, or compared on the line of their type, instead ([docs/VERIFICATION.md](../docs/VERIFICATION.md#the-list-of-statements)) | `scripts/statement_list.py` |
| `reducibility_map.json` | for each numbered proposition of ✱12–✱25 whose proof uses ✱12·1 or ✱12·11, what is known of it without them, by reading of its letters and with and without comprehension (`L1`, `L0`: any order; `P1`, `P0`: predicative): `N` needed, `S` spared, `M` needed with comprehension for matrices and spared with it for every written formula, with the structure or the kind of proof (`how`); for those needed at a letter, what holds when written formulas replace the letters (`W`; `D` where the answer is another if F!(φ!ẑ, x) is not counted a predicative function of x), with the values at which it fails (`at`) and the reading for which it is shown, if not both (`reading`); and `E` for those proved equivalent to the axiom ([docs/REDUCIBILITY_MAP.md](../docs/REDUCIBILITY_MAP.md)) | `scripts/reducibility_map/reducibility_map.py --update` |
| `reducibility_map_relations.json` | the same for each numbered proposition of ✱30–✱38 whose proof uses ✱12·1 or ✱12·11, for any function (`L`) or a predicative one (`P`) in place of each letter, with no comprehension (`0`) or with that of the first, the second or the third reading on [docs/REDUCIBILITY_MAP_RELATIONS.md](../docs/REDUCIBILITY_MAP_RELATIONS.md) (`1`, `2`, `3`); `C1` and `C2` are for a predicative one on the first and the second reading where classes and relations of individuals may be arguments, the page's second count: `N` fails, `S` is a theorem, `O` no result recorded; `how` names the bound and the structure (`functions`, `individuals`, `variables`, which the page marks (f), (x) and (e), `orders`, for ✱38·3 under `K`, or one of those of `reducibility_map.json`) or the kind of proof, `at` the values of the letters at which it fails, `K` what fails on the third reading where a class or a function stands for an individual, `W` what stands for a letter where it fails at a written formula, and `with` the labels `N` of the three readings that become `S` if statements about classes are granted besides as functions of individuals only (`statements`, or already for F!{x̂(xRy)} and F!{ŷ(xRy)}: `contexts`) | `scripts/reducibility_map/relations_map.py --update` |
| `second_statement.tsv` | for each numbered proposition of ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62 and ✱70–✱73, how our statement compares with the one that another AI model wrote: `verdict` (`same`; `equivalent`; `ours wider`; `check`, the same as a check theorem beside the numbered one; `check, term`, the same but for a term that shows that there is something of a type; `different`), `by` (what joins the two), the Lean `theorem` compared, and, where ours was found to say less than the page and was widened, in what (`widened`) ([docs/VERIFICATION.md](../docs/VERIFICATION.md#the-statements-written-twice)) | by hand; `scripts/second_statement.py --check` compares each row again |
| `reducibility_map_40_to_81.json` | for each of the 1,168 numbered propositions of ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80 and ✱81, with individuals for PM's terms and predicative letters: `P3`, on the third reading of [docs/REDUCIBILITY_MAP_RELATIONS.md](../docs/REDUCIBILITY_MAP_RELATIONS.md), `S` a theorem, `N` not one, `A` not one on p. 57's clause with functions of one and two arguments, and turning on that number (28 of ✱73), with the theorem that says so (`by`); `P1` and `P2`, the first and the second reading, where they are proved; `identity`, `S` if it is shown to be a theorem where identity between individuals is granted; `I`, whether identity as a relation occurs in it when the definitions are written out; `from`, theorems by which it follows from something granted besides; `back`, theorems by which it gives something back (`gives`; `not X`, that X is excluded), with what each supposes besides (`if`), unless a theorem (`PM/WithoutRed/SomeLetters.lean`) says that there is such a letter; `if` and `gives` are tags, and the theorem named in `by` has the exact hypotheses and the conclusion; in `P1`, `P2` and `P3` of a refutation `bound`, what is asked of a system; `letter`, `predicative` where the library's theorem is for any function φ and this for a predicative one ([docs/REDUCIBILITY_MAP_40_TO_81.md](../docs/REDUCIBILITY_MAP_40_TO_81.md)) | `scripts/reducibility_map/map_40_to_81.py --update` |
| `naming/vocabulary.json` | the closed list of words descriptors may use, and the word for each Lean connective | by hand |
| `naming/readings.json` | the closed list of reading words (A `printed`, C `russell`, L `landini`, B `convention`, P `prenex`) | by hand |
| `naming/readings.lock` | the reading words and meanings released, which never change; empty, since release 1.0.0 uses no reading | `scripts/export_names.py --write-lock`, at a release |
| `naming/slots.json` | which items take the `_rule` slot besides Vol I's rules in words: the primitive propositions PM states as rules | by hand |
| `naming/counterparts.json` | the 68 exact Lean and Mathlib counterparts of ✱1–✱5, each with its declaration, signature, the instantiation of its variables, statement, file and line at a pinned commit, whether it is classical or has an equivalence reversed, and how it is checked: the 54 of Lean's core by Lean (`Checks/Counterparts.lean`), the 14 of Mathlib by Lean against the pinned Mathlib (`Checks/MathlibCounterparts/`, run by hand with `scripts/release_check.sh`) and from their source (metadata, not names) | by hand, from an external review |
| `naming/definition_bundles.json` | the names of the definition bundles an export uploads (`PM_core_<words>`), one per source module, with what each holds ([docs/NAMING.md](../docs/NAMING.md)) | by hand |
| `pm_mm_roots.txt` | the subject of `metamath/pm.mm`: the 195 Lean theorems of the first subject of proof-checking-across-foundations, of which 193 are exported ([docs/PM_MM.md](../docs/PM_MM.md)) | by hand, copied from that project |
| `pm_mm_ramified_roots.txt` | the subject of a Metamath export of ✱9–✱13·101 with reducibility: the 119 numbered propositions of ✱9–✱11 proved by ✱10's method, ✱12·1, ✱12·11, ✱13·1 and ✱13·101, which `scripts/pm_mm/RamifiedSubject.lean` reads | by hand |
| `pm_mm_ramified_syntax.txt` | the 40 statements of `metamath/pm-ramified.mm` that build formulas and terms, and the 41 of `metamath/pm-ramified-compr.mm`, which has `Lowest p` besides: sort, signs, variables and their sorts; `scripts/pm_mm/pm_ramified.py` and `scripts/pm_mm/ramified_compr.py` compare the files with it | by hand, apart from the generators |
| `pm_mm_sources.json` | PM's words for the items of pm.mm that PM states in words (✱1·1, ✱1·11, ✱1·7, ✱1·71, the paragraph on Df), which `vol1.jsonl` does not hold (its parser keeps only formulas: its statement of ✱1·1 is `p`), and the notes on ✱1·1 and ✱1·4 | `scripts/pm_mm/pm_mm.py sources --html HTML`, notes by hand |
| `pm_mm_index.json` | every `$a` and `$p` of `metamath/pm.mm`: PM number and page, Lean name and line, statement, the axioms, definitions and scaffolding it rests on; the roots not exported and why; the commit the sources were taken from; for `metamath/pm.mm` and `metamath/pm-unfolded.mm`, the sha256 and the `$a` statements by class | `scripts/pm_mm/pm_mm.py` |
| `naming/pm_names.json` | PM's "Alphabetical list of propositions referred to by names" (Vol I front matter, Gutenberg eBook #78050) | `scripts/export_names.py --pm-names` |
| `changes.tsv` | dated changes of export names: a statement superseded by `name_vN` ([docs/VERSIONING.md](../docs/VERSIONING.md)); header only until the first change | by hand, with the change |
| `fidelity_counts.py` | the three fidelity counts per chapter, and consistency checks on the ledgers | — |

The meaning of the labels is in [docs/FIDELITY.md](../docs/FIDELITY.md); how the progress tables use these
files is in [docs/PROGRESS.md](../docs/PROGRESS.md).

## Sources and provenance

`vol1.jsonl`, `vol1_items.json` and `vol2_labels.json` are derived from the HTML editions of Project
Gutenberg eBooks #78050 (*Principia Mathematica*, Vol. I, release date February 26, 2026) and #78255 (Vol. II, <!-- source-date -->
March 20, 2026). These are transcriptions of the 1910 and 1912 printings, prepared by Distributed Proofreaders <!-- source-date -->
volunteers. The derived files reproduce the ebook's statements and proof lines (its LaTeX), its page markers and its labels. They do not reproduce the ebook's front or back
matter, except that `naming/pm_names.json` reproduces Vol I's list of propositions referred to by names (each
name, number and formula).

The ebooks and the 1910–1913 books are in the public domain in the USA. Terms elsewhere may differ: in some
countries copyright runs for a fixed period after an author's death, and for a joint work from the death of
the last surviving author (in the UK, 70 years from the end of that year); Whitehead died in 1947 and Russell
in 1970. If you are outside the USA, check the laws of your country before using these files. The HTML files themselves are not in this repository; see
[scripts/README.md](../scripts/README.md) for where to get them and how to regenerate everything from them.

`vol1.jsonl` records, one JSON object per line, sorted by the chapter in the label and then by position in the HTML:

| Field | Meaning |
|---|---|
| `id` | label, `*N.M` (PM's ✱N·M) |
| `chapter`, `page` | chapter number; page of the 1910 print, from the ebook's page markers |
| `statement` | the statement's LaTeX, as in the ebook, without a trailing bracketed hint |
| `inline_hint` | the bracketed hint printed after the statement, or `null` |
| `has_dem`, `proof` | whether a *Dem.* follows; its lines as `{hint, formula, label}` |
| `is_def`, `is_pp` | flagged as a definition (Df) or primitive proposition (Pp) by the parser |
| `pos`, `occurrences` | offset of the label in the HTML; how many times the label occurs (the record kept is the one with a proof, hint or flag) |

`vol1.jsonl` is what the parser makes of the transcription, uncorrected. For eight items it goes wrong at the label:

| Item | Its label | In `vol1.jsonl` |
|---|---|---|
| ✱24·51 (p. 239) | `*24*51` in the transcription | no row; its Dem. is in the row of ✱24·5 |
| ✱40·81 (p. 330) | not in bold in the transcription | no row; its Dem. is in the row of ✱40·8 |
| ✱71·341 (p. 455) | not in bold in the transcription | no row |
| ✱93·12 (p. 610) | `*92·12` in the transcription | in the row of ✱92·12, whose own statement (p. 602) is lost |
| ✱93·2 (p. 611) | `*92·2` in the transcription | in a row for ✱92·2, a number that PM does not have |
| ✱96·31 (p. 644) | ✱95·31 in the 1910 print, and so in the transcription | in the row of ✱95·31, whose own statement (p. 630) is lost |
| ✱72·32 (p. 468) | `*72*32` in the transcription | the quotation in ✱72's summary (p. 462); its Dem. is in the row of ✱72·312 |
| ✱52·46 (p. 366) | `52·46`, without the asterisk, in the 1910 print and in the transcription | the quotation in ✱52's summary (p. 364); its Dem. is in the row of ✱52·45 |

That ✱95·31 on p. 644 stands for ✱96·31 is seen from its place, between ✱96·303 and ✱96·311, and from the Dem. of ✱96·32,
which cites it (✱96·301·31 there is ✱96·301 and ✱96·31).

`vol1_items.json` has each of these items once, in its place and with its page, and has no ✱92·2. It corrects the
pages of 34 more items: 19 that are the last on their page, where the transcription puts the mark for the next page
before them, and 15 on p. 374 and p. 487, for which it has no mark (`scripts/vol1_items.py` lists them). It puts each
item in one category: `assertion`, `Df`, `Pp` or `rule/prose` (a rule stated in words that is neither Df nor Pp, ✱1–✱14 only).
For four items the category does not follow from the parser's record: PM marks ✱1·11 and ✱11·07 Pp, derives ✱3·03, a
rule stated in words, and heads ✱9·131 "Definition".
Counts: 3,235 assertions, 187 Df, 19 Pp, 13 rules in words. These counts are "from the Gutenberg text with a
few corrections" in [docs/FORMALIZATION_COMPARISON.md](../docs/FORMALIZATION_COMPARISON.md).

`vol2_labels.json` has 3,901 rows `{chapter, number, page}`: each distinct label in bold, with the page of
its first bold occurrence. Combined labels such as ✱106·4·41·411 count once per number. 3,898 are in
✱100–✱234; the other 3 (✱21·411, ✱55·61, ✱73·63) are references back to Vol I. A label repeated in a
quotation counts once. Definitions are included, and the list has not been checked item by item, so it is
an upper bound on Vol II's assertions, not a count of them.

## The ledgers

There are two schemas.

**`replay_ledger.json`** (188 rows, one per ✱2–✱5 proposition):

| Field | Meaning |
|---|---|
| `id` | `*N.M` |
| `tag` | result of the replay search, or of a later rewrite after PM's lines: `FAITHFUL`, a proof from the propositions PM cites alone (and the steps in `tacit`); `REPAIRED`, one that needs those in `extra`, which PM does not cite; `UNRESOLVED`, none found |
| `in_lean` | whether that replay is a theorem of `PM/Replay.lean` (absent for `UNRESOLVED`) |
| `pm_cites` | for the proofs of `PM/Replay.lean`: PM's citations as PM prints them, a number or a name (`Transp`). Definitions, ✱1·1, ✱1·11 and ✱3·03 are left out |
| `analogue`, `hint` | for ✱2·37 and ✱2·38, whose proofs PM calls exactly analogous to an earlier one: that proposition, whose citations `pm_cites` has, and the bracketed hint that PM prints besides |
| `cited` | the same as numbers. PM gives three names, Syll, Transp and Simp, to several propositions each; where PM cites by such a name, all of them that come before the proposition are here |
| `cited_used`, `cited_unused` | for the proofs of `PM/Replay.lean`: PM's citations that the proof uses, and does not use, in the sense that [docs/FIDELITY.md](../docs/FIDELITY.md#the-labels) gives. Of a name with several propositions, those not used are in neither list if one is used |
| `extra` | propositions used that PM does not cite, without a reason for each |
| `note` | what a proof writes out in place of a citation (✱2·36, ✱5·14); a citation that stands just before PM's demonstration and not in it (✱2·31) |
| `tacit` | for a proof rewritten after PM's lines: the steps PM leaves tacit that it uses (`Syll`, `*3.03`), as in `replay2_ledger.json` |
| `uses_unresolved`, `repair_src` | bookkeeping of the search: cited propositions that were themselves unresolved, and where a repair came from |

Counts: 100 `FAITHFUL`, 45 `REPAIRED`, 43 `UNRESOLVED`. `in_lean` is true for 103 rows (94 `FAITHFUL`,
9 `REPAIRED`): the 103 theorems of `PM/Replay.lean`. 22 of the 94 were `REPAIRED` by the search and were
rewritten to follow PM's Dem. or hint (they have `tacit`, as has ✱2·4). Ten of the 103 leave out something that PM cites, and six of
the ten use nothing that PM cites (`cited_used` is empty).

**`replay2_ledger.json` and `star*_ledger.json`** (the second schema):

| Field | Meaning |
|---|---|
| `id` | `*N.M` |
| `page` | page of the 1910 print (`star*` only) |
| `category` | `assertion`, `rule/prose` or `primitive` (`star*` only); `type` in `star9f` for ✱9·131 and ✱9·6–✱9·63, on types and on which functions there are, which are not stated |
| `method` | how the Lean proof is built (`explicit`: a proof written out as a Lean term); in `star9f` also `primitive`, `not stated` (on types and significance; the note says what the syntax has built in) and `open` (not proved; the note says what is) |
| `pm_text` | what PM gives for the proof: `dem`, `hint`, `none` or `analogue`. For `analogue` PM omits the proof and refers to an earlier proof. The `note` names that proof, ours follows it, and `cited_used` and `cited_unused` have its citations, translated. [Which rows have `analogue`](#which-rows-have-analogue) |
| `pm_cites` | `replay2` only: PM's citations as PM prints them, as in the first schema |
| `cited_used`, `cited_unused` | PM's citations that the proof uses, and does not use |
| `extra_used` | propositions used that PM does not cite (not chain glue, not a step in `tacit`) |
| `tacit` | the steps PM leaves tacit throughout that the proof may use silently |
| `fidelity` | `pm-lines`, `pm-lines+extra` or `unchanged` ([docs/FIDELITY.md](../docs/FIDELITY.md)) |
| `reason`, `note` | why each extra is needed; other remarks. A `reason` ends with the helper lemmas that bring extras. From ✱38 on a lemma has the same description in every ledger, and the description names each condition of the lemma in a [standard phrase](#how-a-helper-lemma-is-described). The descriptions for a new ledger are taken from the earlier ledgers |
| `glue`, `glue_kind` | propositions used only for structural moves PM leaves unstated, and their kinds (`chain`, `order`, `under-exists`); ✱11, ✱13, ✱14, ✱20, ✱21, ✱22, ✱23, ✱24, ✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 (`star9f` has the fields too, empty in every row) |
| `scan_check` | the result of checking the 1910 print (3 rows of `replay2_ledger.json`) |

Rows per file: `replay2` 85; `star11` 55 (51 assertions, 4 rules); `star12` 2 (the primitive propositions
✱12·1, ✱12·11); `star13` 25; `star14` 47; `star20` 53 (51 assertions, 2 rules); `star21` 46 (44 assertions, 2
rules); `star22` 72; `star23` 72; `star24` 70; `star25` 70; `star30` 31; `star31` 25; `star32` 38;
`star33` 69; `star34` 53; `star35` 97; `star36` 23; `star37` 132; `star38` 13; `star40` 63; `star41` 43; `star42` 9; `star43` 37; `star50` 51; `star51` 51; `star52` 35; `star53` 53; `star54` 32; `star55` 79; `star56` 47; `star60` 47; `star61` 44; `star62` 28; `star70` 43; `star71` 139; `star72` 114; `star73` 74; `star74` 86; `star80` 75; `star81` 18; `star82` 32; `star83` 54; `star84` 50; `star85` 46; `star88` 43; `star90` 43; `star91` 113; `star92` 41; `star93` 57; `star94` 27; `star95` 58; `star96` 82; `star97` 51; `star9f` 43 (32 assertions,
6 primitive propositions, 5 rows on types). (`tests/test_data_readme.py` checks these counts against the files.) The 32
assertions of `star9f` are the 28 numbered ✱9 propositions and four of ✱10 (✱10·01 for an elementary φ, ✱10·12
for an elementary p), all proved under the working reading C, the definitions as printed with Russell's ✱8·13
carried over: 32 of 32 (also under L, our formalization of Landini's ✱9+; under the definitions as printed alone, ✱9·31 is derived
only by another route than PM's; the row says so, and [docs/STAR9_READINGS.md](../docs/STAR9_READINGS.md)
gives each reading). There is no ledger for ✱9–✱10 by ✱10's method, the one the rest of the repository builds
on; `star9f` is ✱9 by its own method.

### Which rows have `analogue`

The value is the maintainer's ruling 63.

<details><summary>The rows, by chapter</summary>

- all of ✱23, whose proofs are those of the analogous propositions of ✱22 (p. 226);
- all of ✱25, whose proofs "proceed precisely as in ✱24" (p. 241);
- the 14 rows of ✱21 where PM prints "Proof as in ✱20·…";
- ✱14·112 (as in ✱14·111), ✱20·702 (as in ✱20·701) and ✱34·351 (as in ✱34·35);
- ✱32·31 to ✱32·35, whose proofs PM's note after ✱32·35 calls similar to that of ✱32·3, as corrected;
- ✱33·31, ✱33·33, ✱33·351, ✱33·46 and ✱33·48 ("Proof as in ✱33·…");
- the 20 rows of ✱35 where PM names an earlier number of ✱35 ("Similar proof to", "Proof similar to that of" or "Proof as in" it);
- the nine rows of ✱37 with "Proof as in ✱37·…" and the five of ✱40 with "Proof as in ✱40·…";
- ✱41·1 to ✱41·27, whose proofs PM omits as "exactly analogous" to those of ✱40 (p. 331);
- the rows with "Proof as in" of ✱41 to ✱43 (ten), ✱50 (three), ✱53 (twelve), ✱55 (five), ✱56 (three) and ✱60 (one);
- 41 rows of ✱61, whose proofs PM omits as "exactly analogous to those in ✱60" (p. 412);
- ✱90·331, eight rows of ✱91, and ✱92·101, ✱92·102 and ✱92·111 ("Proof as in");
- twelve more of ✱92, whose proofs PM omits as "always exactly analogous" to those for R ∈ 1 → Cls (p. 602);
- the 16 rows of ✱94 to ✱97 with "Proof as in": ✱94·13, twelve of ✱95, ✱96·121, ✱96·122 and ✱97·501.

</details>

### How a helper lemma is described

From ✱38 on, the description of a helper lemma in a `reason` says what the lemma asks for, in these phrases.
`tests/test_ledger_helper_descriptions.py` reads the lemma's Lean statement and asks for the phrase of each condition that
it finds there. The letters are those of PM's proposition, or those that the description itself brings in.

| In the Lean statement | Phrase | Meaning |
|---|---|---|
| `QThm S (symGiven x)` | "when a predicative function gives x", "when predicative functions give x and y" | x is identical with what some φ! gives (✱12·1, ✱12·11). PM proves this of every class and relation (✱20·151, ✱21·151); of an arbitrary Lean function it is asked |
| `QThm S (imp H (symGiven x))` | "under Hp, which implies that a predicative function gives x" | the same under a hypothesis Hp, which the statement keeps |
| `Arg.app k φ`, for a letter of the lemma | "for a value of the apparent variable x", "at every value of the apparent variable x" | x is what φ! gives, and not only identical with it. These are the values over which PM's (x) and (∃x) run. "For any x" means any Lean function of the type, and "given" lies between the two |
| `∀ θ, QThm S (F (…) =ₖ G (…))`, or the same with ≡ | "if Fy and Gy agree at every value of the apparent variable y" | the two are identical, or equivalent, for those values only |
| `Kind.Ext` | "an extensional G", "G is extensional in x" | identical x have equivalent Gx |
| `KMap S F` | "F preserves identity" | identical x have identical Fx |
| `KFun S F` | "F preserves identity and each value of F is one that a predicative function gives" | the condition for the relation x̂ŷ(x = Fy) |
| `KRel S R F` | "R belongs to F"; "D belongs to x-hat{(∃y) . xRy} as a function of R", where F is named by its value | xRy ≡ x = Fy for values of the apparent variables, F being as in the row before. So R'y is Fy. It is not membership of a class |
| `KIs S Φ X` | "the known term X" of a description | (ιX)(ΦX) = X is proved |
| `Double S op` | "the condition on ♀ of *38" | x ♀ y exists, and identical x, and identical y, have identical x ♀ y |
| `symE`, `E‼` in a hypothesis | "E!R'y", "E!!R''β being asserted" | the description exists; "asserted" where the lemma asks for a proof of it, and not for it under Hp |
| `(y : V k.ty)`, y not in the statement | "proved for a given variable that its statement does not show" | the type must have an element |

A lemma with a hypothesis of another form is in the list `READ` of that test, once a reader has compared its description with
it. The test does not judge the rest of a description.

## Overlap, precedence and how to total

- **✱2–✱5.** `replay2_ledger.json`'s 85 rows are a subset of `replay_ledger.json`'s 188, not a further 85
  propositions. They are the proofs of `PM/Replay2.lean`, the rows whose `in_lean` is not true: 43
  `UNRESOLVED` in the first ledger, 36 `REPAIRED` and 6 `FAITHFUL` (found by the search but not put in
  `PM/Replay.lean`, for example because they use an unresolved proposition). **For these 85,
  `replay2_ledger.json` takes precedence.** For the other 103 (the proofs of `PM/Replay.lean`), use
  `replay_ledger.json`'s `tag`. So:
  - only PM's citations and the steps PM leaves tacit: 94 (`FAITHFUL`, in `PM/Replay.lean`) + 46 (`pm-lines`) = 140;
  - with extras: 9 (`REPAIRED`, in `PM/Replay.lean`) + 39 (`pm-lines+extra`) = 48;
  - no demonstration or hint in PM: none (`unchanged`). 140 + 48 = 188.
- **✱11, ✱20, ✱21, ✱22, ✱24, ✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88, ✱90–✱97.** Count rows with `category` = `assertion` for the assertion tables. The rule rows
  (✱11·07, ✱11·11, ✱11·13, ✱11·311; ✱20·62, ✱20·633; ✱21·62, ✱21·633) are proved too. PM states
  these rules in words. The item list `vol1_items.json`, and with it [docs/PROGRESS.md](../docs/PROGRESS.md), counts
  those of ✱20 and ✱21 as assertions and excludes ✱11's (✱11·07 is `Pp` there, as PM marks it). `data/fidelity_counts.py` leaves all eight out.
- **✱12.** Its two rows are primitive propositions, rules of the system: neither assertions nor proved
  theorems.
- **✱14.** One row per numbered proposition; the variant `q14_21_neg` has no row of its own.
- **`star9f`.** ✱9 by ✱9's own method (`PM.F9.f9_…`), a second foundation beside the one the other files
  use; its 4 rows for ✱10 are ✱10's propositions proved in ✱9. Its primitive rows (✱9·1–✱9·15) and its
  rows on types (✱9·131, ✱9·6–✱9·63, not stated) are not assertions, and
  [docs/PROGRESS.md](../docs/PROGRESS.md) does not count it (it counts ✱9 by ✱10's method).
  `Checks/LedgerCheck.lean`, check 3, checks its rows against the proofs, in both directions; `data/fidelity_counts.py` does not
  read it.
- Each `star*` file covers one chapter, and the files do not overlap.

To recompute: `python3 data/fidelity_counts.py` (the three fidelity counts) and `python3 scripts/progress.py`
(stated, proved, and proofs compared with PM, per volume, range and chapter).
