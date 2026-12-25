# The String-free twin of ✱1–✱5

The propositions of ✱1–✱5 are about any propositions p, q, r, whatever names their letters have. In the Lean
files the letters are named by strings (`F.var "p"`), which no proof makes any use of. `PM/Generic/` holds
✱1–✱5 a second time, a copy in which the names may be of any type `N`. It is for those who check these proofs
with a program of their own: a checker of the released files has to implement Lean's strings, with byte
arrays, proofs about UTF-8 and the kernel's arithmetic on them ([KERNEL_CENSUS.md](KERNEL_CENSUS.md)). The
copy's code names neither `String` nor any string.

PM's text is formalized once, in the released files. The copy, called the twin here, is generated from them,
and adds nothing about PM. A bridge, `PM/GenericInstances.lean`, has Lean derive each of the 193 released ✱1–✱5
propositions (✱1·2–✱1·6 and the 188 theorems of the replay files) from its twin at `N := String`: 193 of
the lock's 196 rows ([below](#the-bridge-what-lean-checks-and-what-it-does-not)).

It changes none of these: the five released ✱1–✱5 Lean files (`PM/Basic.lean`, `PM/Statements.lean`,
`PM/Replay.lean`, `PM/Derived.lean`, `PM/Replay2.lean`), declaration names, `data/export_names.json`, the
lock `data/export_names.lock` and its digests, `metamath/pm.mm`, and the cards published from them.
`PM.lean` imports the twin and the bridge, so `import PM` brings them in too.

## What it is

[`scripts/gen_generic.py`](../scripts/gen_generic.py) writes the twin from the released files, and nothing
in `PM/Generic/` is written by hand:

| Released | Twin | What the twin leaves out or changes |
|---|---|---|
| `PM/Basic.lean` | `PM/Generic/Basic.lean` | `inductive F (N : Type)`, `var : N → F N`; no `deriving` clause and no injectivity lemmas (`F.var.injEq` …, which no proof uses and which Lean proves with `propext`); the semantics (`F.eval`, `sound`, `not_thm_of_countermodel`, `F.vars`, `assignments`, `F.isTaut`) left out |
| `PM/Statements.lean` | `PM/Generic/Statements.lean` | the 193 statements `s…`; the 193 truth-table checks `check_s…_tautology`, which evaluate formulas over strings, left out |
| `PM/Replay.lean` | `PM/Generic/Replay.lean` | the 103 theorems, unchanged but for `F N` |
| `PM/Derived.lean` | `PM/Generic/Derived.lean` | the rules; `Pf.nth`, `Pf.hyN` and `Pf.hy` take as their first argument the formula `nth` returns out of range, which no proof reaches (the released `nth` returns `.var ""`), and `Pf.orE_schema` passes its `c`; the tactic macros `intro_` and `split_iff`, which name the released `PM.Pf` and which no proof of the slice uses, left out |
| `PM/Replay2.lean` | `PM/Generic/Replay2.lean` | the 85 theorems, unchanged but for `F N` |

Every other line is the released line with each `F` used as a type written `F N` (`(F N)` after `List`),
the namespace `PM` as `PM.Generic` and the imports as their twins', and `variable {N : Type}` after each
file's `open` line (in `PM/Generic/Basic.lean`, which has none, after `F`). Comments and docstrings are
copied as they are. The twin imports nothing of the released development, so no name in it can resolve to
a released one. `PM/Generic.lean` imports the five files, and `PM.lean` imports it and the bridge. To take
✱1–✱5 without `String`, import `PM.Generic` (or one of its files), not `PM`.

The generator stops (exit 2) on anything in the released files it has no rule for: `F` in another
context, a declaration added to what it keeps or leaves out of `PM/Basic.lean`, a changed `nth` or call of
`hy`, a string literal in a proof. A change to the released files then needs a decision about the twin,
not a guess. Its `--check` fails when a committed file differs from what it would write, or when
`PM/Generic/` holds a file it does not write.

Size: 450 declarations (249 theorems, 199 definitions, 2 inductive types) in 2,717 lines, and the bridge
below, 201 declarations in 468 lines.

## The bridge: what Lean checks, and what it does not

`PM/GenericInstances.lean`, also written by the generator, is imported by `PM.lean`, so every `lake build`
checks it. It is outside `PM/Generic/` because it names the released `PM.F`, and so `String`. It is not a
root of its own in `lakefile.toml`, because the Metamath export reads that file and `metamath/pm.mm` records its
digest and last commit. It proves:

- **The formulas correspond one to one.** `ofF : PM.F → F String` and `toF : F String → PM.F` translate
  constructor for constructor; `toF_ofF : ∀ p, toF (ofF p) = p` and `ofF_toF : ∀ p, ofF (toF p) = p`.
- **The two systems have the same theorems, both ways.** `thm_toF : Thm q → PM.Thm (toF q)` (a theorem of
  the twin over `String` is a released theorem) and `thm_ofF : PM.Thm p → Thm (ofF p)` (a released
  theorem is a theorem of the twin over `String`), each by induction on the derivation; `thm_iff p :
  PM.Thm p ↔ Thm (ofF p)` joins them.
- **Each released ✱1–✱5 proposition, from its twin.** One check theorem for each of 193 of the lock's
  196 rows: the five primitive propositions ✱1·2–✱1·6 (`Thm`'s constructors) and the 188 theorems of
  `PM/Replay.lean` and `PM/Replay2.lean`. The lock's other three rows, results about the system, have
  none, and no twin declaration to have one from: `PM.sound` is about the truth-table semantics
  (`F.eval`), which the twin leaves out; `PM.complete`, in `PM/Complete.lean`, which the twin does not
  copy, is about tautologies (`F.isTaut`), the same semantics; and `PM.star1_4_variant_not_a_theorem`, in
  `PM/Star2.lean`, which it does not copy either, is a non-theorem proved by a countermodel in that
  semantics. `check_instance_t2_01` has the type of `PM.t2_01`
  itself (`type_of% @PM.t2_01`, so the statement cannot be copied wrongly), and its proof is the twin's
  `PM.Generic.t2_01` applied to `ofF` of the variables, carried over by `thm_of_twin`. It checks only
  because the twin's statement at `ofF p` unfolds to `ofF` of the released statement at `p`: a twin
  statement that differed from its source, even one the twin still proves, makes this file fail at that
  card (`tests/test_generic_twin.py` plants one).

It does not prove:

- that the released theorems are instances of the twin's in Lean's literal sense: `PM.F` is its own
  inductive type, not `PM.Generic.F String`, and `PM.t2_01` is not `@PM.Generic.t2_01 String`. The link
  is the translation and the check theorems, both checked by Lean;
- the converse card by card: no check theorem derives a twin theorem from its released one. The converse
  holds for every formula at once, by `thm_ofF`;
- anything about the twin at a name type other than `String`. That the twin's statements hold for every
  `N` is the twin's own proofs, checked by Lean like any other;
- that the twin's proofs follow PM as the released ones do. They are the released proof terms, copied by
  the generator; the ledgers and `FIDELITY.md` describe the released files only.

## Checks

- `lake build`: the twin and the bridge.
- `tests/run_all.sh`: `scripts/gen_generic.py --check`;
  [`tests/test_generic_twin.py`](../tests/test_generic_twin.py) (a line added by hand to each file the
  generator writes, a file added to `PM/Generic/` and one deleted each fail `--check`; a changed released
  proof reaches its twin; a source the generator has no rule for stops it; a twin statement changed with
  its proof, so that the twin still builds, fails the bridge at that card while the unchanged copy builds;
  one check theorem for each of the lock's 193 rows of `Thm`'s constructors and the replay theorems, and
  none other, each proved from the twin declaration of the same name; no `String` and no string literal
  in the twin's code); `tests/test_regeneration.py`, which runs the generator with the others.
- Axioms: `AxiomCheck.lean` prints every theorem of the twin and of the bridge (its generator reads every
  file under `PM/`), and `AllAxioms.lean` checks every declaration of both. None depends on an axiom, and
  `tests/expected_axiom_users.txt` is unchanged.
- The kernel census ([KERNEL_CENSUS.md](KERNEL_CENSUS.md)) has the twin as a group of its own, (g), and its
  closure as a column; the bridge is a group of its own too, walked for its axioms and in no column. The ratchet pins the closure's features, and it fails, whatever
  `tests/expected_kernel_features.txt` says, if the closure names `String` or `Char` or holds a string
  literal.
