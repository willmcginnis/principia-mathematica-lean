# Which propositions need the axiom of reducibility

[← back to the documentation](README.md)

PM says of its two axioms of reducibility, ✱12·1 and ✱12·11, that "the first is chiefly needed in the theory of classes
(✱20), and the second in the theory of relations (✱21)", and that the first "is also essential to the theory of identity, if
identity is to be defined (as we have done, in ✱13·01)" (p. 175). This page asks which propositions of ✱12 to ✱25 can do
without them.

The two are taken away from the system as formalized here, and one thing is put in their place: for each matrix ψx, that
is, a function without apparent (bound) variables, some predicative function has the same truth-values,
(∃φ) : ψx . ≡ₓ . φ!x; and likewise for two arguments. This is our addition. PM says that a function "is said to be
predicative when it is a matrix" (p. 172), but that is a definition, and it does not say that there is a function φ!ẑ for each
matrix that can be written. Nor does ✱10·122, "If, for some a, there is a proposition φa, then there is a function φx̂, and
vice versa" (p. 146), say that the function is predicative. With this addition, and without the axioms:

- **Identity.** ✱13·101, x = y . ⊃ . ψx ⊃ ψy, is a theorem for every function ψ written out from matrices by ∼, ∨ and
  quantifiers, in variables for predicative functions of one or two arguments, if F! in F!(φ!ẑ, x), a predicative function of
  φ!ẑ and x, stands for a matrix. If F! may have apparent variables of its own, as on p. 56, then F!(φ!ẑ, x) need not be a
  matrix. If accordingly no formula is granted in which x stands anywhere but in predicative functions of individuals,
  ✱13·101 is not a theorem at (φ) . F!(φ!ẑ, x) for a variable F. On either reading it is not a theorem for a letter ψ of
  which nothing is given, if that letter may take any value of a type of functions that are not predicative.
- **Classes.** On either reading x ∈ ẑ(ψz) . ≡ . ψx (✱20·3) is not a theorem where ψx is x = a, that is
  (φ) : φ!x . ⊃ . φ!a, which PM itself gives as an example: it "is not a function of the form φ!x" (p. 54). Nor is α ∩ α = α
  (✱22·5) where α is the class ẑ(z = a), later ι‘a (✱51·11). That class need not be identical with itself, and the
  individual a need not be a member of it. This is so even if functions with apparent variables for individuals are granted too.

PM itself is not touched by this. It has the axioms, says that these theories need them, and proves all these propositions
with them. The rest of the page says, proposition by proposition, where matrices are enough, and what holds if not even they
are granted. Of the 403 propositions of its [table](#the-propositions), 247 are theorems for letters of any order if matrices
are granted, and 148 are not. The other eight, on functions of classes and relations, turn on what counts as a predicative
function of φ!ẑ ([below](#functions-of-classes)). For four of the 148, whether they fail at x = a turns on what counts as a
predicative function of φ!ẑ and x ([below](#classes-and-relations)).

The page covers ✱12 to ✱25. [REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md) asks the same of ✱30 to ✱38.
There much turns on which functions count as predicative, and in the system for each reading some propositions are not
theorems without the axioms. [REDUCIBILITY_MAP_40_TO_81.md](REDUCIBILITY_MAP_40_TO_81.md) asks it of ✱40 to ✱81, at the
lowest types. The Introduction's readings cover the whole range; for ✱40 to ✱43 its data file has all three. No map in this release classifies propositions after ✱81. Mathematical induction without the two axioms, for relations between
individuals, is on [a page of its own](MATHEMATICAL_INDUCTION.md), and so is ✱73·88, the [Schröder-Bernstein
theorem](SCHROEDER_BERNSTEIN.md). [Another page](REDUCIBILITY_AT_ALL_TYPES.md) asks what some propositions say of the
axioms if they are asserted for all types.

## What is granted in place of the axioms

Without the axioms, something has to say which functions are values of the variable φ!ẑ. Here that is called
*comprehension*: for each formula ψx on a stated list, (∃φ) : ψx . ≡ₓ . φ!x is granted, and likewise for two arguments. PM
does not state such a principle. Landini holds that it has none but the axioms: its "comprehension
principles are precisely its reducibility schemata" (*Russell's Hidden Substitutional Theory*, 1998, p. 267). For readers
who agree with him, the [table](#the-propositions) also says what holds with no comprehension at all.

PM describes a predicative function in more than one place, and the places differ on one point: whether it may have
apparent variables of its own. Pages 54 to 57 allow some: for an individual x, φ!x may be a function "which involves no
variables except individuals" (p. 54), such as (y) . ψ(x, y). Pages 172 and 175 allow none. For functions of individuals
the results below hold with such functions granted or not. The difference matters in two places: for [functions of
classes](#functions-of-classes), and for the F! in F!(φ!ẑ, x), which gives two readings.

| | F! stands for | F!(φ!ẑ, x), with F and φ assigned | PM |
|---|---|---|---|
| First reading | matrices | is a predicative function of x | "A predicative function is one which contains no apparent variables, i.e. is a matrix" (p. 175; so also pp. 171 to 173) |
| Second reading | functions that may have apparent variables | need not be one | (ψ) . f!(φ!ẑ, ψ!ẑ, x), "where f is given, is a function of φ!ẑ and x, and is predicative. Thus it is of the form F!(φ!ẑ, x)" (p. 56) |

Page 55 has both as cases. If the function of φ!ẑ and x "contains no first-order function as apparent variable, we shall
obtain a predicative function of x if we assign a value to φ!ẑ"; if it contains one, the assignment "gives us a second-order
function of x". Each reading applies one of the two cases throughout. The Preface says that the explanation of types in
✱12 "is stricter and is that which is assumed throughout the rest of the book" (p. viii). That is for the first reading. The
page has the results for both.

The results do not all grant the same formulas.

| Result | What is granted | In Lean |
|---|---|---|
| ✱13·101 is a theorem at everything written out | at least all matrices, on the first reading | `Matrices` |
| ✱20·3 and the others fail at x = a | at most, as predicative functions of individuals, matrices and formulas with apparent variables for individuals. On the second reading F!(φ!ẑ, x) need not be a matrix and is not among them, and anything at all may be a predicative function of φ!ẑ and x | `FirstOrderOnly` |
| a proposition fails for a letter ψ | at most everything written out from matrices, with apparent variables of any type | `WrittenOnly` |
| on the second reading, ✱13·101 fails at a written formula | at most, as predicative functions of individuals, formulas in which x stands only in predicative functions of individuals, with apparent variables of any type. So F!(φ!ẑ, x) is not among them | `OwnOrder` |

The first two go together: one system meets both conditions (`sysFirstOrder .first`), and in it ✱13·101 holds where ψx is
x = a, while ✱20·3 fails there. The third bound allows more. The system that grants everything written out (`sysWritten`)
keeps to it, and x = a is then itself granted, so that ✱12·1 and ✱20·3 hold at x = a (`written_12_1`, `written_20_3`).

## What the labels assert, and what they do not

The systems compared have ✱1 to ✱11, at every type, and neither ✱12·1 nor ✱12·11. In Lean, `QThm S` says that a formula is a
theorem of the system S. The variables of a system come from a *family*, which gives each type its variables and is
otherwise arbitrary.

| Label | Lean has checked |
|---|---|
| S | a proof of the proposition, as the library states it, in every such system and for every family. With comprehension it uses only a restricted collection of matrices, common to both readings (`Built false`), or, in the column "Written" for ✱13 and ✱14, all matrices of the first reading; without comprehension, none |
| N | that, whatever systems are chosen within the bounds of the last table (for the columns "no comprehension", among those without it), there is a family at which the proposition has no proof: a structure in which all theorems of the system are true and the proposition is false |
| M | both that the proposition fails with comprehension for matrices alone, and that it is a theorem if everything written out is granted and, for a letter f, also the formulas in which f itself stands (eight rows, [below](#functions-of-classes)) |

A letter for a function stands for one of three things.

- **Any order.** For an S, any function, as the library states it. For an N, a variable for a function of the order next
  above the predicative ones. It may take any value of that type, also one that no formula supplies: this is an assumption
  about the range of the letter. With no comprehension an N may rest on a predicative variable, where the proposition fails
  already for that. PM's real Greek letters for classes, which stand for x̂(φx) and not only for x̂(φ!x)
  (p. 217), are read in the same way.
- **Written.** Any formula built by ∼, ∨ and quantifiers of any type from elementary propositions and from variables for
  predicative functions, applied to variables. The Lean condition, `Written true`, restricts only how the varying x may
  stand: a variable for a non-predicative function is never applied to it. Such a variable may stand in a part without x,
  or as the other argument beside x. For a letter with two arguments this is asked of each, the other being fixed. S says
  that the proposition is a theorem at each of them, N that it fails at the one named.
- **Predicative.** A variable for a predicative function.

What the labels do not assert:

- **An N is no objection to the proposition in PM**, which has the axioms.
- **An N at a letter is a weak statement.** Each of the 148 in the first column of labels holds even of the system that
  grants everything written out. There ✱12·1 itself is a theorem at every written formula, and so are ✱20·3 and α ∩ α = α
  (`written_12_1`, `written_20_3`, `written_22_5`), and the N says only that no one derivation serves for a ψ of which
  nothing is given. PM's variables are "either individuals or matrices" (p. 172), and ψx is its notation for a function
  "whose order, relatively to its argument, is not given" (p. 173). An N in the column "Written" says more: it names a
  formula at which the proposition fails, with no more granted than the table above allows.
- **"Written" is less than all that PM might write.** Function variables here have one or two arguments; for more, the
  proof for identity would go through by the same steps, but it is not written out. No proposition stands as an argument;
  PM too says "For the present we neglect the case in which the argument to a function is a proposition" (p. 57). No
  argument is itself given by a formula, as χ!(ẑ, x) is, except where it defines a class or relation, as in f{ẑχ!(z, x)}
  (`Written.cls`). And no variable for a non-predicative function is applied to x, not even an apparent one. With such a
  one ✱13·101 can fail (`not_13_101_second`); but PM says that "the only functions which will be so used will be
  predicative functions" (p. 173).
- **The N entries are for individuals**, not for every type. An S marked (i) is a proof for individuals only.
- **✱14·3 is counted in the library's form**, a schema with a congruence premiss that has to be proved for each f. The
  printed one has propositions as apparent variables, which PM says it "cannot do legitimately without the explicit
  introduction of the hierarchy of propositions with a reducibility-axiom such as ✱12·1" (p. 194).
- **✱22·94, ✱22·95, ✱23·94 and ✱23·95 have a premiss** in the library too: that fα is extensional. ✱20·11 and ✱21·11 give
  it for each f{α} in PM's sense, without the axioms.

## Identity and descriptions

All 24 propositions of ✱13 and ✱14 marked N at a letter are theorems at every written formula on the first reading (✱13·12 is
`iff_written`). The proof goes through ψ part by part. Where x stands in a matrix, comprehension for that matrix and for its
negation carries it from x to y; ∼, ∨ and the quantifiers are then put back. So a predicative function is needed for each
value of an apparent variable by itself, and none for ψ as a whole.

On p. 177 PM says that without the axiom "two terms x and y might agree in respect of all predicative functions, but not in
respect of all non-predicative functions". For a letter that is borne out (`not_13_101`). Among functions written out from
matrices, on the first reading, there is no such case. PM adds that ✱13·15·16·17 would then have to be primitive
propositions as well, identity being taken as primitive. With the definition ✱13·01 kept, ✱13·15 and ✱13·17 need neither the
axiom nor comprehension, and ✱13·16 needs comprehension only (`spared_13_16`, `not_13_16`).

On the second reading the same 24 fail at a written formula: ✱13·101 at (φ) . F!(φ!ẑ, x) for a variable F
(`not_13_101_own_all`), one of the two forms to which PM reduces every non-predicative function of x (p. 56), and all of them
at (φ, F) : F!(φ!ẑ, x) . ⊃ . F!(φ!ẑ, a) (`not_13_101_own`). Here F may again take any value of its type. If F! is given, and
written out from matrices, then the whole is written out from matrices, and falls under the first result.

## Classes and relations

✱12·1, ✱12·11 and the 122 propositions of ✱20 to ✱25 marked N fail where a letter is x = a (`not_12_1_ident`,
`not_12_11_ident`, `not_20_2_ident`, `not_20_3_ident`, `not_22_5_ident`). They do so on either reading, but for ✱20·701,
✱20·702, ✱21·701 and ✱21·702, on functions of a class or relation and an individual. These four fail there on the first
reading. On the second each holds there if x = a has a predicative equivalent as a function of the argument types of its
g!, in their order: for ✱20·701, one of φ!ẑ and x (`ident_20_701_second` and the like). The construction on p. 56, by
which (ψ) . f!(φ!ẑ, ψ!ẑ, x) is predicative as a function of φ!ẑ and x, suggests that they have.

- **Why classes differ from identity.** By ✱20·01 and ✱20·02, x ∈ ẑ(ψz) is (∃φ) : ψy . ≡ᵧ . φ!y : φ!x, which "leads to"
  ✱20·3 "by the help of ✱12·1" (p. 197). One predicative function has to have all the values of ψ. For x = a there need be
  none, though for each φ the matrix φ!x ⊃ φ!a is predicative. Where there is none, ✱20·01 still applies, but its existential
  fails, so x ∈ ẑ(z = a) is false for every x, a included. Where α is ẑ(z = a), α ∩ α is then the null class, which a
  predicative function determines, while none determines α. PM expects one for people: each great general "certainly
  possessed some predicate not possessed by any other human being—for example, the exact instant of his birth" (p. 59).
- **PM draws the comparison with descriptions.** The condition that corresponds to E!(℩x)(ψx) "is
  (∃φ) : φ!x . ≡ₓ . ψx, which is always satisfied because of ✱12·1" (p. 197). As E!(℩x)(φx) is equivalent to
  (℩x)(φx) = (℩x)(φx) (✱14·28), so ẑ(ψz) = ẑ(ψz) is equivalent to ✱12·1 at ψ, comprehension being granted for matrices
  (`equiv_20_2`). So are ẑ(ψz) ∈ Cls (✱20·41), α ∩ α = α, −(−α) = α (✱22·8) and the others marked in the table.
- **Most propositions need no axiom.** 247 of the 403 are theorems for letters of any order, for instance the distributive
  law ✱22·68. For a law already proved for classes that a predicative function determines, a letter for any other can be
  replaced by the null class wherever it stands in "x ∈ α".
- **For predicative letters every proposition is a theorem.** ✱20·3, ✱20·2 and ✱22·5 then need no comprehension either
  (`spared_20_3`, `spared_20_2`, `pred_22_5`).

### Functions of classes

Eight propositions carry the axiom over to functions whose arguments are all classes or relations: ✱20·112, ✱20·7,
✱20·703, ✱21·112, ✱21·7, ✱21·703, ✱21·704 and ✱21·705. PM says of the first, "Thus the axiom of reducibility still holds
for classes as arguments" (p. 200). Whether they need it turns on what counts as a predicative function of φ!ẑ, and there
PM's two accounts differ.

- In ✱12 only a matrix does (p. 171), and (x) . φ!x is none. If matrices are all that is granted, the eight fail, at
  f{α} = (x) . x ∈ α, or for a relation (x, y) . xRy (`not_20_112_matrices`), even if every function of individuals is
  predicative.
- In the Introduction (x) . φ!x is among the values of f!(φ!ẑ) (p. 55): a predicative function may involve the totalities
  "presupposed by any one of the possible arguments" (p. 57), here the individuals. If f{ẑ(φ!z)} has a predicative
  equivalent as a function of φ!ẑ, the proposition is a theorem for that f; where f has two arguments, f{ẑ(φ!z), ẑ(ψ!z)}
  must have one as a function of both (`rep_20_112`, `rep_20_703` and the like). If everything written out is granted, and f
  may stand in it, they are theorems for every f (`written_20_112`).

Not settled is a letter f when everything written out is granted but the formulas in which f itself stands.

## With no comprehension

If no comprehension is granted either, ✱1 to ✱11 are all there is. Of the 403 propositions 28 are then still theorems for
letters of any order, and 90 for predicative letters, the 28 among them. The other 375, and for predicative letters the
other 313, fail.

- **One half of ✱20·3 needs nothing:** x ∈ ẑ(ψz) . ⊃ . ψx (`of_mem`), since a member of the class satisfies a predicative
  function that has the values of ψ. So α ∩ β ⊂ α (✱22·43) is a theorem (`alt_22_43`).
- **What it is to be a member of an intersection, a union or a negative needs comprehension even for predicative α and β.**
  x ∈ α ∩ β . ≡ : x ∈ α . x ∈ β (✱22·33) fails (`not_22_33`), as do ✱22·34 on the union and ✱22·35 on the negative. If no predicative function has the values of
  φ!x . ψ!x, then α ∩ β has no members, whatever is common to α and β.
- **The symmetry of identity**, ✱13·16, fails too (`not_13_16`). By ✱13·01 x = y says that every predicative function which
  holds of x holds of y. The converse is had by taking ∼φ!x for φ!x, and that takes comprehension.

## Beside the second edition

| Introduction to the second edition (1925) | Here |
|---|---|
| Russell asks when (φ) . g!(φ!ẑ, x) implies g!(φ₂ẑ, x). His "important particular case" is x = a: "Put g!(φ!ẑ, x) . = . φ!a ⊃ φ!x. Then (φ) . g!(φ!ẑ, x) . = . x = a" (p. xxxvii) | The function at which classes fail. By ✱13·01 as PM has it, (φ) . φ!a ⊃ φ!x is a = x, equivalent to x = a by ✱13·16, which needs comprehension for matrices |
| From (φ) . φ!a ⊃ φ!x he gets φ₂a ⊃ φ₂x "without the need of any axiom of reducibility", φ₂x being (φ) . f!(φ!ẑ, x) or (∃φ) . f!(φ!ẑ, x). He takes f!(φ!ẑ, x) to come from a stroke-function by putting φ!x, φ!b, φ!c, … in it: "As soon as φ is assigned, this is of the form ψ!x" (pp. xxxvii, xxxviii) | His premiss supplies the predicative functions of x that his argument uses. Comprehension for matrices supplies them for every variable F (`written_13_101_all`, `written_13_101_ex`), and `iff_written` extends the conclusion to nested quantifiers. `not_13_101_own_all` drops the premiss, and so is no objection to him |
| Functions occur only through their values, so x̂(φx) no longer differs in meaning from φx̂, and "the general logical properties of classes will be the same for classes of all orders", for example α ⊂ β . β ⊂ γ . ⊃ . α ⊂ γ (p. xxxix) | The failures for classes come from ✱20·01, which asks for a predicative function and is kept here. The example, ✱22·44, uses no axiom in the library |

## Counts

<!-- begin counts -->
With comprehension, for letters of any order:

| Chapter | Proofs that use the axioms | N | S | M |
|---|---|---|---|---|
| ✱12 | 2 | 2 | 0 | 0 |
| ✱13 | 20 | 12 | 8 | 0 |
| ✱14 | 32 | 12 | 20 | 0 |
| ✱20 | 44 | 25 | 16 | 3 |
| ✱21 | 37 | 23 | 9 | 5 |
| ✱22 | 66 | 14 | 52 | 0 |
| ✱23 | 66 | 14 | 52 | 0 |
| ✱24 | 68 | 23 | 45 | 0 |
| ✱25 | 68 | 23 | 45 | 0 |
| all | 403 | 148 | 247 | 8 |

All four cases:

| Letters | Comprehension | N | S | M |
|---|---|---|---|---|
| any order | granted | 148 | 247 | 8 |
| any order | none | 375 | 28 | 0 |
| predicative | granted | 0 | 403 | 0 |
| predicative | none | 313 | 90 | 0 |

The proofs for predicative letters with comprehension are for individuals only at ✱13·21, ✱13·22, ✱14·123, ✱14·124, ✱25·37.

The 148 marked N in the first table, when written formulas stand for the letters:

| Propositions | Chapters | First reading | Second reading |
|---|---|---|---|
| 24 | ✱13, ✱14 | each is a theorem at every one | each fails at one |
| 120 | ✱12, ✱20, ✱21, ✱22, ✱23, ✱24, ✱25 | each fails where a letter is x = a | the same |
| 4 | ✱20, ✱21 | each fails where a letter is x = a | each holds there if x = a has a predicative equivalent as a function of the arguments of its g!, in their order |
<!-- end counts -->

## The structures

- **For a letter, with comprehension** (`constS`, `PM/WithoutRed/Constant.lean`). There are two individuals, and a
  predicative function that takes an individual does not depend on it. Then no written formula depends on it either, so
  comprehension for all of them is sound (`constS_sound`), and x = y is true of the two. A function of the second order
  tells them apart.
- **For x = a** (`Periodic`, `PM/WithoutRed/Periodic.lean`). The individuals are the numbers 0, 1, 2, …, and a predicative
  function of numbers is periodic: for some p > 0 it has the same value at n and at n + p, whatever n is, and one of two
  numbers has one such p for both. On the first reading a predicative function of a number and a function has a period in the
  number for each function; on the second it may be any function at all. The formulas granted on the respective reading have
  a period if the functions in them do, and quantifiers over individuals keep it (`fo_periodic`). x = y is true only of a
  number and itself. So x = a is true of one number, and has no period.
- **For functions of classes** (`Entries`, `PM/WithoutRed/Entries.lean`). The individuals are the numbers, and every function
  of them is predicative. A predicative function of such functions takes its value, at each of them, from finitely many of
  the values of that function. (x) . φ!x takes it from all.
- **For ✱13 and ✱14 on the second reading** (`ownS`, `PM/WithoutRed/Constant.lean`). As the first, but a predicative
  function of a function and an individual may be any at all.
- **With no comprehension** any choice of predicative functions will do (`qsound_base`), and one or two individuals, or four,
  with a few functions of them are enough (`PM/WithoutRed/Constant.lean` and `NoComprehension.lean`). For ✱22·33 the
  individuals are the pairs of truth values, and "the first is true" and "the second is true" are predicative, but "both
  are" is not (`Few.pairs`).

## From PM's notation to these systems

An N speaks of a formal system. It rules out a derivation in PM's notation if the derivation can be carried over into the
system, and that step is argued here, not proved in Lean. It takes for granted:

- that the real letters may take the values at which the proposition fails;
- that each use of ✱10·1 puts a variable for a variable of the same type. Putting ẑ(ψz) for a variable class is something
  else: PM has ✱20·61 for ẑ(φ!z) and ✱20·17, which rests on ✱12·1, for ẑ(ψz) (p. 206);
- that every formula for which comprehension is used, after all substitutions, is on the list granted.

Then the argument is by induction on the lines. An instance of ✱1·2 to ✱1·6, ✱10·1 or ✱10·12 is an axiom of the system. ✱1·1
is a rule of it, and ✱10·11 generalizes a line that is a theorem for every value of its variable, as the system's rule does.
So the proposition would be a theorem at the family of the N, which it is not.

The lists are conditions on how x may stand in a formula, and not a definition of PM's formulas. A part without x may be
anything, even a function of Lean that compares variables, which no formula of PM does. For a letter, and for x = a, the
conditions exclude the use of such a comparison to tell apart the values of x in the structure. The library's own styles
of comprehension do not exclude it, and by such a term ✱13·101 is proved for every ψ at some families
(`ident_imp_predicative_dec`, [SEMANTICS.md](SEMANTICS.md)). So N with comprehension is not asserted of those styles.

## How the labels are found

`scripts/reducibility_map/` finds them and writes `data/reducibility_map.json` and the tables of this page. The searches are
not trusted: each result is a theorem, stated from the library's own statement of the proposition, that Lean's kernel checks
and that uses no axiom of Lean.

- For an S, `PM/WithoutRed/Spare.lean` takes the library's proof, unfolds it to its uses of ✱12·1, ✱12·11 and ✱13·101, and
  replaces each by a predicative function at hand, by comprehension, or by going through the formula part by part. For letters
  of any order it distinguishes whether a predicative function has the letter's values.
- Without comprehension a proof is also looked for afresh, by analytic tableaux (`PM/WithoutRed/Tableau.lean`): the types are
  then only so many kinds of variable, and the question is one of first-order logic.
- For an N at a letter, the statement is evaluated in a finite structure.
- For an N at x = a, the negation of the proposition is derived from the statement that no predicative function has the values
  of ψ, which holds of some individual and not of another. That statement is true of x = a in `Periodic`. Some refutations on
  the second reading are found by evaluation instead.
- Some proofs were written by hand (`PM/WithoutRed/Selected.lean`, `Periodic.lean`, `Entries.lean`,
  `NoComprehension.lean`): both halves of the M entries; the four on functions of a class or relation and an individual;
  those for ✱14·3 and ✱14·16; and, at predicative letters, those for ✱20·19, ✱20·191, ✱20·71, ✱22·5 and the like
  propositions on relations.

The library aims to follow PM's demonstrations, and none of its existing proofs was changed. Twenty-eight propositions have another
that needs nothing beyond ✱1 to ✱11, for letters of any order: ✱13·3, ✱14·14, ✱14·142, ✱14·144, ✱14·2, ✱14·204, ✱14·22,
✱14·23, ✱14·241, ✱14·31, ✱14·33, ✱20·34, ✱22·43, ✱22·47, ✱22·64, ✱22·89, ✱23·43, ✱23·47, ✱23·64, ✱23·89, ✱24·105, ✱24·12,
✱24·53, ✱24·561, ✱25·105, ✱25·12, ✱25·53, ✱25·561. Those of ✱13 and ✱14 were found by hand (`alt_13_3`, `alt_14_22` and
the rest), and so were some of the others (`alt_22_43` and the like).

## Sources, and what was not read

The quotations of 1910 are from Project Gutenberg's transcription, those of the second edition from pictures of the pages.
Landini (1998) was read at pp. 265 to 267, where he argues that the circumflex does not form terms in PM, and at p. 285,
where he states comprehension order by order for "a fully predicative type theory", putting reducibility aside. Linsky
discusses Russell's argument of 1925 in *The Evolution of Principia Mathematica* (2011, pp. 130 to 132); Ramsey's
criticism of defined identity was read only as he reports it (pp. 175 to 177). Not opened: Church (1976), Myhill (1974,
1979), Hazen (1983). Nothing here is claimed to be new.

## The propositions

The table has the propositions whose proofs in this library use the axioms. The others that it proves of these chapters,
for instance ✱13·15 and ✱22·44, use neither the axioms nor comprehension
([VERIFICATION.md](VERIFICATION.md#which-theorem-needs-which-rule) lists them).

The first two columns of labels grant comprehension, the last two do not. What stands for the letters where a proposition
fails is given in parentheses, in the order of its statement:

- x = a; for a relation, as a function of x and y;
- T and F, a true and a false matrix; a and b, individuals; ∼, negation as a function of propositions;
- "a ∈", the function of a class α that says that a is a member of it; for a relation, that aRa;
- (x) . x ∈ α, as a function of the class α, and (x, y) . xRy, as one of the relation R;
- W, for ✱13 and ✱14, the formula (φ, F) : F!(φ!ẑ, x) . ⊃ . F!(φ!ẑ, a).

"Yes" in the third column: Lean has a proof that the proposition is equivalent to ✱12·1 or ✱12·11 at its one letter,
comprehension being granted for matrices. A blank there claims nothing.

<details>
<summary>The 403 propositions whose library proofs use the axioms</summary>

<!-- begin propositions -->
| Proposition | Any order | Written | Equivalent to the axiom | Any order, no comprehension | Predicative, no comprehension |
|---|---|---|---|---|---|
| ✱12·1 | N | N (x = a) | yes | N | S |
| ✱12·11 | N | N (x = a) | yes | N | S |
| ✱13·101 | N | S; second reading N (W, a, b) |  | N | S |
| ✱13·11 | S | S |  | N | N |
| ✱13·12 | N | S; second reading N (W, a, b) |  | N | N |
| ✱13·13 | N | S; second reading N (W, a, b) |  | N | S |
| ✱13·14 | N | S; second reading N (W, a, b) |  | N | S |
| ✱13·16 | S | S |  | N | N |
| ✱13·171 | S | S |  | N | N |
| ✱13·172 | S | S |  | N | N |
| ✱13·181 | S | S |  | N | N |
| ✱13·182 | S | S |  | N | N |
| ✱13·183 | S | S |  | N | N |
| ✱13·191 | N | S; second reading N (W, a) |  | N | N |
| ✱13·192 | N | S; second reading N (W, b) |  | N | S |
| ✱13·193 | N | S; second reading N (W, a, b) |  | N | N |
| ✱13·194 | N | S; second reading N (W, a, b) |  | N | S |
| ✱13·195 | N | S; second reading N (W, b) |  | N | S |
| ✱13·196 | N | S; second reading N (W, b) |  | N | S |
| ✱13·21 | N | S; second reading N (W, a, a) |  | N | N |
| ✱13·22 | N | S; second reading N (W, b, a) |  | N | N |
| ✱13·3 | S | S |  | S | S |
| ✱14·12 | S | S |  | N | N |
| ✱14·122 | N | S; second reading N (W, a) |  | N | N |
| ✱14·123 | N | S; second reading N (W, a, a) |  | N | N |
| ✱14·124 | N | S; second reading N (W) |  | N | N |
| ✱14·13 | S | S |  | N | N |
| ✱14·131 | S | S |  | N | S |
| ✱14·14 | S | S |  | S | S |
| ✱14·142 | S | S |  | S | S |
| ✱14·144 | S | S |  | S | S |
| ✱14·145 | S | S |  | N | S |
| ✱14·15 | N | S; second reading N (T, W, b) |  | N | S |
| ✱14·16 | S | S |  | N | S |
| ✱14·17 | S | S |  | N | N |
| ✱14·171 | S | S |  | N | N |
| ✱14·2 | S | S |  | S | S |
| ✱14·202 | S | S |  | N | N |
| ✱14·203 | N | S; second reading N (W) |  | N | N |
| ✱14·204 | S | S |  | S | S |
| ✱14·205 | S | S |  | N | S |
| ✱14·22 | S | S |  | S | S |
| ✱14·23 | S | S |  | S | S |
| ✱14·241 | S | S |  | S | S |
| ✱14·242 | N | S; second reading N (T, W, b) |  | N | S |
| ✱14·25 | N | S; second reading N (T, W) |  | N | N |
| ✱14·26 | N | S; second reading N (T, W) |  | N | N |
| ✱14·27 | S | S |  | N | S |
| ✱14·3 | N | S; second reading N (T, W, ∼) |  | N | S |
| ✱14·31 | S | S |  | S | S |
| ✱14·32 | N | S; second reading N (T, W) |  | N | S |
| ✱14·33 | S | S |  | S | S |
| ✱14·331 | N | S; second reading N (T, W, F) |  | N | S |
| ✱14·332 | N | S; second reading N (T, W, F) |  | N | S |
| ✱20·112 | M | M ((x) . x ∈ α) |  | N | S |
| ✱20·12 | N | N (x = a, a ∈) |  | N | S |
| ✱20·13 | N | N (x = a, x = a) |  | N | S |
| ✱20·14 | S | S |  | N | N |
| ✱20·15 | N | N (x = a, x = a) |  | N | N |
| ✱20·151 | N | N (x = a) | yes | N | S |
| ✱20·16 | N | N (x = a, T) |  | N | S |
| ✱20·17 | N | N (x = a, T) |  | N | S |
| ✱20·18 | S | S |  | N | N |
| ✱20·19 | N | N (x = a, x = a) |  | N | N |
| ✱20·191 | N | N (x = a, x = a) |  | N | N |
| ✱20·2 | N | N (x = a) | yes | N | S |
| ✱20·21 | S | S |  | N | N |
| ✱20·22 | S | S |  | N | N |
| ✱20·23 | S | S |  | N | N |
| ✱20·24 | S | S |  | N | N |
| ✱20·25 | N | N (x = a, x = a) |  | N | N |
| ✱20·3 | N | N (x = a, a) |  | N | S |
| ✱20·31 | N | N (x = a, x = a) |  | N | N |
| ✱20·32 | N | N (x = a) | yes | N | S |
| ✱20·33 | N | N (x = a, F) |  | N | N |
| ✱20·34 | S | S |  | S | S |
| ✱20·35 | S | S |  | N | N |
| ✱20·4 | S | S |  | N | N |
| ✱20·41 | N | N (x = a) | yes | N | N |
| ✱20·42 | N | N (x = a) | yes | N | S |
| ✱20·43 | N | N (x = a, x = a) |  | N | N |
| ✱20·5 | N | N (x = a, x = a) |  | N | S |
| ✱20·51 | S | S |  | N | N |
| ✱20·52 | S | S |  | N | N |
| ✱20·53 | N | N (x = a, a ∈) |  | N | N |
| ✱20·54 | S | S |  | N | N |
| ✱20·55 | N | N (x = a) | yes | N | N |
| ✱20·56 | N | N (x = a) |  | N | N |
| ✱20·57 | S | S |  | N | N |
| ✱20·58 | N | N (x = a) | yes | N | S |
| ✱20·59 | S | S |  | N | N |
| ✱20·7 | M | M ((x) . x ∈ α) |  | N | S |
| ✱20·701 | N | N (x = a); first reading only |  | N | S |
| ✱20·702 | N | N (x = a); first reading only |  | N | S |
| ✱20·703 | M | M ((x) . x ∈ α) |  | N | S |
| ✱20·71 | N | N (x = a, x = a) |  | N | N |
| ✱20·8 | S | S |  | N | N |
| ✱20·81 | S | S |  | N | N |
| ✱21·112 | M | M ((x, y) . xRy) |  | N | S |
| ✱21·12 | N | N (x = a, a ∈) |  | N | S |
| ✱21·13 | N | N (x = a, x = a) |  | N | S |
| ✱21·14 | S | S |  | N | N |
| ✱21·15 | N | N (x = a, x = a) |  | N | N |
| ✱21·151 | N | N (x = a) | yes | N | S |
| ✱21·16 | N | N (x = a, T) |  | N | S |
| ✱21·17 | N | N (x = a, T) |  | N | S |
| ✱21·18 | S | S |  | N | N |
| ✱21·19 | N | N (x = a, x = a) |  | N | N |
| ✱21·191 | N | N (x = a, x = a) |  | N | N |
| ✱21·2 | N | N (x = a) | yes | N | S |
| ✱21·21 | S | S |  | N | N |
| ✱21·22 | S | S |  | N | N |
| ✱21·23 | S | S |  | N | N |
| ✱21·24 | S | S |  | N | N |
| ✱21·3 | N | N (x = a, a, a) |  | N | S |
| ✱21·31 | N | N (x = a, x = a) |  | N | N |
| ✱21·32 | N | N (x = a) | yes | N | S |
| ✱21·33 | N | N (x = a, F) |  | N | N |
| ✱21·4 | S | S |  | N | N |
| ✱21·41 | N | N (x = a) | yes | N | N |
| ✱21·42 | N | N (x = a) | yes | N | S |
| ✱21·43 | N | N (x = a, x = a) |  | N | N |
| ✱21·53 | N | N (x = a, a ∈) |  | N | N |
| ✱21·54 | S | S |  | N | N |
| ✱21·55 | N | N (x = a) | yes | N | N |
| ✱21·56 | N | N (x = a) |  | N | N |
| ✱21·57 | S | S |  | N | N |
| ✱21·58 | N | N (x = a) | yes | N | S |
| ✱21·7 | M | M ((x, y) . xRy) |  | N | S |
| ✱21·701 | N | N (x = a); first reading only |  | N | S |
| ✱21·702 | N | N (x = a); first reading only |  | N | N |
| ✱21·703 | M | M ((x, y) . xRy) |  | N | S |
| ✱21·704 | M | M ((x, y) . xRy) |  | N | S |
| ✱21·705 | M | M ((x) . x ∈ α) |  | N | S |
| ✱21·71 | N | N (x = a, x = a) |  | N | N |
| ✱22·2 | S | S |  | N | N |
| ✱22·3 | S | S |  | N | N |
| ✱22·31 | S | S |  | N | N |
| ✱22·32 | S | S |  | N | N |
| ✱22·33 | S | S |  | N | N |
| ✱22·34 | S | S |  | N | N |
| ✱22·35 | S | S |  | N | N |
| ✱22·351 | S | S |  | N | N |
| ✱22·36 | S | S |  | N | N |
| ✱22·37 | S | S |  | N | N |
| ✱22·38 | S | S |  | N | N |
| ✱22·39 | N | N (x = a, x = a) |  | N | N |
| ✱22·391 | N | N (x = a, x = a) |  | N | N |
| ✱22·392 | N | N (x = a) |  | N | N |
| ✱22·41 | N | N (x = a, x = a) |  | N | N |
| ✱22·43 | S | S |  | S | S |
| ✱22·45 | S | S |  | N | N |
| ✱22·47 | S | S |  | S | S |
| ✱22·48 | S | S |  | N | N |
| ✱22·481 | S | S |  | N | N |
| ✱22·49 | S | S |  | N | N |
| ✱22·5 | N | N (x = a) | yes | N | S |
| ✱22·51 | S | S |  | N | N |
| ✱22·52 | S | S |  | N | N |
| ✱22·54 | S | S |  | N | N |
| ✱22·55 | S | S |  | N | N |
| ✱22·551 | S | S |  | N | N |
| ✱22·56 | N | N (x = a) | yes | N | S |
| ✱22·57 | S | S |  | N | N |
| ✱22·58 | S | S |  | N | N |
| ✱22·59 | S | S |  | N | N |
| ✱22·6 | S | S |  | N | N |
| ✱22·61 | S | S |  | N | N |
| ✱22·62 | N | N (x = a, x = a) |  | N | N |
| ✱22·621 | N | N (x = a, x = a) |  | N | N |
| ✱22·63 | N | N (x = a, x = a) |  | N | S |
| ✱22·631 | N | N (x = a, x = a) |  | N | N |
| ✱22·632 | S | S |  | N | N |
| ✱22·633 | S | S |  | N | N |
| ✱22·64 | S | S |  | S | S |
| ✱22·65 | S | S |  | N | N |
| ✱22·66 | S | S |  | N | N |
| ✱22·68 | S | S |  | N | N |
| ✱22·69 | S | S |  | N | N |
| ✱22·7 | S | S |  | N | N |
| ✱22·72 | S | S |  | N | N |
| ✱22·73 | S | S |  | N | N |
| ✱22·74 | S | S |  | N | N |
| ✱22·8 | N | N (x = a) | yes | N | N |
| ✱22·81 | S | S |  | N | N |
| ✱22·811 | S | S |  | N | N |
| ✱22·82 | S | S |  | N | N |
| ✱22·83 | N | N (x = a, x = a) |  | N | N |
| ✱22·831 | N | N (x = a, T) |  | N | N |
| ✱22·84 | S | S |  | N | N |
| ✱22·85 | S | S |  | N | N |
| ✱22·86 | S | S |  | N | N |
| ✱22·87 | S | S |  | N | N |
| ✱22·88 | S | S |  | N | N |
| ✱22·89 | S | S |  | S | S |
| ✱22·9 | S | S |  | N | N |
| ✱22·91 | S | S |  | N | N |
| ✱22·92 | N | N (x = a, x = a) |  | N | N |
| ✱22·93 | S | S |  | N | N |
| ✱22·94 | S | S |  | N | N |
| ✱22·95 | S | S |  | N | N |
| ✱23·2 | S | S |  | N | N |
| ✱23·3 | S | S |  | N | N |
| ✱23·31 | S | S |  | N | N |
| ✱23·32 | S | S |  | N | N |
| ✱23·33 | S | S |  | N | N |
| ✱23·34 | S | S |  | N | N |
| ✱23·35 | S | S |  | N | N |
| ✱23·351 | S | S |  | N | N |
| ✱23·36 | S | S |  | N | N |
| ✱23·37 | S | S |  | N | N |
| ✱23·38 | S | S |  | N | N |
| ✱23·39 | N | N (x = a, x = a) |  | N | N |
| ✱23·391 | N | N (x = a, x = a) |  | N | N |
| ✱23·392 | N | N (x = a) |  | N | N |
| ✱23·41 | N | N (x = a, x = a) |  | N | N |
| ✱23·43 | S | S |  | S | S |
| ✱23·45 | S | S |  | N | N |
| ✱23·47 | S | S |  | S | S |
| ✱23·48 | S | S |  | N | N |
| ✱23·481 | S | S |  | N | N |
| ✱23·49 | S | S |  | N | N |
| ✱23·5 | N | N (x = a) | yes | N | S |
| ✱23·51 | S | S |  | N | N |
| ✱23·52 | S | S |  | N | N |
| ✱23·54 | S | S |  | N | N |
| ✱23·55 | S | S |  | N | N |
| ✱23·551 | S | S |  | N | N |
| ✱23·56 | N | N (x = a) | yes | N | S |
| ✱23·57 | S | S |  | N | N |
| ✱23·58 | S | S |  | N | N |
| ✱23·59 | S | S |  | N | N |
| ✱23·6 | S | S |  | N | N |
| ✱23·61 | S | S |  | N | N |
| ✱23·62 | N | N (x = a, x = a) |  | N | N |
| ✱23·621 | N | N (x = a, x = a) |  | N | N |
| ✱23·63 | N | N (x = a, x = a) |  | N | S |
| ✱23·631 | N | N (x = a, x = a) |  | N | N |
| ✱23·632 | S | S |  | N | N |
| ✱23·633 | S | S |  | N | N |
| ✱23·64 | S | S |  | S | S |
| ✱23·65 | S | S |  | N | N |
| ✱23·66 | S | S |  | N | N |
| ✱23·68 | S | S |  | N | N |
| ✱23·69 | S | S |  | N | N |
| ✱23·7 | S | S |  | N | N |
| ✱23·72 | S | S |  | N | N |
| ✱23·73 | S | S |  | N | N |
| ✱23·74 | S | S |  | N | N |
| ✱23·8 | N | N (x = a) | yes | N | N |
| ✱23·81 | S | S |  | N | N |
| ✱23·811 | S | S |  | N | N |
| ✱23·82 | S | S |  | N | N |
| ✱23·83 | N | N (x = a, x = a) |  | N | N |
| ✱23·831 | N | N (x = a, T) |  | N | N |
| ✱23·84 | S | S |  | N | N |
| ✱23·85 | S | S |  | N | N |
| ✱23·86 | S | S |  | N | N |
| ✱23·87 | S | S |  | N | N |
| ✱23·88 | S | S |  | N | N |
| ✱23·89 | S | S |  | S | S |
| ✱23·9 | S | S |  | N | N |
| ✱23·91 | S | S |  | N | N |
| ✱23·92 | N | N (x = a, x = a) |  | N | N |
| ✱23·93 | S | S |  | N | N |
| ✱23·94 | S | S |  | N | N |
| ✱23·95 | S | S |  | N | N |
| ✱24·1 | S | S |  | N | N |
| ✱24·101 | S | S |  | N | N |
| ✱24·102 | S | S |  | N | N |
| ✱24·103 | S | S |  | N | N |
| ✱24·104 | S | S |  | N | N |
| ✱24·105 | S | S |  | S | S |
| ✱24·11 | S | S |  | N | N |
| ✱24·12 | S | S |  | S | S |
| ✱24·13 | N | N (x = a) | yes | N | N |
| ✱24·14 | S | S |  | N | N |
| ✱24·141 | S | S |  | N | N |
| ✱24·15 | N | N (x = a) | yes | N | N |
| ✱24·17 | S | S |  | N | N |
| ✱24·21 | S | S |  | N | N |
| ✱24·22 | S | S |  | N | N |
| ✱24·23 | S | S |  | N | N |
| ✱24·24 | N | N (x = a) | yes | N | S |
| ✱24·26 | N | N (x = a) | yes | N | N |
| ✱24·27 | S | S |  | N | N |
| ✱24·3 | S | S |  | N | N |
| ✱24·31 | S | S |  | N | N |
| ✱24·311 | S | S |  | N | N |
| ✱24·312 | S | S |  | N | N |
| ✱24·313 | N | N (x = a, x = a) |  | N | N |
| ✱24·32 | N | N (x = a, x = a) |  | N | N |
| ✱24·33 | S | S |  | N | N |
| ✱24·34 | S | S |  | N | N |
| ✱24·35 | N | N (T, x = a) |  | N | N |
| ✱24·36 | N | N (F, x = a) |  | N | N |
| ✱24·37 | S | S |  | N | N |
| ✱24·38 | S | S |  | N | N |
| ✱24·39 | S | S |  | N | N |
| ✱24·4 | N | N (x = a, x = a) |  | N | N |
| ✱24·401 | S | S |  | N | N |
| ✱24·402 | S | S |  | N | N |
| ✱24·41 | N | N (x = a, x = a) |  | N | N |
| ✱24·411 | N | N (x = a, x = a) |  | N | N |
| ✱24·412 | S | S |  | N | N |
| ✱24·42 | S | S |  | N | N |
| ✱24·43 | S | S |  | N | N |
| ✱24·431 | S | S |  | N | N |
| ✱24·432 | S | S |  | N | N |
| ✱24·44 | S | S |  | N | N |
| ✱24·45 | S | S |  | N | N |
| ✱24·46 | S | S |  | N | N |
| ✱24·47 | N | N (x = a, x = a, F) |  | N | N |
| ✱24·48 | N | N (x = a, x = a, x = a, x = a, x = a, x = a) |  | N | N |
| ✱24·481 | N | N (x = a, x = a, x = a) |  | N | N |
| ✱24·482 | N | N (x = a, x = a, x = a, x = a) |  | N | N |
| ✱24·49 | S | S |  | N | N |
| ✱24·491 | N | N (x = a, x = a, x = a) |  | N | N |
| ✱24·492 | N | N (x = a, x = a, F) |  | N | N |
| ✱24·493 | N | N (x = a, x = a, x = a) |  | N | N |
| ✱24·494 | N | N (x = a, x = a, x = a, x = a) |  | N | N |
| ✱24·495 | S | S |  | N | N |
| ✱24·51 | N | N (x = a) | yes | N | N |
| ✱24·52 | S | S |  | N | N |
| ✱24·53 | S | S |  | S | S |
| ✱24·54 | N | N (x = a) | yes | N | N |
| ✱24·55 | S | S |  | N | N |
| ✱24·56 | S | S |  | N | N |
| ✱24·561 | S | S |  | S | S |
| ✱24·57 | S | S |  | N | N |
| ✱24·571 | S | S |  | N | N |
| ✱24·6 | N | N (x = a, x = a) |  | N | N |
| ✱24·61 | N | N (x = a, x = a) |  | N | S |
| ✱24·62 | S | S |  | N | N |
| ✱24·63 | S | S |  | N | N |
| ✱25·1 | S | S |  | N | N |
| ✱25·101 | S | S |  | N | N |
| ✱25·102 | S | S |  | N | N |
| ✱25·103 | S | S |  | N | N |
| ✱25·104 | S | S |  | N | N |
| ✱25·105 | S | S |  | S | S |
| ✱25·11 | S | S |  | N | N |
| ✱25·12 | S | S |  | S | S |
| ✱25·13 | N | N (x = a) | yes | N | N |
| ✱25·14 | S | S |  | N | N |
| ✱25·141 | S | S |  | N | N |
| ✱25·15 | N | N (x = a) | yes | N | N |
| ✱25·17 | S | S |  | N | N |
| ✱25·21 | S | S |  | N | N |
| ✱25·22 | S | S |  | N | N |
| ✱25·23 | S | S |  | N | N |
| ✱25·24 | N | N (x = a) | yes | N | S |
| ✱25·26 | N | N (x = a) | yes | N | N |
| ✱25·27 | S | S |  | N | N |
| ✱25·3 | S | S |  | N | N |
| ✱25·31 | S | S |  | N | N |
| ✱25·311 | S | S |  | N | N |
| ✱25·312 | S | S |  | N | N |
| ✱25·313 | N | N (x = a, x = a) |  | N | N |
| ✱25·32 | N | N (x = a, x = a) |  | N | N |
| ✱25·33 | S | S |  | N | N |
| ✱25·34 | S | S |  | N | N |
| ✱25·35 | N | N (T, x = a) |  | N | N |
| ✱25·36 | N | N (F, x = a) |  | N | N |
| ✱25·37 | S (i) | S (i) |  | N | N |
| ✱25·38 | S | S |  | N | N |
| ✱25·39 | S | S |  | N | N |
| ✱25·4 | N | N (x = a, x = a) |  | N | N |
| ✱25·401 | S | S |  | N | N |
| ✱25·402 | S | S |  | N | N |
| ✱25·41 | N | N (x = a, x = a) |  | N | N |
| ✱25·411 | N | N (x = a, x = a) |  | N | N |
| ✱25·412 | S | S |  | N | N |
| ✱25·42 | S | S |  | N | N |
| ✱25·43 | S | S |  | N | N |
| ✱25·431 | S | S |  | N | N |
| ✱25·432 | S | S |  | N | N |
| ✱25·44 | S | S |  | N | N |
| ✱25·45 | S | S |  | N | N |
| ✱25·46 | S | S |  | N | N |
| ✱25·47 | N | N (x = a, x = a, F) |  | N | N |
| ✱25·48 | N | N (x = a, x = a, x = a, x = a, x = a, x = a) |  | N | N |
| ✱25·481 | N | N (x = a, x = a, x = a) |  | N | N |
| ✱25·482 | N | N (x = a, x = a, x = a, x = a) |  | N | N |
| ✱25·49 | S | S |  | N | N |
| ✱25·491 | N | N (x = a, x = a, x = a) |  | N | N |
| ✱25·492 | N | N (x = a, x = a, F) |  | N | N |
| ✱25·493 | N | N (x = a, x = a, x = a) |  | N | N |
| ✱25·494 | N | N (x = a, x = a, x = a, x = a) |  | N | N |
| ✱25·495 | S | S |  | N | N |
| ✱25·51 | N | N (x = a) | yes | N | N |
| ✱25·52 | S | S |  | N | N |
| ✱25·53 | S | S |  | S | S |
| ✱25·54 | N | N (x = a) | yes | N | N |
| ✱25·55 | S | S |  | N | N |
| ✱25·56 | S | S |  | N | N |
| ✱25·561 | S | S |  | S | S |
| ✱25·57 | S | S |  | N | N |
| ✱25·571 | S | S |  | N | N |
| ✱25·6 | N | N (x = a, x = a) |  | N | N |
| ✱25·61 | N | N (x = a, x = a) |  | N | S |
| ✱25·62 | S | S |  | N | N |
| ✱25·63 | S | S |  | N | N |
<!-- end propositions -->

</details>
