# PM 1910 ramified types with the axiom of reducibility: design and acceptance tests

The maintainer's decision: the main road is the 1910 ramified theory of types with the axiom of
reducibility (✱12·1, ✱12·11), "if it actually is consistent and usable". The 1925 second edition is
a later, separate pass.

Page numbers are those of the **1910 print** (Vol. I). They were read from the Distributed Proofreaders
transcription (Gutenberg #78050, `pg78050-images.html`), whose page markers follow the scan images, with
the formulas taken from its LaTeX source. The scan images themselves were not consulted (see test F3).

Code: `PM/Quant.lean` (types, syntax, styles and systems, rules, structures, soundness), `PM/Rules/`
(the opt-in rules), `PM/Pred/` (the styles of predicativity, currying and p. 56's second clause),
`PM/Systems.lean`, `PM/StylesEquiv.lean`, `PM/StylesDiffer.lean`, `PM/Reducibility/` (the other forms of the
axiom of reducibility, Introduction pp. 60–62), `PM/Models/` (the collapse model, the
finite coded model, structures of truth tables and constants, what comprehension forces at a structure's own variables, the Cohen model and three
variants of it),
`PM/Star12.lean`, `PM/Star13.lean`, `PM/Star14.lean`, `PM/Star20.lean`, `PM/Star21.lean`,
`PM/Star22.lean`, `PM/Star23.lean`, `PM/Star24.lean`, `PM/Star25.lean`,
`PM/Star30.lean`, `PM/Star31.lean`, `PM/MixedRelations.lean`, `PM/Star32.lean`, `PM/Star33.lean`,
`PM/Star34.lean`, `PM/Star35.lean`, `PM/Star36.lean`, `PM/Kinds.lean`, `PM/Star37.lean`, `PM/Star38.lean`,
`PM/Orders.lean` (order checker and golden tests), `PM/Trap.lean` (degenerate variable families),
`PM/Exotic.lean` (✱13·101 by an exotic term, a fact about the encoding),
`PM/IdentLowest.lean` (✱13·101 without ✱12·1 for functions built from predicative functions of individuals),
`PM/WithoutRed/` (which propositions of ✱12–✱25 and ✱30–✱38 need ✱12·1 or ✱12·11, [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md),
[REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md), and, at the lowest types, which of ✱40–✱81,
[REDUCIBILITY_MAP_40_TO_81.md](REDUCIBILITY_MAP_40_TO_81.md); mathematical induction without them,
[MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md) and [APPENDIX_B_INDUCTION.md](APPENDIX_B_INDUCTION.md)),
`PM/Vol1.lean` (entry file); checks `RedCheck.lean`, `StyleCheck.lean`, `ClauseSearch.lean`,
`AxiomCheck.lean`, `AllAxioms.lean`.

## 1. Decisions

Each decision is final for this pass. Each gives the page it rests on and the alternative rejected.
Where PM's text allows two readings, the decision also appears as an open question in §5.

### 1. Syntax: one many-sorted formula type

`QF (V : Ty → Type)`, with function variables bound in the PHOAS style already used for ✱9–✱11.

```
Ty  := ind | fn1 (a : Ty) (k : Nat) | fn2 (a b : Ty) (k : Nat)
QF  := atom P xs | app1 f x | app2 f x y | neg p | or p q | all {τ} (φ : V τ → QF V)
```

- **Unary and binary function types only.** PM states reducibility for one and two variables and says
  of more: "these assumptions are not indispensable for our purpose, and are therefore not made in this
  work" (p. 174). PM's later parts work with classes (one argument) and relations (two).
- **No type of propositions.** From ✱12 on, propositions "will no longer" occur as variables "except in
  a few isolated cases of which no subsequent use is made" (p. 172).
- **Rejected:** n-ary `fn (args : List Ty) (m : Nat)`. It needs a nested inductive with nested recursion
  in the model and gains nothing up to ✱12·11. It can be added later without restating anything, as
  `fn1`/`fn2` were added now.

### 2. Orders, and how types carry them

- `Ty.ord`: individuals 0; a function one above the highest order of its arguments, plus its excess `k`.
  Intro p. 56: "If the highest order of variable occurring in a function, whether as argument or as
  apparent variable, is a function of the nth order, then the function in which it occurs is of the
  n + 1th order". ✱12's summary says the same (p. 175, (2)).
- **The excess encoding.** `fn1 a k` has order `a.ord + 1 + k`. A type whose order is not above its
  arguments' orders cannot be written. (The idea of storing an excess is also in Pommeret's
  formalization. We took the idea only, no code.)
- **Orders are disjoint, not cumulative.** `fn1 a 0` and `fn1 a 1` are different types. This follows
  p. 168: "two different types are mutually exclusive".
- **Rejected:**
  - an explicit order `m` with a well-formedness side condition, which would admit junk types such as
    a first-order function of a second-order function;
  - Church's cumulative r-types.

### 3. (a) "Predicative": two styles (decision Q1, §5)

PM's text has two definitions.

- **Lowest order.** Intro p. 56: "We will define a function of one variable as *predicative* when it
  is of the next order above that of its argument, i.e. of the lowest order compatible with its having
  that argument". p. 174 can be taken in this sense: "for higher types of arguments, predicative functions take
  the place that first-order functions take in respect of individuals".
- **Matrix.** ✱12 p. 172: "A function is said to be *predicative* when it is a matrix", and "'Matrix'
  or 'predicative function' is a primitive idea". A matrix is "any function, of however many
  variables, which does not involve any apparent variables" (p. 169). p. 171: "A second-order matrix of
  one variable will be called a predicative second-order function of one variable".

**They come apart.** Take (x) . φ!x as a function of φ!ẑ (p. 171, (1)). It is of order 2, the lowest
order possible for an argument of order 1, so it is predicative by p. 56. It is not a matrix, so it is
not predicative by p. 172. Likewise (y) . ψ(x, y), a first-order function of x (p. 54): predicative by
p. 56, not by p. 172. Holmes calls the matrix definition "completely destructive" (Notes p. 4).

**Decision (maintainer, §5, Q1): both, as a deliberate, documented style choice.** Each reading is its own
module, and the proof system takes the style as a parameter (`Sys.style`, the same mechanism as the
rule capabilities of decision 13):
- `PM/Pred/Matrix.lean`, `Style.matrix`: comprehension at a predicative type (`fn1 a 0`, `fn2 a b 0`)
  accepts a formula only if it is a matrix (`IsMatrix`) AND passes the order check. The matrix test is
  conjoined with the order check, not put in its place (after an external review): φ!x with φ of order 2 is a
  matrix but not of order 1.
- `PM/Pred/LowestOrder.lean`, `Style.lowestOrder`: comprehension at `fn1 a k` accepts every formula
  that passes the order check at the order of `fn1 a k`.
- At non-predicative types (k > 0) the two styles accept the same formulas.
- `PM/Pred/Styles.lean` puts them side by side (`PredReading`, `Style.of`).

**The matrix style is primary** (the maintainer: "the more elegant one"), in the docs and the entry files
(`Style.primary`); the lowest-order style is the alternative (`Style.alternative`). Reasons:
- it is ✱12's own definition, where the formal system starts, and it is "a primitive idea" there
  (p. 172), so the formal reading should use it; p. 56 is in the informal Introduction, and the Preface says
  that the explanation of types in ✱12 "is stricter and is that which is assumed throughout the rest of the
  book" (p. viii);
- it is a syntactic test on the formula, with no arithmetic of orders beyond the order check that both
  styles share;
- PM's proofs never need comprehension, so the stricter style loses nothing that PM uses: every
  function PM forms comes from ✱12·1.

**What is the same in both.** The types: `Ty.pred1 a := fn1 a 0` and `Ty.pred2 a b := fn2 a b 0` are the
predicative functions of either reading, the lowest order compatible with the arguments, and PM's
φ!x̂ is a variable of type `pred1 a` in both. A matrix condition restricts which formulas
comprehension turns into such a value; it is not a range of values itself. (As an external review noted, this is not
to say that values of matrices cannot form a quantified range; the types `pred1 a` are such a range.)
✱12·1 and ✱12·11 (decision 7) have no side condition, so they are the same in both.

**What the choice changes.**
- `matrix_adm1_le`, `QThm.matrix_to_lowestOrder`: the matrix style admits no more than the
  lowest-order style, so every theorem of a system in the matrix style is a theorem of the same system
  in the lowest-order style.
- Golden tests (PM/Pred/Styles.lean), where each refusal takes a value of the argument: p. 171 (1) and
  p. 54 are admitted by the lowest-order style and refused by the matrix style at a predicative type;
  p. 171 (1) at a non-predicative type, and the matrix φ!x ⊃ ψ!x, are admitted by both; (φ) . φ!x as a
  predicative function of x is refused by both. These test the side condition of comprehension, a
  syntactic fact (`p171_compr_lowestOrder`, `p171_compr_matrix`), not derivability.
  `p171_lowestOrder_predicative` derives p. 171 (1)'s existential by the direct comprehension
  application, which both lowest-order styles accept and, given a first-order function variable, both
  matrix styles refuse; `p171_reducibility` derives it in every style by ✱12·1. In the matrix style with
  the p. 54 reading it is not a theorem of the predicative fragment by any route, as a schema uniform in
  the variable family (`not_qthm_p171_matrix_asArgument`, test S2); in the matrix style with the p. 55
  reading that is not proved either way (§6).
- **With reducibility the styles derive exactly the same theorems: `styles_equiv`** (PM/StylesEquiv.lean;
  the maintainer's item (i)). For either setting of comprehension `c` and any two styles,
  `QThm ⟨c, true, Style.of P R⟩ p ↔ QThm ⟨c, true, Style.of P' R'⟩ p`. The proof is an induction over
  derivations (`restyle`): at a predicative type the conclusion of comprehension is literally ✱12·1
  (✱12·11); at `fn1 a (k+1)`, ✱12·1 gives a predicative g with ψx ≡ₓ g!x, every style admits g!x there
  (`admitsPredApp_of`), comprehension in the target style gives f with g!x ≡ₓ f x, and ✱10·301
  (✱11·371) joins them. It uses no axioms, and it USES ✱12·1 / ✱12·11: it takes `[Reducibility S']`,
  and RedCheck.lean reports that `restyle`, `styles_equiv` and `styles_equiv_full` reach
  `Reducibility.red` (and `restyle` cites `QThm.red1` directly). This replaces the earlier unproved
  remark "same theorems either way" (after an external review) with a proof, for the system as built.
- **With comprehension and without reducibility the styles differ: `styles_not_equiv`**
  (PM/StylesDiffer.lean, test S2). In the system with comprehension and without ✱12·1 and ✱12·11, no two
  of the four styles prove the same formulas at every variable family: for any two, it is not the case
  that they prove the same formulas at every family. It is not a claim about each family: at the
  one-element family `U` every formula is a theorem of each (`trap_unit_compr_of`, PM/Trap.lean).
  Without comprehension the style is never consulted. Three schemas tell the styles apart, each uniform
  in the variable family and, where it has one, in its function variable:
  - ✱12·1 for (y) . ψ!(x, y), ψ a real variable for a predicative relation of individuals (`p54`; p. 54's
    first-order function (y) . ψ(x, y) with a variable for its matrix): a theorem of the lowest-order
    style with the p. 55 reading, by comprehension at that body, and not of the other three styles
    (`not_qthm_p54_matrix`, `not_qthm_p54_lowestOrder_asArgument`). When `V .ind` is inhabited, the
    lowest-order style with the p. 54 reading refuses that body because the variable ψ counts as an
    argument, which makes it of order 2 there (`p54_compr_lowestOrder_asArgument`). For p. 54's example
    with an atomic matrix in place of ψ!(x, y), as the golden tests write it
    (`check_order_universal_atom_p54`, `check_lowest_order_admits_universal_p54`), no such result is
    proved in the p. 54 reading;
  - p. 171 (1)'s existential (`p171`): a theorem of both lowest-order styles, and not of the matrix style
    with the p. 54 reading (`not_qthm_p171_matrix_asArgument`);
  - ✱12·11 for the relation (x, φ) ↦ g x, g a second-order function variable of individuals and φ an idle
    first-order argument (`red2Idle`): a theorem of both p. 55 styles, which admit g x at the
    predicative type `pred2 ind (pred1 ind)` (order 2, g counted at its own order 2), and not of the two
    p. 54 styles (`not_qthm_red2Idle_asArgument`).

  The negative halves hold with or without comprehension. They are shown in three variants of the Cohen
  model (PM/Models/Graded.lean), in which the predicative functions of low order take crisp or clopen
  truth values (clopen means decided up to double negation at every condition beyond a fixed depth).
  Each is evaluated at its own variables, so it covers every exotic term: every formula that the style
  admits at a restricted type, exotic or not, has its values in the restricted class, whereas the
  particular instance of the displayed body used in the countermodel has a value outside that class,
  ruling out an admitted exotic representative for that instance. With `QThm.matrix_to_lowestOrder` and
  `QThm.asArgument_to_ownOrder`
  (every theorem of a p. 54 style is one of the p. 55 style with the same reading of "predicative"), in
  each reading of real variables the matrix style proves strictly fewer formulas than the lowest-order
  style, and in each reading of "predicative" the p. 54 reading strictly fewer than the p. 55 reading,
  over all variable families (at each family the weaker style proves no more, and not the same formulas
  at every family).
  Whether every theorem of the lowest-order style with the p. 54 reading is one of the matrix style with
  the p. 55 reading is open: `p171` is the candidate against it, and whether the matrix style with the
  p. 55 reading proves it is not proved either way (§6). All of this is about the systems as encoded here
  (`QThm` with the styles of PM/Pred/), not about PM's own system.
- "Both must pass": every PM theorem of ✱10's method (✱9–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 so far, and the lifted copies of ✱2–✱5) is
  stated for an arbitrary system, so for both styles; `StyleCheck.lean` instantiates each of these PM
  propositions (3123 in release 16.1.0) under each style and named system and reports the result (§3, test S1). Consistency is proved for both styles in both models
  (`consistent_of_style`, `consistent_collapse_of_style`).

**Arguments of a predicative function need not be predicative.** p. 174: "Let fu be a function, of
any order, of an argument u, which may itself be either an individual or a function of any order". So
in `pred1 a`, `a` is any type, including a non-predicative `fn1 b (k+1)`. p. 172 says that in practice
all *variables* will be individuals or matrices. Our types allow that practice without forcing it.

**Rejected:** KLN's restriction of contexts to predicative types. In that system reducibility "cannot
even" be stated (KLN 2002, Rem. 42).

**Several arguments.** p. 56 states the lowest-order rule for several arguments explicitly, right
before the disputed clause: "If a function has several arguments, and the highest order of function
occurring among the arguments is the nth, we call the function predicative if it is of the n + 1th
order, i.e. again, if it is of the lowest order compatible with its having the arguments it has." So
`pred2 a b` (the maximum argument order plus one) is directly supported by p. 56 (after an external review;
the sentence this note quoted before, "If the highest order of variable occurring in a function …", is
a paragraph earlier on the same page and says the same for orders in general). ✱12·11 has functions of two
arguments too, "a predicative function of those variables, i.e. to a matrix" (p. 174); it covers the same case, by
the other definition of "predicative". The clause that follows, "A function of
several arguments is predicative if there is one of its arguments such that, when the other arguments
have values assigned to them, we obtain a predicative function of the one undetermined argument",
agrees with that rule within this encoding (both partial applications evaluated at `()` in `U`, with
the same body order; the maintainer's item (iii), searched): see Q4 (§5) and PM/Pred/Curry.lean.

### 4. Real and apparent function variables

**Real function variables are Lean functions.** PM writes "φx" for "a function (φ or f) whose order,
relatively to its argument, is not given", and "such a function will not be used as an apparent variable"
(p. 173). In
Lean it is a formula with a hole, `φ : V a → QF V`, exactly as for every real function variable of
✱9–✱11. Substituting a formula for it is Lean instantiation, which is how PM uses real variables
(✱9·15 p. 138, ✱10·122 p. 146: if there is a proposition φa, "there is a function φx̂").

**Apparent function variables are object variables.** They have a type `fn1 a k` or `fn2 a b k` and
are applied by `app1` or `app2` (f!x, f!(x, y)). PM uses only predicative ones ("this restriction
involves no loss of generality", p. 173). Non-predicative types exist and can be quantified over,
since p. 173 allows it once "we suppose its order previously fixed", and our types fix the order.

**Rejected:** real function variables as object variables of a function type with a stated order (the
prototype's `red1 (φ : V (fn1 a m))`). Every use of ✱13·101 at a formula (✱13·16 at ẑ = x, ✱14 at
x = b, …) would then need three extra steps:
- comprehension to get a variable;
- an order proof;
- an elimination.

PM does none of this; it substitutes. `q12_1_var` keeps that shape as a corollary, and `q12_1_of_var`
shows the two shapes agree (decision 7).

### 5. The order check: two readings of a real function variable (decision Q3, §5)

**Decision (maintainer, §5, Q3): both readings, as styles; both must pass.** Each is its own
module, and it combines with either reading of "predicative" (decision 3), giving four styles
`Style.of P R` (PM/Pred/Styles.lean):
- `PM/Pred/RealOwnOrder.lean`, `Lvl`: a real function variable counts with its own order (p. 55). The
  default.
- `PM/Pred/RealAsArgument.lean`, `LvlArg`: it counts as an argument and raises the order (p. 54, p. 170:
  "φ!x" is "a function of two variables, namely φ!ẑ and x"). The only difference from `Lvl` is a strict
  inequality for applied function variables, which matters only for the free ones (parameters): an
  apparent variable's quantifier already requires its order to be below n, and the function's own
  argument is always of lower order than the function.
- Golden tests (PM/Pred/Styles.lean): φ!x with φ real of order 1 is admitted at `pred1 ind` in the p. 55
  styles and, given an individual variable, refused in the p. 54 styles; at `fn1 ind 1` both admit it;
  (x) . φ!x as a function of φ passes both order checks. These test the side condition of comprehension
  (`realPhi_compr_ownOrder`, `realPhi_compr_asArgument`), a syntactic fact. They say nothing about the
  derivability of (∃g) : φ!x ≡ₓ g!x: that is a theorem of every system, in every style, without
  comprehension or ✱12·1, since φ itself is a witness (`realPhi_every_system`). What differs between the
  styles is whether the direct comprehension application is accepted.
- `styles_equiv` covers all four styles: with reducibility they derive the same theorems;
  `styles_equiv_real` states the p. 55 / p. 54 case for `Sys.full`. `StyleCheck.lean`, in
  release 16.1.0: all 3123 PM propositions pass in `Sys.full` of each of the four styles.

The p. 55 reading is the default because it is what p. 55 says outright about the case at issue, and
because it is partial application (below): the p. 54 order is that of the same body as a function of φ
and x together.

`Lvl p n` (p. 55 reading) holds when p may be a value of a function of order n:
- every apparent variable in p has order below n;
- every function variable applied in p has order at most n;
- n ≥ 1, since individuals have order 0.

A *real* function variable counts with its own order m, not m + 1. This follows p. 55: "if
f!(φ!ẑ, x) is φ!x, the assignment of a value to φ gives us a predicative function of x". So
comprehension at `pred1 ind` accepts φ!x, with φ real and of order 1. (The existential
(∃g) : g!x ≡ₓ φ!x does not depend on that: φ itself is a witness, `realPhi_every_system`.)

The order of the *function* x̂ ↦ ψx is `fnOrder a ψ = max (a.ord + 1) (order of ψx)` (PM/Orders.lean).
It is decided at the one-element variable family `U` (`lvl_iff_order`, with a `Decidable` instance).

The p. 54 reading (`LvlArg`) counts a real variable φ as an argument that raises the order of φ!x to 2.
That is the order of φ!x as a function of φ *and* x (pp. 54, 170), and, given an individual variable,
it refuses φ!x to comprehension at `pred1 ind` (the existential itself still holds, with φ as witness).
Before the maintainer's decision it was rejected for that reason; it is now the alternative style.

**The p. 55 reading is partial application** (the maintainer's item (ii): "syntactic sugar"?). φ!x seen as a
function of (φ, x) and φ!x with φ fixed, seen as a function of x, are the same body as a
two-parameter function and as a one-parameter closure. `curry_order` (PM/Pred/Curry.lean) makes this a
checked fact: `fnOrder2 a b ψ = max (a.ord + 1) (fnOrder b (ψ φ))`, the order of the two-argument
function is the larger of the first argument's lowest compatible order and the order of the partial
application. `phi_x_two_views`: φ!x has order 2 as a function of (φ!ẑ, x) (pp. 54, 170) and is
predicative as a function of x with φ fixed (p. 55). Golden tests add p. 55's other case: with a
first-order function as apparent variable the partial application is of order 2. Partial application
is also how this encoding reads p. 56's second clause ("when the other arguments have values assigned
to them"), which links this to Q4.

### 6. (b) Comprehension

The decision is to **keep** comprehension (maintainer, §5, Q2: as its own module, marked for what it
is for), as the constructors `compr1` and `compr2`, available in a system with `compr` (class
`Comprehension S`, PM/Rules/Comprehension.lean, decision 13):

```
compr1 (_ : S.compr = true) (ψ : V a → QF V) (h : S.style.adm1 k ψ) :
  ⊢ (∃f : fn1 a k) : ψx . ≡ₓ . f x
```

**Warrant.** ✱9·15 (p. 138) and ✱10·122 (p. 146): "If, for some a, there is a proposition φa, then
there is a function φx̂". Applied to an apparent variable over functions of order m, with ✱10·24 (or
✱10·1), this gives an existential whose witness is that function. PM licenses functions of a given
order to be formed from formulas whose variables are of lower order: pp. 54–56, 169–171, and p. 172,
"non-predicative functions always result from such as are predicative by means of generalization".

**The side condition** is the style's (decisions 3 and 5): the order check (`Lvl`, p. 55, or `LvlArg`,
p. 54) at the order of the type of f, and, in the matrix style at a predicative type, the matrix test.

**Honest limits.**
- PM never states comprehension as a proposition, and PM's proofs in ✱13–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97, as formalized here, do not
  use it: ✱12·1 and ✱12·11 give a predicative equivalent of *every* formula, as a function of one argument or
  of two. For example, ✱14·17 gets (∃χ) : χ!x ≡ₓ x = b from ✱12·1 (p. 188).
- So comprehension is our reading. In release 16.1.0, of the 3123 declarations RedCheck.lean treats as PM
  propositions, exactly one uses it, the helper `q12_1_of_var`; besides the rule itself, 4948 other
  declarations, none of them a PM proposition, do; their kinds are listed there
  ([VERIFICATION.md](VERIFICATION.md#which-theorem-needs-which-rule)).

**If it were dropped:** every numbered theorem of ✱13–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 here would still be provable, since none of
them uses comprehension (RedCheck.lean): where they need a predicative function they take it from ✱12·1 or
✱12·11, as PM does. Two things would be lost:
1. the check `q12_1_of_var`: "✱12·1 for a function variable of order m" plus comprehension at order
   m gives ✱12·1 for every formula of that order, without `red1`. This shows that, assuming
   comprehension, taking φ as a formula (decision 4) adds nothing beyond "✱12·1 at every order", for
   formulas that are uniformly order-bounded (one order m bounds ψx for every x). Exotic HOAS bodies
   whose order is not uniformly bounded are not covered (after an external review);
2. a predicative fragment (the rules without `red1`/`red2`) that can say anything about function
   variables, such as ✱13·101 for functions built from predicative functions of individuals
   (PM/IdentLowest.lean). That fragment matters for the 1925 pass. What systems without these rules
   prove of ✱12–✱25, with comprehension given by clauses and not by a style, is in
   [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md).

### 7. ✱12·1 and ✱12·11

Primitive constructors `red1` and `red2`, with PM's shape (p. 174):

```
✱12·1   ⊢ : (∃f) : φx . ≡ₓ . f!x            red1 (φ : V a → QF V)       : (∃f : pred1 a)   : φx ≡ₓ f!x
✱12·11  ⊢ : (∃f) : φ(x, y) . ≡ₓ,ᵧ . f!(x, y)  red2 (φ : V a → V b → QF V) : (∃f : pred2 a b) : φ(x, y) ≡ₓ,ᵧ f!(x, y)
```

- φ is a real variable of any order (decision 4). The order is that of whatever formula is put for
  it, and there is no side condition.
- f is apparent and of the predicative type. "Every propositional function is equivalent, for all its
  values, to some predicative function of the same argument or arguments" (p. 174).
- "This assumption … is to be made whatever may be the type of their arguments" (p. 174): `a` and `b`
  are Lean parameters (decision 8).
- PM/Star12.lean restates both with PM's macros ≡ₓ (✱10·03) and ≡ₓ,ᵧ (✱11·06), as `q12_1` and
  `q12_11`.
- **✱12 has no other numbered propositions and no definitions.** Its primitive idea "matrix or
  predicative function" (p. 172) is the type `pred1 a` (decision 3). The rest of ✱12 is prose about
  types and orders, covered by decisions 2, 3 and 5 and by PM/Orders.lean.
- **Rejected:**
  - f of the *same* order as φ (Pommeret's constructor). That does not reduce the order, which is the
    point of the axiom (pp. 173–174).
  - ✱12·1 as an informal meta-axiom (KLN).
  - Landini's reading, in which all bindable variables are predicative and ✱12·1 is impredicative
    comprehension (IEP). Our predicative types with `red1` contain that system. Our non-predicative
    types are an addition that PM's p. 173 allows.

### 8. (c) Typical ambiguity

A Lean theorem is a schema: its types are implicit parameters (`{a b : Ty}`, `{τ : Ty}`), and each use
is elaborated at specific types.
- p. 172: "if we prove any proposition on the assumption that one of our variables is an individual,
  and another is a function of order n, the proof will still hold if, in place of an individual, we
  take a function of order m, and in place of our function of order n we take a function of order
  n + m, with corresponding changes for any other variables that may be involved".
- p. 169: "only the relative types of variables are relevant".
- ✱20 (p. 198): the definition of "Cls", "like many future definitions, is ambiguous as to type".

Lean's parameters are more general than PM's uniform shift: any assignment of types that makes the
formula well-typed. Every instance is still a statement at fixed types, which is what PM asserts.

PM's remark is about a proof, and a theorem about derivations states it so. If a formula is a theorem of `QThm` at every
variable family, so is the formula with a type put for the type of individuals throughout: always without comprehension
(`QThm.raise`, `PM/Types/Raise.lean`), and with it under a condition (`QThm.raise_iff`). The same holds for proofs
written out as finite data (`PM/Types/Finite.lean`; [TYPICAL_AMBIGUITY.md](TYPICAL_AMBIGUITY.md)).

Most of PM's formulas are printed without types, and the types are gathered from them. Here all are written with their
types, so which types a printed formula can have is not a question that the library can put, except for a small part of
the signs: [SIGNIFICANCE.md](SIGNIFICANCE.md).

A mismatch of types inside one proof is a Lean type error. That is the role of ✱10·221's identification
of variables (✱13·3's note, p. 180). It is so because the library's theorems are stated for any family `V` of
variables. In one particular family, variables of two of PM's types may be of the same Lean type.

**Rejected:**
- object-level type variables with order inequalities (Holmes 2003's ML-style polymorphism);
- Lean universe polymorphism, which applies only to a shallow embedding.

### 9. Definitions and incomplete symbols

✱13·01–✱13·03, ✱14·01–✱14·04 and ✱20·01–✱20·02 are `@[reducible]` macros, like ✱1·01 and ✱10·01. So
"⊢ ✱13·1 [✱4·2 . (✱13·01)]" is literally ✱4·2.

**Descriptions and classes are incomplete symbols** (pp. 66–67, 181, 196–197), so they have no term
constructor. Their macros take the condition and the context:
- `desc φ ψ` is [(ιx)(φx)] . ψ(ιx)(φx) (✱14·01, p. 184); `desc2 φ ψ f` and `desc2r φ ψ f` are the two
  orders of elimination of two descriptions (✱14·03, ✱14·04);
- `cls ψ f` is f{ẑ(ψz)} (✱20·01, pp. 197, 199).

**The scope is the placement of the context, so it is always explicit.**
- `desc φ (fun z => ∼χ z)` and `∼(desc φ χ)` are the two scopes of ∼χ(ιx)(φx).
- PM's conventions that an unmarked description has the smallest scope, and that of two descriptions
  the one written first has the larger (p. 182), are not mechanized: the author picks the scope when
  writing the term, and the ✱14 statements pick it as PM does.
- Identity of classes eliminates the first class first: "ẑ(ψz) is to have a larger scope than ẑ(χz)
  because it occurs first" (p. 201, `clsEq`).
- Greek letters (✱20, pp. 197–199, 203, 208) are written by the defining function of the class. A real
  α stands for "some expression of the form ẑ(ψz)" (p. 203): a formula with a hole `ψ`, of any order. An
  apparent α stands for ẑ(φ!z) with φ the apparent variable (p. 198): `clsAll F`, `clsEx F` (✱20·07,
  ✱20·071) bind φ and put φ!ẑ for α. An expression fα is a Lean function `F` of the defining function,
  with each occurrence of the class eliminated by ✱20·01 where it stands, under ✱14's conventions
  (p. 197: the smallest scope unless marked, so `x ∈ α` is `clsMem x α`) and with descriptions wider
  than classes (p. 204). A generic "f{ẑ(ψz)}" of PM's general propositions is `cls ψ f` (p. 199: "'fα'
  therefore stands for 'f{ẑ(φz)}'"). Descriptions of classes are `descCls` (✱20·072). This applies the
  decision above to Greek letters; it adds no term constructor. Capital letters for relations (✱21,
  p. 212) are treated the same way, with formulas of two holes (`rel`, `relAll`, `relEx`, `descRel`).
  Classes of classes (✱20·08·081) and their ✱21 analogues are built as printed, with φ of type
  `pred1 (pred1 a)` and each layer of elimination one named lemma (§5, Q6;
  [CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md)).

**Rejected:** ι and ẑ as term constructors. That would make them complete symbols, contrary to PM.

### 10. Quantifier base

✱10's alternative method, unchanged (pp. 143–144; docs/STAR9_DESIGN.md).

### 11. Soundness and consistency

**Structures.** A `QModel` (PM/Quant.lean) gives each type a set of values, application `ap1`/`ap2`
of function values, abstraction `lam1`/`lam2` with `ap (lam g) x = g x`, the letters, and a Boolean
quantifier for each type with its specification. Orders are not seen.
- `qsound` covers every constructor, including `compr1`, `compr2`, `red1` and `red2`, for every system
  `S` (every combination of rules and every style). The witness is the value `lam (x ↦ ⟦φx⟧)`. The
  proof uses no axioms.

**The collapse model** (PM/Models/Collapse.lean), the general one: `Ty.den D`, a function of any order
denotes a Boolean function of its arguments. `QModel.collapse` builds a structure from any domain,
letters and quantifier oracles; `QModel.classical` supplies classical oracles (`classicalAll`) at every
type, for any domain. With reducibility, PM 1910 is no stronger than the simple theory of types
(Holmes 2023), so forgetting orders gives a model. `classicalAll`, its specification and
`QModel.classical` use `propext`, `Classical.choice` and `Quot.sound`, necessarily.

**The finite coded model** (PM/Models/Finite.lean; the maintainer's decision on Q5, §5). Values are
coded by shapes (empty, unit, Booleans, pairs); the values of a function type are the truth tables of
the Boolean functions of its argument values (`Sh.pow`, with `Sh.ap`, `Sh.lam`, `Sh.ap_lam`), and every
quantifier is computed by enumeration (`Sh.all`, `Sh.all_spec`). `finModel D R` is the structure with
individuals of shape D; `twoModel` has two individuals and `emptyModel` none. About 150 lines, as
estimated. Everything in it uses no axioms. `tagFinModel D R` is the same with a tag (a Boolean) beside
each truth table, which application ignores, so that formally equivalent functions need not be identical
("two functions may well be formally equivalent without being identical", p. 87); `tagModel` has one
individual.

**Consistency** is stated at a structure's own variables (`consistent S`, at `twoModel.den`), and for
the theorems that hold at every V (`consistent_all S`), which is how every PM theorem here is stated.
Both are proved for every system `S`, so for every combination of rules and styles, and both use no
axioms. So do the eight counter-model theorems, which evaluate in `twoModel`, `emptyModel` or `tagModel` by
computation (the ✱14 ones include a quantifier over the four predicative functions of individuals, the ✱20 one over
the 32 tagged predicative functions of predicative functions); the counter-structure of ✱13, which
evaluates in `ordStruct` by `qsound_base`; and
the countervaluation of p. 10, a ✱1–✱5 formula evaluated in `twoModel` through `liftThm`.

The model is a consistency proof relative to Lean's type theory with no axioms. It forgets orders like
the collapse model, so it cannot show that comprehension without ✱12·1 is weaker (F4). In none of the
four styles can a two-valued structure at its own variables (`qsound_of_predicativeSound`); the Cohen
model, whose truth values are the regular sets of forcing conditions, does, in each of them, for ✱12·1 at
a second-order function variable of individuals, as a schema uniform in the variable family and the
function (`not_qthm_12_1_nonpred_without_red`; [SEMANTICS.md](SEMANTICS.md)).

### 12. Degenerate variable families (Trap 1)

`QThm` is defined for every V. At a family whose function types are not full ranges, ✱10·11 can say
too much; at the two families below ✱12·1 then proves everything (PM/Trap.lean):
- `trap_empty`: (ι)/1 is empty;
- `trap_unit`: every type has exactly one variable.

`trap_unit` shows that requiring non-empty function types (a natural repair) would
not help. `trap_unit_compr` (from an external review) does the same at `U` with comprehension in place of
✱12·1, so the limitation also affects the comprehension-only fragment, not only reducibility.

**Decision.** The rule is not repaired.
- Every PM theorem is a Lean theorem *for every* V, so it holds at every structure's variables.
- Consistency is stated at a structure's variables, or for ∀-V theorems.
- `QThm` at an arbitrary V is never presented as PM's system.

**Rejected:** an eigenvariable form of ✱10·11 over explicit contexts. It would change the statement or
proof of every ✱10–✱11 theorem.

### 13. Rules as opt-in capabilities (decision Q2, §5; ruling 74)

The proof system is `QThm S` for a system `S : Sys V` over the family of variables `V` (PM/Quant.lean):
two flags, `compr` and `red`, and a style of predicativity (decision 3). The constructors `compr1`/`compr2` need a proof of `S.compr = true`,
and `red1`/`red2` a proof of `S.red = true`. Each rule is its own module with its PM warrant in the
header, and a class that supplies the proof:
- `PM/Rules/Reducibility.lean`: `class Reducibility S` (✱12·1, ✱12·11, p. 174);
- `PM/Rules/Comprehension.lean`: `class Comprehension S` (✱9·15, ✱10·122; our reading, decision 6).

**What Lean enforces, and what is convention.** Lean enforces that a rule is enabled in the system: a
proof that uses `red1` must supply a proof of `S.red = true`, and for an arbitrary `S` it has to get one
from a hypothesis. It does not enforce the form of that hypothesis: a theorem taking
`(h : S.red = true)` can call `QThm.red1 h φ` without `[Reducibility S]` (as an external review pointed out). That is
not a way around the rule (the evidence is equivalent to the capability), but the dependency is then
not shown by the class. That a theorem using a rule takes the class in its signature
(`theorem q13_101 [Reducibility S] …`) is the repository's convention, and `RedCheck.lean` checks it
(below), including that route. Reaching a rule shows that a proof uses it, not that the rule is
logically necessary for the theorem (after an external review); the absence of a cycle in the constant
graph only makes the reachability exact. A theorem that uses no rule holds in every system, including
later ones (the 1925 pass will add an `Extensionality` capability). `QThm.mono` lifts a derivation to
any system with more rules and a more permissive style. `PM/Systems.lean` names four systems: `Sys.full` (both rules),
`Sys.reducibility` (PM's own route), `Sys.predicative` (comprehension only) and `Sys.base` (neither).

Every ✱1–✱11 proof is unchanged; their statements gained the parameter `S`. The ✱12–✱20 theorems that
use ✱12·1 gained `[Reducibility S]`, found by compiling (Lean refuses the proof without some evidence
of `S.red = true`, and the class was the evidence given); the list
was the same 29 that the old after-the-fact scan found. The theorems added since (✱13·3 and the rest of ✱14)
state the class where they use the rule; RedCheck confirms each.

`RedCheck.lean` checks the convention from the proof terms, in two ways. (1) It follows the constants
used by each declaration, transitively, as `#print axioms` does, and reports which reach the class
field `Reducibility.red` or `Comprehension.compr`. (2) It follows only proof terms (the values of
constants) and reports which reach the constructors `QThm.red1`/`red2` or `QThm.compr1`/`compr2`; this
catches evidence supplied other than by the class, directly or through any helper lemma. It does not
look inside recursors, `casesOn`, `below`/`brecOn`, `noConfusion` or matchers, whose types name every
constructor, so that a proof by induction on `QThm`, such as `qsound`, does not count as using every
rule. A declaration uses a rule if either analysis finds it; that is compared with whether the class
occurs in the declaration's type. Result, in release 16.1.0: 2748 PM propositions use reducibility, 1 uses comprehension
(the two analyses agree on all 3123), and 0 disagree with their signatures. The test
`RedCheckTest.red_with_explicit_evidence` (in RedCheck.lean; from an external review) calls
`QThm.red1` with explicit evidence and no class: RedCheck flags it, and fails if it does not.

**Rejected:**
- the earlier after-the-fact scan alone, with `QThm`'s type unchanged: the dependency was invisible in
  the statements;
- a second inductive per system: it would duplicate every rule-lemma of ✱10–✱11 (`qsyl`, `q10_11_27`, …).
  With one parameterised inductive, those lemmas are stated once for every `S`.

**Revision (the maintainer's ruling 74): the system takes the family of variables.** The
style's fields quantified over the family (`adm1 : {V : Ty → Type} → {a : Ty} → Nat → (V a → QF V) →
Prop`), so `Style`, `Sys` and `OrderCheck` lived in `Type 1`, and `Style.mk` was the one statement in the
closure of the derivations that quantified over V below the top (measured by an external run on the
exported environment, whose closure is smaller than the census's; on the census's, below, there were
four). Now `Style V`, `Sys V` and `OrderCheck V` take V as a parameter, with the fields
at that V (`adm1 : {a : Ty} → Nat → (V a → QF V) → Prop`, `style : Style V`, `OrderCheck V := QF V →
Nat → Prop`), and `QThm {V} (S : Sys V)`, `Thm9 {V} (S : Sys V) R`, the classes, the four styles
(`Style.of P R : Style V`) and the named systems follow. The styles and systems are still defined once
for every V, as V-implicit definitions, so `Sys.full (Style.of .matrix R)` reads as before; a theorem
still quantifies over V at the top and takes `{S : Sys V}` at that V. Nothing PM states changes: a
derivation uses its system at one family only, so a system at that family is all it ever used. The
statements whose system is used at a family other than the one they quantify over take it there
(`consistent (S : Sys twoModel.den)`, the traps at `Sys U` and `Sys Vbad`); those that quantify over
every family inside the statement (`consistent_all`, the counter-models `not_qthm_…`) take a system at
every family, `S : (V : Ty → Type) → Sys V`, which says at least as much, since any system of the old
kind gives one at every family. Measured after the change, at `8b40786`, on the kernel census's closure
of the derivation theorems (1,289 theorems, 2,727 constants there): no PM statement there quantifies over a type
below the top, also with type synonyms such as `OrderCheck` unfolded (before: `Style.mk`, `Style.rec`,
`Style.AdmitsPredApp.mk` and `.rec`, and with synonyms unfolded also `Style.matrix` and
`Style.lowestOrder`; of Lean core, `HEq.rec` does, over `Sort u`); no constructor field there is a type
or has a type that binds one (before: `Style`'s `adm1`, `adm2` and `Style.AdmitsPredApp`'s `app1`,
`app2`); and no sort
`Type 1` or higher is written there (before: `Style`, `Sys`, `OrderCheck`), which the census's ratchet
keeps so (docs/KERNEL_CENSUS.md). That is narrower than "nothing there needs `Type 1`": constants were
then used at universe level 2 (`Type 1`) by 48 declarations of the closure, all of them there before
the change; five have come since, three of them with the kinds of argument of PM/Star38.lean. The 48 are Lean core's classes with an `outParam (Type w)` argument (`HAdd` …), equalities of
types in no-confusion constructions and decidable equality (`PM.F9.PF.noConfusion` compares the
parameter V), what Lean generates for structural recursion and constructor elimination (`PM.Ty.below`,
`PM.F.below` …), and the
trap's degenerate family `PM.Vbad`, defined by cases into `Type` (`PM.Ty.casesOn.{2}`); the census
lists all 53 (docs/KERNEL_CENSUS.md, "universe levels above `Type`"), and its ratchet now pins them
(tests/expected_levels.txt).
The theorems derived, StyleCheck's table and RedCheck's report are unchanged.

## 2. What was built

File lengths are for release 16.1.0.

| File | Lines | Contents |
|---|---|---|
| `PM/Quant.lean` | 316 | `Ty` with `fn1`/`fn2` and `Ty.ord`, `pred1`/`pred2`; `QF.app1`/`app2`; `Style V`, `OrderCheck V`, `Sys V`; `QThm S` with gated `compr1`, `compr2`, `red1`, `red2`; `QThm.mono`; `QModel` (values, application, abstraction), `qsound` |
| `PM/Rules/Reducibility.lean`, `PM/Rules/Comprehension.lean` | 25, 41 | the classes `Reducibility S`, `Comprehension S` with their PM warrants; `comprehension1`, `comprehension2` |
| `PM/Systems.lean` | 33 | `Sys.full`, `Sys.reducibility`, `Sys.predicative`, `Sys.base` and their instances |
| `PM/Pred/RealOwnOrder.lean`, `PM/Pred/RealAsArgument.lean` | 29, 74 | `Lvl` (p. 55), `LvlArg` (p. 54) with its decision procedure at `U` |
| `PM/Pred/Matrix.lean`, `PM/Pred/LowestOrder.lean` | 40, 26 | `IsMatrix`, `Style.matrix` (p. 172, primary); `Style.lowestOrder` (p. 56) |
| `PM/Pred/Styles.lean` | 215 | `PredReading`, `RealReading`, `Style.of` (four styles); `QThm.matrix_to_lowestOrder`; golden tests where the styles differ; `p171_…`, `realPhi_…`; `consistent_of_style`, `consistent_collapse_of_style` |
| `PM/StylesEquiv.lean` | 119 | `qex_chain`, `restyle`, `admitsPredApp_of`, `styles_equiv`, `styles_equiv_full`, `styles_equiv_real` |
| `PM/StylesDiffer.lean` | 283 | `asArgument_adm1_le`, `asArgument_adm2_le`, `QThm.asArgument_to_ownOrder`; the schemas `p54`, `red2Idle` with their comprehension side conditions; `p54_lowestOrder_compr`, `p171_lowestOrder_compr`, `red2Idle_ownOrder`, `p54_reducibility`, `red2Idle_reducibility`; `not_qthm_p54_matrix`, `not_qthm_p54_lowestOrder_asArgument`, `not_qthm_p171_matrix_asArgument`, `not_qthm_red2Idle_asArgument`; `not_same_of_schema`, `styles_not_equiv` (test S2) |
| `PM/Reducibility/Extension.lean` | 260 | `QThmWith S Ax`, `RedAx`, `qthmWith_red_iff`, `qthmWith_sound`; derivations from hypotheses (`Der`); `Arity`, `Arity.rep`, `Arity.respects_of_rep` |
| `PM/Reducibility/Combination.lean` | 503 | p. 61's unary alternative (`CombAx1`), its binary analogue (`CombAx2`) and both together (`CombAx`); `qthm_of_comb`, `comb_red1_iff_ident`, `comb_red2_iff_agree2`, `comb_lower_all`, `comb_lower_ex`, `Generated`, `red1_of_generated`, `red2_of_generated`, `comb_iff_red_dec`; `not_comb_12_1`, `not_comb1_12_11`, `not_qthm_comb1_without_red` (B13) |
| `PM/Reducibility/NthOrder.lean` | 727 | p. 61's n-th order form (`NthAx`); `Ty.relabel`, `QF.relabel`, `qthm_relabel`, `red_iff_nth`, `nth_iff_red`, `full_to_nth`, `full_to_nth_converse_fails`, `not_full_to_nth_converse`; `identAt`, `clsAt`, `identAt_imp_of_nth`; `nthAx_of_full`, `not_nth_12_1`, `not_nth_13_101`, `not_red_nth` (B14) |
| `PM/Reducibility/Classes.lean` | 89 | classes as objects of the types of `Ty` (`ClassAx`): `red1_of_classAx`, `classAx_inconsistent`, `class_type_eq_ind`; why B12 is not stated over them |
| `PM/Reducibility/ClassTypes.lean` | 470 | types with classes and relations (`CTy`), formulas with x ∈ α and xRy (`CQF`), systems (`CSys`, `CThm`), derivations (`CDer`); `red1_of_classes`, `red2_of_relations`, `red1_of_relations`; `CSys.existence`, `existence_red1`, `existence_red2`, `existence_iff` (B12) |
| `PM/Reducibility/ExistenceOfClasses.lean` | 591 | classes read as functions (`CQF.tr`, `tr_hasClass`); `existence_conservative`; `CSys.graded`, `graded_conservative`, `not_red1_of_graded`; finite structures (`CQF.eval`, `CThm.sound`), `existence_consistent`, `not_existence_of_red`, `not_red1_without_compr` (B12) |
| `PM/Reducibility/ClassContrasts.lean` | 318 | what the proof of p. 60 uses: `CSys.existenceNoMem`, `membership_needs_comprehension`, `existenceNoMem_red1`; `CSys.existenceNext`, `order_of_membership`. The identity of classes when they share the range of functions: `idByRelation`, `sharedRange_with_identity`, `existence_identity_not_conservative`, `graded_identity_not_conservative` (B12) |
| `PM/Models/Tables.lean` | 108 | `evalS_rep1`, `evalS_rep2`; `tableStruct`: truth tables or constants, chosen independently for each excess and each arity |
| `PM/Pred/Curry.lean` | 163 | `fnOrder2`, `curry_order`, `phi_x_two_views`; `second_clause_iff_lowestOrder`, `second_clause_matrix_iff`, `anyLe_iff_le_maxL` |
| `PM/Models/Collapse.lean`, `PM/Models/Finite.lean` | 54, 334 | `Ty.den`, `QModel.collapse`, `classicalAll`, `QModel.classical`, `consistent_collapse`; shapes `Sh`, `finModel`, `twoModel`, `emptyModel`, `consistent`, `consistent_all`, four counter-models; the countervaluation of p. 10 (`not_thm_syll_regrouped`); `Ty.shTag`, `tagFinModel`, `tagModel` (function values with a tag); `QStruct`, `QF.evalS`, `qsound_base`, `not_qthm_of_struct`, `Ty.shOrd`, `ordStruct` (a structure that sees orders, for the systems without comprehension and ✱12·1) |
| `PM/Models/OwnVariables.lean` | 273 | `QF.verum`, `boolFormula`, `boolFormula2`, `adm1_boolFormula`, `adm2_boolFormula`; `predicativeSound`, `represented_of_predicativeSound`, `represented2_of_predicativeSound`, `evalS_red1_of_predicativeSound`, `evalS_red2_of_predicativeSound`, `qsound_struct`, `qsound_of_predicativeSound`; `not_predicativeSound_of_omits`, `not_predicativeSound_ordStruct` |
| `PM/Models/Cohen.lean` | 388 | conditions (`Cohen.Ext`), truth values (`Cohen.TV`: forcing's negation, conjunction, disjunction, quantifier), crisp values (`CTV`, `Val`), the structure (`Cohen.den`, `Cohen.eval`), `crisp_of_lvl`, `Cohen.sound`; the generic function (`Cohen.bit`, `Cohen.gen`, `Cohen.generic`), `Cohen.not_valid_red1_generic`; `LvlArg.toLvl`, `adm1_lvl`, `adm2_lvl`; `not_qthm_12_1_nonpred_without_red` |
| `PM/Models/Graded.lean` | 619 | variants of the Cohen model: `lowAt`, `KVal`, `Graded.den`, `Graded.eval`, `Graded.sound`; `Clopen`; crisp values at the predicative types of order at most 2 (`crisp_of_lvlArg`, `sound_crisp`, `genericC`, `not_valid_red2Idle_generic`); clopen values there (`clopen_of_matrix`, `sound_clopen`, `phiL`, `not_valid_p171`); clopen values at the functions of order 1 (`clopen_of_matrix1`, `crisp_of_lvlArg1`, `sound_order1_matrix`, `sound_order1_lowestOrder_asArgument`, `relBad`, `not_valid_p54`); the first-order function `badT` whose universal quantification is not clopen (`not_iff_clopen`) |
| `PM/Star12.lean` | 80 | ✱12·1, ✱12·11 with PM's macros; variable-shape corollaries; `q12_1_of_var` |
| `PM/Star13.lean` | 296 | ✱13·01–✱13·03 (macros); all 25 numbered propositions ✱13·1–✱13·3; in `Sys.base`, ✱13·101 is not a theorem for a second-order function of individuals, as a schema uniform in the variable family and the displayed arguments (`not_qthm_ident_nonpred_without_red`, B11) |
| `PM/Star14.lean` | 994 | ✱14·01–✱14·04 (macros); the 47 numbered propositions ✱14·1–✱14·34, ✱14·3 as a schema (`q14_3`, with `TruthFn`, `qtfnCongr`); two counter-models, for scope and for ✱14·17 with ⊃_ψ (p. 188) |
| `PM/Star20.lean` | 1118 | ✱20·01, ✱20·02, ✱20·03, ✱20·04–✱20·081 (macros), class identity, Greek letters, classes of classes (`Cls`, `clsCls`, `memCls`, `clsApp`; [CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md)); 53 of the 55 numbered propositions ✱20·1–✱20·81 (all but ✱20·631, ✱20·632 on significance); class analogues of ✱10·1, ✱10·24, and of ✱20·3 for classes of classes (`qcls20_3`); PM's expressions of classes of terms (`ClsExpr`) and their extensionality (`clsExpr_ext`, p. 200); typical-ambiguity checks; a counter-model for p. 87 (`not_qthm_cls_ident_fn`) |
| `PM/Star21.lean` | 905 | ✱21·01, ✱21·02, ✱21·03, ✱21·07–✱21·083 (macros), identity of relations, relations of relations and classes of relations; 46 of the 48 numbered propositions ✱21·1–✱21·71 (all but ✱21·631, ✱21·632); two-variable forms of ✱10·32, ✱10·321, ✱10·43; `qelim1_2`, `qelim2` (✱21·701–✱21·705); `qrelCls20_3`; `RelExpr`, `relExpr_ext` (p. 213) |
| `PM/Star22.lean` | 732 | ✱22·01–✱22·05, ✱22·53, ✱22·71 (macros, with the notation ⊂, ∩, ∪, −); all 72 numbered propositions ✱22·1–✱22·95; ✱20·18 for an extensional expression (`qcls20_18`); `clsExt_neg`, `clsExt_compl`; `ClsExpr.clsSubset_left`, `ClsExpr.clsSubset_right` |
| `PM/Star23.lean` | 859 | ✱23·01–✱23·05, ✱23·53, ✱23·71 (macros, with the notation ⪽, ∩̇, ⊍, ∸); all 72 numbered propositions ✱23·1–✱23·95, each proved as the analogous ✱22 proposition; ✱21·18 for an extensional expression (`qrel21_18`); `relExt_neg`, `relExt_compl`; `RelExpr.relSubset_left`, `RelExpr.relSubset_right` |
| `PM/Star24.lean` | 1129 | ✱24·01–✱24·03 (macros, with the notation 𝐕, Λ); all 70 numbered propositions ✱24·1–✱24·63; chains of identities of classes (`≐`, joined by ✱20·22); ✱20·18 for an expression whose value is a class (`qclsEqCongr`); ✱20·53 for an extensional expression (`qcls20_53`); ✱22·68 with the common factor second (`qclsDistribRight`) |
| `PM/Star25.lean` | 1226 | ✱25·01–✱25·03 (macros, with the notation 𝐕̇, Λ̇); all 70 numbered propositions ✱25·1–✱25·63, each proved as the analogous ✱24 proposition; chains of identities of relations (`≑`, joined by ✱21·22); ✱21·18 for an expression whose value is a relation (`qrelEqCongr`, `RelExpr.relOf`, `rel_expr`); ✱21·53 for an extensional expression (`qrel21_53`); ✱23·68 with the common factor second (`qrelDistribRight`) |
| `PM/Star30.lean` | 457 | ✱30·01, ✱30·02 (macros, with the notation R ʻ y, R ʻ S ʻ y); all 31 numbered propositions ✱30·1–✱30·52; ✱14·28 with two descriptions (`qdescSelf`); the change of scope in ✱30·501's Dem. (`qdescScopeProd`) |
| `PM/Star31.lean` | 661 | ✱31·01, ✱31·02 (macros, with the notation P̆), Cnv a relation of relations; all 25 numbered propositions ✱31·1–✱31·52; ✱30·01 and ✱30·02 for relations of relations (`relDescFun`, `relDescFunDesc`, `Cnv ʻ P`); ✱21·3 for relations of relations given by an expression extensional in each argument (`qrelRel21_3`); ✱21·57 for an extensional context (`qrel21_57`), and ✱30·31 and ✱30·4 for a description of a relation with an extensional condition (`qrel30_31`, `qrel30_4`); P̆ put for Cnv'P (`qcnvAt`, `qcnvAtRel`, `qcnvAt2`); `RelExpr` lemmas for R = X, R Ψ Y and a description's scope; counter-models to ✱31·51 and ✱31·52 without the premise that f is extensional |
| `PM/MixedRelations.lean` | 604 | ✱21·08 and ✱21·081 read at five further pairs of arguments (macros): a class and an individual, a class and a relation, an individual and a relation, two classes, and a relation of a class to an individual beside a relation; their ✱21·3 for a defining expression extensional in each class and relation argument (five instances of `qmixed21_3`, the fifth at a real A extensional in its class); ✱30·3, ✱30·4 (for an extensional condition) and ✱20·57 (for an extensional context) for a description of a class; analogues of some of ✱21's propositions on identity and descriptions, and of ✱14·21, ✱30·3 and ✱30·4, for a symbol eliminated as ✱21·08 eliminates one, under the premises stated there (`namespace Sym`); the step from a predicative such symbol to a real one (`Sym.iff_of_apparent`) |
| `PM/Star32.lean` | 714 | ✱32·01–✱32·04 (macros, with the notation R⃗, R⃖, `sg`, `gs`); all 38 numbered propositions ✱32·1–✱32·42, ✱32·2, ✱32·201, ✱32·25 and ✱32·251 for any real A; ✱30·01 for these relations and for sg'Q (`clsDescFun`, `relDescFunAR`, `clsDescFunDesc`); a class put for a description of it (`qdescClsAt` and the lemmas after it), R⃗ for sg'R (`qsgAt`) |
| `PM/Star33.lean` | 1448 | ✱33·01–✱33·04 (macros, with the notation 𝐃, ᗡ, 𝐂, 𝐅); all 69 numbered propositions ✱33·1–✱33·62, ✱33·29 with three types and ✱33·28 with one (a check theorem has it with three); ✱33·24 and ✱33·241 for D'R and ᗡ'R where the terms of R may be of two types (`qdomNonempty`, `qcdomNonempty`, `qdomNull`, `qcdomNull`); ✱10·11 with ✱20·43, ✱22·1, ✱22·33, ✱22·34, ✱24·14 and ✱24·51 for descriptions of classes; F⃗ and D⃖ (`relReferentsIR`, `relRelataCR`), the identity of relations of a class to a relation, and classes of relations (`relKC`, `relClsEq`, `descRelCls`) |
| `PM/Star34.lean` | 1159 | ✱34·01, ✱34·02, ✱34·03, ✱34·22 (macros, with the notations R ❘ S, R², R³); all 53 numbered propositions ✱34·1–✱34·85, ✱34·12 with S⃗'z where the print has S⃗'x; `qcnvEqI` and `qcnvEqR` (Cnv'M = R and R = F(Cnv'P) from pointwise equivalence, the latter for F built pointwise by `RelExpr`); ✱24·5 and ✱24·51 for the product of two descriptions |
| `PM/Star35.lean` | 2024 | ✱35·01–✱35·05, ✱35·24, ✱35·25, ✱35·27 (macros, with the notations α ↿ R, R ↾ β, α ↿ R ↾ β, α ⇡ β); all 97 numbered propositions ✱35·1–✱35·942, ✱35·89 as its authors corrected it, ✱35·93, ✱35·931 and ✱35·932 with the premise that φ is extensional in the class, and ✱35·93–✱35·942 for relations whose terms have one type (check theorems have ✱35·93, ✱35·931, ✱35·94 and ✱35·941 for two); `ClsExpr` proofs for the propositions R(α) = T(α) and γΨR(α), the defining formulas of the relations being built pointwise by `ClsExpr` (`ClsExpr.relEq`, `ClsExpr.relCRHolds`); ✱22·33, ✱24·5 and ✱24·51 for a description and a class; a description inside the argument of another (`clsDescFunRDesc`, `qdescFunRDesc`); ✱14·18 for a description of a class (`qdescClsAll`); a class put for a description in an expression that need not be extensional (`qdescClsSome`); counter-models to ✱35·93, ✱35·931 and ✱35·932 without their premise |
| `PM/Star36.lean` | 289 | ✱36·01 (a macro, with the notation P ⥏ α); all 23 numbered propositions ✱36·11–✱36·4; α = β implies F(α) = F(β) for a relation F(α) whose defining formula is built pointwise by `ClsExpr` (`qrelEqOfCls`) |
| `PM/Kinds.lean` | 1077 | classes, relations and descriptions for arguments of any kind with the laws `Kind.IsKind`: terms, classes, classes of classes, and relations between terms, classes or one of each; analogues at those kinds of propositions of ✱14, ✱20, ✱21 and ✱30, and of ✱33·11, ✱33·111, ✱34·42, ✱37·1, ✱37·13, ✱37·28, ✱37·35, ✱37·353, ✱37·45, ✱37·6, ✱37·601, ✱37·62–✱37·66 and ✱37·68, for extensional expressions where the statement names that premise |
| `PM/Star37.lean` | 2320 | ✱37·01–✱37·05, ✱37·371 (macros, with the notations R ʻʻ β, R₍∈₎, R ʻʻʻ κ, E‼ R ʻʻ β), ✱37·01 for four kinds of relation; all 132 numbered propositions ✱37·1–✱37·82, ✱37·706, ✱37·707, ✱37·71, ✱37·711, ✱37·712 and ✱37·713 with the premise that the function ψ or κ of a class is extensional; relations of a term to a class (`relIC`); identity, inclusion, V, Λ, ∃!, descriptions and apparent classes for classes of classes; a description inside the argument of '' (`qimgDesc`, `qdescEqFAt`); counter-models to the six without their premise, and to (R̆)_∈ = Cnv'(R_∈) for every R |
| `PM/Star38.lean` | 1034 | the kinds of argument as an inductive type (`Arg`: the terms of a type, the classes of any kind of thing, the relations of any kind of thing to any other), with f{X} for each (`Arg.el`) and the laws of `PM/Kinds.lean` for all (`Arg.isKind`); ✱38·01, ✱38·02, ✱38·03 (macros `opLeft`, `opRight`, `opImg`); all 13 numbered propositions ✱38·1–✱38·31, for any function ♀ with the condition `Double` (✱38·31 without it too, as a check theorem), ✱38·1, ✱38·101, ✱38·11, ✱38·12, ✱38·22 and ✱38·23 with the premise that a real letter is given by a predicative function; the condition for ∩, ∪, ∩̇, ⊍, \|, ↿, ↾, ⥏ and ↑, and for a function that `ClsExpr` builds (`Double.ofClsExpr`); the premise for a letter that `ClsExpr` or `RelExpr` builds (`Arg.given_clsExpr`, `Arg.given_relExpr`); x ♀ y as a description (`DoubleDesc`); counter-models to the six without their premise, to ✱38·101 with PM's printed condition on ♀ alone, and to R\| = \|R for every R |
| `PM/KindCalculus.lean` | 455 | definitions of ✱22 to ✱25 for things of any kind that `Arg` lists (macros, with the notations ∈ₖ, ⊂ₖ, ∩ₖ, ∪ₖ, −ₖ, =ₖ, 𝐕ₖ, Λₖ, ∃!ₖ and those for relations); analogues of ✱20·3, ✱20·43, ✱21·3 and ✱21·43, and of the propositions of ✱22, ✱23, ✱24 and ✱25 that ✱40 to ✱43 use; what is proved, of an extensional function, for the members that predicative functions give, for every member (`qofMem`) |
| `PM/KindRelations.lean` | 290 | R̆, R⃗, R⃖, D, ᗡ, C, F and E!!R''β for things of any kind (macros); a class put for R⃗'Y, R⃖'X, D'R, ᗡ'R or C'R (`KFun`); analogues of the propositions of ✱31, ✱32, ✱33 and ✱37 that ✱40 uses |
| `PM/Star40.lean` | 1359 | ✱40·01, ✱40·02 (macros, with the notations pʻκ, sʻκ), for a class of classes of things of any kind; all 63 numbered propositions ✱40·1–✱40·81, ✱40·18 as its authors corrected it, ✱40·1 with the premise that a predicative function gives x, ✱40·62 that one gives R, and ✱40·7 with the condition `Double` on ♀; counter-models to the three without it |
| `PM/KindProducts.lean` | 519 | ❘, ↿, ↾, ⥏ and Cnv for things of any kind (macros, with the notations ❘ₖ, ↿ₖ, ↾ₖ, ⥏ₖ), and R❘, ❘R, α↿, ↾α and ⥏α as relations; relations that belong to a function (`KRel`), and descriptions with a known value (`KIs`); analogues of the propositions of ✱31 and ✱33 to ✱38 that ✱41 to ✱43 use |
| `PM/Star41.lean` | 966 | ✱41·01, ✱41·02 (macros, with the notations ṗʻλ, ṡʻλ), for a class of relations of things of any two kinds; all 43 numbered propositions ✱41·1–✱41·6, ✱41·1 with the premise that predicative functions give x and y; counter-models to it without the premise on x and without that on y |
| `PM/Star42.lean` | 383 | s, p, F² and F³ as relations (macros); all 9 numbered propositions ✱42·1–✱42·31, ✱42·2, ✱42·21 and ✱42·22 with the premise that a predicative function gives P; counter-models to the three without it |
| `PM/Star43.lean` | 753 | ✱43·01 (macro, with the notation ‖ₖ); all 37 numbered propositions ✱43·1–✱43·51, ✱43·491 with β for the printed α, and fifteen with the premise that a predicative function gives Q, P or R; counter-models to the fifteen without it and to ✱43·491 as printed |
| `PM/KindUnits.lean` | 636 | ≠, α ↿ R ↾ β, α ↑ β, Cls and Rel for things of any kind (macros, with the notations ≠ₖ, ⇡ₖ, 𝐂𝐥𝐬ₖ, 𝐑𝐞𝐥ₖ); steps under a hypothesis that implies that a predicative function gives a letter; analogues of the propositions of ✱13, ✱14, ✱20 to ✱25, ✱31, ✱33 to ✱35 and ✱37 that ✱50 to ✱52 use |
| `PM/Star50.lean` | 967 | ✱50·01, ✱50·02 (macros, with the notations 𝐈ₖ, 𝐉ₖ), for things of any kind; all 51 numbered propositions ✱50·1–✱50·761, twelve with the premise that a predicative function gives a real letter, and ✱50·13, ✱50·34 and ✱50·35 given a variable that the formula does not show; counter-models to the twelve without it, one for each letter; ∃̇!J for classes, given a variable of their members' type, and for relations, given a variable of the type of each of their two arguments, and that for individuals it is not a theorem (pp. 351–352) |
| `PM/Star51.lean` | 1243 | ✱51·01 (macro, with the notation ιₖ), and the class ŷ(y = x) that ι'x is; all 51 numbered propositions ✱51·1–✱51·59, 22 with the premise that a predicative function gives a real letter, and ✱51·234, ✱51·235, ✱51·238 and ✱51·239 with the premise that φ is extensional; counter-models to the 26 without it, one for each letter |
| `PM/Star52.lean` | 613 | ✱52·01 (macro, with the notation 𝟏ₖ), for classes of things of any kind; all 35 numbered propositions ✱52·1–✱52·7, ✱52·22, ✱52·31, ✱52·4 and ✱52·7 with the premise that a predicative function gives a real letter, and ✱52·601 and ✱52·602 with the premise that φ or ψ is extensional, and ✱52·23 and ✱52·24 given a variable that the formula does not show; counter-models to the six without it, one for each letter |
| `PM/KindCouples.lean` | 314 | further forms of propositions of ✱22 to ✱25 and ✱33 that ✱53 and ✱54 use, for things of any kind; ∪, ∩, −, ⊍ and ∩̇ of identical terms; steps for two descriptions at once and under a hypothesis; the class ŷ(y = x) ∪ ẑ(z = y) that ι'x ∪ ι'y is, and its members |
| `PM/Star53.lean` | 1276 | all 53 numbered propositions ✱53·01–✱53·641, for things of any kind, 28 with the premise that a predicative function gives a real letter; counter-models to the 28 without it, one for each letter; the first link of ✱53·35 by PM's second proof |
| `PM/Star54.lean` | 2157 | ✱54·01, ✱54·02 (macros, with the notations 𝟎ₖ, 𝟐ₖ), for classes of things of any kind; all 32 numbered propositions ✱54·1–✱54·6, fifteen with the premise that a predicative function gives a real letter, seven of them also with the premise that φ has equivalent values at identical pairs, at the pairs named (`PairExt`); ✱13·21 for a pair of things of any two kinds and such a φ; counter-models to the fifteen without them, one for each letter and one for each pair; ✱54·43 without ι, 1 and 2 |
| `PM/KindPairs.lean` | 250 | further forms of propositions of ✱23, ✱25, ✱31, ✱33, ✱35 and ✱37 that ✱55 uses, for things of any kind; ↑ of identical classes; ✱13·22 and ✱14·123 for a pair of things of any two kinds, the first for a function with equivalent values at identical pairs (`PairExt`) |
| `PM/WiderStatements.lean` | 128 | ✱50·76 and ✱50·761 where Q relates to things of any kind of which there is something; ✱37·71, ✱37·711, ✱37·712 and ✱37·713 for every κ that some φ! gives; check theorems, the numbered forms being in PM/Star50.lean and PM/Star37.lean |
| `PM/Star55.lean` | 3330 | ✱55·01, ✱55·02 (macros), and x↓ and ↓y as relations (with the notations ↓ₖ), for things of any two kinds; the relation ŷ(y = x) ↑ ẑ(z = y) that x ↓ y is; all 79 numbered propositions ✱55·1–✱55·64, 44 with the premise that a predicative function gives a real letter, and ✱55·41 and ✱55·42 with the premise `PairExt` on φ at x and y and at z and w; counter-models to the 46 without them, one for each letter and one for each premise on φ, and one to ✱55·41 with half of `PairExt`; ✱55·13 and ✱55·521 with another scope of x ↓ y |
| `PM/KindPairClasses.lean` | 152 | further forms of propositions that ✱56 uses, for things of any kind: ✱13·172, ✱14·124, ✱33·24 for the class that D'R or ᗡ'R is, ✱37·106 for a relation that belongs to a function, ✱51·4 from left to right; steps that put the relation of x ↓ y under (∃x) or (∃x, y) |
| `PM/Star56.lean` | 1277 | ✱56·01, ✱56·02, ✱56·03 (macros, with the notations 𝟐̇ₖ, 𝟐ᵣₖ, 𝟎ᵣₖ): 2̇ for relations between things of any two kinds, 2ᵣ for relations between things of one kind, and 0ᵣ, the description ι'Λ̇; all 47 numbered propositions ✱56·1–✱56·4, nine with the premise that a predicative function gives one or two real letters, and ✱56·24 and ✱56·25 given two variables that the formula does not show; counter-models to the nine without the premise, one for each letter, and one to ∃!2̇, on the variables of the model without individuals |
| `PM/KindParts.lean` | 332 | what ✱60 and ✱61 have in common, for things of any kind: a relation κ̂α̂{κ = β̂A(β, α)} for any A extensional in both its letters, with the class that it has to an α that a predicative function gives (`KRel.part…`); ∪ and ⊍ of descriptions; analogues of ✱22·43, ✱22·68, ✱22·72, ✱23·43 and ✱25·56; λ ∩ Rel = λ when a predicative function gives λ; three descriptions read at once |
| `PM/Star60.lean` | 821 | ✱60·01, ✱60·02, ✱60·03, ✱60·04 (macros, with the notations 𝐂𝐥ₖ, 𝐂𝐥𝐞𝐱ₖ, 𝐂𝐥𝐬²ₖ, 𝐂𝐥𝐬³ₖ), for classes of things of any kind; all 47 numbered propositions ✱60·1–✱60·72, 24 with the premise that a predicative function gives one or two real letters; counter-models to the 24 without the premise, one for each letter |
| `PM/Star61.lean` | 799 | ✱61·01, ✱61·02, ✱61·03, ✱61·04 (macros, with the notations 𝐑𝐥ₖ, 𝐑𝐥𝐞𝐱ₖ, 𝐑𝐞𝐥²ₖ, 𝐑𝐞𝐥³ₖ), for relations of things of any two kinds, Rel² being a class of relations between relations and Rel³ one of relations between those; all 44 numbered propositions ✱61·1–✱61·7, 22 with the premise that a predicative function gives one, two or four real letters; counter-models to the 22 without the premise, one for each letter |
| `PM/KindReferents.lean` | 58 | for ✱62: sg (✱32·03, with the notation 𝐬𝐠ₖ) for things of any two kinds; ✱33·21 for classes; ✱14·131, from left to right, for descriptions of any kind |
| `PM/Star62.lean` | 534 | ✱62·01 (a macro, with the notation ϵₖ): ∈ as a relation of things of any kind to classes of them, and ∈² (with the notation ϵ²ₖ), its second ∈ for classes of them; ∈ between two expressions, as in x ∈ α, α ∈ 1, Λ ∼∈ κ and R'α ∈ α, is that of ✱20, but for the first ∈ of ✱62·1; ∈ by itself, as in D'∈, R ⪽ ∈ and ∈'α, is the relation of ✱62·01; all 28 numbered propositions ✱62·1–✱62·57, six with the premise that a predicative function gives a real letter; counter-models to the six without the premise; the seven other propositions with an ∈ between two expressions once more, with the new meaning there |
| `PM/KindSides.lean` | 188 | for ✱70 and ✱71, for things of any kind: ✱22·45, ✱22·65, ✱24·34, ✱24·36, ✱31·33, ✱32·3–✱32·33, ✱33·2, ✱35·44, ✱35·441, ✱35·442, ✱37·13 and ✱37·301; y ∈ ᗡ'R and x ∈ D'R for the description and for the class, with no condition on R; ✱30·32, from left to right, and ✱30·4 for descriptions; `qgivenAll` |
| `PM/Star70.lean` | 1026 | ✱70·01 (a macro, with the notation ⟶ₖ): α → β, the class of the relations R with R⃗''ᗡ'R ⊂ α and R⃖''D'R ⊂ β; all 43 numbered propositions ✱70·1–✱70·63, had for both sides from lemmas for a relation that belongs to a function whose values are classes; 21 with the premise that a predicative function gives R, and a counter-model to each without it; ✱70·6 with a class of its own in the consequent (`qprodSided`) |
| `PM/Star71.lean` | 2304 | 1 → Cls, Cls → 1 and 1 → 1, for relations between things of any two kinds; all 139 numbered propositions ✱71·01–✱71·701; 48 with a premise on one letter, that a predicative function gives R, S, α or β, or that ψ is extensional, and a counter-model to each without it; ✱35·7 for any G; the authors' Dem. of ✱71·25 and their other one |
| `PM/KindImages.lean` | 281 | for ✱72 and ✱73, for things of any kind: gs (✱32·04, with the notation 𝐠𝐬ₖ); ✱14·15; ✱22·7, ✱24·51, ✱32·14, ✱32·15, ✱33·26, ✱33·261, ✱33·6, ✱33·61, ✱34·2, ✱34·7, ✱34·81, ✱34·85, ✱35·431, ✱35·452, ✱35·52, ✱37·2, ✱37·25, ✱37·26, ✱37·27, ✱37·4 and ✱37·401 |
| `PM/Star72.lean` | 2024 | all 114 numbered propositions ✱72·1–✱72·94, for relations between things of any two kinds; 20 with the premise that a predicative function gives one or two real letters, and ✱72·242 and ✱72·243 with the premise that φ and ψ are extensional; ✱72·14 for a sign ♀ with the condition of ✱38; counter-models to the 22 without the premise, one for each letter, and one to ✱72·14 with the printed part of its condition alone; line (4) of PM's Dem. of ✱72·57 and line (2) of that of ✱72·7 refuted with only the hypotheses that are printed on them |
| `PM/Star73.lean` | 2032 | ✱73·01, ✱73·02 (macros, with the notations 𝐬𝐦̄ₖ and 𝐬𝐦ₖ): α s̄m̄ β and sm, for classes of things of any two kinds; all 74 numbered propositions ✱73·03–✱73·88, 41 with the premise that a predicative function gives one or two real letters; counter-models to the 41 without it, one for each letter; the Schröder-Bernstein theorem (✱73·88); what α sm β comes to for classes of terms |
| `PM/KindLimits.lean` | 137 | for ✱74·1 to ✱74·531, for things of any kind: α ↿ Q ↾ β as a function of α and of β; ✱72·57 for the classes that D'Q and ᗡ'Q are; ✱35·66, ✱37·321 and ✱37·322; D'(Q_∈); R̆'R'y; the hypothesis of ✱74·521 turned into that of ✱74·52 |
| `PM/KindCorrelates.lean` | 305 | for ✱74·6 to ✱74·843, for things of any kind: 1 → Cls and Cls → 1 turned into each other for limited fields; (β ∪ γ) ↿ R and (s'κ) ↿ R in 1 → Cls; ✱74·701 for the class that ᗡ'Q is; the correlator A ↾ λ; a class of classes that comes back from its images |
| `PM/Star74.lean` | 1652 | all 86 numbered propositions ✱74·1–✱74·843, for relations between things of any two kinds; 30 with the premise that a predicative function gives one or two real letters; counter-models to the 30, one for each letter, without its premise and with that on the other letter where there are two; ✱74·761 with the whole hypothesis of ✱74·76; line (1) of PM's Dem. of ✱74·774 proved, and the equivalence from which line (3) of that of ✱74·84 starts refuted for some x and z |
| `PM/KindSubrelations.lean` | 40 | for ✱80 and ✱81, for things of any kind: ✱33·263 and ✱33·264 for the classes that D'R and ᗡ'R are; ι'x as a described class under a hypothesis; ∃!(ιμ)(Φμ) and μ ∈ D''(ιν)(Φν) for any description |
| `PM/KindLimitSums.lean` | 280 | for ✱80·1 to ✱80·69: inference under a hypothesis; for things of any kind ✱35·412 and ✱35·644 on R ↾ β, and ✱33·241 |
| `PM/KindRemainders.lean` | 138 | for ✱80·7 to ✱80·94 and ✱81, for things of any kind: ✱24·4 and ✱25·491 on sums less a term, the members of −α, and relations whose converse domains have no common member |
| `PM/Star80.lean` | 2491 | ✱80·01 (a macro, with the notation 𝚫ₖ): P_Δ, for a relation P between things of any two kinds; all 75 numbered propositions ✱80·1–✱80·94, 37 with the premise that a predicative function gives one, two or three real letters; counter-models to the 37 without any of their premises, one for each letter; ✱80·4 without its factor y ∈ κ |
| `PM/Star81.lean` | 730 | all 18 numbered propositions ✱81·1–✱81·31, eight with the premise that a predicative function gives two or three real letters; counter-models to the eight without any of their premises, one for each letter |
| `PM/KindProductSteps.lean` | 49 | for ✱82, for things of any kind: relative products and relations of 1 → Cls under a hypothesis |
| `PM/KindProductMaps.lean` | 40 | for ✱82: relative products and images under a hypothesis |
| `PM/Star82.lean` | 1697 | all 32 numbered propositions ✱82·2–✱82·53, 27 with the premise that a predicative function gives one or two real letters; ✱82·23, ✱82·231, ✱82·41 and ✱82·411 corrected, and their printed forms refuted; counter-models to the 27 without any of their premises, one for each letter |
| `PM/KindTypeClasses.lean` | 46 | ✱63·01, ✱63·02, ✱63·03 and ✱64·021 (macros): t'x, t₀'α, t₁'κ and t₁₀'α, each the class of all things of a kind |
| `PM/KindSelectedClasses.lean` | 39 | for ✱83: classes and domains under a hypothesis |
| `PM/Star83.lean` | 1279 | all 54 numbered propositions ✱83·1–✱83·904, 27 with the premise on one or two real letters; counter-models to the 27 without any of their premises, one for each letter; ✱83·54, ✱83·56, ✱83·57 and ✱83·73 without their factor κ ∩ λ = Λ |
| `PM/KindExclusiveImages.lean` | 54 | for ✱84, for things of any kind: membership and images under a hypothesis |
| `PM/Star84.lean` | 1079 | ✱84·01, ✱84·02 and ✱84·03 (macros): Cls² excl, Cl excl'γ and Cls ex² excl; all 50 numbered propositions ✱84·1–✱84·62, 20 with the premise on one or two real letters; counter-models to the 20 without any of their premises, one for each letter |
| `PM/KindRelationSums.lean` | 73 | for ✱85, for things of any kind: the sums ṡ'λ of classes of relations, and ṡ''D''λ |
| `PM/KindCoupleClasses.lean` | 25 | for ✱85·56: R ⊍ Λ̇ and α ∪ Λ, which predicative functions give |
| `PM/KindSubclassSelections.lean` | 94 | for ✱85: classes of referents and selections from sub-classes under a hypothesis |
| `PM/Star85.lean` | 1831 | ✱85·5 (a macro): P ↧ y; all 46 numbered propositions ✱85·1–✱85·81, 27 with the premise on one or two real letters; ✱85·72 corrected, and its printed form refuted; counter-models to the 27 without any of their premises, one for each letter |
| `PM/KindMultipliable.lean` | 45 | for ✱88: x ∈ ᗡ'R . α = R⃗'x ∪ ι'x and α ∈ κ . β = ι''α ∪ ι'α as functions of their letters |
| `PM/Star88.lean` | 921 | ✱88·01, ✱88·02 and ✱88·03 (macros): Rel Mult, Cls² Mult and Mult ax, the last with the kind of things that it is about; all 43 numbered propositions ✱88·1–✱88·53, nine with the premise that a predicative function gives one real letter; counter-models to them without any of their premises, one for each letter |
| `PM/KindHereditary.lean` | 133 | for ✱90 and later numbers, for things of any kind: classes that are hereditary for a relation, and propositions of ✱33, ✱34 and ✱37 |
| `PM/KindAncestrySteps.lean` | 42 | for ✱90: images and converses of sums of relations |
| `PM/Star90.lean` | 824 | ✱90·01 (a macro, with the notation ✱ₖ): R_✱; all 43 numbered propositions ✱90·1–✱90·42, 14 with the premise on one or two real letters, and ✱90·112 with the premise that identical things have equivalent φ; counter-models to them without any of their premises, one for each letter |
| `PM/KindPowerSteps.lean` | 83 | for ✱91·1 to ✱91·46: images and descriptions under a hypothesis |
| `PM/KindPowerSums.lean` | 24 | for ✱91·502 to ✱91·75: identity in a field, and images by a sum |
| `PM/Star91.lean` | 2048 | ✱91·01 to ✱91·05 (macros): R_st, R_ts, Pot'R, Potid'R and R_po; all 113 numbered propositions ✱91·1–✱91·75, 50 with the premise on one or two real letters and four with the premise on φ; counter-models to them without any of their premises, one for each letter, but that those for φ in ✱91·371 and ✱91·373 keep the premise on R |
| `PM/KindOneManyPowers.lean` | 54 | for ✱92: converses of products, and products with the converse of a one-many relation |
| `PM/Star92.lean` | 791 | all 41 numbered propositions ✱92·1–✱92·34, none with a premise that PM does not print |
| `PM/KindGenerations.lean` | 86 | for ✱93: α − β, α ∩ β and α ∩ γ − R''α as functions; Λ̇ and x ↓ y ⊍ y ↓ x for the refutations of printed forms |
| `PM/Star93.lean` | 1589 | ✱93·01, ✱93·02, ✱93·021 and ✱93·03 (macros): B, min_P, max_P and gen'P; all 57 numbered propositions ✱93·1–✱93·56, 25 with the premise on one or two real letters; ✱93·132 and ✱93·31 corrected, and the printed form of the first refuted; counter-models to them without any of their premises, one for each letter |
| `PM/KindPowerProducts.lean` | 31 | for ✱94 and ✱95·1 to ✱95·383: the relative product as a function of one factor |
| `PM/Star94.lean` | 596 | all 27 numbered propositions ✱94·12–✱94·64, none with a premise that PM does not print |
| `PM/KindEqualFactors.lean` | 161 | for ✱95·4 to ✱95·71: equal factors and domains under a hypothesis |
| `PM/Star95.lean` | 2964 | ✱95·01 (a macro): P ✱ Q; all 58 numbered propositions ✱95·1–✱95·71 and two without a number, eight with the premise on one or two real letters and three with the premise on φ; nine corrected, and with one of them the four that have its hypothesis, and the printed forms of eight refuted, six of them where there is a relation such as that of n + 1 to n; counter-models to them without any of their premises, one for each letter |
| `PM/KindPosterity.lean` | 33 | for ✱96·1 to ✱96·352: images and descriptions under a hypothesis |
| `PM/KindJunctions.lean` | 18 | for ✱96·4 to ✱96·52: values of a description under a hypothesis |
| `PM/Star96.lean` | 2276 | ✱96·01 and ✱96·02 (macros): I_R'x and J_R'x; all 82 numbered propositions ✱96·1–✱96·52 and five without a number, 20 with the premise on one or two real letters; one of the five corrected, and its printed form refuted; counter-models to them without any of their premises, one for each letter |
| `PM/Star97.lean` | 1784 | ✱97·01 (a macro): R⃡'x; all 51 numbered propositions ✱97·1–✱97·58, 14 with the premise on one or two real letters; ✱97·402 corrected, and its printed form refuted; counter-models to them without any of their premises, one for each letter |
| `PM/AsPrinted.lean` | 725 | twenty places of ✱14 to ✱74 in the 1910 print: the printed formula as a definition, and a counterexample under the stated reading and hypotheses (✱34·6: a step taken alone; ✱55·42: the strict reading of the dots) |
| `PM/AsPrinted90.lean` | 296 | the same for six lines of Dem.s of ✱91 to ✱97: ✱91·33, ✱93·36, ✱95·21, ✱95·302, ✱95·7 and ✱97·231 |
| `PM/Orders.lean` | 171 | decidable order checker; order tests |
| `PM/Trap.lean` | 94 | `trap_empty`, `trap_unit`, `trap_unit_compr`, `trap_unit_compr_of` |
| `PM/Exotic.lean` | 107 | `ident_imp_of_rep` (✱13·101's steps with line (1) a hypothesis), `nident_of_ne_compr`, `ident_imp_predicative_dec` (✱13·101 with comprehension and without ✱12·1, in each of the four styles, at a family whose variables of x's type have decidable equality, by an exotic term: a fact about the encoding, not about PM) |
| `PM/IdentLowest.lean` | 201 | `OfPred`, `ident_iff_ofPred` (with comprehension, with or without ✱12·1, in the two p. 55 styles, ✱13·12 for each function of an individual in `OfPred`, built from variables for predicative functions of individuals), `ident_symm_compr`; the steps, with a hypothesis in place of comprehension (`ident_iff_of_reps`, `impIff_neg`, `impIff_or`, `impIff_all`, `ident_left_congr`); `rep_imp_of_rep2`, `rep_of_rep2`, `red1_of_red2_compr` (when ✱12·11 gives ✱12·1) |
| `PM/WithoutRed/Basic.lean`, `PM/WithoutRed/Written.lean`, `PM/WithoutRed/Constant.lean`, `PM/WithoutRed/Struct.lean`, `PM/WithoutRed/Periodic.lean`, `PM/WithoutRed/Entries.lean`, `PM/WithoutRed/Steps.lean`, `PM/WithoutRed/Spare.lean`, `PM/WithoutRed/Selected.lean`, `PM/WithoutRed/Tableau.lean`, `PM/WithoutRed/NoComprehension.lean` | 303, 180, 436, 219, 594, 424, 178, 1659, 521, 275, 178 | which propositions of ✱12–✱25 need ✱12·1 or ✱12·11 ([REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md)): comprehension by clauses (`Built`, `Written`), `iff_written`; the structures `constS`, `ownS`, `Periodic.struct`, `Entries.struct` and their soundness; `not_12_1_ident`, `not_20_112_matrices`, `written_20_112`; meta code that looks for proofs without the axiom and for formulas at which a proposition fails; the results stated in full; and, with no comprehension either, meta code that looks for proofs by tableaux, and finite structures (`Few`) |
| `PM/WithoutRed/Presupposed.lean`, `PM/WithoutRed/Limit.lean`, `PM/WithoutRed/Absent.lean`, `PM/WithoutRed/Refute.lean`, `PM/WithoutRed/Domain.lean`, `PM/WithoutRed/Symbols.lean`, `PM/WithoutRed/Exchange.lean`, `PM/WithoutRed/EveryReading.lean`, `PM/WithoutRed/Tagged.lean`, `PM/WithoutRed/Given.lean`, `PM/WithoutRed/Assigned.lean` | 566, 476, 297, 660, 554, 98, 341, 749, 342, 1091, 194 | the same for ✱30–✱38 ([REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md)): comprehension for formulas with apparent variables (`Presupposes`); the structure `Limit.struct`; which definitions by ✱21·08 are absent from `Entries.struct` (`absent_cls`); meta code that refutes by these two structures; ✱33·13 and the domain of a relation; what the symbols for classes and relations come to in a structure; the structure `Exchange.struct`; the propositions of ✱33, ✱37 and ✱38 that fail in it; the structure `Tagged.struct`, for ✱38·3 where x and y are functions; proofs of others under `Presupposes`, of ✱37·71·711·712·713 for the κ and R for which a statement about a class is given, and of ✱38·1 for ∩ between classes of individuals (`inter_38_1`); and systems in which F!(φ!ẑ, x), F and φ being assigned, is granted as a function of x |
| `PM/WithoutRed/Supplied.lean`, `PM/WithoutRed/ByHand.lean`, `PM/WithoutRed/Renaming.lean`, `PM/WithoutRed/RenamingMatrices.lean`, `PM/WithoutRed/Far.lean`, `PM/WithoutRed/FromFacts.lean`, `PM/WithoutRed/NotGiven.lean`, `PM/WithoutRed/NotGivenClasses.lean`, `PM/WithoutRed/NotGivenBoth.lean`, `PM/WithoutRed/Closed.lean`, `PM/WithoutRed/NoProduct.lean`, `PM/WithoutRed/NoImage.lean`, `PM/WithoutRed/Contexts.lean`, `PM/WithoutRed/LimitContexts.lean`, `PM/WithoutRed/EmptyGiven.lean`, `PM/WithoutRed/WithContexts.lean`, `PM/WithoutRed/Uniform.lean` | 76, 164, 517, 439, 326, 138, 404, 301, 182, 684, 322, 318, 257, 118, 317, 226, 427 | the propositions of ✱30–✱38 that need more than the files above, and two extensions of the systems: what a description in a premiss makes given, and proofs with matrices (`Supplied`, `ByHand`); ✱38·22·23·3 for individuals on the third reading, by putting other letters for letters (`pred_38_3`); ✱38·2 for individuals under `LetteredLow` (`matrices_38_2`), and on the first reading for a class x, a predicative α and x ♀ y = c (`matrices_38_2_class`); the structure `Far.struct`, made from data that say what is far out, and 53 refutations in it under `MatricesOnly`; the structure `Closed.struct`, made from a choice of functions of individuals, and 47 refutations in it where a product R \| S or an image R‘‘β is not given; two extensions of the systems by statements about classes as functions of individuals (`withContexts`, `withStatements`); meta code that refutes in the first reading so extended (`failsWithContexts%`); what follows where α = Λ is given as a function of α (`EmptyGiven`), and the 22 propositions that the extensions make theorems; the structure `Uniform.struct`, and 11 refutations in it for ✱38 where classes and relations may stand for arguments (next row) |
| `PM/WithoutRed/Classes.lean`, `PM/WithoutRed/WithClasses.lean`, `PM/WithoutRed/RenamingClasses.lean`, `PM/WithoutRed/FiniteValues.lean`, `PM/WithoutRed/FiniteValuesRelations.lean`, `PM/WithoutRed/FiniteValuesByHand.lean`, `PM/WithoutRed/CountableValues.lean`, `PM/WithoutRed/FirstOrderFormulas.lean`, `PM/WithoutRed/FirstOrderStruct.lean`, `PM/WithoutRed/FirstOrderImages.lean`, `PM/WithoutRed/ClosedClasses.lean`, `PM/WithoutRed/Twofold.lean` | 405, 374, 101, 490, 164, 264, 453, 139, 374, 372, 376, 613 | ✱30–✱38 on the first two readings with more granted, above all statements about classes and relations of individuals: what is granted, and within which bounds the systems are (`ClassForm`, `withClasses`, `ForClasses`, `ClassesOnly`, `IndividualClasses`, `MatrixClasses`); what becomes a theorem, by the two cases in which α = Λ is given as a function of α and in which it is not (`classes%`), with four propositions by hand (`classes_37_24`), and ✱33·13 on the second reading if still more is granted (`back_33_13`); ✱38·2 for individuals (`letteredLow_classes`), and for a class x and a predicative α if x ♀ y = c (`classes_38_2_class`); three structures, in which a predicative function of classes depends near each argument on finitely many values of it (`FiniteValues.struct`, with meta code that refutes in it, `falls%`, and 67 refutations by hand), on countably many (`CountableValues.struct`, five refutations), or is defined by a first-order formula (`FirstOrder.struct`, two); `Closed.struct` again, for the first reading (`firstFails%`); and systems with functions of individuals for arguments and without the statements about classes (`withFunctions`; `Named` says of which functions a letter is assumed to have the values), with a structure in which ✱37·712 and ✱37·713 fail there (`Twofold.struct`) |
| `PM/WithoutRed/TwoRows.lean`, `PM/WithoutRed/Similar.lean`, `PM/WithoutRed/Rows.lean`, `PM/WithoutRed/SchroederBernstein.lean`, `PM/WithoutRed/SchroederBernsteinSteps.lean`, `PM/WithoutRed/SchroederBernsteinOrder.lean`, `PM/WithoutRed/SchroederBernsteinAssigned.lean`, `PM/WithoutRed/SchroederBernsteinRule.lean`, `PM/WithoutRed/Families.lean`, `PM/WithoutRed/SchroederBernsteinClasses.lean` | 343, 268, 276, 190, 265, 207, 144, 36, 456, 332 | ✱73·88, the Schröder-Bernstein theorem, without ✱12·1 and ✱12·11 ([SCHROEDER_BERNSTEIN.md](SCHROEDER_BERNSTEIN.md)): two rows of individuals and a count (`Rows.no_bijection`); what α sm β comes to in a structure (`PStruct.holds_sim`); the structures `Rows.struct` and `Families.struct` and their soundness; ✱73·88 and eight propositions before it on the three readings of "predicative" (`fails_73_88`), and ✱73·88 on the first two with classes and relations as arguments (`classes_fail_73_88`); the correlation of the second order (`second_order_73_88`, `not_12_11_joined`); a predicative one where, on the third reading, every F!(c, x) agrees with a predicative function of x (`assigned_73_88`), and what else that rule gives (`assigned_all`), ✱12·1 for the functions of one argument written out with predicative letters among it (`assigned_12_1`); ✱73·801·81·82·83·84 true in the first structure when written out (`Rows.written_steps`) |
| `PM/WithoutRed/SchroederBernsteinAnyOrder.lean`, `PM/WithoutRed/SchroederBernsteinOrders.lean`, `PM/WithoutRed/SimilarOrders.lean`, `PM/WithoutRed/ManyRows.lean`, `PM/WithoutRed/ManyRowsCount.lean`, `PM/WithoutRed/SchroederBernsteinSecondOrder.lean`, `PM/WithoutRed/SchroederBernsteinWeaker.lean`, `PM/WithoutRed/SchroederBernsteinSupposed.lean`, `PM/WithoutRed/CorrelationsOfEachOrder.lean`, `PM/WithoutRed/UnitClasses.lean`, `PM/WithoutRed/AssignedSections.lean`, `PM/WithoutRed/SchroederBernsteinSigns.lean`, `PM/WithoutRed/ColouredRows.lean`, `PM/WithoutRed/SchroederBernsteinPredicativeClasses.lean` | 238, 197, 108, 599, 333, 349, 346, 176, 305, 307, 155, 246, 442, 502 | ✱73·88 for relations of higher orders ([SCHROEDER_BERNSTEIN.md](SCHROEDER_BERNSTEIN.md#higher-orders)): a system that grants functions of every order (`sysOrdersFrm`); for given correlations of order n one of order n if n ≥ 3, and one of order n + 1 if n is 1 or 2 (`order_kept`, `order_raised`), and in general none of order n then (`first_order_fails`, `second_order_fails_predicative`), but one if n = 2 and unit classes are predicative (`second_order_with_units`); the pointwise reading of ✱70·11 (`pointwise_order_kept`); none of any order with the signs as they are defined (`signs_fail_orders`), but as when written out, from the second order on, in the pointwise reading of ✱70·11 with ✱20·01 changed to admit functions of the order in question (`redefined_kept`, `redefined_fails`); a second system, with assigned functions (`second_order_fails_assigned`); two classes with a correlation of order n + 1 and none of order n (`Moves.and_so_on`); ✱12·11 not a consequence of ✱73·88 (`weaker_than_12_11`) |
| `PM/WithoutRed/AllTypesByOrder.lean`, `PM/WithoutRed/AllTypes.lean`, `PM/WithoutRed/AllTypesPrinted.lean`, `PM/WithoutRed/AllTypesClasses.lean`, `PM/WithoutRed/AllTypesKinds.lean`, `PM/WithoutRed/IdentityByMatrices.lean` | 220, 319, 172, 167, 191, 129 | ✱33·11, ✱34·1 and ✱40·11 asserted for all types ([REDUCIBILITY_AT_ALL_TYPES.md](REDUCIBILITY_AT_ALL_TYPES.md)): `reducible2_iff_34_1`, `reducible1_iff_33_11` where a system grants what p. 56 calls predicative (`ByOrder`); the like for formulas of `Frm` with predicative letters (`written_iff_34_1`); identity of given classes and relations by matrices (`eq_coext`) |
| `PM/WithoutRed/MatrixStatement.lean`, `PM/WithoutRed/MatrixOperations.lean`, `PM/WithoutRed/MatrixCalculus.lean`, `PM/WithoutRed/MatrixFormulas.lean`, `PM/WithoutRed/MatrixConverse.lean`, `PM/WithoutRed/MatrixLetter.lean` | 153, 299, 254, 154, 157, 234 | ✱32·11, ✱33·11, ✱33·111, ✱34·1 and ✱42·12 asserted for individuals and all classes and relations built from them, "predicative" meaning a matrix: they hold if and only if every formula in one or two letters made from x ∈ α, xRy and X = Y defines a class or relation that is given (`krep_iff_five`), and matrices alone do not give them (`not_five_matrices`); ✱12·1 for a second-order letter stays open (`not_letter_five`) |
| `PM/WithoutRed/Induction/Formulas.lean`, `PM/WithoutRed/Induction/Ancestral.lean`, `PM/WithoutRed/Induction/Extensional.lean`, `PM/WithoutRed/Induction/Forcing.lean`, `PM/WithoutRed/Induction/Chains.lean`, `PM/WithoutRed/Induction/Structure.lean`, `PM/WithoutRed/Induction/Refuted.lean`, `PM/WithoutRed/Induction/Predicative.lean`, `PM/WithoutRed/Induction/NoDefinition.lean`, `PM/WithoutRed/Induction/Page55.lean`, `PM/WithoutRed/Induction/Grant.lean`, `PM/WithoutRed/Induction/MapWritten.lean`, `PM/WithoutRed/Induction/Relations.lean`, `PM/WithoutRed/Induction/Limits.lean` | 328, 230, 116, 208, 244, 355, 352, 107, 245, 273, 104, 235, 254, 101 | mathematical induction without ✱12·1 and ✱12·11 ([MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md)): comprehension by orders (`Wr`, `Orders`, `sysOrders`, `sysOwn`, `sys55`), R∗ with classes of one order (`anc`), the further primitive propositions `Ext`, the structure `chains` and its soundness; `not_89_29`, `not_89_33`, `not_89_34`, `no_formula`, `NoOrderEnough`; `grant_iff_red`, `both_89`, `own_12_1_alone`, `s55_12_1_alone`, `red1_not_89_29`, `not_89_16_3` |
| `PM/WithoutRed/AppendixB/Grammar.lean`, `PM/WithoutRed/AppendixB/Deduction.lean`, `PM/WithoutRed/AppendixB/Extensionality.lean`, `PM/WithoutRed/AppendixB/Inductive.lean`, `PM/WithoutRed/AppendixB/Identity.lean`, `PM/WithoutRed/AppendixB/Structure.lean`, `PM/WithoutRed/AppendixB/Refuted.lean`, `PM/WithoutRed/AppendixB/Support.lean`, `PM/WithoutRed/AppendixB/AllOrders.lean`, `PM/WithoutRed/AppendixB/Cantor.lean`, `PM/WithoutRed/AppendixB/Sums.lean`, `PM/WithoutRed/AppendixB/ImplicationA.lean`, `PM/WithoutRed/AppendixB/Infinity.lean` | 326, 151, 151, 322, 625, 322, 532, 443, 113, 189, 265, 179, 546 | mathematical induction in systems whose functions take arguments of every order ([APPENDIX_B_INDUCTION.md](APPENDIX_B_INDUCTION.md)), with a calculus of their own (`BThm`): `sysInd`, `sysAll`, `sys90`; `sysAll_ind`, `not_ind`, `sys90_not_ind`, `sysAll_not_red`, `sysAll_every`, `cantor`, `sum_exists`, `stroke_A`, `inf_not_ind` |
| `PM/Types/Raise.lean`, `PM/Types/Finite.lean`, `PM/Types/Examples.lean` | 347, 528, 197 | typical ambiguity as a theorem about proofs: `Ty.raise`, `QF.raise`, `QThm.raise_iff`, `QThm.raise`, `QThm.raise_full`, `QThm.raise_styles`; formulas and proofs as finite data (`QExpr`, `QProof`), `QProof.raise`, `QProof.lines_raise`, `QProof.toQThm`, `QProof.at_kind`; raised theorems, one finite proof, why the same family is not enough (`raise_needs_every_family`), and ∃!2 (`two_has_no_way_back`) |
| `PM/Types/Significance.lean`, `PM/Types/SignificancePilot.lean`, `PM/Types/TypeFinding.lean` | 720, 539, 1123 | a pilot on significance ([SIGNIFICANCE.md](SIGNIFICANCE.md)): signs and formulas without types (`Sign`, `Form`), kind compatibility under a fixed assignment (`Compat`), what a reading says (`Reads.den`, `PReads.den`), how PM's propositions determine the operations on classes and relations up to identity at admissible values of the letters (`Meaning.unique`), and that formulas are then equivalent, if this holds at all admissible values (`Meaning.form`); ✱63·5, ✱63·16, ✱64·231, ✱65·2 and ✱65·13 with 1, V ∈ V, ✱10·14 as on p. 146, and the fallacy of Vol. II, p. 35; a function that finds the kinds (`find`, `find_none`, `find_some`, `found_iff`) |
| `PM/Types/Star63To65.lean`, `PM/Types/RangeOfSignificance.lean`, `PM/Types/Star63To65Notes.lean`, `PM/Types/KindConditions.lean`, `PM/Types/TrueByShape.lean` | 821, 1158, 364, 229, 194 | ✱63 to ✱65 on significance ([SIGNIFICANCE_63_65.md](SIGNIFICANCE_63_65.md)): 109 propositions as printed, without types, the kinds at which each can be read (`table_kinds`), and that it is then a theorem in every system with ✱12·1 and ✱12·11 for all admissible values of the letters, but for three that are each equivalent to ∃!V at the type in question (`table_true`, `exists63_18`, `exists63_181`, `exists63_382`); the six with a general φ or f, for each φ and f that the signs of the pilot can write (`Determination`, `Value`, `Determinate`, `values_of_one`, `true_value`, `same_type_iff`, `range_is_type`, `true_part`); the definitions, ✱65 with a kind and a value for each occurrence of an ambiguous symbol (`occurrences_true`), and three proofs that cite a proposition for a part of it. No proposition of these chapters is proved by them for the record |
| `PM/Types/IndexArithmetic.lean` | 1551 | the indices of t in ✱63 ([TYPE_INDICES.md](TYPE_INDICES.md)): the kinds at which a row of t, t₀ and t₁ before a sign can be read (`reads_word`), when two such types can be compared (`compat_words`, `compat_one_sign`) and that they are then identical (`everywhere_words`), the law of p. 421 for all integers (`index_add`, `law421`), replacement at fixed types (`replace_word`, `replace_back`, `replace_iff`) and from theorem to theorem (`everywhere_of_replace`), chains of equivalences (`Atom.chain`, `chains63_next`), implications with products (`products63_next`), double indices (`double_add`) |
| `PM/Types/RowsOfSigns.lean`, `PM/Types/RowsCompared.lean` | 495, 530 | rows of t, t₀, t₁, ι, s and Cl ([TYPE_INDICES.md](TYPE_INDICES.md#rows-with-ι-s-and-cl)): the typing rule of each sign (`Op.Rule`, `reads_op`), the kinds at which a row before a sign can be read (`reads_ops`, `reads_ops_word`), the same with ∃! and E! in the row (`Says`, `says_iff`), the law of p. 421 with s and Cl (`ops_index`), s'ι and s'Cl left out (`red_same`), which rows before a letter stand for a word of one or more of t, t₀ and t₁ (`covered_iff`), and which for the letter itself (`letter_iff`) |
| `RedCheck.lean`, `StyleCheck.lean`, `ClauseSearch.lean` | 122, 76, 47 | rule use vs signatures; every PM proposition under every style and system; the p. 56 search |

✱13·3 (p. 180) concerns significance, and its proof turns on ✱10·221 (identifying the types of two
variables), which is built into the Lean typing: x and a have one type, so ✱10·13 joins the lines.
✱14·3 (p. 194) is proved as a schema, not as printed: it takes propositions as apparent variables, and
there is no type of propositions (decision 1). `q14_3` takes the antecedent p ≡ q . ⊃_{p,q} . f(p) ≡ f(q)
with p, q real, as a premise proved for every p, q (one theorem per f, φ, χ), and `qtfnCongr` proves it
for every truth-function built by ✱1–✱11's processes (`TruthFn`, p. 193). The printed form: §5, Q8.

The proofs aim to follow PM's Dem. lines or bracketed hints, as in ✱11; where one takes
another way, its ledger row says so ([FIDELITY.md](FIDELITY.md)). Steps PM leaves tacit beyond those listed
in PM/Star11.lean's header are named in each docstring. The commonest are:
- ✱10·1 used at two arguments and joined by Comp;
- factors commuted by ✱3·22 or ✱4·3 where PM's ✱13·13 or ✱10·35 has them in the other order;
- ✱13·16 to turn y = x into x = y;
- orientation of ≡ₓ: PM writes ψx ≡ₓ φ!x in ✱20·13 and ✱20·3, but φ!x ≡ₓ ψx in ✱20·01, so ✱10·32 is
  used between them.

✱20·13's line (2) uses the first line of ✱13·195's proof (✱3·2, ✱13·15, ✱10·24) instead of ✱13·195
itself. The per-proposition ledgers have the format of `data/star11_ledger.json`, and cover ✱12–✱14, ✱20–✱25, ✱30–✱38,
✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97.

## 3. Acceptance tests

| Test | Result | Lean names / evidence |
|---|---|---|
| **C1** soundness covers every constructor, axiom-free | **pass** | `qsound`: "does not depend on any axioms" |
| **C2** consistency at a model's own V | **pass** | `consistent S` (at `twoModel.den`, the finite coded model), `consistent_all S` (∀ V), for every system `S`. No axioms (decision 11) |
| **C3** degenerate V documented or removed | **pass (documented, not removed)** | `trap_empty`, `trap_unit` in PM/Trap.lean; header of `consistent` and docs/SEMANTICS.md |
| **C4** old counter-models still refute | **pass** | `not_qthm_phiy_imp_all` (φy ⊃ (x).φx), `not_qthm_ex_imp_all` ((∃x).φx ⊃ (x).φx), `not_qthm_all_imp_ex_empty` ((x).φx ⊃ (∃x).φx, empty D); also `not_qthm_converse_11_26` and the new `not_qthm_neg_desc_imp_exists1` |
| **U1** ✱2–✱5, ✱9–✱11: proofs unchanged | **pass** | PM/QuantLift.lean, PM/Star10.lean, PM/Star11.lean: the statements gained the system parameter `S` (decision 13) and the proofs were kept (✱11·71's chains were later written as `calc` blocks, PM/Chain.lean); all compile against the new `QF`/`QThm` |
| **U2** ✱10 used at a function sort | **pass** | `q13_101` uses ✱10·1, ✱10·27, ✱10·23 at `pred1 a`; `q20_14` uses ✱10·23 at `pred1 a`; `q12_1_of_var` at `fn1 a k` and `pred1 a` |
| **U3** ✱13·101, ✱13·12 along PM's lines, citing ✱12·1 | **pass** | `q13_101` (lines (1), (2) of p. 177; (1) is `q12_1`), `q13_12`; also ✱13·1–✱13·3 |
| **U4** ✱14·21 with explicit scope | **pass** | `q14_21`, `q14_21_neg` ([(ιx)(φx)] . ∼χ(ιx)(φx) ⊃ E!), `not_qthm_neg_desc_imp_exists1` (∼{[(ιx)(φx)] . χ(ιx)(φx)} ⊃ E! is not a theorem); also ✱14·1–✱14·34 (✱14·3 as a schema) |
| **U5** one ✱20 class theorem | **pass** | `q20_15` (ψx ≡ₓ χx . ≡ . ẑ(ψz) = ẑ(χz), p. 201), via `q20_13` (cites ✱12·1), `q20_14`; also `q20_3` (x ∈ ẑ(ψz) . ≡ . ψx, cites ✱12·1), and the rest of ✱20 (✱20·4·41 since Q6) |
| **U6** cost | **reported** | see below |
| **F1** decidable order checker | **pass** | `QF.order`, `lvl_iff_order`, `instance : Decidable (Lvl p n)` at `U`; `fnOrder` |
| **F2** golden order tests | **pass** | PM/Orders.lean: 6 type orders; 12 tests from Intro pp. 54–56; 12 from ✱12 pp. 170–171 (incl. the p. 56 / p. 172 divergence); 1 on comprehension (refuses (φ) . φ!x as a predicative function of x). What each style admits, (x) . φ!x as a function of φ among them, is tested in PM/Pred/Styles.lean |
| **F3** ✱12·1 shape vs the print; choices listed | **pass, against the transcription** | `red1`/`red2` and `q12_1`/`q12_11` match p. 174 term for term ((∃f) first, φx before f!x, ≡ₓ = ✱10·03, ≡ₓ,ᵧ = ✱11·06). Checked against the DP transcription's LaTeX, not against the scan image. Choices: §1 above |
| **F4** impredicative comprehension not derivable without ✱12·1 | **pass, for a function variable** | ✱12·1 for a second-order function variable of individuals g, (∃f) : g x . ≡ₓ . f!x, is not a theorem of a system without ✱12·1, ✱12·11, with or without comprehension, in each of the four styles, as a schema uniform in the variable family and g (`not_qthm_12_1_nonpred_without_red`). Shown in the Cohen model (PM/Models/Cohen.lean), whose truth values are the regular sets of forcing conditions, for both settings of comprehension. For the setting with comprehension, `qsound_of_predicativeSound` rules out a two-valued countermodel at its own variables in each of the four styles. For the different body (φ) . φ!x, `check_universal_phi_refused_comprehension` (PM/Orders.lean) checks that it fails the predicative order bound at the one-element variable family `U`; whether ✱12·1 at that body is derivable without ✱12·1 is not treated here. Of the four systems of each of the four styles, `ordStruct` validates only the base system (for comprehension: `not_predicativeSound_ordStruct`; [SEMANTICS.md](SEMANTICS.md)) |
| **F5** one theorem at two sorts | **pass** | PM/Star20.lean check theorems: `q13_15` at ι, (ι)/1, ((ι)/1)/2 (`check_star13_15_typical_ambiguity`); `q13_101` at ι and (ι)/1 (`check_star13_101_typical_ambiguity`). In use: `q20_13` and `q20_14` use `q13_15`, `q13_16`, `q13_195` at `pred1 a`, hence ✱12·1 at `pred1 (pred1 a)` |
| **S1** every PM theorem under every style (maintainer, Q1 and Q3) | **pass** | `StyleCheck.lean`, in release 16.1.0: each of the 3123 PM propositions instantiates in `Sys.full` of each of the four styles (matrix / lowest order × p. 55 / p. 54): 3123/3123 each; 0 without a parameter `S`; per system, in every style: reducibility 3122, predicative 375, base 374 (the 2748 that take `Reducibility` and the 1 that takes `Comprehension` drop out as expected). Consistency in every style: `consistent_of_style` (finite model, no axioms), `consistent_collapse_of_style` (collapse model, classical axioms) |
| **S2** `styles_equiv` (maintainer, item (i)) | **pass** | PM/StylesEquiv.lean: with reducibility, any two styles derive the same `QThm` theorems, for either setting of comprehension. Kernel-checked induction (`restyle`), no axioms; uses ✱12·1/✱12·11 (RedCheck). Without reducibility, with comprehension: no two of the four styles prove the same formulas at every variable family (`styles_not_equiv`, PM/StylesDiffer.lean), by three schemas each uniform in the variable family and, where it has one, in its function variable (`p54`, `p171`, `red2Idle`), refuted in three variants of the Cohen model, each sound, at its own variables, for the systems without ✱12·1, ✱12·11 of some styles (PM/Models/Graded.lean; §1, decision 3). Open: whether the matrix style with the p. 55 reading proves `p171` (§6) |
| **S3** currying (maintainer, item (ii)) | **pass** | `curry_order`, `phi_x_two_views`, golden tests (PM/Pred/Curry.lean) |
| **S4** p. 56 second clause vs lowest order (maintainer, item (iii)) | **no case exists within this encoding** | `second_clause_iff_lowestOrder`, `second_clause_matrix_iff`, `anyLe_iff_le_maxL` (proofs, no axioms); `ClauseSearch.lean`: 2,784,780 cases, 0 disagreements, comparing the same definitions. Both partial applications are evaluated at `()` in `U` with the same body order, so the result is the arithmetic O ≤ a + 1 ∨ O ≤ b + 1 ↔ O ≤ max a b + 1; it does not show that the encoding captures PM's "assignment of values", nor extend to arbitrary variable families. Not added as a style (none needed within this encoding) |

### U6: cost numbers

- **Lines per proposition** in release 3.0.0 (Lean lines after the `theorem` line, comments excluded; a
  measure, not PM's line count):

  | File | Lines per proposition |
  |---|---|
  | ✱10 | 4.3 (53, the variants of ✱10·11 counted) |
  | ✱11 | 5.3 (55, the 4 rules counted) |
  | ✱13 | 5.2 (25 propositions) |
  | ✱14 | 9.7 (48; the helper lemmas of PM/Star14.lean not counted) |
  | ✱20 | 5.0 (53; the helper lemmas not counted) |
  | ✱21 | 4.2 (46; the helper lemmas not counted) |

  A chain written as a `calc` block (PM/Chain.lean) states each line's formula, as PM does, so it takes
  more Lean lines than the nested term it replaced. ✱13·101 is 15 lines, against PM's 5 Dem. lines.
  ✱20·13 is 15, ✱20·19 33 (and its step `qclsIndisc`, 22). ✱14·124 is 59, against PM's 6 numbered
  Dem. lines; most of it is bookkeeping for its four variables.
- **Direct citations of ✱12·1 / ✱12·11 in PM's ✱13–✱20** (1910 text; citations inside formulas and
  proofs, not prose): 10 of 145 numbered items (propositions and definitions).
  - ✱13: 1 of 28 (✱13·101);
  - ✱14: 2 of 51 (✱14·17, ✱14·171);
  - ✱20: 7 of 66 (✱20·112, ·12, ·13, ·151, ·19, ·3, ·703);
  - ✱21 (hints only): 5 of 58 (✱21·112, ·12, ·13, ·151, ·3).
- **Here:**
  - **Direct citations:** in release 3.0.0, 23 propositions of ✱13–✱21 use ✱12·1 or ✱12·11 directly, or
    through its turned form (`qred1cls`, `qred2rel`). In 15 of them PM's own proof or hint cites it (prose not
    counted, as above):
    `q13_101`, `q14_17`, `q14_171`, `q20_112`, `q20_12`, `q20_13`, `q20_151`, `q20_19`, `q20_3`, `q20_703`,
    `q21_112`, `q21_12`, `q21_13`, `q21_151`, `q21_3`. The other 8 are `q20_701`, whose hint names ✱12·11
    in prose, `q20_702`, whose hint says only "Proof as in ✱20·701", and `q21_19` and `q21_701`–`q21_705`, whose proofs follow those of ✱20. The class analogues
    of ✱10·1 and ✱10·24 (`qclsAllAt`, `qclsExAt`, in ✱20·25, ✱20·4, ✱20·53, ✱20·54) also use ✱12·1, and those
    for relations (`qrelAllAt`, `qrelExAt`, in ✱21·4, ✱21·53, ✱21·54) ✱12·11.
  - **Transitive dependence (RedCheck):** 133 of the 172 formalized ✱13/✱14/✱20/✱21 propositions
    (counting the variant `q14_21_neg`) depend on ✱12·1 or ✱12·11:
    - ✱13: 20 of 25;
    - ✱14: 32 of 48;
    - ✱20: 44 of 53 (✱20·112–✱20·59, ✱20·7–✱20·81);
    - ✱21: 37 of 46 (✱21·112–✱21·58, ✱21·7–✱21·71).
  - **Not dependent:**
    - ✱13·1, ✱13·15, ✱13·17, ✱13·18, ✱13·19;
    - ✱14·1, ✱14·101, ✱14·11, ✱14·111, ✱14·112, ✱14·113, ✱14·121, ✱14·18, ✱14·201, ✱14·21 (and
      `q14_21_neg`), ✱14·24, ✱14·271, ✱14·272, ✱14·28, ✱14·34;
    - ✱20·1, ✱20·11, ✱20·111, and the analogues of ✱10's primitive propositions ✱20·6, ✱20·61, ✱20·62,
      ✱20·63, ✱20·633, ✱20·64;
    - the same nine of ✱21: ✱21·1, ✱21·11, ✱21·111, ✱21·6, ✱21·61, ✱21·62, ✱21·63, ✱21·633, ✱21·64.
  - **Comprehension:** among the PM propositions, only `q12_1_of_var` uses it.
- **What reducibility costs in practice.**
  - In ✱13 it is paid once, inside ✱13·101: line (1) is 3 Lean lines (✱12·1, then ✱10·1 at x and y
    joined by Comp under ✱10·11·28). The elimination at the end is ✱10·23 plus Comm, 2 lines.
  - The remaining ✱13 proofs reach ✱12·1 only through ✱13·101, at no further cost (✱14·17, ✱14·171 and ✱20 cite ✱12·1 directly).
  - Each direct use in ✱20 costs 1–2 lines, mostly turning ψ ≡ₓ φ! into φ! ≡ₓ ψ (✱10·32 under ∃).
- **Build:** `lake build`, 528 jobs in release 16.1.0.

## 4. Axioms

In release 16.1.0, `AxiomCheck.lean` lists 17215 names: every public theorem written under `PM/`, check theorems
included, except in the files that `tests/structure_files.txt` lists; the results made there and elsewhere by the commands listed in
`scripts/gen_axiomcheck.py`; and
the public definitions whose names contain "model" ([VERIFICATION.md](VERIFICATION.md)); 17208
report no axioms. The other 7 are the
three propositional metatheorems and four declarations of the classical collapse model (below). Every PM
theorem (✱2–✱5, the `q…` theorems of ✱9–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97, and ✱9 by its own method, `PM.F9.f…`), `complete`, `qsound`, `QThm.mono`,
`consistent`, `consistent_all`, `consistent_of_style`, the eight counter-models, the counter-models which show that the eleven propositions of ✱31, ✱35 and ✱37 and the six of ✱38 with a premise on a letter do not hold for all Lean functions when that premise is dropped, those which show the same of ✱40·1, ✱40·62 and ✱40·7, of the nineteen propositions of ✱41 to ✱43 with a premise, of the forty-four of ✱50 to ✱52, of the forty-three of ✱53 and ✱54, of the forty-six of ✱55, of the nine of ✱56, of the forty-six of ✱60 and ✱61, of the six of ✱62, of the twenty-one of ✱70, of the forty-eight of ✱71, of the twenty-three of ✱72, of the forty-one of ✱73, of the thirty of ✱74, of the thirty-seven of ✱80, of the eight of ✱81, of the twenty-seven each of ✱82, ✱83 and ✱85, of the twenty each of ✱84 and ✱96, of the nine of ✱88, of the fifteen of ✱90, of the fifty-two of ✱91, of the twenty-five of ✱93, of the eleven of ✱95 and of the fourteen of ✱97, the one which shows that half of the premise on φ is not enough for ✱55·41, the one that refutes ✱43·491 as printed, the one which shows that ∃̇!J is not a theorem for individuals, the one which shows that ∃!2̇ is not a theorem for relations between individuals on the variables of the model without individuals, those which show that ✱38·101 does not follow from PM's printed condition on ♀ alone, and that neither (R̆)_∈ = Cnv'(R_∈) nor R| = |R holds for all R, the countervaluation of p. 10, the finite models,
`qsound_base` and the counter-structure of ✱13 in `ordStruct`, the theorems of PM/Models/OwnVariables.lean
(`qsound_of_predicativeSound`, `not_predicativeSound_ordStruct`), the Cohen model (`Cohen.sound`,
`not_qthm_12_1_nonpred_without_red`), its three variants (PM/Models/Graded.lean) and the theorems of
PM/StylesDiffer.lean (`styles_not_equiv` among them), the theorems of PM/Found9/Herbrand.lean,
PM/Found9/Expr.lean, PM/Found9/Completeness.lean, PM/Found9/RepPrenex.lean, PM/Found9/Drinker.lean,
PM/Found9/SimulDrinker.lean, PM/Found9/RepOneVar.lean, PM/Found9/Orders.lean, PM/Found9/RepAll.lean and
PM/Found9/NoDummy.lean (`complete_AE_russell`, `drinker_russell`, `rep_iff_prenexAdm`, `rep_all`,
`noDummy_iff` among them), the theorems of PM/Reducibility/ and PM/Models/Tables.lean, the exotic-term theorems of PM/Exotic.lean, the theorems of PM/IdentLowest.lean, PM/WithoutRed/ (but for the declarations set apart below) and PM/Types/, `restyle`, `styles_equiv` (and `styles_equiv_full`, `styles_equiv_real`), `curry_order`,
`second_clause_iff_lowestOrder`, `anyLe_iff_le_maxL`, `lvl_iff_order`, `lvlArg_iff_orderArg`, the trap
theorems and the golden theorems are axiom-free.

`AllAxioms.lean`: all 34304 declarations under `PM` in release 16.1.0 and all 2243 private declarations of the PM modules
(`_private.PM.…`, skipped before an external review). 1,174 declarations in the files listed in
`tests/structure_files.txt` use an axiom
([VERIFICATION.md](VERIFICATION.md#leans-axioms)), and exactly 40 other declarations:

| Declarations | Axioms | Why |
|---|---|---|
| `classicalAll`, `classicalAll_spec`, `QModel.classical` | propext, Classical.choice, Quot.sound | the general collapse model, kept: classical quantifiers over arbitrary function spaces (`Classical.propDecidable`) |
| `consistent_collapse`, `consistent_collapse_of_style` | propext, Classical.choice, Quot.sound | consistency evaluated in the classical collapse model (the axiom-free consistency proofs are `consistent`, `consistent_of_style`) |
| `PM.sound`, `PM.not_thm_of_countermodel`, `PM.star1_4_variant_not_a_theorem` | propext, Quot.sound | propositional metatheorems (unchanged from before) |
| `PM.check_pinned_star1_4_variant` | propext, Quot.sound | the check theorem pinning the last of them (Checks/PinnedStatements.lean) |
| `injEq` lemmas of `F`, `QF`, `Ty`, `Sh`, `Style`, `Sys`, `QModel`, and of ✱9's syntax `F9.EF`, `F9.PF`, `F9.PE`, `F9.Reading` (29), `instReprF`, `instReprF.repr` | propext | compiler-generated |

What the repository may not contain, the search that checks it, and the one exception are in
[VERIFICATION.md](VERIFICATION.md).

## 5. Decisions log and open questions

1. **"Predicative": p. 56 or p. 172?** DECIDED by the maintainer: both, as a deliberate,
   documented style choice, the matrix reading (p. 172) primary as the more elegant one. Done: decision
   3; `PM/Pred/Matrix.lean` (matrix test conjoined with the order check, after an external review),
   `PM/Pred/LowestOrder.lean`, `PM/Pred/Styles.lean`; every PM theorem checked under both
   (`StyleCheck.lean`); consistency for both.
2. **Keep comprehension?** DECIDED by the maintainer: keep it, "mark it for what it's for", as its
   own module imported where needed. Done: `PM/Rules/Comprehension.lean`, class `Comprehension S`
   (decisions 6 and 13).
3. **Real variables count with their own order (p. 55) or as arguments (p. 54)?** DECIDED by the maintainer:
   both, as styles, both must pass. Done: decision 5;
   `PM/Pred/RealOwnOrder.lean` (default) and `PM/Pred/RealAsArgument.lean`, each combined with both
   readings of "predicative" (four styles); every PM theorem checked under every combination
   (`StyleCheck.lean`); consistency for each; golden tests where they differ; `styles_equiv` (and
   `styles_equiv_real`) shows that with reducibility they derive the same theorems. The maintainer's framing
   ("syntactic sugar"?) is made precise by `curry_order` (decision 5): the two readings are the same
   body seen as a closure and as a two-argument function.
4. **Several-argument predicativity.** Proceeding on the recommended default (no separate type; the maintainer
   has not objected), and SEARCHED as the maintainer asked: is there a
   function of our types on which p. 56's second clause ("if there is one of its arguments such that,
   when the other arguments have values assigned to them, we obtain a predicative function of the one
   undetermined argument") and the lowest-order rule stated just before it disagree? **None exists
   within this encoding.** The encoding reads "the other arguments have values assigned to them" as
   evaluating both partial applications at `()` in the one-element family `U`, so both have the same
   body order O, and the order of the function of argument i, the others fixed, is max (oᵢ + 1) O
   (`fnOrder`). Under that reading, `second_clause_iff_lowestOrder` proves agreement for every
   two-argument body (fixed arguments counted at their own order, p. 55), `second_clause_matrix_iff`
   for the matrix reading, and `anyLe_iff_le_maxL` for any number of arguments; all three reduce to
   the arithmetic O ≤ a + 1 ∨ O ≤ b + 1 ↔ O ≤ max a b + 1. The concrete search (`ClauseSearch.lean`:
   34,380 bodies of depth ≤ 2 over 9 types × 81 pairs of argument types, 2,784,780 cases) compares the
   same definitions and found 0 disagreements. This is a theorem about this encoding; it does
   not independently show that the encoding captures PM's "assignment of values", nor extend to
   arbitrary variable families. **No separate style is needed within this encoding**, so the clause is
   not added as one. The earlier note that the clause is "weaker" does not hold in this encoding. A
   different reading of "assignment of values" (one in which assigning a value can change the order
   of the remaining function other than through max (oᵢ + 1) O) could make the clause differ; that
   question stays open.
5. **Axiom-free consistency.** DECIDED by the maintainer: yes, "its own little module". Done:
   PM/Models/Finite.lean; `consistent`, `consistent_all` and the counter-models use no axioms; the
   classical collapse model is kept as the general one (decision 11).

6. **Classes of classes.** DECIDED by the maintainer: (A), literal. Done: ✱20·03, ✱20·08,
   ✱20·081 (`Cls`, `clsCls`, `memCls`, with φ!α as `clsApp`), ✱20·4, ✱20·41; ✱21·03, ✱21·08–✱21·083,
   ✱21·4, ✱21·41. Each layer of elimination is one named lemma, statements use the scoped notation
   `α ∈ κ`, and the ✱20·3 of ✱20·4's hint is its analogue for classes of classes (`qcls20_3`, p. 206).
   See [CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md). The options were: (A) literal: φ of type
   `pred1 (pred1 a)`, ≡_α by `clsAll`, φ!α as ✱20·01 with context φ!χ!ẑ; (B) ✱20·01 itself at type
   `pred1 a` (typical ambiguity), simpler but not the printed definiens; (C) leave classes of classes
   for a later pass. Within (A), `qcls20_3` takes the extensionality of the defining expression
   (`ClsExt`, ✱20·11 for it) as a premise, which PM asserts in general on p. 200. That premise is kept.
   `clsExpr_ext` discharges it, by induction with ✱20·11, for the expressions of classes of terms that
   `ClsExpr` builds (from formulas by ∼, ∨, (x) and ✱20·01 at the class), and `relExpr_ext` does the same
   for the expressions of relations between terms that `RelExpr` builds. So `qclsExpr20_3` and
   `qrelExpr20_3` are ✱20·3 for these with no premise ([PM_CLAIMS.md](PM_CLAIMS.md), D1). The general result
   at higher types remains open. Apparent classes of classes and their identity are built for ✱37
   (`clsClsAll`, `clsClsEq`) and, for every kind of argument, for ✱38 (`symEx`, `symEq`). What ✱40 to ✱43
   use of ✱22–✱25 is in PM/KindCalculus.lean, for every kind, and what ✱50 to ✱52 use besides is in
   PM/KindUnits.lean, what ✱53 and ✱54 use besides in PM/KindCouples.lean, what ✱55 uses besides in PM/KindPairs.lean, what ✱56 uses besides
   in PM/KindPairClasses.lean, what ✱60 and ✱61 use besides in PM/KindParts.lean, what ✱62 uses besides
   in PM/KindReferents.lean, what ✱70 and ✱71 use besides in PM/KindSides.lean, what ✱72 and ✱73 use besides
   in PM/KindImages.lean, what ✱74 uses besides in PM/KindLimits.lean and PM/KindCorrelates.lean, what ✱80 and ✱81 use besides in PM/KindSubrelations.lean,
   PM/KindLimitSums.lean and PM/KindRemainders.lean, what ✱82 to ✱85 use besides in PM/KindProductSteps.lean, PM/KindProductMaps.lean,
   PM/KindTypeClasses.lean, PM/KindSelectedClasses.lean, PM/KindExclusiveImages.lean, PM/KindRelationSums.lean, PM/KindCoupleClasses.lean and
   PM/KindSubclassSelections.lean, and what ✱88 and ✱90 to ✱97 use besides in PM/KindMultipliable.lean, PM/KindHereditary.lean, PM/KindAncestrySteps.lean,
   PM/KindPowerSteps.lean, PM/KindPowerSums.lean, PM/KindOneManyPowers.lean, PM/KindGenerations.lean, PM/KindPowerProducts.lean,
   PM/KindEqualFactors.lean, PM/KindPosterity.lean and PM/KindJunctions.lean.
7. **Which fidelity counts to show.** DECIDED by the maintainer: (A), keep all three.
   The `fidelity` field counts the steps that join the lines of a chain under a hypothesis (✱4·22, ✱3·43,
   ✱2·02, ✱2·83, ✱2·05, ✱3·26: `glue` of kind `chain`) as tacit and reordering or carrying a step under
   (∃x) (`order`, `under-exists`) as extra. That is a choice, so docs/FIDELITY.md shows three columns per
   chapter from `data/fidelity_counts.py`: strict (all glue extra), as recorded, and all glue tacit.
   The options were: (A) keep all three; (B) show one (which) and keep the others in the script; (C)
   change what `fidelity` records. When this was decided the columns differed at ✱11, ✱13, ✱14 (as
   recorded 34/17, 12/13, 9/38; all glue tacit 39/12, 16/9, 12/35) and at ✱14·25, ✱20·11, ✱21·11
   (strict); the current figures are in docs/FIDELITY.md.
8. **A type of propositions, so that ✱14·3 could be stated as printed.** OPEN: maintainer decision.
   ✱14·3 is proved as a schema (§2; `q14_3`): PM's antecedent
   p ≡ q . ⊃_{p,q} . f(p) ≡ f(q) is a premise with p, q real, asserted for every p, q, and f is a Lean
   function `QF V → QF V`. Below is a cost estimate for the printed form. It is an estimate only; none of
   it is built.

   *What PM says.* The hierarchy of propositions is in the Introduction, ch. II: §III (pp. 44–50) on
   "first truth", "second truth" and the systematic ambiguity of "not" and "or"; §V (pp. 51–58), where
   elementary propositions contain no functions and no apparent variables, first-order ones only
   individuals as apparent variables (p. 57), and "a proposition of the nth order" is "one which involves
   an apparent variable of the n − 1th order in the functional hierarchy" (p. 58). That hierarchy "can,
   therefore, be derived from the functional hierarchy", and "is never required in practice" (p. 58).
   ✱9 says the same: "we never have occasion, in practice, to consider propositions as apparent
   variables" (p. 134). ✱14·3 is the exception, and PM says that it "cannot" be done "legitimately
   without the explicit introduction of the hierarchy of propositions with a reducibility-axiom such
   as ✱12·1" (p. 194).

   *Where propositions are apparent variables.* A scan of the 1910 Vol. I text (Gutenberg #78050,
   pp. 1–666, ✱1–✱97) finds, among numbered propositions, only ✱14·3. Elsewhere it is prose:
   `(p) . p` (pp. 44–45), `(p) . p ∨ ∼p` (✱9, p. 134), p. 172, and the truth-function remark pp. 120–121.
   From ✱40 on, p "must not be used for a variable" (p. 5); in ✱72·16 p is ✱40·01's constant (p. 465).
   Vols. II and III are not in this text and were not scanned.

   *What it would need.*
   - `Ty`: a constructor `prop (n : Nat)` with `Ty.ord (prop n) = n`. Functions of propositions then
     come free as `fn1 (prop n) k`, so a variable f(p̂) is already expressible.
   - `QF`: a constructor that asserts a propositional variable, `pv : V (prop n) → QF V`. The quantifier
     `(p)` is the existing `all` at `prop n`. Every function that matches on `QF` gets a case: the order
     checker and `Lvl`/`LvlArg` (PM/Orders.lean, PM/Pred/RealOwnOrder.lean, RealAsArgument.lean),
     `IsMatrix`, evaluation and soundness in each kind of structure (`qsound`; `evalS` with `qsound_base`
     and `qsound_struct`; `Cohen.eval` with `Cohen.sound`; `Graded.eval` with `Graded.sound`), the
     translations to ✱9's method, and the restyle induction (PM/StylesEquiv.lean).
   - `QThm`: instantiating `(p)` at a *formula* ψ of order ≤ n. ✱10·1 instantiates only at variables
     (PHOAS: the hole is a `V τ`), and a hole of type `QF V → QF V` would be unsound for exotic bodies,
     since they need not treat equivalent formulas alike. So it needs a new gated rule, the analogue of
     comprehension, `⊢ (∃p : prop n) . p ≡ ψ` when ψ has order ≤ n, and PM's "reducibility-axiom" for
     propositions (every proposition equivalent to one of the lowest order), with a `Sys` flag and a
     class, as for ✱12·1 (decision 13). Note that even then, line (2) of ✱14·3's Dem. puts the formula
     [(ιx)(φx)] . χ(ιx)(φx) for p. With only these rules, getting from f(p) to f of that formula uses
     f's extensionality, which is ✱14·3's own antecedent. So f would have to be a function variable
     `V (fn1 (prop n) k)` applied by `app1`, and the antecedent read at variables.
   - Models: `Ty.den (prop n) = Bool` in the collapse model and a Boolean shape in the finite model.
     The quantifier over `prop n` and the soundness of the two new rules are routine there, because
     both models are extensional. They would not see orders of propositions, any more than orders of
     functions (F4).
   - Checks: RedCheck and AllAxioms need nothing new. `Sys` gets a third flag, so every `Sys` literal
     changes, in PM/Systems.lean and in every other file that writes a system out. The new constructors of
     `Ty` and `QF` add two compiler-generated `injEq` lemmas (`propext`), so AllAxioms' count rises from 40.

   *Size.* About 300–500 Lean lines of infrastructure across about twelve files, plus about 40 for
   ✱14·3 itself. That is less than `PM/Star20.lean` (1114 lines in release 2.1.0), but unlike ✱20 it changes the core (`Ty`, `QF`,
   `QThm`, `Sys`), so every file is rechecked and the design note and documentation change in several places.
   The payoff in Vol. I is one proposition, which PM itself "ha[s] not used … in subsequent proofs"
   (p. 194).

   *Options.* (A) Keep the schema (`q14_3`, `qtfnCongr`), as now: no cost, one theorem per instance.
   (B) Add `prop n` with comprehension and reducibility for propositions, as above, and restate
   ✱14·3 with p, q apparent and f a function variable. (C) Rebuild on ✱9's own hierarchy of
   propositions (elementary and first-order propositions, ∼ and ∨ at each order): the method
   docs/STAR9_DESIGN.md did not choose, in favour of ✱10's alternative method, and far larger. **Recommendation: (A).** Revisit with (B) only
   if Vol. II or III, or the 1925 pass, turns out to need propositions as apparent variables.

## 6. Not done

- ✱14·3 as printed, with propositions as apparent variables (it is proved as a schema; §5, Q8); ✱63
  to ✱65, and Volumes II and III.
- The rest of ✱20–✱25 and ✱30–✱37 for classes of classes; what ✱37, ✱38, ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 to ✱74 and ✱80 to ✱97 use of it is built and proved, (κ) . fκ
  and the identity of classes of classes included ([CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md)).
- Whether, in the system with comprehension and without ✱12·1 and ✱12·11, every theorem of the
  lowest-order style with the p. 54 reading is one of the matrix style with the p. 55 reading, and in
  particular whether the latter proves p. 171 (1)'s existential, which the former does. All six pairs of
  styles are told apart (`styles_not_equiv`, test S2), this one by `red2Idle`, which the matrix style
  with the p. 55 reading proves and the lowest-order style with the p. 54 reading does not; the other
  direction is open. No variant of the Cohen model here is shown to reach it. In the graded structures
  used here, the non-predicative type `fn1 ind 1` contains every map from individuals to truth values.
  The soundness proof (`Graded.sound`) uses the evaluated body as an explicit witness of comprehension
  at that type. A matrix in the p. 55 reading may apply such a function at order 2. These facts explain
  a difficulty with adapting the present constructions to `p171`. Whether the matrix style with the
  p. 55 reading proves the uniform schema in this system remains open.
  The Cohen model sees orders and validates the systems with comprehension and without ✱12·1 in all four
  styles alike; in it ✱12·1 fails for the generic second-order function of individuals, so F4 passes for
  ✱12·1 at a second-order function variable of individuals, as a schema uniform in the variable family and
  the function (B11; [SEMANTICS.md](SEMANTICS.md)).
- The scan images were not viewed (F3).
- The n-ary function types and the 1925 route.
