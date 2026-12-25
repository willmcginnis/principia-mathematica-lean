# Mathematical induction without the axiom of reducibility

[← back to the documentation](README.md)

**The question.** In *Principia* xR∗y says that y can be reached from x by steps of a relation R. By ✱90·01 it means that x belongs to the
field of R, and y to every hereditary class to which x belongs. A class is hereditary if, whenever it contains z and zRw, it contains w; a
property is hereditary if it passes from z to w in the same way. Two of the things proved of R∗ matter here:

1. If x belongs to the field of R, then xR∗x; and if xR∗z and zRw, then xR∗w (half of ✱90·12, and ✱90·16).
2. If xR∗y, then y has every hereditary property that x has (✱90·112). This is mathematical induction.

Both proofs use the axiom of reducibility; the first can do without it. In the second edition (1925) Russell tried to do without the axiom.
"Every class" then has to mean every class of some one order. He writes R∗ₘ for R∗ with classes of the mth order, and argues in Appendix B
that the fifth order is enough: "so far as mathematical induction is concerned, all proofs remain valid without the axiom of reducibility
provided “R∗” is understood to mean “R∗₅”" (p. 658).

**What is shown. In the two systems described [below](#what-is-granted) no order is enough for induction.** They have the types of the first
edition (1910): each argument place of a function admits one type, of one order. They lack the axiom. In its place we grant three things that
the first edition does not assume: comprehension by orders, which says what functions there are; ✱13·101 for functions of every order; and
extensionality within a type. The proof checker Lean has verified of both, for relations between individuals:

- Russell's equations R∗₍₃₊ₘ₎ = R∗₃, for relations that are one-many or many-one (✱89·29), and R∗₍₅₊ₘ₎ = R∗₅ (✱89·33) are not theorems for
  any m above 0. Nor is ✱89·34, induction by R∗₅, a theorem for the properties of any higher order. That is so whatever numbers stand for 3
  and 5, and also if the equations are to say only that both sides reach the same terms (`own_not_89`, `s55_not_89`). If the axiom is added,
  all three are theorems.
- No single formula T(R, x, y) with just these three free variables, [written out](#what-is-granted) by ∼, ∨ and quantifiers of any order,
  has both 1 and 2 as theorems when put for xR∗y, if 2 is asked for the properties of every order; not even for one-one relations
  (`no_formula`). For the properties of one order k, R∗ₖ has both.

**Whose the idea is.** That no fixed order is enough is not our idea. We know of it from Bernard Linsky's book *The Evolution of Principia
Mathematica* (2011, pp. 148 to 153, 168). By his account John Myhill proved it for the natural numbers in 1974, after Hao Wang had asserted
it (1962) and James Royse had sketched the argument (1969). As Linsky quotes him, the main purpose of Myhill's paper is to answer "in the
negative" the question whether ✱89·29 has a correct proof (p. 153). We have not read these three. The proof here may be Myhill's, or may be
known otherwise, and we claim no priority for it. [More of what Linsky reports](#whose-the-ideas-are) is below.

**What is not shown.**

- **Nothing is settled about Appendix B on another reading of its types.** These are in dispute. By Linsky's account Gödel, Davoren and
  Hazen, and Landini find in it a grammar in which functions take arguments of the fitting simple type, of any order (pp. 158 to 166).
  [Another page](APPENDIX_B_INDUCTION.md) asks the question of three systems with such a grammar.
- **Nothing is shown about the natural numbers.** In *Principia* they are classes of classes; the relations here are between individuals.
  Nor is anything shown with the axiom of infinity.
- **Induction need not fail wherever the axiom is lacking.** With the same three grants, a [wider comprehension](#a-wider-comprehension)
  brings it back, and with it both forms of the axiom for whatever can be written out, although neither is assumed.

## An example

Choose an order, however high. Call it and those below it low, and the others high. Take the chains 0, 1; then 0, 1, 2; then 0, 1, 2, 3; and
so on, all of them at once, and let R be "next". An individual names one member in each chain: x the first member of every chain, y the
last. Statements are judged on infinite selections of the chains. One that is true or false at each single chain holds for a selection if it
fails at only finitely many of its chains. Whatever the two systems prove is true of these chains, so what fails here is not a theorem.

- **By the low orders y is reached from x.** A class of low order is given chain by chain. In each chain a hereditary class that contains
  the first member contains the last.
- **"For all" works chain by chain too, over the low orders.** If a statement about all classes of a low order fails on infinitely many
  chains, choose on each of these a class for which it fails. Together they make one class of that order for which it fails.
- **By a high order y is not reached.** At a high order a property need not be given chain by chain. It counts if on each selection it is
  the same for individuals that coincide on all but finitely many chains of that selection. One is: some one number is at least as large as
  this member in all but finitely many chains of the selection. The first member has it. If a member has it, so has the next. The last
  member has it for no selection: the last members are 1, 2, 3, … .

So this property is hereditary, x has it, and y does not. It is the same with any formula T(R, x, y) in variables of low order that has 1.
Every infinite selection has an infinite part on which what T reaches from x is given chain by chain. There it contains the first member and
is hereditary, so it contains y. And any order could be chosen.

## What is granted

There are two systems, `sysOwn` and `sys55`. Both have ✱1 to ✱11 for functions of every type and order, and neither ✱12·1 nor ✱12·11.
Something then has to say which functions there are. Three things are granted:

1. **Comprehension by orders.** A formula is *written out* if it is built by ∼, ∨ and quantifiers from elementary propositions and from
   function variables of one or two arguments. It determines a function of order n if every apparent (bound) variable in it is of lower
   order than n, and every function in it of order n at most. For two arguments `sys55` limits this. *Principia* states no such proposition:
   ✱9·15 says that where there is a proposition φa there is a function φx̂ (p. 138), but not of what order.
2. **✱13·101 for functions of every order.** If x = y by ✱13·01, then whatever is written out and holds of x holds of y. *Principia* proves
   this by ✱12·1. Without the axiom, it says, ✱13·101 "would have to be a primitive proposition", and strict identity a primitive idea
   (p. 177). Here the definition ✱13·01 is kept.
3. **Extensionality.** Two functions of one type that have the same values are identical. The first edition does not assume this, since it
   allows for functions of functions that are not extensional (pp. 76, 77). The second has "φx ≡ₓ ψx . ⊃ . φx̂ = ψx̂" (p. xxxix).

The second and third exclude an easy reason for the failure: that some function might tell identical terms apart, or functions with the same
values (`Equality.ext_true`).

Both systems admit somewhat more than the rule of *Principia* for orders. `sysOrders` keeps to the rule, and the result holds for it too
(`orders_not_89`).

<details>
<summary>Three remarks on orders</summary>

- **How they are counted.** The rule of *Principia* is: "If the highest order of variable occurring in a function, whether as argument or as
  apparent variable, is a function of the nth order, then the function in which it occurs is of the n + 1th order" (p. 56). It does not say
  how a given function is counted. Here it counts at its own order, as φ!x does on page 55 when a value is assigned to φ. That is our
  convention. Russell's μₘ, "a variable class of the mth order" (1925, p. 650), is here a variable for functions of order m.
- **More than the rule allows.** Both systems also admit apparent variables of the function's own order, and any formula as a part
  independent of x and of the variables bound outside that part, which makes the result stronger. So some predicative function of x has in
  them the values of x = a, that is, of (φ) : φ!x . ⊃ . φ!a, which *Principia* calls second-order, not predicative (pp. 54, 171).
- **Predicative apparent variables.** *Principia* holds that it needs no others (pp. 56, 173), since every function of x that is not
  predicative has the form (φ) . F!(φ!û, x) or (∃φ) . F!(φ!û, x) (p. 56). The failure remains if reaching is tested by properties of these
  two forms alone, and the second is enough for 2 to fail (`not_reachP`, `no_definitionP`). Here φ ranges over one type at each order:
  individuals, φ!ẑ, f!(φ̂!ẑ) and so on.

</details>

### F!(φ!ẑ, x) as a function of x

The two systems differ on one question. Once φ!ẑ has a value, does some predicative function of x have the same values as F!(φ!ẑ, x)?
`sysOwn` follows what *Principia* says of this on pp. 55 and 56, and `sys55` what it says on p. 172; each grants somewhat more. With
comprehension by orders for functions of one and of two arguments, to grant this of every F!(φ!ẑ, x), for φ of every order, is to have ✱12·1
for the function variables of x of every order (`red_of_predicative_grant`).

<details>
<summary>The passages, and what each system grants</summary>

*Principia* says:

- "If our function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value
  to φ!ẑ." If it does contain one, the assignment "gives us a second-order function of x" (p. 55).
- "(ψ) . f!(φ!ẑ, ψ!ẑ, x), where f is given, is a function of φ!ẑ and x, and is predicative. Thus it is of the form F!(φ!ẑ, x)" (p. 56).
- "A function of several arguments is predicative if there is one of its arguments such that, when the other arguments have values assigned
  to them, we obtain a predicative function of the one undetermined argument" (p. 56).
- "A function is said to be predicative when it is a matrix" (p. 172). A matrix has no apparent variables (p. 169).

In the table "predicative in x" means: some predicative function of x has the same values. The second and third grants hold in the first three
rows; the last needs neither.

| Passage | System | What is granted | Is an order enough? |
|---|---|---|---|
| Pages 55 and 56 | `sysOrders` | Comprehension by orders alone. F! may be any function of its order | no (`orders_not_89`) |
| Pages 55 and 56, and more | `sysOwn` | Comprehension by orders with the additions named above. What the two pages say is proved in restricted forms: for page 55 F! is written out, in functions of the order of φ! at most and with apparent variables of lower order (`p55_own`); for page 56 the given f! is replaced by a formula in functions of the order of F! at most, with apparent variables of lower order than F! (`p56_own`). In every case a function of x of the next order has the values (`p55_second`). But F!(φ!ẑ, x) can also be predicative in x where page 55 has "a second-order function of x", and x = a is predicative in x too (`own_beyond_55`) | no (`own_not_89`) |
| Page 172, and more | `sys55` | The first half of page 55 without its condition, hence the name: F!(φ!ẑ, x) is always predicative in x. In return F! is limited to functions that are predicative in each argument when the other is assigned, as every matrix is; page 56 asks this of one argument only | no (`s55_not_89`; for matrices alone `sysMatrices_not_89`) |
| More than page 55 grants | both at once | F! may be any function of its order, and F!(φ!ẑ, x) is always predicative in x. That is ✱12·1 again: any function g of x is an F!(φ!ẑ, x) in which φ, of high enough order, is idle | yes, any order; proved with the two equations read as equivalences (`p89_29_of_red`, `p89_33_of_red`, `p89_34_of_red`) |

</details>

### A wider comprehension

The widest system of [the map of reducibility](REDUCIBILITY_MAP.md) counts as predicative every function of x that is written out in
predicative function variables, whatever its apparent variables. Among them are x = a, (φ) . F!(φ!ẑ, x) and (∃φ) . F!(φ!ẑ, x), which
*Principia* calls second-order functions (pp. 55, 171). For all of these its comprehension is ✱12·1 under another name (`widest_p56_all`,
`widest_p56_ex`). Here a part without x may be anything, also under a quantifier, so (∃z) . z = x . ψz is among them too, for every ψ. By
✱13·101 for every ψ it is equivalent to ψx, and so ✱12·1 and ✱12·11 hold for whatever is written out (`written_12_1_ext`,
`written_12_11_ext`). With the three grants added, ✱89·29, ✱89·33 and ✱89·34 are theorems of this system for all orders (`both_89`,
`p89_34_low`). It is consistent (`ext_consistent`).

## The statements

<details>
<summary>What is a theorem and what is not, with the names in Lean</summary>

The entries hold for both systems, with the three grants, for any orders k < n, unless another system is named. "No" means: there is a
structure in which everything is true that follows from the system with the grants, and the proposition is not.

| Statement | Theorem? | In Lean |
|---|---|---|
| 1 for a formula T, and 2 for T and the properties of any one order above those of the variables in T | not both | `no_definition` |
| 1 for R∗ₖ, and 2 for R∗ₖ and the properties of order k; R∗ₖ is transitive | yes | `anc_self`, `anc_step`, `anc_same`, `anc_trans` |
| xR∗ₙy . ⊃ . xR∗ₖy | yes | `anc_mono` |
| xR∗ₖy . ⊃ . xR∗ₙy, for one-one R | no | `not_reach` |
| ✱89·29, R ∈ (1 → Cls) ∪ (Cls → 1) . ⊃ . R∗ₙ = R∗ₖ; Russell has k = 3 | no, with = or with ≡ for all x and y | `not_89_29`, `not_89_29'` |
| ✱89·33, R∗ₙ = R∗ₖ; Russell has k = 5 | no, with = or with ≡; R∗ₖ = R∗ₖ is true in the structure | `not_89_33`, `not_89_33'`; `same_true` |
| ✱89·34, yR∗ₖx . x ∈ λ . R“λ ⊂ λ . ⊃ . y ∈ λ, for λ of order n | no; yes for λ of order k at most | `not_89_34`; `p89_34_low` |
| ∃! α − β . α ⊂ β ∪ ι‘y . ⊃ . α = β ∪ ι‘y, line (3) in Russell's proof of ✱89·16 | no, and not with the axiom | `not_89_16_3` |
| With ✱12·1 added: ✱89·34, 2 for every property that is written out, and ✱89·29 and ✱89·33 with ≡ | yes | `p89_34_of_red`, `anc_any_of_red`, `p89_29_of_red`, `p89_33_of_red` |
| With ✱12·1 added: ✱89·29 and ✱89·33 with =, as ✱21·01 defines it, and R∗ₖ = R∗ₖ | yes | `own_12_1_alone`, `s55_12_1_alone` |
| The same in `sysRed1`, where a relation may have only apparent variables of lower order | no; yes if ✱12·11 is added too | `red1_not_89_29`, `red1_not_89_33`; `p89_29_red`, `p89_33_red` |

The propositions of ✱89 are taken for relations between individuals. The entries named `anc_` hold for arguments of every type. The "not
both" for T and the "no" for ✱89·29, ✱89·33 and ✱89·34 are collected in `NoOrderEnough`, and proved for `sysOrders` and `sysMatrices` too.
The files are in `PM/WithoutRed/Induction/`. ✱89 is not formalized here as a chapter. ✱90 is, with the axiom of reducibility
([PM/Star90.lean](../PM/Star90.lean); induction is ✱90·112, `q90_112`). R∗ₖ is written out as in ✱90·111. No theorem named on this page
uses an axiom of Lean. The step from the notation of *Principia* to the systems is argued, not proved, as in [the
map](REDUCIBILITY_MAP.md#from-pms-notation-to-these-systems).

</details>

## Whose the ideas are

All of this is Bernard Linsky's account (*The Evolution of Principia Mathematica*, 2011, ch. 6), by page. We have not read the works named
in it, except Landini's of 1996, and that only in an imperfect text.

- **Gödel** (1944) wrote that Russell's proof "is certainly not conclusive", that line (3) of ✱89·16 "is evidently false", and that the
  question whether the integers can be had without the axiom was unsolved (p. 152).
- **Wang** (1962) wrote that "what Russell tried to do cannot be done" (p. 150). **Royse**, in a dissertation of 1969, sketched the argument
  that Myhill was to publish, "apparently arrived at independently" (p. 151).
- **Myhill** (1974), "The undefinability of the set of natural numbers in the ramified Principia", treats induction for the natural numbers
  in the system of the first edition, with a principle of extensionality and without the axiom, and proves that no order is enough (pp. 148
  to 150, 168).
- **The other grammar** was seen in Appendix B by Gödel, by Davoren and Hazen, and by Landini (pp. 158 to 160, 166, 168). Landini (1996)
  proves there, by a further principle of extensionality, ✱89·17, which Russell drew from ✱89·16, and with it induction. Hazen and Davoren
  (2000) derive the axiom from that principle. Landini (2007) acknowledges this, and suggests that his principle is the "further axiom"
  Russell looked for. Linsky calls it "an open question whether some other plausible extensional system of ramified type theory (or
  so-called “predicative analysis”) will have such a result", by which we take him to mean induction without the axiom, and refers to
  Hazen (2004) "for the negative conjecture" (p. 168).

## Objections

<details>
<summary>Four objections, and what can be said to them</summary>

| Objection | Answer |
|---|---|
| *Principia* has no comprehension but the axiom itself (Landini 1998, p. 267) | Then less is granted, less can be proved, and the failure remains |
| Extensionality is said to bring the axiom back | That is said of Landini's principle: functions of any orders that agree for the arguments of one order may replace each other everywhere (Linsky, p. 166). Here only functions of one type are compared |
| A formula might determine a function of lower order than is granted | Much of this is allowed for. ✱12·1 may hold for all functions of order N at most, k ≤ N < n (`gap_12_1`), and for x = a (`gap_ident`) |
| ✱89·34 has a slip: it should read xR∗₅y (Linsky, p. 146) | As printed it goes with R“λ ⊂ λ, which carries a class from x down to y. The proofs of ✱89·3 to ✱89·33 run the same way, and so does ✱120·01, where the finite numbers are the α such that α(+c 1)∗0 |

</details>
