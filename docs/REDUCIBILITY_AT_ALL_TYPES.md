# What some propositions of PM say about reducibility, if they are asserted for all types

[← docs](README.md) · the other pages on the axiom: [CLASSES_GIVE_REDUCIBILITY.md](CLASSES_GIVE_REDUCIBILITY.md), [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md), [REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md), [SCHROEDER_BERNSTEIN.md](SCHROEDER_BERNSTEIN.md), [PM_RAMIFIED.md](PM_RAMIFIED.md), [MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md), [APPENDIX_B_INDUCTION.md](APPENDIX_B_INDUCTION.md); at the lowest types, [REDUCIBILITY_MAP_40_TO_81.md](REDUCIBILITY_MAP_40_TO_81.md) and [REDUCIBILITY_AT_THE_LOWEST_TYPES.md](REDUCIBILITY_AT_THE_LOWEST_TYPES.md)

**Drop ✱12·1 and ✱12·11, but count predicative functions of one and two arguments as values of φ!. If "predicative" goes by order (p.
56), ✱34·1, asserted for all types, gives both axioms back for functions of any given order. If it means a matrix (✱12), five
propositions do so for individuals, for formulas built from membership, relations applied and identity.**

**What we assume.** A class or relation is *given* if some predicative function agrees with the one that defines it. PM states no
general rule that what it calls predicative is a value of φ!. In one case it argues so: a function "is predicative. Thus it is of
the form F!(φ!ẑ, x)" (p. 56); and φ!x "represents any value of any elementary function of one variable" (p. 170). By order we
grant it for every formula within the bound of order, in Lean even for families of formulas that PM could not write; by matrices,
for every matrix in one or two letters, other letters being assigned. Holmes finds comprehension by order "implicit in what he
does say" (2023, p. 3, of Russell). Landini rejects it: PM's "comprehension principles are precisely its reducibility schemata"
(1998, p. 267). PM permits corresponding shifts of type (p. 172). By "for all types" we also allow compatible types to be chosen
independently for the several terms; PM itself joins unequal orders in ✱55·291 and ✱62·24. By order, functions may be terms,
though PM "shall never have occasion explicitly to consider classes of functions" (p. 199).

| | "Predicative" by order | "Predicative" as "a matrix" |
|---|---|---|
| where PM says so | Introduction, p. 56: "of the lowest order compatible with its having the arguments it has" | ✱12, p. 172; by the Preface, p. viii, this is "assumed throughout the rest of the book" |
| the propositions | ✱34·1; for ✱12·1 alone, ✱33·11 | ✱32·11, ✱33·11, ✱33·111, ✱34·1, ✱42·12, together |
| asserted for | individuals and functions of one or two arguments, of any order; in ✱34·1 only the middle terms must be of one type (p. 269) | individuals and all classes and relations built from them, each term for itself |
| what they give | ✱12·11 and ✱12·1, for every function of one or two arguments that has an order | every formula in one or two letters that is made from x ∈ α, xRy and X = Y by ∼, ∨ and quantifiers defines a class or relation that is given |
| of what form that is | that of ✱12·1 and ✱12·11, whatever the arguments | for individuals, that of ✱12·1 and ✱12·11, for these functions only; for classes and relations, that of PM's analogues, ✱20·7·701·702·703 and ✱21·7·701 to ✱21·705 |
| what escapes | reducibility for three arguments, for which there is no function type here | (∃y, z) . χ(x, y, z), χ being a matrix (p. 54); (x) . ∼φ!x as a function of φ!ẑ, not of the class ẑ(φ!z); a letter for a second-order function. The first two are shown on paper only |
| conversely | ✱12·11 gives ✱34·1, and ✱12·1 gives ✱33·11 | what is given in this way gives the five |
| if only what we assume is granted | neither ✱34·1 nor ✱33·11 is a theorem for all types; for individuals both are ([the map of ✱30 to ✱38](REDUCIBILITY_MAP_RELATIONS.md#the-propositions)) | the five are not all theorems; the map has ✱32·11, ✱33·11, ✱33·111 and ✱34·1 as no theorems, even for individuals |
| in Lean, `PM/WithoutRed/` | `AllTypesByOrder.lean`: `reducible2_iff_34_1`, `reducible1_iff_33_11`, `not_34_1_by_order`. Besides: `written_of_40_11`, ✱12·1 from ✱40·11 for formulas with predicative letters and none of two arguments applied, after Crabbé, and `written_iff_34_1`, where less is granted (`AllTypesPrinted.lean`); ✱34·1 with a relation for its middle term (`AllTypesKinds.lean`) | `MatrixStatement.lean`, `MatrixConverse.lean`: `krep_iff_five`, `not_five_matrices`; `MatrixLetter.lean`: `not_letter_five` |

R, S and λ stand for predicative functions, as such letters do in PM (✱21·07). A function has an order if some order bounds all its
values; "every function must be of a finite order" (p. 56). A letter that is not an argument counts at its own order (p. 55). PM
proves these propositions from the axiom (✱34·1 from ✱21·3, that from ✱12·11, p. 214); so this is the converse, and no reproach.

## Whose idea it is

For classes, with union in place of the relative product, the first result is in substance due to Crabbé
([1976](https://www.logiqueetanalyse.be/archive/issues1-86/LA074-075-076/LA074_5_6_05crabbe.pdf), theorem 3a and lemma 5; [1978](https://www.logiqueetanalyse.be/archive/issues1-86/LA084/LA084_02crabbe.pdf)). Holmes ([1999](https://randall-holmes.github.io/Papers/euclid.ndjfl.1038949535.pdf), p. 187, with a short proof, and a note of [2023](https://randall-holmes.github.io/Drafts/demystifyingreducibility.pdf)) states it in terms close to ours: reducibility is
"exactly equivalent to … the axiom of set union" (2023, p. 1); the note is about functions of any number of arguments, and codes
tuples as classes (pp. 3 to 5). In these results the union is asserted to be predicative. Unions of a higher order need not bring ✱12·1
back: one of our systems for [Appendix B](APPENDIX_B_INDUCTION.md) has them, and ✱12·1 is not a theorem of it. We have not found the
equivalences with ✱34·1 or ✱33·11. We have not been able to read Hazen (1983). The proof by matrices is in method the class theorem of von
Neumann, Bernays and Gödel. That finitely many instances of comprehension give all is Hailperin's (1944), for Quine's NF; with
extensionality, their typed instances axiomatize the simple theory of types ([Holmes and Wilshaw](https://arxiv.org/pdf/1503.01406), 2.4).
Holmes has a basis for NFU with converse, relative product, domain, unit classes, union and projections for pairs
([2018](https://randall-holmes.github.io/Papers/foundations3.pdf), sect. 8); for pairs see also Tarski and Givant (1987). Escardó
([2019](https://arxiv.org/pdf/1911.00580)) checked a like theorem, on unions, in Agda.

## By order

**Another way** (on paper only) adapts Crabbé's argument by unit classes. Let Q be of any given order, let xRu be Qx, u being of high
enough order, and let uTx' always hold. By ✱34·1 R | T is given, and its diagonal, as in step 4 below, is ✱12·1 for Q. So P(x, z)
respects x = x', even if P is a letter of higher order; and each x has an f with `f!y . ≡_y . y = x`. Let xJf mean this. It is
predicative, since the φ in y = x (✱13·01) is of the order of f. If "some x with P(x, z) reaches w by k steps J" is taken for a high
enough k, it is predicative in w and z, and k products with J bring it down to P. So Crabbé's idea gives the theorem on ✱34·1 too.
Here the first product supplies ✱12·1.

**The proof in Lean** uses one product and no identity. Choose n to bound P and the orders of its arguments, and let w range over
predicative functions of an argument of order n.

1. P(x, y), as a function of y and w for a given x, is predicative by p. 56. So for each x some z!(y, w) is equivalent to P(x, y).
2. Let xFz be `z!(y, w) . ≡ . P(x, y)` for all y and w, and zGy `(∃w) . z!(y, w)`. No apparent variable here is of higher order than
   z, so F and G are predicative.
3. `P(x, y) . ≡ . (∃z) . xFz . zGy`: take the z of 1, and any w; there is one, since a tautology gives a function of that type.
4. By ✱21·01 and ✱21·02, x(F | G)y says that some h!(u, v) is equivalent to `(∃z) . uFz . zGv`, and that h!(x, y). By ✱34·1 there is
   such an h if P holds of some x and y; if of none, a contradictory function will do. That is ✱12·11 for P. With φx for P(x, x'), and
   then x for x', it gives ✱12·1.
5. For ✱12·1 from ✱33·11 let xRw be φx. Then φx is `(∃w) . xRw`; and that x̂{(∃w) . xRw} is D'R says, by ✱20·01, that some predicative
   function is equivalent to φ.
6. If either followed from what we assume, so would ✱12·1 for every letter g for a second-order function of individuals. It does not:
   in `PM/Models/Cohen.lean`, by Cohen's forcing, predicative functions of the individuals n have decided values, and no condition
   decides gn for every n.

Where w does not occur in P, some will say that P is no function of w: a propositional function "contains a variable" (p. 41). We read
p. 56 as allowing it. But nothing turns on this: add `θ!w . ∨ . ∼θ!w` to P(x, y) as a factor, and w occurs (`not_idle`).

## By matrices

F and G above have apparent variables, so they are no matrices, and that proof fails. The five do it by what each asserts to exist.

1. ✱32·11, `x̂(xRy) = R⃗'y`, says that x̂(xRy) is given, and R⃗ as a relation; ✱33·11 and ✱33·111 say it of D'R and ᗡ'R, and of D and
   ᗡ; ✱34·1 of R | S. ✱42·12, `ṡ'ṡ''λ = ṡ's'λ`, says it of ṡ, which PM too takes as a relation (p. 318, ✱37·01): let λ have all
   classes of relations for members.
2. Matrices give the sum of two classes and the converse of a relation. But negating a defining function need not give the complement
   of a class of classes: if φ!ẑ is replaced by another function with the same members, ∼(f!φ) need not keep its truth-value.
3. The relation of y to z when `xRy . ≡ₓ . xSz` is the product of the converse of R⃗ and S⃗. So "having the same members" is given,
   and the complement of a class: the x for which the class of all classes u of individuals with φx is the null class.
4. A pair is a relation that holds between one x and one y only. A class of pairs gives a relation, so two arguments can be treated as
   one, and a quantifier as a domain. By induction on a formula, the things in its places being paired, what it defines is given.

## What PM says itself

"If φ!û is a predicative function of a sufficiently high order, any assigned non-predicative function of x will be of one of the two
forms (φ) . F!(φ!û, x), (∃φ) . F!(φ!û, x), where F is a predicative function of φ!û and x" (p. 56). The second is a domain, once the
arguments are exchanged, and the first the complement of the domain for ∼F. So this is step 5 in substance, but for the absent
argument. On p. 56 a sufficiently high argument makes every quantifier in a given formula admissible.
