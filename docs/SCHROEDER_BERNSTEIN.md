# Does the Schröder-Bernstein theorem need the axiom of reducibility?

[← back to the documentation](README.md)

✱73·88 says: `⊢ : α sm γ . β sm δ . γ ⊂ β . δ ⊂ α . ⊃ . α sm β`. If α is similar to a part of β, and β to a part of α, then α is similar to β. PM proves it with its axiom of reducibility. Without the axiom the answer depends on two things: of which order the correlating relations may be, and how "R correlates α with β" is said.
In 1 and 2 below we write out that α is the domain of R and β its converse domain. In 2 each unit class so required must also be predicative.

| "R correlates α with β" | the given relations and the one asserted are of the first order | the given ones are of the first order, the one asserted is of the second | all are of the second order | all are of order n, n ≥ 3 |
|---|---|---|---|---|
| 1. *Written out.* If xRy, there is a c such that zRy if and only if z is identical with c, and likewise on the other side. | no | yes | no | yes |
| 2. *With unit classes.* If xRy, the class of what has R to y is identical with some given class ẑ(z = c), and likewise on the other side. | no | yes | yes | yes |
| 3. *By the signs of 1910.* R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R. | no | no | no | no |

"Yes" says that this is a theorem for all predicative classes of individuals: if γ ⊂ β and δ ⊂ α, and relations of the orders given correlate α with γ and β with δ, then one of the order asserted correlates α with β. "No" says that it is not a theorem. The system is [our reconstruction](#higher-orders) of the orders of the first
edition, without the axiom.

- **PM's own question is in the first column.** Its variable for relations ranges over predicative ones (✱21·071). There ✱73·88 needs the axiom, or something in its place. This is so on each of [three readings](#the-systems) of what PM calls a predicative function.
- **In 3 the signs and their definitions are PM's; the letters of higher order are not.** To let them stand for R is our extension of the question.
- **The last line comes from ✱21·01, not from the theorem.** By that definition whatever is said of a relation is said of some predicative relation with its extension (p. 212). So a higher order gains nothing. If we [change ✱20·01](#higher-orders) to admit functions of the order in question, and use the pointwise condition of
  ✱70·11, we get the answers of 1 from the second order on.
- **Russell's remarks of 1925 are not to be read by 3.** "A relation is no longer to be distinguished from a function of two variables", he says then (p. xliii), and so speaks of a relation by its defining function. [Below](#what-the-second-edition-says) we compare his remarks with ours.

So what the axiom would supply in the first column is a predicative relation with the extension of the second-order one. Lean, a proof checker, has checked these results. PM has the axiom, and none of this is an objection to it.

## Why the order of the correlation matters

By ✱73·1 (p. 478) α sm β is equivalent to "(∃R) . R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R". By ✱21·071 the apparent variable R ranges here over predicative relations. With the axiom this is no restriction, since a relation of any order has the same extension as a predicative one (✱12·11). Without it, α sm β does not follow from a
correlation of higher order.

✱73·1 is itself proved with the axiom, and without it the sign sm needs care. PM defines sm as a relation between classes (✱73·02), so α sm β speaks of a predicative function of two classes that agrees with the definition (✱21·01, ✱21·08). If there is none, α sm β is false for all α and β, even for the null class and itself,
which the null relation correlates. On the third reading below, with functions of one and two arguments, there need be none
([the map of ✱40 to ✱81](REDUCIBILITY_MAP_40_TO_81.md#similar-classes-the-28)). Our refutation does not come from this. In the two-row structures `Rows` and `Families`, used below, there is such a function, and for predicative classes of individuals α sm β is true there if and only if some predicative relation correlates α with β (`PStruct.holds_sim`).

## What PM's proof uses the axiom for

PM follows Zermelo (pp. 487 to 489). Let R correlate α with γ, and S correlate β with δ. PM takes the relation R | S, which x has to z if, for some y, xRy and ySz. Call it U. Its domain is α, and its converse domain is contained in δ, which is contained in α (✱73·86). To U and δ PM applies ✱73·85: a class that contains the
converse domain of a one-one relation, and is contained in its domain, is similar to both. So δ sm α, and with β sm δ this gives the theorem (✱73·87, ✱73·88).

For ✱73·85, with U and δ for PM's letters R and β, PM takes the class κ = α̂(α ⊂ D‘U . δ − ᗡ‘U ⊂ α . Ŭ‘‘α ⊂ α), of the classes contained in D‘U that contain δ − ᗡ‘U and with each member what U takes it to. (α is here an apparent variable.) What is common to all of them is p‘κ. The correlation of δ with ᗡ‘U is U on p‘κ, and
identity on δ − p‘κ.

By ✱40·01, the function that defines p‘κ says of x that x is a member of every α that is a member of κ. That x ∈ p‘κ is equivalent to this is ✱40·1, which PM has from ✱20·3, whose proof cites ✱12·1 (p. 203). The function has the apparent variable α. By the Introduction to the first edition a function of an individual with an
apparent variable for functions is not predicative (pp. 55 to 57), and the same then holds of one for classes. PM's proof takes p‘κ to be a class of the kind over which α ranges in ✱73·81, `⊢ : Hp ✱73·8 . ⊃ . p‘κ ∈ κ`, and again in ✱73·82, where p‘κ − ι‘x is shown to be a member of κ. With the axiom both have the extension of a
predicative class.

The step was disputed before PM. Zermelo sent the proof to Poincaré in 1906, and Poincaré printed it with an objection by the vicious circle principle: a set in whose definition the intersection of certain sets figures may not be counted among these sets (Warren Goldfarb, "Poincaré against the Logicists", 1988, p. 73; Akihiro
Kanamori, "The Mathematical Import of Zermelo's Well-Ordering Theorem", 1997, p. 298, n. 37). PM's theory of types keeps to that principle, and it is the axiom of reducibility that lets the proof through.

## A structure in which the theorem fails

Let the individuals stand in two rows, without end:

> a₀, a₁, a₂, a₃, …
> b₀, b₁, b₂, b₃, …

Let R be the relation of each individual to the next one of its row. R is one-one. Its domain is V, the class of all individuals, and its converse domain is V without a₀ and b₀. Let β be V without b₀ only. Then V is similar to a part of β, by R; and β is similar to a part of V, namely to itself, by identity confined to β. If
✱73·88 were true here, some predicative relation would correlate V with β.

**What counts as predicative in the structure.** Far enough from the beginning, a predicative function cannot tell in which row an individual stands. To be exact: for each predicative function of one or of two individuals there is a number n such that, for every p from n on, the function keeps its value when the two rows are
exchanged from the number p on, provided that none of its arguments has a number from p to p + n − 1. The relation R has this property, with n = 1, and so has identity. Functions with the property can be joined by ∼ and ∨, and quantified over all individuals, and the result has it again (`Rows.fi_firm`; a name in this type is
that of a theorem of this library).

**What the structure shows.** Whatever the three systems grant is true in it, and with that every theorem of theirs (`Rows.sound`). So a proposition that is false in it is not a theorem of any of the three. (On the first two readings a predicative function of an individual and a function has the property above for each value of
the function. On the third every function of an individual and a function counts as predicative in the structure.)

**Why no such relation correlates V with β.** Suppose that T did.

1. *Far from the beginning T respects pairs.* Suppose T takes x to y, and x has a large number. Then y has a large number too. Otherwise the rows could be exchanged beyond y, and T would take the other individual with x's number to the same y, though it is one-one. And if both numbers are large, exchange the rows from below
   both: T takes the other individual with x's number to the other with y's.
2. *Now count.* Take a large N, and the members of β with the numbers 0 to N. They are 2N + 1, since b₀ is not one of them. By 1, the individuals that T takes to them come in pairs aₘ, bₘ, those with small numbers included if N is large enough. So they are even in number. But a one-one relation takes as many individuals to these
   as they are, and 2N + 1 is odd.

This is `Rows.no_bijection`. Here S is identity confined to β, so that R | S is R, and δ is β. The function by which PM defines p‘κ, that x is a member of every member of κ, is true of a₀, a₁, a₂, …, the first row alone (`Rows.holds_product`), and no predicative function is true of just these (`Rows.product_not_given`).

**It fails already in the simplest case.** One of the two classes is here a part of the other, and lacks one member of it. So ✱73·85, `R ∈ 1 → 1 . ᗡ‘R ⊂ β . β ⊂ D‘R . ⊃ . β sm ᗡ‘R . β sm D‘R`, fails in the structure, and ✱73·87 with it (`fails_73_85`, `fails_73_87`).

## The correlation of the next higher order

Let α, β, γ and δ be predicative classes of individuals, γ ⊂ β and δ ⊂ α. Let predicative relations R and S correlate α with γ and β with δ respectively. For a member of α there may be something that S takes to it, or nothing. Say that a class μ is *closed* if it contains the members of α to which nothing has S, and if, whenever
u ∈ μ, uRv and vSw, also w ∈ μ. Let the *chain* C consist of what is in every predicative closed class. Then this relation correlates α with β (`second_order_73_88`):

> x has it to y if x ∈ C . xRy, or if x ∈ α . x ∼∈ C . ySx.

It has an apparent variable μ for predicative functions of individuals, and is of the second order (`joined_order`). The displayed formula defines it. We do not say that it is a value of some variable for relations. The chain is made as Zermelo makes p‘κ, but from the two given relations separately.

The point at which PM uses the axiom is passed as follows. Let x be in C, and ySx. We need a w in C with wRy. Let μ be a predicative closed class, and suppose that nothing in μ has R to y. Then ẑ(z ∈ μ . ∼(ySz)) is closed as well. It is predicative, as μ is, because no apparent variable has been added, and x is not in it, so
that x is not in C. So in every predicative closed μ something has R to y. Since R is one-one it is the same thing in each, and it is in C. Nothing is taken away from C itself.

The only thing the proof takes in place of the axiom is that matrices of a restricted kind, this one among them, agree with predicative functions (`Low false`). So this form of the theorem holds on each of the three readings (`second_order_first_reading`, `second_order_second_reading`, `second_order_third_reading`). The
hypothesis is there written out, without the sign sm: R is one-one, α is its domain, and so on (`crossed`).

In the two rows this relation does correlate V with β, though no predicative relation does (`second_not_first`). So ✱12·11 itself fails at it (`not_12_11_joined`).

## What would be enough for a predicative correlation

With the restricted matrices, it is enough that the system proves that C agrees with a predicative class. Then, for given predicative correlations, ✱73·88 written out is a theorem with a predicative correlation (`from_chain`). One rule that secures this in the third system is the following.

> For every predicative F, and every c, there is a predicative function of x that agrees with F!(c, x) for all x.

On the third reading "(μ) : κ!μ . ⊃ . μ!x" is a predicative function of κ and x together. Its apparent variable μ is for classes, and κ presupposes these, since they are its possible arguments. Now assign κ, for example as the class of the closed classes. By the rule C then has the extension of a predicative class. So, if the
rule is added to the third system, ✱73·88, with the correlations written out, is a theorem with a predicative correlation, and neither ✱12·1 nor ✱12·11 is assumed as a primitive proposition (`assigned_73_88`).

- **The third reading does not give the rule.** With φ!ẑ where we have κ, one order lower, PM says: "if f!(φ!ẑ, x) contains a first-order function as apparent variable, the assignment of a value to φ!ẑ gives us a second-order function of x" (p. 55). This is about the order of the function that results. Whether some predicative
  function agrees with it is another question, as PM says on p. 59 of the predicates of Napoleon; that one always does is what the axiom says. So PM's words leave open whether the rule is true.
- **The rule is a strong one.** Each case of it is a case of ✱12·1. With it, in the third system, every function (φ) . F!(φ!ẑ, x) or (∃φ)
  . F!(φ!ẑ, x) of an individual x agrees with a predicative one (`assigned_all`, `assigned_ex`). These are the two forms to which PM
  brings the second-order functions of x (p. 56). With the rule ✱12·1 holds in the third system for every function of one argument that
  is written out with predicative letters, of whatever order (`assigned_12_1`). For by the rule the domain of every predicative relation
  is given, and that is enough (`rep1_of_domains`; [the page on all types](REDUCIBILITY_AT_ALL_TYPES.md#by-order) argues it for p. 56).
  Whether ✱12·11 follows, or ✱12·1 for a letter for a second-order function, we have not asked.

The first sum of [the page on ✱30 to ✱81](REDUCIBILITY_AT_THE_LOWEST_TYPES.md#what-each-proposition-uses) is enough too. On the third reading, with ṡ‘λ given for each class λ of relations between individuals, ✱73·88 is a theorem as PM prints it, for predicative classes of individuals (`sum_73_88`).

## Higher orders

**The system.** The three systems grant functions of the lowest order only. For higher orders we use this reconstruction of the hierarchy of pp. 51 to 57, for functions of one and of two arguments (`sysOrdersFrm`). For arguments of orders below n, a formula agrees with some function of order n if its apparent variables are of
orders below n, and the functions applied in it are of order n at most. An assigned function counts at its own order. There is no axiom of
reducibility. The page on [induction](MATHEMATICAL_INDUCTION.md#what-is-granted) follows the same rule of p. 56 with formulas set up in
another way (`sysOrders`). Identity is that of ✱13·01, by predicative functions. PM's text leaves room for other reconstructions.

**The three ways, in full.**

1. *Written out* (`oneOne`). α consists of the terms that have R to something, and β of the terms to which something has R. If x has R to y, there is a c such that whatever has R to y is identical with c, and conversely; and the same on the other side.
2. *With unit classes* (`oneOneP`). The same, but in the second sentence: if x has R to y, the class of what has R to y is identical with some given class ẑ(z = c); and the same on the other side. In PM, put 1 for both α and β in ✱70·11 and apply ✱52·1: this gives the condition with ι‘c. Here z = c is written out directly, and not through the relation I, by which ✱51·01 defines ι‘c. By ✱20·01 some predicative function then has the extension of ẑ(z = c). We do not ask that some predicative function have the extension
   of R, of 1 or of 1 → 1.
3. *By the signs of 1910* (`bySigns`). We use the right side of ✱73·03, R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R. For R we put x̂ŷφ(x, y), φ being a letter of the order in question. We keep the two inclusions of ✱70·01 and the definitions ✱33·01·02, and eliminate classes and relations by ✱20·01 and ✱21·01, with PM's usual scopes.

The answers are in the table at the head of the page, for predicative classes α, β, γ and δ of individuals. The theorems behind it are, in its order: for 1, `first_order_fails`, `order_raised`, `second_order_fails_predicative`, `order_kept`; for 2, `pointwise_fails_orders` and, for the other three, `pointwise_order_kept`; for 3,
`signs_fail_orders`. At the second order the answer for 1 is yes if the unit class of each member of α is predicative (`second_order_with_units`). And if the given relations are of the second order, there is one of the third by 1 and by 2 (`order_kept`, `pointwise_order_kept`), but by 3 there need be none of any order.

**Why 3 fails at every order.** This comes from the definition of relations, not from the theorem. PM notes that a{x̂ŷψ(x, y)}b is equivalent to "(∃φ) : φ!(x, y) . ≡ₓ,ᵧ . ψ(x, y) : φ!(a, b)" (p. 212). So if no predicative relation has the extension of ψ, x̂ŷψ(x, y) holds between no two things, and neither R ∈ 1 → 1 nor α = D‘R
is true of it. In the [two rows](#a-structure-in-which-the-theorem-fails) every sign used here agrees with a predicative function, and the three factors together say that some predicative relation has the extension of R and correlates α with β (`PStruct.holds_bySigns`). None correlates V with V without b₀. It is the same if the
two inclusions are put for R ∈ 1 → 1 (`inclusions_fail_orders`).

**If ✱20·01 is changed in the pointwise reading.** Let ✱20·01 ask, for a class, only that some function of order n have its extension, n being 2 or more. We use R directly and ask for no representative of the signs 1 and 1 → 1. For a relation R between individuals, of order n or lower, ι‘c, D‘R and ᗡ‘R have such functions. Said
for each x and y, as in ✱70·11, "R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R" then comes to 1 (`oneOneOf_iff`). So on this reading, with one order throughout, ✱73·88 is not a theorem for the second order (`redefined_fails`), and it is one from the third on (`redefined_kept`). From here on "correlation" is meant as in 1.

**Why the unit classes matter.** [Our proof](#the-correlation-of-the-next-higher-order) for the first order takes away from a predicative class what S correlates with y. If S is of the second order, what is left need not be predicative. One would rather take away the one thing x that S correlates with y. But "z is identical with
x" has, by ✱13·01, an apparent variable for predicative functions, and without ✱12·1 no predicative function need agree with it. If one does, for each member x of α, the proof goes through. This is so in two cases.

- *With unit classes, as in 2.* R correlates α with β in the sense of 2 if and only if it does so in the sense of 1 and the unit class of each member of α and of β is predicative (`pointwise_gives`, `gives_pointwise`).
- *Identity as a predicative relation.* Without the axiom, PM says, "Strict identity would ... have to be taken as a primitive idea" (p. 177). If some predicative relation agrees with identity, every unit class is predicative (`units_from_identity`).

**The counterexample at the second order.** There is a counterexample in which only one unit class is predicative. The individuals stand in infinitely many rows, each with a beginning. b₀ is one of the beginnings. Let α be V, the class of all individuals, β and δ V without b₀, and γ V without all the beginnings. Let R be the
relation of each individual to the next of its row, and S identity confined to β. The four classes are predicative, and R and S are of the second order.

Suppose that a relation U of the second order correlates V with β. Far out, U cannot tell a row from another that is like it for a long way. So take finitely many rows, s in number, that of b₀ among them, and for each a second one like it. Up to a great number H these rows contain 2s(H + 1) − 1 members of β. That is an odd
number, since b₀ is left out. But the individuals that U takes to them come in pairs, and a one-one relation takes as many individuals to them as they are. So there is no such U (`ManyRows.Coloured.no_bijection`).

<details>
<summary>The structure, and the count in detail</summary>

*Marks.* Each individual bears some of infinitely many marks. Any two individuals differ in some mark. And marks are free: whatever is laid down, for finitely many marks and up to any number, about which individuals of a row are to have which, there is a new row in which it is so. *The first order.* A function is of the first
order if finitely many marks decide it, together with three permanent classes: b₀ by itself, the beginnings of the other rows, and the rest. So the four classes above are predicative, and so is the class ẑ(z = b₀) (`ManyRows.Coloured.unit_b0`). No other class ẑ(z = c) is (`ManyRows.Coloured.no_unit`), since a new row has an individual with the
same of these marks, in the same of the three classes.

*The second order.* A function is of the second order if, with finitely many individuals held fast, b₀ among them, it does not distinguish like positions. Two positions are alike if the arguments have the same numbers; if, up to some distance along their rows, the same of finitely many marks and of the three classes are found
there; and if arguments within twice that distance belong to the same row in the one position when they do in the other. So "next" is of the second order. Whatever the system grants is true in this structure (`ManyRows.Coloured.sound_orders`).

*The count.* If U takes x to y, then y is near x in its row, or both are near individuals held fast. Otherwise one of them could be exchanged for a like individual in a new row, and U would not be one-one. Take the rows of the individuals held fast, s in number, and s new rows that are like them up to a number greater than H,
except at the beginning of the row of b₀. Their individuals with the numbers 0 to H, without b₀, are 2s(H + 1) − 1. What U takes to them is in these rows too. Pair each such individual with the one of the same number in the companion row. If the number is small, U takes the companion into the same rows, to a number not above H,
and not to b₀, since it takes nothing to b₀. If the number is great, the two rows are alike around it, and U takes the companion to the companion. So the individuals that U takes to those 2s(H + 1) − 1 are even in number.

</details>

**Why the given order suffices from the third on.** One may take x away without raising the order, by going up a type. Let κ be a predicative class of predicative classes that contains, with each class, every predicative class contained in it. By z ∈ s‘κ we mean here that some predicative member of κ contains z. To take x away
from s‘κ, take away from κ each class of which x is a member. What is left of κ is defined by a matrix, in which S does not occur. Nothing is lost from s‘κ but x. For if z is not identical with x, by ✱13·01 some predicative function is true of z and not of x; and the common part of its class with a member of κ that contains z is
a member of κ, and contains z and not x.

Say that κ is *closed* if s‘κ contains every member of α to which nothing has S, and if, whenever u ∈ s‘κ, uRv and vSw, also w ∈ s‘κ. Let the chain consist of what is in s‘κ for every closed κ. The relation that is R on the chain, and elsewhere the converse of S, correlates α with β (`any_order_73_88`). For relations between
individuals its apparent variables, besides those within R and S, are for individuals, for predicative classes of them, and for predicative classes of such classes, of orders 0, 1 and 2. So it is then of the third order, or of that of R and S if this is higher, and in `sysOrdersFrm` a function of that order agrees with it
(`order_kept`).

<details>
<summary>If assigned functions are predicative</summary>

In `sysOrdersFrm` f!(φ!ẑ, x), with a value assigned to φ!ẑ, is a function of x of the second order. PM calls it predicative in x if f! contains no first-order function as apparent variable (p. 55). In a second reconstruction F!(c, x), for a predicative F and a given c, is a predicative function of x; in return a predicative
function of two arguments may have apparent variables for individuals only, and only predicative functions may be applied in it to its arguments (`sysOrdersAssigned`). So it leaves out (ψ) . f!(φ!ẑ, ψ!ẑ, x), which p. 56 calls predicative in φ!ẑ and x. All the answers in the table stand (`second_order_fails_assigned`,
`signs_fail_assigned`).

If instead all the predicative functions of p. 56 are kept, and a predicative representative of F!(c, x) is granted for every predicative
F and every c, ✱73·88, written out, for predicative classes of individuals and with one order throughout, is a theorem for every order.
For the first order this is by the rule [above](#what-would-be-enough-for-a-predicative-correlation) (`all_assigned_first_order`), and
from the second on because every unit class is then predicative (`unit_given_assigned`, `all_assigned_order_kept`). But so much brings
✱12·1 back, for functions of one argument, of whatever order (`red1_allAssigned`): take an idle argument of g's own type in F!(h, x), and
assign g to h. [Another page](MATHEMATICAL_INDUCTION.md#fφẑ-x-as-a-function-of-x) finds the same of its systems.

</details>

## Is ✱73·88 as strong as the axiom?

No: ✱12·11 does not follow from it. Add ✱73·88 to any of our three systems, or to any system within the bound `IndividualsOnly r`, with the sign sm for all predicative classes of individuals, and written out for predicative classes and relations of terms of any types. Add even ✱12·1. Then ✱12·11 is still not a theorem for
relations between individuals (`weaker_than_12_11`, `weaker_with_12_1`). In the structure that shows this every class of individuals is predicative, and so the chain is; but no predicative relation agrees with that of each number to the next.

## What the second edition says

In the Introduction of 1925 Russell works out what follows if the axiom is given up, without asserting that theory: "We are not prepared to assert that this theory is certainly right" (p. xiv). ✱73·88 is in the first volume, and of this he says: "It appears that everything in Vol. I remains true (though often new proofs are
required)" (p. xiv). Zermelo's proof is one of his examples (pp. xxxix to xlii). He finds the fault at ✱73·82, where PM infers `p‘κ ⊂ p‘κ − ι‘x` from `p‘κ − ι‘x ∈ κ`: "At this point, therefore, where we infer p‘κ ⊂ p‘κ − ι‘x, the proof breaks down" (p. xli). "It is easy, however, to remedy this defect in the proof" (p. xli). His
remedy is to take ι‘x away from the members α of κ and not from p‘κ, and he concludes: "Thus the Schröder-Bernstein theorem survives" (p. xlii).

**What a draft says of similarity.** The manuscript "The Hierarchy of Propositions and Functions" is, as Linsky reconstructs it, an early draft of this Introduction and of its Appendices A and B (*The Evolution of Principia Mathematica*, 2011, pp. 19 and 20). On leaf 59, in what Linsky notes as a late addition in blue ink,
Russell writes of ✱73 and its relation as apparent variable (p. 321):

> So far as appears, two classes may have a correlative of the second order without having one of the first, or of the third but not the second order, and so on. Thus the notion of similarity becomes blurred. Nevertheless the propositions
> of ✱73 remain valid, even those proving the Schröder–Bernstein theorem, though such statements as "p‘κ ∈ κ" require explanation.

The leaf was replaced by the section on classes (Linsky, p. 320, n. 34). What is printed there, of "α sm β . ≡ . (∃R) . R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R", is more general:

> Here R must be confined within some type; but whatever type we choose, there may be a correlator of higher type by which α and β can be correlated. (p. xliii)

- **He speaks of a relation by its defining function.** "A relation is no longer to be distinguished from a function of two variables", he says just before (p. xliii), and he makes identity of relations equivalence of these functions. He keeps the signs for similarity and lets the type of the correlator vary. His correlators of
  higher type therefore escape the objection to 3. The distinction between 1 and 2 belongs to our reconstruction.
- **The two rows are a case of what he describes.** In the [structure above](#a-structure-in-which-the-theorem-fails) V and V without b₀ have a correlation of the second order and none that is predicative (`second_not_first`), nor any of the first order: every function made from predicative functions of individuals by ∼, ∨ and
  apparent variables for individuals agrees with a predicative one (`Rows.fi_firm`). The structure is one for systems of the first edition without the axiom, not for that of 1925.
- **His "and so on" is realized in our reconstruction.** For each n ≥ 1 there is a structure for `sysOrdersFrm` in which two predicative classes of individuals, with no common member, have a correlation of order n + 1 and none of order n or lower (`Moves.and_so_on`). The two classes are infinite rows. A function is admitted as of
  order n or lower only if there is a finite set of individuals such that every permutation within the rows that fixes each member of the set preserves the function. Neither class is correlated there, by a relation of order n or lower, with a part of the other (`Moves.none_into`). His remark does not require that.
- **On which reading ✱73·88 remains valid.** If the type of R is chosen once, as he says here, the given correlations and the one asserted are of the same order. In our reconstruction, with the correlations written out, ✱73·88 is then not a theorem for the first or second order, and is one from the third on. At the second it
  holds if the unit class of each member of α is predicative. If the one asserted may be one order higher than the given ones, it is a theorem for given ones of the first and of the second order too. In print he says: "Almost all our propositions are concerned in proving that two classes *are* similar, and these can all be
  interpreted so as to remain valid" (p. xliii). These are such interpretations. He does not speak of the first order by itself. If the words of p. xiv are meant of it too, they do not hold in our systems. Whether they hold in his we have not asked.
- **His remedy is like the step used above.** He takes away ι‘x, and secures that this does not raise the order "by taking α to be of at least the second order" (p. xlii). We take away what S correlates with y. If S is predicative, no apparent variable is added by this, and classes of the first order are enough. He does not
  write out the correlation. By our count, with α of the second order p‘κ is of the third, and so is the correlation if p‘κ is put into it as it stands. The one above, for given predicative correlations, is of the second.
- **His system is not ours.** In 1925 a function occurs in a proposition only through its values, and the quantifiers are those of ✱8. There ✱73·81 is "admissible in the limited sense" that p‘κ may be put for α in the defining function of κ (pp. xl and xli). In our two rows, with the R and β given there, Hp ✱73·8 holds, but p‘κ
  ∈ κ is false, because no predicative function has the extension of p‘κ. Which theory of types the second edition has is disputed. Gödel took the remarks on p‘κ ∈ κ to allow a function arguments "of a higher order than the predicate itself" (1944, quoted by Linsky, p. 159). Hazen and Landini have each stated a system of this
  kind. Linsky, who looks for other evidence in Appendix B, holds that these remarks are none (pp. 159 to 161). We have formalized neither.
  [Another page](APPENDIX_B_INDUCTION.md) has three systems of our own with a grammar of this kind; it does not treat ✱73·88.

## The steps of PM's proof

These are PM's propositions, for predicative R and β, with a variable for a predicative function also for κ. "Fails" means: in the structure above it is false, and so it is not a theorem on any of the three readings.

| | PM | |
|---|---|---|
| ✱73·801 | Hp ✱73·8 . ⊃ . β − ᗡ‘R ⊂ p‘κ | fails (`fails_73_801`) |
| ✱73·81 | Hp ✱73·8 . ⊃ . p‘κ ∈ κ | fails (`fails_73_81`) |
| ✱73·82 | Hp ✱73·812 . ⊃ . p‘κ − ι‘x = p‘κ . x ∼∈ p‘κ | fails (`fails_73_82`) |
| ✱73·83 | Hp ✱73·8 . ⊃ . p‘κ − (β − ᗡ‘R) = R̆‘‘p‘κ . p‘κ = (β − ᗡ‘R) ∪ R̆‘‘p‘κ | fails (`fails_73_83`) |
| ✱73·84 | Hp ✱73·8 . ⊃ . β = p‘κ ∪ (ᗡ‘R − R̆‘‘p‘κ) | fails (`fails_73_84`) |
| ✱73·841, ✱73·85, ✱73·87, ✱73·88 | the conclusions about sm | fail (`fails_73_841`, `fails_73_85`, `fails_73_87`, `fails_73_88`) |
| ✱73·8, ✱73·802, ✱73·811, ✱73·812, ✱73·821, ✱73·86 | | theorems on the third reading ([the map](REDUCIBILITY_MAP_40_TO_81.md)); not decided on the other two |

The first five fail for a reason that belongs to PM's way of speaking of classes. By ✱20·01 a statement about p‘κ says that some *predicative* function has the extension of p‘κ and is so and so. Where there is none, a statement that something is a member of p‘κ is false, and so is one that p‘κ is identical with something. So
"fails" points to no error in PM, which has the axiom, and with it a predicative function of that extension. Let κ be written out by its defining condition, let the function that defines p‘κ stand in the place of the class, and let two classes count as identical if they have the same members. Then these five are true in this
structure, whatever predicative relation R is and whatever predicative class β is, if ᗡ‘R ⊂ β and β ⊂ D‘R (`Rows.written_steps`).

## The systems

They are those of [the map of ✱30 to ✱38](REDUCIBILITY_MAP_RELATIONS.md#what-pm-says-and-where), where PM's words for each reading are quoted. Both axioms of reducibility are taken away. In their place each system grants that the functions on a stated list agree with predicative ones; this is our addition. In each it is a
theorem that, if the given correlations are predicative, the [formula above](#the-correlation-of-the-next-higher-order) of the second order correlates α with β, all written out.

| What a predicative function is | ✱73·88 with the sign sm |
|---|---|
| 1. a matrix, a function without apparent variables | not a theorem (`first_reading`) |
| 2. for individuals, a function with apparent variables for individuals at most; otherwise a matrix | not a theorem (`second_reading`) |
| 3. a function whose apparent variables its arguments presuppose | not a theorem (`third_reading`) |

- **The proposition refuted is the library's own.** `prop_73_88` is the formula of `q73_88`, for classes of individuals and with a variable for a predicative function for each letter; with the axiom it is a theorem (`with_axiom_73_88`).
- **The sign sm.** In the two-row structures `Rows` and `Families` a predicative function agrees with sm (`Rows.given_sim`, `Families.given_sim`), and one with each of the signs by which PM defines it, so that α sm β has its [intended meaning](#why-the-order-of-the-correlation-matters) for predicative classes of individuals. The
  refutation does not hang on this: ✱73·88 also fails if the correlations are written out and no sign defined from ✱20 on is used (`fails_written`).

<details>
<summary>The bound within which the refutation holds, and classes and relations as arguments</summary>

- **The bound.** `fails_73_88` is for every system without the two axioms that keeps within a bound (`IndividualsOnly`). What is granted as a predicative function of one or two individuals must be a formula in which an apparent variable with one of these individuals in its scope is itself an individual, and in which a function
  letter applied to one of them, or to such a variable, is predicative. A part of the formula that is independent of them all may be anything. What is granted for functions of functions only is not limited.
- **Its proviso.** F!(φ!ẑ, x) and F!(x, φ!ẑ), for a given φ, are no exception. Our second and third systems do not grant them as functions of x. The first does, but there what is granted as a function of an individual and a function is limited in the same way for each φ. Without the proviso the refutation for the written form
  (`fails_written`) would fail, as the rule [above](#what-would-be-enough-for-a-predicative-correlation) shows.
- **Classes and relations as arguments.** On the first two readings one may also grant statements such as F!{x̂(xRy)} as functions of y (the
  [second count](REDUCIBILITY_MAP_RELATIONS.md#why-there-are-two-counts) of the map). ✱73·88 is not a theorem then either
  (`first_reading_with_classes`, `second_reading_with_classes`). For this there is a second structure on the same two rows (`Families`),
  with fewer functions of classes, since such a statement could single out the first row. On the third reading we have not asked.

</details>

## What is not shown

- **Classes of other things than individuals.** The refutations are for classes of individuals, and so is the correlation of the second order for given predicative ones. The constructions `order_kept`, `order_kept_with_units` and `pointwise_order_kept` allow arguments of any types, the orders being counted from the greater
  argument order.
- **Other reconstructions of the orders.** Our two have functions of one and two arguments, as have the three systems, and PM also has
  functions of three and more (p. 54). We have not treated identity by functions of higher order ("identities of different degrees", p.
  177), nor a system that has both the comprehension of p. 56 and the distinction of p. 55.
- **Other scopes for the signs in 3.** By hand we find that none helps: α = D‘U is asserted, and on any scope asks for a predicative relation with the extension of U. We have no theorem in Lean for this.
- **Whether an axiom weaker than ✱12·1 and ✱12·11 would do.** Both are taken away together. The rule
  [above](#what-would-be-enough-for-a-predicative-correlation) would do in the third system for the written form with a predicative
  correlation. But it gives ✱12·1 back for the functions written out with predicative letters, and we have not shown that it is weaker than
  the two axioms. ✱73·88 itself, added as an axiom, would do, and does not give ✱12·11 ([above](#is-7388-as-strong-as-the-axiom)). We have
  not looked for a more natural one.
- **The rest of the theory of similarity.** For ✱73·1 to ✱73·72, for individuals and with predicative letters, the third reading is answered in
  [the map of ✱40 to ✱81](REDUCIBILITY_MAP_40_TO_81.md#similar-classes-the-28). On the other two readings, and for relations of higher orders, they have not been gone through, so that we do not say of each
  proposition of ✱73 whether it remains valid in Russell's sense.

## Earlier work

- **Russell**, in the second edition of PM (1925) and in the draft, as quoted. Linsky transcribes the manuscripts of both (2011; on this theorem pp. 250 to 255 and 321).
- **Leon Chwistek**, "The Theory of Constructive Types", Part II (*Annales de la Société Polonaise de Mathématique* 3, 1924–25, [pp. 106 to 110](https://rcin.org.pl/Content/15807/PDF/WA35_32691_cz159-r1924-T3_Annales-art-8.pdf#page=15)), does without the axiom and keeps PM's numbers. He proves a ✱73·88 in his own theory of
  types. His similarity is by relations of one type, the same in hypothesis and conclusion (his ✱73·02), and the correlation he constructs is again of that type (✱73·8401, p. 109). One of the four classes is of his type K, the other three are of his type DₐC. The theorem, he notes, "is true" when all four are of the type K, "but
  it is not proved" when they are of the type DₐC (p. 110). He takes the unit class away from the members of the class of classes (✱73·812, ✱73·82), as Russell does. So a proof that keeps the type of the correlation is older than ours, in his system. We have not compared his types with our orders.
- **Arie Hinkis**, *Proofs of the Cantor-Bernstein Theorem* (2013), has a chapter on the proofs in PM (pp. 265 to 281), with a section 26.3, "Without the Reducibility Axiom" (pp. 269 to 271). To judge by its title it treats the question of this page. We have not been able to read it, and know it from the table of contents. Nor
  have we read his chapter on these proofs in *The Palgrave Centenary Companion to Principia Mathematica* (2013, pp. 391 to 412). We should be glad to learn what they say.
- **Gregory Landini** writes: "Impredicative comprehension of properties and relations is required", and names Schröder-Bernstein among what requires it (*Repairing Bertrand Russell's 1913 Theory of Knowledge*, 2021, p. 33). His system has unrestricted comprehension (pp. 2 and 3). He does not say on p. 33 of which order the
  correlations are to be. At the first order our refutation concerns predicative correlations throughout. A second-order formula in the conclusion, for given predicative correlations, is another case, and for that the restricted matrices suffice. Our third-order version uses no comprehension with bound variables of the resulting
  order or higher.
- **Harvey Friedman and Albert Visser**, "When Bi-interpretability Implies Synonymy" (arXiv 2506.01028; first a Utrecht preprint, 2014), Theorem 4.1, is close to our correlation of the second order. From two injections they define a bijection by a formula with apparent variables for classes, and prove that it is one. Of classes
  they assume that there is an empty one, that one thing can be added to any, and that classes with the same members are identical, which can be had, they say, by so defining identity of classes. The proof they print has a simplification by Tonny Hurkens. Ours asks for matrices instead. Their first two assumptions together give
  every unit class. For us, if the given correlations and the one asserted are of the second order, it is enough that the members of α have predicative unit classes. Theirs is not about PM.
- **Esther Elbaz**, "A Grothendieck ring of finite characteristic" (arXiv 2011.00280). Her Corollary 1.5 says that, in a set with a one-one map f onto the set without N points, f having no cycles, there are definable injections both ways between the set and the set without one point, but no definable bijection, if N ≥ 2.
  "Definable" means there: by a first-order formula, with parameters, in which f is the only sign besides identity. For N = 2 the two rows, with the relation "next", are such a set, so that her result includes this case. The predicative relations of our structure include many that are not definable in this way, and our argument
  is another, a count of pairs.

Our search was a short one, and we do not claim that any of these results is new.

The Lean files are listed in [ARCHITECTURE.md](ARCHITECTURE.md). No theorem in them uses an axiom of Lean.
