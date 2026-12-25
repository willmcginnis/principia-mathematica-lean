# Mathematical induction in a grammar that some find in Appendix B

[← back to the documentation](README.md)

**The systems are ours.** In Appendix B of the second edition of *Principia* (1925) Russell argues that mathematical induction can do
without the axiom of reducibility, ✱12·1. By Bernard Linsky's account (*The Evolution of Principia Mathematica*, 2011, pp. 158 to 166)
Gödel, Davoren and Hazen, and Landini find in that edition a grammar in which a function of classes takes classes of every order. The
plainest sentence for it that we have found is: "“β ⊂ α” is significant when β is of higher order than α, provided its members are of the
same type as those of α" (p. xlii). This page is about three formal systems that we have made with such a grammar. None of them is put
forward as Russell's.

**What is asked.** A class is *hereditary* along a relation R if it contains every R-successor of each of its members. Let x be in the field
of R, and let y belong to every hereditary class of order m that contains x. We write xR∗ₘy for this (✱89·01). Does y then belong to every
hereditary class of any order that contains x? The inference to that is induction by R∗ₘ. Russell argues that m = 5 is enough. (*Orders* are
1, 2, 3, …; what speaks of all functions of order n is of a higher order than n.)

**What all three grant.** ✱12·1 is not granted, and it is not a theorem of any of them, not even of the larger (`sysAll_not_red`,
`not_red`). Granted are comprehension by orders, which *Principia* does not state, and extensionality: functions that have the same values
for the arguments of every order may replace each other. This is a rule with a separate premise for each order.

**What is answered.** By ✱13·01 x = y means that every predicative function that holds of x holds of y. By ✱13·101 whatever holds of x then
holds of y, which *Principia* proves by ✱12·1. Here we grant a form of ✱13·101: for terms of order n at most, "=" speaks of the functions of
order n, and for n = 1 these are the predicative ones. For relations R of the first order between individuals Lean has verified:

- **The larger system** grants it at every type. It has induction by R∗ₘ for every m from 2 up (`sysAll_ind`). The proof needs a class of
  classes that has members of every order.
- **The smaller** grants it for individuals alone. For no m does it prove induction by R∗ₘ for properties of an order above m (`not_ind`).
- **The third** adds induction to the smaller, for m from 2 up. Even then ✱13·101 for functions of classes does not follow (`not_p13_101`).

**What is not answered.** The passages of 1925 that we have read do not determine which rules Russell intended. Appendix B has an index on
the variable under the ^: κ = μ̂ₘ{…} (p. 650), κ = α̂ₘ(…) and λ = β̂ₘ(…) (p. 653). Our proof of induction in the larger system needs one
class κ containing the hereditary classes of every order that contain x. We put no order on the variable under the ^. If that index confines
membership to order m, our grammar does not render those definitions, and our proof gives no result for them. Nomura (2005) argues that the
grammar is not Russell's at all. Nothing is proved here about the natural numbers.

**What may be known already.** That induction can be proved in such a grammar is not new: by Linsky's account Landini proved it in 1996, by
a principle from which ✱12·1 follows (pp. 166 to 168). We have read neither Hazen (2004) nor Hazen and Davoren (2000), and do not know
whether either paper contains our positive result for the larger system or our negative result for the smaller. More is
[below](#whose-the-ideas-are). With the types of the first edition no order is enough in the two systems of
[another page](MATHEMATICAL_INDUCTION.md).

## The three systems

|  | The smaller system | The larger system | The third system |
|---|---|---|---|
| Granted, besides [the rules common to all three](#exact-rules-and-order-restrictions) | ✱13·101 for individuals | ✱13·101 at every type | what the smaller has, and induction by R∗ₘ for m from 2 up and R of order m at most |
| Induction by R∗ₘ for the properties of every order, along a relation R of the first order between individuals | not a theorem for any m: it fails for the properties of each order above m (`not_ind`) | a theorem for every m from 2 up (`sysAll_ind`); for m = 1 open | granted for m from 2 up; not a theorem for m = 1 (`sys90_not_ind`). ✱13·101 for functions of classes is not one either, at a class of higher order than the functions (`not_p13_101`) |
| Has every class λ of classes of individuals, λ of the first order, a union s‘λ of some one fixed order, whatever the order of its members? | No fixed order suffices: for members of higher order than the union it is not a theorem (`withInd_not_sumAll`) | a theorem: there is one of the second order, for members of every order (`sum_exists`, `sum_ub`, `sum_least`) | as in the smaller |
| Cantor: no relation assigns to every class of individuals some individual, and never the same one to two classes with different members. (Russell's correlators are one-one both ways, p. xlii; his argument needs only this much) | For the classes of one order, not a theorem for relations of higher order than theirs (`withInd_not_noCorr`). For the classes of every order together: open | For the classes of one order, not a theorem for relations of higher order than theirs (`sysAll_not_noCorr`). For the classes of every order together, a theorem for relations of any order (`cantor`) | as in the smaller |
| ✱12·1 for functions of one individual, of any order above the first | not a theorem (`not_red`) | not a theorem (`sysAll_not_red`) | not a theorem (`not_red`) |

**None of the three reproduces Russell's account in full.** The smaller fails to give his induction. The larger supplies unions and a
diagonal argument beyond those he considers; others may have them. The third obtains his conclusions about induction by granting a principle
that he undertakes to prove.

## What the second edition says

| Passage | Smaller | Larger | Third |
|---|---|---|---|
| "so far as mathematical induction is concerned, all proofs remain valid without the axiom of reducibility provided “R∗” is understood to mean “R∗₅”" (p. 658, after ✱89·34). Here only ✱89·34 is considered, for R of the first order | not a theorem for λ of any order above that of R∗, whatever order replaces 5 (`not_89_34`) | a theorem for λ of every order, with 5 or any order from the second up (`sysAll_89_34`) | the same, by the grant (`sys90_89_34`) |
| With "elementary" properties in R∗, that is for m = 1, "if φ₂ is any second-order property, we cannot deduce" induction for φ₂ (p. xliii; he leaves out x ∈ C‘R there, which our R∗ has) | agrees: not a theorem, for R of any order (`not_ind`) | for R of the first order open; with the wider comprehension [below](#exact-rules-and-order-restrictions) it follows (`wideAll_ind`). For R of higher order not a theorem (`sysAll_not_ind`) | agrees: not a theorem, for R of any order (`sys90_not_ind`) |
| On Dedekindian relations: ✱211·64, λ ⊂ D‘P_∈ . ⊃ . s‘λ ∈ D‘P_∈ (p. xliv), where D‘P_∈ has the classes P“β for members. s‘λ "is a class of higher order than the members of λ", and "we cannot infer s‘λ ∈ D‘P_∈" but for special reasons (p. xlv) | For arbitrary λ of the first order no fixed order suffices for the union (`withInd_not_sumAll`). The case restricted by λ ⊂ D‘P_∈ is not settled here | For arbitrary λ of order n there is a union of order n + 1, over members of every order (`sum_exists`); one of lower order than λ need not exist, so no one order serves every λ (`sysAll_not_sumAll`). Whether this gives ✱211·64 is not settled here | as the smaller |
| On Cantor's proof: "no way of escaping from the result that ξ is of higher order than the sub-classes of α contemplated"; "whatever type we choose, there may be a correlator of higher type" (p. xliii) | For the classes of one fixed order the weaker assignment described in the first table is not ruled out at higher orders (`withInd_not_noCorr`). For those of every order together the case is open | For the classes of one fixed order the weaker assignment is not ruled out at higher orders (`sysAll_not_noCorr`). For those of every order together it is ruled out, for relations of any order, by a diagonal proof in which φ has another range than Russell's (`cantor`) | as the smaller |
| "It appears that everything in Vol. I remains true (though often new proofs are required)" (p. xiv): said tentatively. If this includes ✱13·101 for classes of classes P and Q of the first order, P = Q . ⊃ : Pβ . ⊃ . Qβ: | a theorem for β of the first order (`p13_101_low`), not for β of any higher order (`not_p13_101`) | a theorem for β of every order (`sysAll_leib`) | as the smaller |
| ✱89·104: κ = α̂(x ∈ α . R̆“α ⊂ α) . ⊃ : x(R\|R∗)z . ⊃ . z ∈ p‘R̆“‘κ (p. 651). Here R is of the first order, and R∗ and the intersection use classes of order m | If κ is only a name for the sign on the right, a theorem for every m (`sign_89_104`). For an arbitrary κ of the first order, a theorem for m = 1 (`p89_104_low`), but not for m above 1 (`not_89_104`) | a theorem for every m, also for an arbitrary κ of the first order (`sysAll_89_104`) | as the smaller |
| "φx ≡ₓ ψx . ⊃ . f(φẑ) ≡ f(ψẑ)" of "all functions of functions" (p. xxxix); here for φ, ψ and f of the first order, with x ranging over the classes of individuals of one fixed order | may have it added, for every such order (`wideInd_ext39`) | not a theorem for any such order (`not_ext39`). If added for the classes of the first order, it gives the implication of the next row for g! ranging over all first-order functions of classes, and for the classes of every order in place of φ₂ (`A_of_both`) | may have it added, for every such order |
| (φ) . g!(φ!ẑ, x) . ⊃ . g!(φ₂ẑ, x), called (A) (p. xxxvii). Russell takes φ₂ to be defined by universal or existential quantification over predicative functions (p. xxxvii). He warrants the inference when the premise is known because the underlying stroke-function is always true (p. xxxviii). For a hypothesis the inference is "sometimes legitimate and sometimes not" (p. xxxix) | For each g! that is a stroke function of finitely many values of φ (p. xxxviii), a theorem, with any class of individuals in place of φ₂ (`stroke_A`). With g! ranging over all first-order functions of classes, and φ₂ over all classes of any one order above the first, not a theorem (`not_infA`). The case of p. xl, with the one class R⃖∗‘a in place of φ₂, is open here for R of the first order | the same (`stroke_A`, `sysAll_not_infA`); the case of p. xl is open too | as the smaller |

We have read pp. xiv, xxix, xxxiv to xlv and 650 to 659. They do not say whether classes of classes that are identical by ✱13·01 have the
same members of every order. For it one may cite pp. xiv and 651, and in 1910, with ✱12·1, ✱20·18 (identical classes may replace each
other), ✱20·19 (their identity is by predicative functions) and p. 209; against it p. xxxix, if (A) is not to hold of every first-order g!.

## Why the larger system has induction

Let R be of the first order, κ the class of the hereditary classes that contain x (p. xl), and S the class of the z with
κ = α̂(α ∈ κ . z ∈ α): to demand z as well takes nothing from κ.

1. If z is in S, z belongs to every member of κ, of whatever order. This is ✱13·101 for the two classes of classes that are equated.
2. If z belongs to every member of κ, of whatever order, the two have the same members, so by extensionality they are identical: z is in S.
3. So x is in S, and S is hereditary. It is of the second order: it speaks of all individuals, and in "=" of all first-order functions.
4. If xR∗₂y, then y is in S, and by 1 it belongs to every hereditary class that contains x, of whatever order.

In the types of 1910 S is of a higher order than the members of κ, and [no order is enough](MATHEMATICAL_INDUCTION.md) in the systems of
that page. Step 3 counts "=" as ✱13·01 written out. In a fourth system of ours, with functions of the next order in "=", S is of the third
order and R∗₃ is enough (`sysUp_ind`).

**The bounds on such equations.** Let the given variables of φ be of order n at most, and its apparent (bound) ones below n. Then α̂(φα ⊃
φα) = α̂(φα), with functions of order n in "=", is derivable in the larger system exactly when φα is derivable for α of each order
(`sysAll_every`). If φ depends on x too, this gives a class of x of order n + 1; if α stands for classes of individuals, the resulting class
is itself among the classes over which α ranges (`pi11`). Unions and Cantor's argument use this. Elsewhere the equation may say less, but
the example against unions covers every member of λ.

## Why the smaller system has not

Take the chains 0, 1; then 0, 1, 2; then 0, 1, 2, 3; and so on, all at once. An individual names a member of each, R is "next", x is the
first member of every chain and y the last. Choose an order, however high, and call it and those below it low. A class of low order is given
chain by chain, so if it is hereditary and contains x, it contains y. Statements are judged on infinite selections of the chains, as in
[the example on the other page](MATHEMATICAL_INDUCTION.md#an-example). A class of high order need not be given chain by chain: "some one
number bounds z in all but finitely many chains of the infinite selection considered" is hereditary and contains x, but not y. Now κ and
α̂(α ∈ κ . y ∈ α) have the same low members, so by ✱13·01 they are identical; but "bounded" is a member of the first alone, and ✱13·101 is
false of them. What the smaller system proves is true here.

## Exact rules and order restrictions

<details><summary>The rules of the three systems, and a table of theorems with the names in Lean</summary>

|  |  |
|---|---|
| Grammar and rules | Individuals, and functions of one and of two arguments, of every simple type and of the orders 1, 2, 3, …. In f(t) the simple types have to fit; the order of t is free. An argument is a variable or a sign x̂(Bx), x̂ŷ(Bxy), of any order. Rules: ✱1·1 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12 at every type and order, and (x̂(Bx))(t) . ≡ . Bt without restriction. ✱10·11 has a premise for each value of its variable |
| Comprehension | What holds of every function of order n holds of x̂(Bx), if its given variables are of order n at most and its apparent (bound) variables of lower order. The variable under the ^ is not counted and has no order. These are our conventions |
| Extensionality | If P and Q have the same values for the arguments of every order, whatever holds of P holds of Q. This is a rule, with a premise for each order; the formula of p. xxxix is another matter |
| ✱13·101, where granted | If every function of order n that holds of s holds of t, whatever holds of s holds of t; s and t are of order n at most. For functions of individuals, and for relations between individuals, it is a theorem of all three (`leib_functions`) |
| Left out | Variables for propositions, functions of three arguments, and infinity. Nothing is proved about the natural numbers. To see what infinity changes, add both a first-order injection of the individuals into a proper part and the assertion that the whole class of them is inductive at no orders. For R of the first order induction by R∗ₘ is still not a theorem of the smaller system, for properties of any order above m (`inf_not_ind`), nor is ✱12·1 one of the larger (`largerInf_not_red`). Of the third nothing is shown with infinity. The counterexample for the smaller assumes a selector and function extensionality in the mathematics used to construct it; the one for the larger needs neither |
| What gives what | Let α and f be of the first order. Taken for every f and every order of β, (α) . fα . ⊃ . fβ gives P = Q . ⊃ : Pβ . ⊃ . Qβ for first-order P and Q. These instances, for β of every order, suffice for induction by R∗₂ and R∗ of any higher order, for R of the first order. Neither implication reverses. In the smaller system even ✱12·1 for classes of individuals through order N leaves induction unproved for properties above N, if the classes in R∗ are of lower order than the property (`redTo_not_ind`) |
| "Theorem", "no" | A theorem is what can be derived whatever the variables are, if there are some of every type and order. "No" and "not a theorem": the system is true in some structure where the proposition is false. For the smaller and the third system (`sys90`) more is true there: a wider comprehension, with apparent variables of order n too, and extensionality as one formula, when no variable in the compared expressions or the context of substitution exceeds the order of x. The files are in `PM/WithoutRed/AppendixB/`, and the names in `PM.AppendixB`: some of them are also names of other theorems, about the systems of [MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md). There k stands for the order k + 1. No theorem here uses an axiom of Lean |

| Statement | Smaller | Larger | Third |
|---|---|---|---|
| Induction by R∗ₘ for properties of a given order above m | no, for R of any order, and for one-one R of the first (`not_ind`, `not_oneOne`) | yes if R is of lower order than m (`sysAll_ind`), no if of higher (`sysAll_not_ind`), open if of order m | granted for m from 2 up and R of order m or lower; for R of higher order open if m is above 1. No for m = 1, for R of any order (`sys90_not_ind`) |
| For R of the first order: ✱89·29 and ✱89·33, read as equivalences, and ✱89·34, with the orders 3, 5 and 5 | no for each positive increase in ·29 and ·33 (`not_89_29`, `not_89_33`), and for λ of any order above that of R∗ in ·34 (`not_89_34`), whatever that order | yes, for every increase and for λ of every order, and with any orders from the second up (`sysAll_89_29`, `sysAll_89_33`, `sysAll_89_34`) | the same, by the grant (`sys90_89_29`, `sys90_89_33`, `sys90_89_34`) |
| ✱89·17: a part α of an inductive class γ of individuals is inductive. η is the class to which one individual is adjoined in the definition of "inductive" | no, if "inductive" is of the third order or higher and α of a higher one than that, whatever the orders of γ and η (`not_89_17`) | yes, for α and γ of every order, with the fourth order or a higher one for Russell's third, η being of the second (`sysAll_89_17`); with the third itself open | open |

</details>

## Whose the ideas are

The systems, and their proofs in Lean, are this project's. The grammar is not ours, nor is it new that induction can be proved in it. What
follows about other works is Linsky's account, by page, where a page of his is given.

- **Davoren and Hazen** (1991), in an abstract that Linsky quotes, hold that "All of Appendix B can be formalized in the liberalized
  system", that is, in this grammar, and that "proofs of crucial lemmas remain, as Gödel pointed out, invalid" (p. 166).
- **Landini** (1996) proves induction in this grammar, and ✱89·17, by a stronger principle: functions that agree for the arguments of some
  one order may replace each other everywhere (pp. 166 to 168). We do not know whether he uses the class S defined above.
- **Hazen and Davoren** (2000) object that this is too strong: it gives ✱12·1 (pp. 166 to 168; so it does here, `red1_of_landini`).
- **Hazen** (2004) made the grammar exact: Linsky quotes his types, with an order for each non-individual type, and his rule that a
  function applies to an argument if the simple types fit (pp. 159, 160). Our grammar follows that quotation. Linsky calls it "an open question whether some other plausible
  extensional system of ramified type theory (or so-called “predicative analysis”) will have such a result", by which we take him to mean
  induction without the axiom, and refers to this paper "for the negative conjecture" (p. 168). Whether our larger system is one that Hazen
  would count, we cannot say.
- **Myhill** (1974), whom we have not read, proved for the natural numbers, in the types of 1910, that no order is enough (pp. 148 to 153,
  168).
- **Nomura** (2005, in Japanese) argues that the grammar is not that of the second edition. We have read the paper itself.

The quotations from 1925 were compared with page images by an AI model, and a person's check is still to come.
