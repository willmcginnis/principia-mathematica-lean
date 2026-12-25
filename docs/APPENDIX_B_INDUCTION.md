# Mathematical induction in a grammar like that of Appendix B

[← back to the documentation](README.md)

**The systems are ours.** In Appendix B of the second edition of *Principia* (1925) Russell argues that mathematical induction can do
without the axiom of reducibility, ✱12·1. By Bernard Linsky's account (*The Evolution of Principia Mathematica*, 2011, pp. 158 to 166) Gödel,
Davoren and Hazen, and Landini find in that edition a grammar in which a function of classes takes classes of every order (p. xlii). This
page is about three formal systems that we have made with a grammar of that kind. None of them is put forward as Russell's.

**What is asked.** A class is *hereditary* along a relation R if it contains every R-successor of each of its members. Let x be in the field
of R, and let y belong to every hereditary class of order m that contains x. Does y belong to every hereditary class of any order that
contains x? If so, there is induction by R∗ₘ. Russell argues that m = 5 is enough. (*Orders* are 1, 2, 3, …; what speaks of all functions of
order n is of a higher order than n.)

**What is answered.** The systems lack ✱12·1. They differ in how much they have of ✱13·101: whatever holds of x holds of y if x = y, that
is, if every *predicative* function that holds of x, here every one of the first order, holds of y (✱13·01). *Principia* proves this by
✱12·1. Here it is *granted*, that is, taken as a primitive proposition. For R of the first order:

- If it is granted at every type, there is induction by R∗ₘ for every m from 2 up. Hazen and Davoren (2000) may already have this.
- If it is granted for individuals alone, no m is enough. Hazen (2004) may already have this.
- So it is one sufficient principle, not the only one: a third system has induction without it, by granting induction.

What this page calls a theorem, or not a theorem, is verified in the proof checker Lean.

**What is not answered.** The passages of 1925 that we have read do not determine which rules Russell intended. Appendix B has an index on the
variable under the ^: κ = μ̂ₘ{…} (p. 650), κ = α̂ₘ(…) and λ = β̂ₘ(…) (p. 653). In our signs κ = α̂(…) has members of every order. If that index
confines membership to order m, our grammar does not render those definitions, and our proof gives no result for them. Nomura (2005) argues
that the grammar is not Russell's at all. Nothing is proved here about the natural numbers.

**What may be known already.** That induction can be proved in such a grammar is not new: by Linsky's account Landini proved it in 1996, by a
stronger principle. We have read neither Hazen (2004) nor Hazen and Davoren (2000). Whether Hazen's work covers our smaller system is to be
checked, and the proofs here may be known. [Whose the ideas are](#whose-the-ideas-are) has what we know. [Another
page](MATHEMATICAL_INDUCTION.md) asks the question of two systems with the types of the first edition (1910), and there no order is enough.

## The three systems

|  | The smaller system | The larger system | The third system |
|---|---|---|---|
| Granted, besides [the usual rules](#exact-rules-and-order-restrictions) | ✱13·101 for individuals | ✱13·101 at every type | what the smaller has, and induction by R∗ₘ for m from 2 up and R of order m at most |
| Induction by R∗ₘ for the properties of every order, along a relation R of the first order between individuals | not a theorem for any m (`not_ind`) | a theorem for every m from 2 up (`sysAll_ind`) | granted for m from 2 up; not a theorem for m = 1 (`sys90_not_ind`). ✱13·101 for functions of classes is not one either (`not_p13_101`) |
| Has every λ of the first order a union s‘λ of some one fixed order, whatever the order of its members? | No fixed order suffices: it is not a theorem that there is a union of lower order than the members tested (`withInd_not_sumAll`) | a theorem that there is one of the second order, for members of every order (`sum_exists`, `sum_ub`, `sum_least`) | as in the smaller |
| Cantor: no relation assigns to every class of individuals some individual, and never the same one to two classes with different members. (Russell's correlators are one-one both ways, p. xlii; his argument needs only this much) | Classes of one order: not a theorem for relations of higher order than theirs (`withInd_not_noCorr`). Classes of every order together: open | Classes of one order: as in the smaller (`sysAll_not_noCorr`). Classes of every order together: a theorem, for relations of any order (`cantor`) | as in the smaller |
| ✱12·1 | not a theorem (`not_red`) | not a theorem (`sysAll_not_red`) | not a theorem (`not_red`) |

**None of the three reproduces Russell's account in full.** The smaller fails to give his induction. The larger supplies unions and a
diagonal argument beyond those he considers; others may have them. The third obtains his conclusions about induction by granting a principle
that he undertakes to prove.

## What the second edition says

| Passage | Smaller | Larger | Third |
|---|---|---|---|
| "so far as mathematical induction is concerned, all proofs remain valid without the axiom of reducibility provided “R∗” is understood to mean “R∗₅”" (p. 658, after ✱89·34) | not a theorem, for any order in place of 5 (`not_89_34`) | a theorem, for R of the first order (`sysAll_89_34`) | by the grant, for R of the first order (`sys90_89_34`) |
| With "elementary" properties in R∗, "if φ₂ is any second-order property, we cannot deduce" induction for φ₂ (p. xliii; he leaves out x ∈ C‘R there, which our R∗ has) | agrees (`not_ind`) | open; with the wider comprehension [below](#exact-rules-and-order-restrictions) it can be deduced (`wideAll_ind`) | agrees (`sys90_not_ind`) |
| On Dedekindian relations: ✱211·64, λ ⊂ D‘P_∈ . ⊃ . s‘λ ∈ D‘P_∈ (p. xliv), where D‘P_∈ has the classes P“β for members. s‘λ "is a class of higher order than the members of λ", and "we cannot infer s‘λ ∈ D‘P_∈" but for special reasons (p. xlv) | No fixed order suffices for these unions, even for λ of the first order (`withInd_not_sumAll`) | has unions over members of every order for λ of bounded order; no one order serves every λ (`sysAll_not_sumAll`). Whether this supplies the closure that ✱211·64 asserts is unproved | as the smaller |
| On Cantor's proof: "no way of escaping from the result that ξ is of higher order than the sub-classes of α contemplated"; "whatever type we choose, there may be a correlator of higher type" (p. xliii) | For subclasses of one fixed order it leaves room for such a relation (`withInd_not_noCorr`). For those of every order together the case is open | For one fixed order the same (`sysAll_not_noCorr`). For every order together it has a diagonal proof (`cantor`), in which φ has another range than Russell's | as the smaller |
| "It appears that everything in Vol. I remains true (though often new proofs are required)" (p. xiv): said tentatively. If this includes substitution for predicatively identical first-order classes of classes, at arguments of every order: | not a theorem (`not_p13_101`) | a theorem (`sysAll_leib`) | not a theorem (`not_p13_101`) |
| ✱89·104: κ = α̂(x ∈ α . R̆“α ⊂ α) . ⊃ : x(R\|R∗)z . ⊃ . z ∈ p‘R̆“‘κ (p. 651) | a theorem if κ is only a name for the sign on the right (`sign_89_104`); not one about every κ of the first order (`not_89_104`) | a theorem about every κ of the first order (`sysAll_89_104`) | as the smaller |
| "φx ≡ₓ ψx . ⊃ . f(φẑ) ≡ f(ψẑ)" of "all functions of functions" (p. xxxix); here for φ and ψ of the first order whose arguments x are classes of some one order | may have it added (`wideInd_ext39`) | not a theorem for any fixed order of x (`not_ext39`). If added for first-order x, it gives the next implication for every first-order g! and every order of the substituted class (`A_of_both`) | may have it added |
| (φ) . g!(φ!ẑ, x) . ⊃ . g!(φ₂ẑ, x), called (A) (p. xxxvii). Russell warrants the inference if the left side is a truth of logic; if it is "a hypothesis", the inference is "sometimes legitimate and sometimes not" (p. xxxix) | For g! a stroke function of finitely many values of φ (p. xxxviii) a theorem, also under a hypothesis (`stroke_A`). For every first-order g! not a theorem (`not_infA`). The case of p. xl, with the one class R⃖∗‘a in place of φ₂, is open here for first-order R | the same (`stroke_A`, `sysAll_not_infA`); the case of p. xl is open too | as the smaller |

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
φα) = α̂(φα), with functions of order n in "=", is derivable in the larger system exactly when φα is at every order (`sysAll_every`). If φ
depends on x too, this gives a class of x of order n + 1; if α stands for classes of individuals, that class is one of the α (`pi11`).
Unions and Cantor's argument use this. Elsewhere the equation may say less, but the example against unions covers every member of λ.

## Why the smaller system has not

Take the chains 0, 1; then 0, 1, 2; then 0, 1, 2, 3; and so on, all at once. An individual names a member of each, R is "next", x is the
first member of every chain and y the last. Choose an order, however high, and call it and those below it low. A class of low order is given
chain by chain, so if it is hereditary and contains x, it contains y. A class of high order need not be: "some one number bounds z in nearly
all the chains" is hereditary and contains x, but not y. Now κ and α̂(α ∈ κ . y ∈ α) have the same low members, so by ✱13·01 they are
identical; but "bounded" is a member of the first alone, and ✱13·101 is false of them. What the smaller system proves is true here.

## Exact rules and order restrictions

<details><summary>The rules of the three systems, and a table of theorems with the names in Lean</summary>

|  |  |
|---|---|
| Grammar and rules | Individuals, and functions of one and of two arguments, of every simple type and of the orders 1, 2, 3, …. In f(t) the simple types have to fit; the order of t is free. An argument is a variable or a sign x̂(Bx), x̂ŷ(Bxy), of any order. Rules: ✱1·1 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12 at every type and order, and (x̂(Bx))(t) . ≡ . Bt without restriction. ✱10·11 has a premise for each value of its variable |
| Comprehension | What holds of every function of order n holds of x̂(Bx), if its given variables are of order n at most and its apparent (bound) variables of lower order. The variable under the ^ is not counted and has no order. These are our conventions |
| Extensionality | If P and Q have the same values for the arguments of every order, whatever holds of P holds of Q. This is a rule, with a premise for each order; the formula of p. xxxix is another matter |
| ✱13·101, where granted | If every function of order n that holds of s holds of t, whatever holds of s holds of t; s and t are of order n at most. In the smaller system it is a theorem for functions of individuals (`leib_functions`) |
| Left out | Variables for propositions, functions of three arguments, and infinity. Nothing is proved about the natural numbers. To see what infinity changes, add both a first-order injection of the individuals into a proper part and the assertion that the whole class of them is inductive at no orders. Induction is still not a theorem of the smaller system (`inf_not_ind`), nor ✱12·1 of the larger (`largerInf_not_red`). The counterexample for the smaller assumes a selector and function extensionality in the mathematics used to construct it; the one for the larger needs neither |
| What gives what | Let α and f be of the first order. Taken for every f and every order of β, (α) . fα . ⊃ . fβ gives P = Q . ⊃ : Pβ . ⊃ . Qβ for first-order P and Q. These instances suffice for induction by R∗₂, for first-order R. Neither implication reverses. Even ✱12·1 for classes of individuals through order N leaves induction unproved for properties above N, if the classes in R∗ are of lower order than the property (`redTo_not_ind`) |
| "Theorem", "no" | A theorem is what can be derived whatever the variables are, if there are some of every type and order. "No" and "not a theorem": the system is true in some structure where the proposition is false. For the smaller and the third system (`sys90`) more is true there: a wider comprehension, with apparent variables of order n too, and extensionality as one formula, when no variable in the compared expressions or the context of substitution exceeds the order of x. The files are in `PM/WithoutRed/AppendixB/`, and the names in `PM.AppendixB`: some of them are also names of other theorems, about the systems of [MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md). There k stands for the order k + 1. No theorem here uses an axiom of Lean |

| Statement | Smaller | Larger | Third |
|---|---|---|---|
| Induction by R∗ₘ for properties of a given order above m | no, for R of any order, and for one-one R of the first (`not_ind`, `not_oneOne`) | yes if R is of lower order than m (`sysAll_ind`), no if of higher (`sysAll_not_ind`), open if of order m | granted for m from 2 up and R of order m or lower; no for m = 1 (`sys90_not_ind`) |
| For first-order R: ✱89·29 and ✱89·33, read as equivalences, and ✱89·34, with the orders 3, 5 and 5 | no for each positive increase in ·29 and ·33 (`not_89_29`, `not_89_33`), and for properties above the order of R∗ in ·34 (`not_89_34`), whatever that order | yes, and with any orders from the second up (`sysAll_89_29`, `sysAll_89_33`, `sysAll_89_34`) | yes, by the grant (`sys90_89_29`, `sys90_89_33`, `sys90_89_34`) |
| ✱89·17: a part of an inductive class is inductive. η is the class to which one individual is adjoined in the definition of "inductive" | no, if "inductive" is of the third order or higher and the part of a higher one than that (`not_89_17`) | yes, with the fourth order or a higher one for Russell's third, η being of the second (`sysAll_89_17`) | open |

</details>

## Whose the ideas are

The systems, and their proofs in Lean, are this project's. The grammar is not ours, nor is it new that induction can be proved in it. What
follows about other works is Linsky's account, by page, where a page of his is given.

- **Landini** (1996) proves induction in this grammar, and ✱89·17, by a stronger principle: functions that agree for the arguments of some
  one order may replace each other everywhere (pp. 166 to 168). S does not occur in what we could read of his paper, and may be there: we
  could not read all of it.
- **Hazen and Davoren** (2000) object that this is too strong: it gives ✱12·1 (pp. 166 to 168; so it does here, `red1_of_landini`). We have
  not read their paper. It may already have the induction of our larger system.
- **Hazen** (2004) is cited for the conjecture that no plausible system of this kind has induction (p. 168). We have not read his paper. It
  may already have what is said here of our smaller system, and whether it covers that system is to be checked.
- **Myhill** (1974), whom we have not read, proved for the natural numbers, in the types of 1910, that no order is enough (pp. 148 to 153).
- **Nomura** (2005, in Japanese) argues that the grammar is not that of the second edition. We have read the paper itself.

The quotations from 1925 were compared with page images by an AI model, and a person's check is still to come.
