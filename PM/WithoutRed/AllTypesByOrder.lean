import PM.WithoutRed.AllTypesPrinted
import PM.WithoutRed.AllTypesKinds
import PM.Models.Cohen
/-!
  ✱34·1 and ✱33·11, asserted for all types, and the axiom of reducibility, "predicative" being read by order as on p. 56. This is the file to
  read first; the others of the name AllTypes add to it.

  Read "predicative" by order, as the Introduction does on p. 56, and leave out ✱12·1 and ✱12·11. Then PM's
    ✱34·1    x(R | S)z . ≡ . (∃y) . xRy . ySz,
  asserted for all types for which it is significant, is equivalent to ✱12·11 for every function of a given order, and gives ✱12·1
  for every function of a given order (`reducible2_iff_34_1`, `reducible1_of_34_1`);
    ✱33·11   D'R = x̂{(∃y) . xRy},
  so asserted, is equivalent to ✱12·1 for every function of a given order (`reducible1_iff_33_11`). Without the axiom p. 56 gives neither (`not_34_1_by_order`, `not_33_11_by_order`).
  docs/REDUCIBILITY_AT_ALL_TYPES.md says this without Lean, and why. It is about the Introduction's account only: see "What this is not about".

  What p. 56 calls predicative. A function of several arguments is predicative "if it is of the lowest order compatible with its having the arguments
  it has". `ByOrder S`: the system S grants every such function of one or of two arguments, a letter counting at its own order (p. 55). "Every function
  must be of a finite order" (p. 56); a function φ of a given order may contain letters of any order, and quantifiers of any order below its own. The
  library's style for p. 56 is such a system (`byOrder_lowestOrder`). That there is a predicative function for each formula of the right order is a rule of
  comprehension; it is the project's, not a rule of PM's (PM/Rules/Comprehension.lean).

  How far the words go. The types are those of individuals and of functions of one or two arguments, iterated without bound. "Of a given order" means that one order bounds the function at
  all its arguments (`Reducible1`, `Reducible2`). A function is here any function of Lean from terms to formulas, which is wider than PM's; but F, G and the function with
  w below are made from the given one alone, so nothing turns on this. What is compared is derivability in one system S.

  The proof, and what of it is PM's. For ✱33·11 it is in substance a sentence of PM's on the same page: "if φ!û is a predicative function of a sufficiently high order,
  any assigned non-predicative function of x will be of one of the two forms (φ) . F!(φ!û, x), (∃φ) . F!(φ!û, x), where F is a
  predicative function of φ!û and x." The second form is the domain of the converse of F, and the first its complement for the
  function ∼F. Here φx is taken as a function of x and a w of sufficiently high order; this is predicative, and φ is its domain. What that sentence does not have is the case
  of two variables, for which PM would need a function F!(φ!û, x, y) of three. One relative product does it (`reducible2_of_products`): let
    x F z  be  z(y, w) . ≡ . P(x, y)  for all y, w,        z G y  be  (∃w) . z(y, w),
  z being of higher order than P; then P is F | G.

  The argument w does not occur in φx. The definition goes by the arguments that a function has, and we read it as granting this one. Whoever holds that an
  argument has to occur (a function "contains a variable", p. 41) may add θ!w ∨ ∼θ!w, with θ some predicative function, by which nothing changes (`not_idle`).

  Another proof, on paper only (docs/REDUCIBILITY_AT_ALL_TYPES.md), adapts Marcel Crabbé's argument for classes (1976), by unions of unit classes, after ✱12·1 has been had from ✱34·1. The proof here
  uses one product and no identity.

  What this is not about. In ✱12 "a function is said to be predicative when it is a matrix" (p. 172), and the Preface (p. viii) says that this explanation
  "is stricter and is that which is assumed throughout the rest of the book". F and G have apparent variables, and so has φ in every case of interest;
  none of them is a matrix, and nothing is shown here for that reading: see PM/WithoutRed/MatrixStatement.lean. Nor is it said that PM proves the axiom: PM's proofs of ✱33·11 and ✱34·1 go through
  ✱21·3, which uses ✱12·11 (p. 214), and so do the library's. On p. 56 a single (∃w) gives every function of one variable; what is of interest is what
  these propositions assert, since x ∈ ẑ(ψz) and D'R say that something exists (✱20·01, ✱14·21).

  Akin to it: the assumption that "any combination or disjunction of predicates is equivalent to a single predicate" (pp. 61 and 62) is about classes of
  predicates. PM/Reducibility/Combination.lean treats it, for a function f(φ!ẑ) of any kind. PM/WithoutRed/AllTypesClasses.lean has the sum of a
  class of classes, ✱40·11, where the theorem and its proof are in substance Marcel Crabbé's (1976). PM/WithoutRed/AllTypes.lean and
  PM/WithoutRed/AllTypesPrinted.lean show that much less than p. 56 grants is enough for functions written out with predicative letters.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-- S grants every function of one or of two arguments that is "of the lowest order compatible with its having the arguments it has" (p. 56), a
    letter counting at its own order (p. 55). -/
structure ByOrder (S : Sys V) : Prop where
  compr : S.compr = true
  b1 : ∀ {a : Ty} (ψ : V a → QF V), (∀ x, Lvl (ψ x) (Ty.pred1 a).ord) → S.style.adm1 0 ψ
  b2 : ∀ {a b : Ty} (ψ : V a → V b → QF V), (∀ x y, Lvl (ψ x y) (Ty.pred2 a b).ord) → S.style.adm2 0 ψ
/-- the system with that comprehension and without ✱12·1 and ✱12·11 -/
abbrev sysByOrder : Sys V := Sys.predicative (Style.of (V := V) .lowestOrder .ownOrder)
theorem byOrder_lowestOrder : ByOrder (sysByOrder (V := V)) := ⟨rfl, fun _ h => h, fun _ h => h⟩
theorem ByOrder.low (h : ByOrder S) : Low false S :=
  ⟨h.compr, fun ψ k => h.b1 ψ fun x => (k.adm x).1, fun ψ k => h.b2 ψ fun x y => (k.adm x y).1⟩
/-- ✱12·1 for every function of one variable of a given order n, whatever n is -/
def Reducible1 (S : Sys V) : Prop := ∀ (a : Ty) (φ : V a → QF V) (n : Nat), (∀ x, Lvl (φ x) n) → Rep1 S φ
/-- ✱12·11 for every function of two -/
def Reducible2 (S : Sys V) : Prop := ∀ (a b : Ty) (P : V a → V b → QF V) (n : Nat), (∀ x y, Lvl (P x y) n) → Rep2 S P

/-! ## Orders -/
theorem lvl_wide {p : QF V} {n m : Nat} (h : Lvl p n) (k : n ≤ m) : Lvl p m := by
  induction h with
  | atom h => exact .atom (Nat.lt_of_lt_of_le h k)
  | app1 h => exact .app1 (Nat.le_trans h k)
  | app2 h => exact .app2 (Nat.le_trans h k)
  | neg _ ih => exact .neg (ih k)
  | or _ _ ih1 ih2 => exact .or (ih1 k) (ih2 k)
  | all h _ ih => exact .all (Nat.lt_of_lt_of_le h k) fun y => ih y k
theorem lvl_ex {τ : Ty} {φ : V τ → QF V} {n : Nat} (h : τ.ord < n) (k : ∀ x, Lvl (φ x) n) : Lvl (ex φ) n := .neg (.all h fun x => .neg (k x))
theorem lvl_and {p q : QF V} {n : Nat} (h : Lvl p n) (k : Lvl q n) : Lvl (QF.and p q) n := .neg (.or (.neg h) (.neg k))
theorem lvl_iff {p q : QF V} {n : Nat} (h : Lvl p n) (k : Lvl q n) : Lvl (iff p q) n := lvl_and (.or (.neg h) k) (.or (.neg k) h)
/-- predicative functions of individuals, of these, and so on: a type of the order n -/
def highTy : Nat → Ty
  | 0 => .ind
  | n + 1 => Ty.pred1 (highTy n)
theorem highTy_ord : (n : Nat) → (highTy n).ord = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (highTy_ord n)
/-- the type of w, of an order above n -/
abbrev wTy (n : Nat) : Ty := Ty.pred1 (highTy n)
theorem wTy_ord (n : Nat) : n ≤ (wTy n).ord := Nat.le_trans (Nat.le_of_eq (highTy_ord n).symm) (Nat.le_succ _)

/-! ## ✱12·1 from the domain, and ✱12·11 from the relative product -/
/-- φx is `(∃w) . F(x, w)`, F(x, w) being φx, a predicative function of x and w. -/
theorem reducible1_of_domains (hS : ByOrder S) (h : Domains S) : Reducible1 S := fun a φ n hφ =>
  rep1_congr _ _ (fun _ => qiffSymm (ex_idle_fn hS.low (highTy n) _))
    (h.of_rep (F := fun x (_ : V (wTy n)) => φ x) (.compr2 hS.compr _ (hS.b2 _ fun x _ =>
      lvl_wide (hφ x) (Nat.le_trans (wTy_ord n) (Nat.le_trans (le_max_right' a.ord _) (Nat.le_succ _))))))
/-- P(x, y) is `(∃z) . F(x, z) . G(z, y)`. -/
theorem reducible2_of_products (hS : ByOrder S) (h : Products S) : Reducible2 S := fun a b P n hP =>
  let U := wTy n
  let F : V a → V (Ty.pred2 b U) → QF V := fun x z => .all fun y => .all fun w => iff (.app2 z y w) (P x y)
  let G : V (Ty.pred2 b U) → V b → QF V := fun z y => ex fun w => .app2 z y w
  have ob : b.ord < (Ty.pred2 b U).ord := Nat.lt_succ_of_le (le_max_left' b.ord U.ord)
  have oU : U.ord < (Ty.pred2 b U).ord := Nat.lt_succ_of_le (le_max_right' b.ord U.ord)
  have oP : n ≤ (Ty.pred2 b U).ord := Nat.le_trans (wTy_ord n) (Nat.le_of_lt oU)
  have r : (Ty.pred2 b U).ord ≤ (Ty.pred2 a (Ty.pred2 b U)).ord := Nat.le_trans (le_max_right' a.ord _) (Nat.le_succ _)
  have l : (Ty.pred2 b U).ord ≤ (Ty.pred2 (Ty.pred2 b U) b).ord := Nat.le_trans (le_max_left' _ b.ord) (Nat.le_succ _)
  have hF : Rep2 S F := .compr2 hS.compr _ (hS.b2 _ fun x _ => .all (Nat.lt_of_lt_of_le ob r) fun y => .all (Nat.lt_of_lt_of_le oU r) fun _ =>
    lvl_iff (.app2 r) (lvl_wide (hP x y) (Nat.le_trans oP r)))
  have hG : Rep2 S G := .compr2 hS.compr _ (hS.b2 _ fun _ _ => lvl_ex (Nat.lt_of_lt_of_le oU l) fun _ => .app2 l)
  have row (x : V a) : QThm S (ex (F x)) := QThm.mp (.compr2 hS.compr (fun y (_ : V U) => P x y) (hS.b2 _ fun y _ => lvl_wide (hP x y) oP))
    (q10_11_28 fun _ => qiffMp (qfiff2Symm _ _))
  rep2_congr _ _ (fun x y => product_logic (ex_fn hS.low (highTy n)) (P x) y (row x)) (h.of_rep hF hG)

/-- and conversely: the domain and the product are functions of a given order -/
theorem domains_of_reducible1 (h : Reducible1 S) : Domains S := fun a b _ => h a _ ((Ty.pred2 a b).ord + b.ord + 1) fun _ =>
  lvl_ex (Nat.lt_succ_of_le (Nat.le_add_left _ _)) fun _ => .app2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
theorem products_of_reducible2 (h : Reducible2 S) : Products S := fun a b c _ _ =>
  h a c _ (max (Ty.pred2 a b).ord (Ty.pred2 b c).ord + b.ord + 1) fun _ _ => lvl_ex (Nat.lt_succ_of_le (Nat.le_add_left _ _)) fun _ =>
    lvl_and (.app2 (Nat.le_trans (le_max_left' _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
      (.app2 (Nat.le_trans (le_max_right' _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
/-- ✱12·1 from ✱12·11: φx as a function of x and an x' -/
theorem reducible1_of_2 (hS : Low false S) (h : Reducible2 S) : Reducible1 S := fun a φ n hφ =>
  rep1_of_diag hS φ (h a a (fun x _ => φ x) n fun x _ => hφ x)

/-! ## The printed propositions -/
/-- **✱34·1 for all types is equivalent to ✱12·11** for every function of a given order, in a system that grants what p. 56 calls predicative. -/
theorem reducible2_iff_34_1 (hS : ByOrder S) : Reducible2 S ↔ Printed34_1 S :=
  ⟨fun h => printed34_1_of_products (products_of_reducible2 h), fun h => reducible2_of_products hS (products_of_34_1 hS.low h)⟩
/-- **And it gives ✱12·1.** -/
theorem reducible1_of_34_1 (hS : ByOrder S) (h : Printed34_1 S) : Reducible1 S := reducible1_of_2 hS.low ((reducible2_iff_34_1 hS).mpr h)

section Domain
/-- `x ∈ α . ≡ₓ . (∃y) . xRy`, as a function of α and R, is predicative by p. 56, and for an α that is given it is equivalent to `α = x̂{(∃y) . xRy}`; so D is given as a relation,
    and α has it to R if α = D'R. The identity as it is written, by ✱13·01, need not be of the lowest order. -/
theorem dom_holds (hS : ByOrder S) (α : V (Ty.pred1 a)) (R : V (Ty.pred2 a b)) :
    QThm S (iff (relCRHolds (pf α) 𝐃 (pf2 R)) (fiff (pf α) fun x => ex fun y => relHolds x (pf2 R) y)) :=
  let F : V (Ty.pred1 a) → V (Ty.pred2 a b) → QF V := fun α R => .all fun x => iff (.app1 α x) (ex fun y => .app2 R x y)
  let Eq (α : V (Ty.pred1 a)) (R : V (Ty.pred2 a b)) : QF V := clsEq (pf α) fun x => ex fun y => relHolds x (pf2 R) y
  let el (g : V (Ty.pred2 (Ty.pred1 a) (Ty.pred2 a b))) (α : V (Ty.pred1 a)) (R : V (Ty.pred2 a b)) : QF V := relCRApp g (pf α) (pf2 R)
  have oa : a.ord < (Ty.pred2 (Ty.pred1 a) (Ty.pred2 a b)).ord := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ _) (le_max_left' _ _))
  have ob : b.ord < (Ty.pred2 (Ty.pred1 a) (Ty.pred2 a b)).ord :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans (le_max_right' a.ord _) (Nat.le_succ _)) (le_max_right' (Ty.pred1 a).ord _))
  have hF : Rep2 S F := .compr2 hS.compr _ (hS.b2 _ fun _ _ => .all oa fun _ => lvl_iff (.app1 (Nat.le_trans (le_max_left' _ _) (Nat.le_succ _)))
    (lvl_ex ob fun _ => .app2 (Nat.le_trans (le_max_right' (Ty.pred1 a).ord _) (Nat.le_succ _))))
  -- α = x̂{(∃y) . xRy} is formal equivalence, α being given
  have e1 α R : QThm S (iff (Eq α R) (F α R)) :=
    qiffTrans (clsEq_rep hS.low _ _ (rep1_var α)) (q10_11_271 fun x => iff_right_congr (q10_11_281 fun y => letter_holds R x y))
  -- and depends on α and R by formal equivalence only
  have ext α R α' R' : QThm S (imp (fiff (pf α') (pf α)) (imp (fiff2 (pf2 R') (pf2 R)) (iff (F α' R') (F α R)))) :=
    QThm.mp (impIff_all fun x => QThm.mp (qandI
      (qsyl (QL.t3_26 (fiff (pf α') (pf α)) (fiff2 (pf2 R') (pf2 R))) (q10_1 (fun x => iff (.app1 α' x) (.app1 α x)) x))
      (ex_congr fun y => qsyl (QL.t3_27 (fiff (pf α') (pf α)) (fiff2 (pf2 R') (pf2 R))) (q11_1 (fun x y => iff (.app2 R' x y) (.app2 R x y)) x y))) (iffs _ _ _ _ _)) (QL.t3_3 _ _ _)
  have e2 g : QThm S (imp (fiff2 F fun α R => .app2 g α R) (.all fun α => .all fun R => iff (Eq α R) (el g α R))) :=
    q10_11_21 fun α => q10_11_21 fun R => qimpIffTransL (e1 α R) (elim ext g α R)
  qiffTrans (qiffTrans (of_ex (fun g => .all fun α => .all fun R => iff (Eq α R) (el g α R)) (Eq α R) (fun g => el g α R)
      (fun g => q11_1 (fun α R => iff (Eq α R) (el g α R)) α R) (ex_use hF fun g => qsyl (e2 g) (q10_24 (fun g => .all fun α => .all fun R => iff (Eq α R) (el g α R)) g)))
    (e1 α R)) (q10_11_271 fun x => iff_right_congr (q10_11_281 fun y => qiffSymm (letter_holds R x y)))
where
  iffs (e p q r s : QF V) : QThm S (imp (QF.and (imp e (iff p q)) (imp e (iff r s))) (imp e (iff (iff p r) (iff q s)))) := byLogic% 20000
  of_ex {τ : Ty} (A : V τ → QF V) (p : QF V) (f : V τ → QF V) (h : ∀ g, QThm S (imp (A g) (iff p (f g)))) (hA : QThm S (ex A)) :
      QThm S (iff (ex fun g => QF.and (A g) (f g)) p) :=
    qiffI (QThm.mp (q10_11 fun g => QThm.mp (qsyl (h g) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
      (ex_use hA fun g => QThm.mp (qsyl (qcomp (QL.t3_26 _ _) (QThm.mp (qsyl (h g) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)))
        (q10_24 (fun g => QF.and (A g) (f g)) g)) (QL.t3_3 _ _ _))
  /-- F!(α, R) with α and R eliminated is F(α, R), F being extensional. -/
  elim {F : V (Ty.pred1 a) → V (Ty.pred2 a b) → QF V} (ext : ∀ α R α' R', QThm S (imp (fiff (pf α') (pf α)) (imp (fiff2 (pf2 R') (pf2 R)) (iff (F α' R') (F α R)))))
      (g : V (Ty.pred2 (Ty.pred1 a) (Ty.pred2 a b))) (α : V (Ty.pred1 a)) (R : V (Ty.pred2 a b)) :
      QThm S (imp (fiff2 F fun α R => .app2 g α R) (iff (F α R) (relCRApp g (pf α) (pf2 R)))) :=
    let E := fiff2 F fun α R => .app2 g α R
    have at_ α R : QThm S (imp E (iff (F α R) (.app2 g α R))) := q11_1 (fun α R => iff (F α R) (.app2 g α R)) α R
    have l : QThm S (imp E (imp (F α R) (relCRApp g (pf α) (pf2 R)))) :=
      have k : QThm S (imp (.app2 g α R) (relCRApp g (pf α) (pf2 R))) :=
        qsyl (qsyl (QThm.mp (q11_11 fun x y => QL.t4_2 (.app2 R x y)) (QL.t3_2 _ _)) (q10_24 (fun θ => QF.and (fiff2 (pf2 θ) (pf2 R)) (.app2 g α θ)) R))
          (qsyl (QThm.mp (q10_11 fun x => QL.t4_2 (.app1 α x)) (QL.t3_2 _ _)) (q10_24 (fun χ => QF.and (fiff (pf χ) (pf α)) (rel (pf2 R) fun θ => .app2 g χ θ)) α))
      qimpImpTransR (qsyl (at_ α R) (QL.t3_26 _ _)) k
    have r : QThm S (imp E (imp (relCRApp g (pf α) (pf2 R)) (F α R))) :=
      logic.ex_under fun χ => QThm.mp (logic.ex_under fun θ =>
          QThm.mp (qandI (at_ χ θ) (ext α R χ θ)) (inner _ _ _ _ _ _) : QThm S (imp (QF.and E (fiff (pf χ) (pf α))) (imp (rel (pf2 R) fun θ => .app2 g χ θ) (F α R))))
        (outer _ _ _ _)
    qcomp l r
  inner (e p q r s t : QF V) : QThm S (imp (QF.and (imp e (iff p q)) (imp r (imp s (iff p t)))) (imp (QF.and e r) (imp (QF.and s q) t))) := byLogic% 20000
  outer (e r s t : QF V) : QThm S (imp (imp (QF.and e r) (imp s t)) (imp e (imp (QF.and r s) t))) := byLogic% 20000

/-- If the domain is given, D'R is x̂{(∃y) . xRy}. -/
theorem printed33_11_of_domains (hS : ByOrder S) (h : Domains S) : Printed33_11 S := fun a b R =>
  let D : V a → QF V := fun x => ex fun y => relHolds x (pf2 R) y
  have hD : Rep1 S D := rep1_congr _ _ (fun x => q10_11_281 fun y => letter_holds R x y) (h a b R)
  ex_use hD fun θ =>
    have k1 : QThm S (imp (fiff D (pf θ)) (.all fun χ => iff (relCRHolds (pf χ) 𝐃 (pf2 R)) (clsEq (pf χ) (pf θ)))) := q10_11_21 fun χ =>
      qimpIffTransL (dom_holds hS χ R) (qimpIffTransR (right (pf χ) D (pf θ)) (qiffSymm (clsEq_rep hS.low _ _ (rep1_var χ))))
    have k2 : QThm S (imp (fiff D (pf θ)) (clsEq (pf θ) D)) := qsyl (qiffMp (q10_32 _ _)) (qiffMpr (clsEq_rep hS.low _ _ (rep1_var θ)))
    qsyl (qcomp k1 k2) (q10_24 (fun θ => QF.and (.all fun χ => iff (relCRHolds (pf χ) 𝐃 (pf2 R)) (clsEq (pf χ) (pf θ))) (clsEq (pf θ) D)) θ)
where
  right {a : Ty} (φ ψ χ : V a → QF V) : QThm S (imp (fiff ψ χ) (iff (fiff φ ψ) (fiff φ χ))) :=
    impIff_all fun x => QThm.mp (q10_1 (fun x => iff (ψ x) (χ x)) x) (mid _ _ _ _)
  mid (e p q r : QF V) : QThm S (imp (imp e (iff q r)) (imp e (iff (iff p q) (iff p r)))) := byLogic% 20000
end Domain
/-- **✱33·11 for all types is equivalent to ✱12·1** for every function of a given order, in a system that grants what p. 56 calls predicative. -/
theorem reducible1_iff_33_11 (hS : ByOrder S) : Reducible1 S ↔ Printed33_11 S :=
  ⟨fun h => printed33_11_of_domains hS (domains_of_reducible1 h), fun h => reducible1_of_domains hS (domains_of_33_11 h)⟩
/-- In particular, if ✱33·11 is given for all types, a letter g for a function of one variable, of any order, is reducible: "Let fu be a function, of any order, of an argument u" (p. 174). -/
theorem letter_of_33_11 (hS : ByOrder S) (h : Printed33_11 S) (k : Nat) (g : V (.fn1 a k)) : Rep1 S fun x => .app1 g x :=
  (reducible1_iff_33_11 hS).mpr h a _ (Ty.fn1 a k).ord fun _ => .app1 (Nat.le_refl _)

/-! ## Checks -/
/-- **Without the axiom p. 56 gives neither**: neither proposition is a theorem for all types, of the system that grants what p. 56 calls predicative
    and nothing more. For then a letter for a second-order function would be reducible there, and this fails in PM/Models/Cohen.lean. -/
theorem not_33_11_by_order : ¬ ∀ V : Ty → Type, Printed33_11 (sysByOrder (V := V)) := fun h =>
  not_qthm_12_1_nonpred_without_red .lowestOrder .ownOrder true fun V g => letter_of_33_11 (a := .ind) byOrder_lowestOrder (h V) 1 g
theorem not_34_1_by_order : ¬ ∀ V : Ty → Type, Printed34_1 (sysByOrder (V := V)) := fun h =>
  not_qthm_12_1_nonpred_without_red .lowestOrder .ownOrder true fun V _ =>
    reducible1_of_34_1 byOrder_lowestOrder (h V) .ind _ (Ty.fn1 .ind 1).ord fun _ => .app1 (Nat.le_refl _)
/-- The argument w may be made to occur, in a tautology, and the function is as before. -/
theorem not_idle (p : QF V) (θ : V (Ty.pred1 b)) (w : V b) : QThm S (iff (QF.and p (.or (.app1 θ w) (.neg (.app1 θ w)))) p) := byLogic% 2000
end WithoutRed
end PM
