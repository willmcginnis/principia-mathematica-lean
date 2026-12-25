import PM.WithoutRed.Induction.Ancestral
/-!
  F!(z, x) counted as a predicative function of x for every F!, of whatever order: the axiom of reducibility returns.

  PM says of a second-order function of φ!ẑ and x (p. 55): "If our function contains no first-order function as apparent
  variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ", and if it does contain one, the
  assignment "gives us a second-order function of x". Take the first sentence without its condition, so that F!(z, x) counts as
  predicative in x for every predicative function F! of two arguments. And let there be such a function for every formula of its
  order (`Orders`), as on p. 56 for (ψ) . f!(φ!ẑ, ψ!ẑ, x). Then ✱12·1 holds for the functions of x of every order, and the converse is
  true too (`grant_iff_red`). It is enough to grant it for z a predicative function (`red_of_predicative_grant`), and then every formula
  written out has a predicative equivalent (`rep_of_red`). So ✱89·29, ✱89·33 (as equivalences) and ✱89·34 are theorems for all
  orders, and so is ✱90·112 for every property written out (`anc_any_of_red`). The reason is short: a function g of x of any order is an
  F!(z, x) in which z is idle.

  Neither of the two is enough alone. PM/WithoutRed/Induction/Page55.lean has a system for each, in which no order of classes is enough
  for induction.

  `Red S a` is ✱12·1 for the function variables of every order, at arguments of the type a. That ✱12·11 follows as well is not proved.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a : Ty}

/-- F!(z, x) is granted as predicative in x, for every predicative F! and for arguments z of type b. -/
abbrev Grant (S : Sys V) (b a : Ty) : Prop := ∀ (F : V (Ty.pred2 b a)) (z : V b), Rep1 S fun x => .app2 F z x
/-- One type of argument z at a time. A function g of x, of order not above that of F!, is some F!(z, x) with z idle. -/
theorem grant_rep (hS : Orders S) {c : Ty} {k i : Nat} (hF : Grant S (.fn1 c k) a)
    (h : (Ty.fn1 a i).ord ≤ (Ty.pred2 (.fn1 c k) a).ord) (g : V (.fn1 a i)) : Rep1 S fun x => .app1 g x :=
  have h1 : Rep2 S fun (_ : V (.fn1 c k)) x => .app1 g x := .compr2 hS.compr _ (hS.two _ (.app1 (.con g) (.plc (.s .z)) h))
  have h2 : QThm S (ex (τ := .fn1 c k) fun φ => fiff (fun _ => .atom "p" []) fun x => .app1 φ x) :=
    .compr1 hS.compr _ (hS.one _ (.atom "p" []))
  QThm.mp h1 (QThm.mp (q10_11 fun F => QThm.mp h2 (QThm.mp (q10_11 fun φ => underE _
      (mpE (exE (fun f => fiff (fun x => .app2 F φ x) fun x => .app1 f x) fun f =>
          curryE (qsyl (qcomp (fstE (q10_1 _ φ)) (sndE (idE _)))
            (qsyl (q10_301 (fun x => .app1 g x) (fun x => .app2 F φ x) fun x => .app1 f x)
            (q10_24 (fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) f))))
        (underE _ (hF F φ)))) (qiffMp (q10_23 _ _)))) (qiffMp (q10_23 _ _)))

/-- ✱12·1 for the function variables of every order, at the argument type a. -/
abbrev Red (S : Sys V) (a : Ty) : Prop := ∀ (i : Nat) (g : V (.fn1 a i)), Rep1 S fun x => .app1 g x

/-- Granted for z a function of x's of each order: ✱12·1. -/
theorem red_of_grant (hS : Orders S) (hF : ∀ k, Grant S (.fn1 a k) a) : Red S a := fun i g =>
  grant_rep hS (hF i) (Nat.le_trans (le_max_left' (Ty.fn1 a i).ord a.ord) (Nat.le_succ _)) g
/-- Granted for predicative arguments only, F!(φ!ẑ, x), F!(f!(φ̂!ẑ), x) and so on, as PM has no other apparent variables: ✱12·1
    again. -/
theorem red_of_predicative_grant (hS : Orders S) (hF : ∀ n, Grant S (tower a (n + 1)) a) : Red S a := fun i g =>
  grant_rep (c := tower a i) (k := 0) hS (hF i) (by
    show a.ord + 1 + i ≤ max (tower a (i + 1)).ord a.ord + 1
    refine Nat.le_trans ?_ (Nat.succ_le_succ (le_max_left' _ _))
    rw [tower_ord]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm a.ord 1 i)) (Nat.le_succ _)) g
/-- The converse: with ✱12·1 for the functions of each order, F!(z, x) is predicative in x, z of any type. So, beside
    comprehension by orders, the grant and ✱12·1 are the same. -/
theorem grant_of_red (hS : Orders1 S) (h : Red S a) (b : Ty) : Grant S b a := fun F z =>
  have e : (Ty.pred2 b a).ord ≤ (Ty.fn1 a b.ord).ord := by
    show max b.ord a.ord + 1 ≤ a.ord + 1 + b.ord
    exact Nat.le_trans (Nat.succ_le_succ (max_le' (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
      (Nat.le_of_eq (Nat.add_right_comm a.ord b.ord 1))
  have h1 : RepAt S b.ord fun x => .app2 F z x := .compr1 hS.compr _ (hS.one _ (.app2 (.con F) (.con z) (.plc .z) e))
  QThm.mp h1 (QThm.mp (q10_11 fun f => mpE (exE (fun g => fiff (fun x => .app1 f x) fun x => .app1 g x) fun g =>
      curryE (qsyl (q10_301 (fun x => .app2 F z x) (fun x => .app1 f x) fun x => .app1 g x)
        (q10_24 (fun g => fiff (fun x => .app2 F z x) fun x => .app1 g x) g)))
    (underE _ (h _ f))) (qiffMp (q10_23 _ _)))
theorem grant_iff_red (hS : Orders S) : (∀ b, Grant S b a) ↔ Red S a :=
  ⟨fun h => red_of_grant hS fun _ => h _, grant_of_red hS.toOrders1⟩

/-- Then every formula written out, of whatever order, has a predicative equivalent. -/
theorem rep_of_red (hS : Orders1 S) (h : Red S a) {N M : Nat} {ψ : V a → QF V} (hψ : Wr N M (Γ := [a]) fun v => ψ v.1) : Rep1 S ψ :=
  have l1 : N ≤ (Ty.fn1 a (N + M)).ord := Nat.le_trans (Nat.le_add_right N M) (Nat.le_add_left _ _)
  have l2 : M ≤ (Ty.fn1 a (N + M)).ord := Nat.le_trans (Nat.le_add_left M N) (Nat.le_add_left _ _)
  have h1 : RepAt S (N + M) ψ := .compr1 hS.compr _ (hS.one _ (hψ.mono l1 l2))
  QThm.mp h1 (QThm.mp (q10_11 fun f => mpE (exE (fun g => fiff (fun x => .app1 f x) fun x => .app1 g x) fun g =>
      curryE (qsyl (q10_301 ψ (fun x => .app1 f x) fun x => .app1 g x) (q10_24 (fun g => fiff ψ fun x => .app1 g x) g)))
    (underE _ (h _ f))) (qiffMp (q10_23 _ _)))

/-! ## Induction returns with it -/
/-- With ✱12·1 for the functions of every order, induction by R∗ₖ holds for every property that is written out, whatever k is (✱90·112). -/
theorem anc_any_of_red (hS : Orders1 S) (h : Red S a) (j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) {N M : Nat} {ψ : V a → QF V}
    (hψ : Wr N M (Γ := [a]) fun v => ψ v.1) : QThm S (imp (anc j R x y) (Here R ψ x y)) :=
  anc_rep j R x y ψ (repAt_mono hS (Nat.zero_le j) (rep_of_red hS h hψ))
theorem reach_of_red (hS : Orders1 S) (h : Red S a) (j i : Nat) (R : V (Ty.pred2 a a)) (x y : V a) :
    QThm S (imp (anc j R x y) (anc i R x y)) :=
  qcomp (QL.t3_26 _ _) (q10_11_21 fun μ => anc_rep j R x y _ (repAt_mono hS (Nat.zero_le j) (h i μ)))
/-- ✱89·33, the equation read as an equivalence, for all orders. -/
theorem p89_33_of_red (hS : Orders1 S) (h : Red S .ind) (j m : Nat) : QThm S (p89_33' j m) :=
  q10_11 fun R => q11_11 fun x y => qiffI (reach_of_red hS h _ _ R x y) (reach_of_red hS h _ _ R x y)
/-- ✱89·29, read in the same way. -/
theorem p89_29_of_red (hS : Orders1 S) (h : Red S .ind) (j m : Nat) : QThm S (p89_29' j m) :=
  q10_11 fun R => underE _ (q11_11 fun x y => qiffI (reach_of_red hS h _ _ R x y) (reach_of_red hS h _ _ R x y))
theorem p89_34_of_red (hS : Orders1 S) (h : Red S .ind) (j i : Nat) : QThm S (p89_34 j i) :=
  p89_34_of j i fun μ => repAt_mono hS (Nat.zero_le j) (rep_of_red hS h (N := (Ty.fn1 .ind i).ord) (M := 0)
    (.neg (.app1 (.con μ) (.plc .z) (Nat.le_refl _))))

/-! ## Granted for the second order only -/
/-- If F!(φ!ẑ, x) is granted as a predicative function of x for every second-order F!, each second-order function of x has a
    predicative equivalent. -/
theorem collapse (hS : Orders S) (hF : Grant S (Ty.pred1 a) a) (g : V (.fn1 a 1)) : Rep1 S fun x => .app1 g x :=
  grant_rep (c := a) (k := 0) (i := 1) hS hF (Nat.succ_le_succ (le_max_left' (a.ord + 1) a.ord)) g
/-- So induction by classes of the first order is there induction by those of the second. -/
theorem collapse_reach (hS : Orders S) (hF : Grant S (Ty.pred1 a) a) (R : V (Ty.pred2 a a)) (x y : V a) :
    QThm S (imp (anc 0 R x y) (anc 1 R x y)) := qcomp (QL.t3_26 _ _) (q10_11_21 fun μ => anc_rep 0 R x y _ (collapse hS hF μ))
end WithoutRed
end PM
