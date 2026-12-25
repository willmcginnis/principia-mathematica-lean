import PM.WithoutRed.AnyKind
import PM.WithoutRed.Guided
import PM.Star73
/-!
  Lemmas for PM/WithoutRed/ByForms.lean (docs/REDUCIBILITY_MAP_RELATIONS.md): how a class or relation given by a formula is put for a letter, and identity of individuals.

  `xIy` (✱50) says that identity of individuals is given and that x = y: that is `EqI x y`. It is not the same as x = y, since nothing secures without the axioms of
  reducibility that identity is given.
-/
namespace PM
namespace WithoutRed
namespace AnyKind
open QF
open Arg (Sym)
set_option maxHeartbeats 0
variable {V : Ty → Type} {S : Sys V} {k l m : Arg} {τ σ υ : Ty}
/-- x = y, kept as it is -/
def Idn (x y : V .ind) : QF V := ident x y
/-- Identity of individuals is given. -/
def IdG (V : Ty → Type) : QF V := ex fun i : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (Idn x y) (.app2 i x y)
/-- Identity of individuals is given, and x = y. -/
def EqI (x y : V .ind) : QF V := QF.and (IdG V) (Idn x y)
theorem idn_of (x y : V .ind) : QThm S (iff (symEq (k := .ind .ind) x y) (Idn x y)) := iff_refl' _
theorem eqI_of (x y : V .ind) : QThm S (iff (symHolds (k := .ind .ind) (l := .ind .ind) x symIdent y) (EqI x y)) :=
  have l (p : V .ind → V .ind → QF V) : QThm S (iff (ex fun φ : V (Ty.pred2 .ind .ind) => QF.and (.all fun x => .all fun y => iff (.app2 φ x y) (p x y)) (.app2 φ x y))
      (QF.and (ex fun φ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (p x y) (.app2 φ x y)) (p x y))) := byLogic% 1000
  l _
/-! ## Equivalences under a hypothesis, and without one -/
theorem cg_imp {a a' b b' : QF V} (h : QThm S (iff a a')) (h' : QThm S (iff b b')) : QThm S (iff (imp a b) (imp a' b')) := iff_or' (iff_neg' h) h'
theorem cg_ex {φ ψ : V τ → QF V} (h : ∀ x, QThm S (iff (φ x) (ψ x))) : QThm S (iff (ex φ) (ex ψ)) := q10_11_281 h
theorem cg_and {a a' b b' : QF V} (h : QThm S (iff a a')) (h' : QThm S (iff b b')) : QThm S (iff (QF.and a b) (QF.and a' b')) := qandIffCongr h h'
theorem cg_iff {a a' b b' : QF V} (h : QThm S (iff a a')) (h' : QThm S (iff b b')) : QThm S (iff (iff a b) (iff a' b')) := qiffIffCongr h h'
theorem T_and (p : QF V) : QThm S (iff (QF.and T p) p) := byLogic% 100
theorem and_T (p : QF V) : QThm S (iff (QF.and p T) p) := byLogic% 100
theorem T_imp (p : QF V) : QThm S (iff (imp T p) p) := byLogic% 100
theorem imp_T (p : QF V) : QThm S (iff (imp p T) T) := byLogic% 100
theorem imp_self (p : QF V) : QThm S (iff (imp p p) T) := byLogic% 100
theorem T_iff (p : QF V) : QThm S (iff (iff T p) p) := byLogic% 100
theorem iff_T (p : QF V) : QThm S (iff (iff p T) p) := byLogic% 100
theorem iff_self (p : QF V) : QThm S (iff (iff p p) T) := byLogic% 100
theorem F_and (p : QF V) : QThm S (iff (QF.and (.neg T) p) (.neg T)) := byLogic% 100
theorem and_F (p : QF V) : QThm S (iff (QF.and p (.neg T)) (.neg T)) := byLogic% 100
theorem F_or (p : QF V) : QThm S (iff (.or (.neg T) p) p) := byLogic% 100
theorem or_F (p : QF V) : QThm S (iff (.or p (.neg T)) p) := byLogic% 100
theorem T_or (p : QF V) : QThm S (iff (.or T p) T) := byLogic% 100
theorem or_T (p : QF V) : QThm S (iff (.or p T) T) := byLogic% 100
theorem F_imp (p : QF V) : QThm S (iff (imp (.neg T) p) T) := byLogic% 100
theorem imp_F (p : QF V) : QThm S (iff (imp p (.neg T)) (.neg p)) := byLogic% 100
theorem F_iff (p : QF V) : QThm S (iff (iff (.neg T) p) (.neg p)) := byLogic% 100
theorem iff_F (p : QF V) : QThm S (iff (iff p (.neg T)) (.neg p)) := byLogic% 100
theorem neg_neg (p : QF V) : QThm S (iff (.neg (.neg p)) p) := byLogic% 100
theorem all_T (τ : Ty) : QThm S (iff (.all fun _ : V τ => T) T) := byLogic% 100
theorem pull_r (a b : QF V) : QThm S (iff (QF.and a b) (QF.and b a)) := byLogic% 100
theorem pull_l (a H r b : QF V) (h : QThm S (iff a (QF.and H r))) : QThm S (iff (QF.and a b) (QF.and H (QF.and r b))) := QThm.mp h (byLogic% 1000)
theorem pull_m (a b H r : QF V) (h : QThm S (iff b (QF.and H r))) : QThm S (iff (QF.and a b) (QF.and H (QF.and a r))) := QThm.mp h (byLogic% 1000)
section
variable {H : QF V}
theorem un_refl (p : QF V) : QThm S (imp H (iff p p)) := Kind.qimpOf (iff_refl' p)
theorem un_neg {a a' : QF V} (h : QThm S (imp H (iff a a'))) : QThm S (imp H (iff (.neg a) (.neg a'))) :=
  QThm.mp h (byLogic% 100)
theorem un_or {a a' b b' : QF V} (h : QThm S (imp H (iff a a'))) (h' : QThm S (imp H (iff b b'))) : QThm S (imp H (iff (.or a b) (.or a' b'))) :=
  QThm.mp h' (QThm.mp h (byLogic% 1000))
theorem un_and {a a' b b' : QF V} (h : QThm S (imp H (iff a a'))) (h' : QThm S (imp H (iff b b'))) : QThm S (imp H (iff (QF.and a b) (QF.and a' b'))) := Kind.qimpAndIffCongr h h'
theorem un_imp {a a' b b' : QF V} (h : QThm S (imp H (iff a a'))) (h' : QThm S (imp H (iff b b'))) : QThm S (imp H (iff (imp a b) (imp a' b'))) := un_or (un_neg h) h'
theorem un_iff {a a' b b' : QF V} (h : QThm S (imp H (iff a a'))) (h' : QThm S (imp H (iff b b'))) : QThm S (imp H (iff (iff a b) (iff a' b'))) := un_and (un_imp h h') (un_imp h' h)
theorem un_all {F G : V τ → QF V} (h : ∀ x, QThm S (imp H (iff (F x) (G x)))) : QThm S (imp H (iff (.all F) (.all G))) := Kind.qimpAll h
theorem un_ex {F G : V τ → QF V} (h : ∀ x, QThm S (imp H (iff (F x) (G x)))) : QThm S (imp H (iff (ex F) (ex G))) := Kind.qimpEx h
theorem un_trans {a b c : QF V} (h : QThm S (imp H (iff a b))) (h' : QThm S (imp H (iff b c))) : QThm S (imp H (iff a c)) := QThm.mp h' (QThm.mp h (byLogic% 1000))
theorem un_symm {a b : QF V} (h : QThm S (imp H (iff a b))) : QThm S (imp H (iff b a)) := QThm.mp h (byLogic% 1000)
end
/-- what the values of b are, by the hypothesis -/
theorem at1 (ψ f : V τ → QF V) (t : V τ) : QThm S (imp (.all fun t => iff (ψ t) (f t)) (iff (f t) (ψ t))) := un_symm (q10_1 (fun t => iff (ψ t) (f t)) t)
theorem at2 (ψ f : V τ → V σ → QF V) (t : V τ) (u : V σ) : QThm S (imp (.all fun t => .all fun u => iff (ψ t u) (f t u)) (iff (f t u) (ψ t u))) := un_symm (q11_1 (fun t u => iff (ψ t u) (f t u)) t u)
/-! ## Letters with the values of a formula ψ -/
section
variable [Fun k] [Fun l]
theorem app_ex (φ : V (Arg.cls k).ty) (X : Sym V k) : QThm S (iff (Arg.app (.cls k) φ X) (ex fun χ => QF.and (Same k X χ) (Arg.app (.cls k) φ (Arg.app k χ)))) :=
  have l (N g : V k.ty → QF V) (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ)))
      (iff (ex fun χ => QF.and (N χ) (g χ)) (ex fun χ => QF.and (N χ) (ex fun ζ => QF.and (E χ ζ) (g ζ)))))) := byLogic% 1500
  qiffTrans (el_any X _) (qiffTrans (QThm.mp (q11_11 (Fun.trans X)) (QThm.mp (q10_11 Fun.refl) (l _ _ fun θ χ => Same k (Arg.app k θ) χ)))
    (qiffSymm (q10_11_281 fun χ => qandIffCongr (iff_refl' _) (el_any _ _))))
/-- the first argument of a relation put as a letter, the second being anything -/
theorem app2_ex1 (ρ : V (Arg.rel k m).ty) (X : Sym V k) (Y : Sym V m) : QThm S (iff (Arg.app (.rel k m) ρ X Y) (ex fun χ => QF.and (Same k X χ) (Arg.app (.rel k m) ρ (Arg.app k χ) Y))) :=
  have l (N g : V k.ty → QF V) (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ)))
      (iff (ex fun χ => QF.and (N χ) (g χ)) (ex fun χ => QF.and (N χ) (ex fun ζ => QF.and (E χ ζ) (g ζ)))))) := byLogic% 1500
  qiffTrans (el_any X _) (qiffTrans (QThm.mp (q11_11 (Fun.trans X)) (QThm.mp (q10_11 Fun.refl) (l _ _ fun θ χ => Same k (Arg.app k θ) χ)))
    (qiffSymm (q10_11_281 fun χ => qandIffCongr (iff_refl' _) (el_any _ _))))
end
theorem app2_ex2_ind {a : Ty} [Fun l] (ρ : V (Arg.rel (.ind a) l).ty) (x : V a) (Y : Sym V l) :
    QThm S (iff (Arg.app (.rel (.ind a) l) ρ x Y) (ex fun χ => QF.and (Same l Y χ) (Arg.app (.rel (.ind a) l) ρ x (Arg.app l χ)))) :=
  have l' (N g : V l.ty → QF V) (E : V l.ty → V l.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ)))
      (iff (ex fun χ => QF.and (N χ) (g χ)) (ex fun χ => QF.and (N χ) (ex fun ζ => QF.and (E χ ζ) (g ζ)))))) := byLogic% 1500
  qiffTrans (el_any Y _) (qiffTrans (QThm.mp (q11_11 (Fun.trans Y)) (QThm.mp (q10_11 Fun.refl) (l' _ _ fun θ χ => Same l (Arg.app l θ) χ)))
    (qiffSymm (q10_11_281 fun χ => qandIffCongr (iff_refl' _) (el_any (Arg.app l χ) fun ζ => .app2 ρ x ζ))))
theorem app2_ex2 [Fun k] [Fun l] (ρ : V (Arg.rel k l).ty) (θ : V k.ty) (Y : Sym V l) :
    QThm S (iff (Arg.app (.rel k l) ρ (Arg.app k θ) Y) (ex fun χ => QF.and (Same l Y χ) (Arg.app (.rel k l) ρ (Arg.app k θ) (Arg.app l χ)))) :=
  have l' (N : V l.ty → QF V) (A : V k.ty → QF V) (g : V k.ty → V l.ty → QF V) (E : V l.ty → V l.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ)))
      (iff (ex fun ζ => QF.and (A ζ) (ex fun χ => QF.and (N χ) (g ζ χ))) (ex fun χ => QF.and (N χ) (ex fun ζ => QF.and (A ζ) (ex fun ξ => QF.and (E χ ξ) (g ζ ξ))))))) := byLogic% 1500
  qiffTrans (qiffTrans (el_any _ _) (q10_11_281 fun ζ => qandIffCongr (iff_refl' _) (el_any Y _)))
    (qiffTrans (QThm.mp (q11_11 (Fun.trans Y)) (QThm.mp (q10_11 Fun.refl) (l' _ (fun ζ => Same k (Arg.app k θ) ζ) _ fun θ χ => Same l (Arg.app l θ) χ)))
      (qiffSymm (q10_11_281 fun χ => qandIffCongr (iff_refl' _) (qiffTrans (el_any _ _) (q10_11_281 fun ζ => qandIffCongr (iff_refl' _) (el_any _ _))))))
/-- An application says the same of letters with the same values. -/
theorem app_un1 [Fun k] (φ : V (Arg.cls k).ty) (θ θ' : V k.ty) : QThm S (imp (Same k (Arg.app k θ) θ') (iff (Arg.app (.cls k) φ (Arg.app k θ')) (Arg.app (.cls k) φ (Arg.app k θ)))) := un_symm (el_same θ θ' _)
theorem app2_un1 [Fun k] (ρ : V (Arg.rel k m).ty) (θ θ' : V k.ty) (Y : Sym V m) :
    QThm S (imp (Same k (Arg.app k θ) θ') (iff (Arg.app (.rel k m) ρ (Arg.app k θ') Y) (Arg.app (.rel k m) ρ (Arg.app k θ) Y))) := un_symm (el_same θ θ' _)
theorem app2_un2 [Fun l] (ρ : V (Arg.rel k l).ty) (X : Sym V k) (θ θ' : V l.ty) :
    QThm S (imp (Same l (Arg.app l θ) θ') (iff (Arg.app (.rel k l) ρ X (Arg.app l θ')) (Arg.app (.rel k l) ρ X (Arg.app l θ)))) := un_symm (el_under X fun _ => el_same θ θ' _)
/-- a formula put for a letter that is an argument: some letter with its values is taken -/
theorem un_arg {N g : V τ → QF V} {b : V τ} (h : ∀ c, QThm S (imp (N b) (imp (N c) (iff (g b) (g c))))) : QThm S (imp (N b) (iff (g b) (ex fun c => QF.and (N c) (g c)))) :=
  have l : QThm S (imp (.all fun c => imp (N b) (imp (N c) (iff (g b) (g c)))) (imp (N b) (iff (g b) (ex fun c => QF.and (N c) (g c))))) := byLogic% 1000
  QThm.mp (q10_11 h) l
theorem two_same {H H' E a b : QF V} (h : QThm S (imp H (imp H' E))) (h' : QThm S (imp E (iff b a))) : QThm S (imp H (imp H' (iff a b))) := QThm.mp h' (QThm.mp h (byLogic% 1000))
theorem both1 (p q r : V τ → QF V) : QThm S (imp (.all fun θ => iff (p θ) (q θ)) (imp (.all fun θ => iff (p θ) (r θ)) (.all fun θ => iff (q θ) (r θ)))) := byLogic% 1000
theorem both2 (p q r : V τ → V σ → QF V) :
    QThm S (imp (.all fun θ => .all fun η => iff (p θ η) (q θ η)) (imp (.all fun θ => .all fun η => iff (p θ η) (r θ η)) (.all fun θ => .all fun η => iff (q θ η) (r θ η)))) := byLogic% 1000
theorem one_point {N g : V τ → QF V} {p : QF V} (e : QThm S (ex N)) (h : ∀ b, QThm S (imp (N b) (iff (g b) p))) : QThm S (iff (ex fun b => QF.and (N b) (g b)) p) :=
  have l : QThm S (imp (ex N) (imp (.all fun b => imp (N b) (iff (g b) p)) (iff (ex fun b => QF.and (N b) (g b)) p))) := byLogic% 1000
  QThm.mp (q10_11 h) (QThm.mp e l)
theorem one_point_if {N g : V τ → QF V} {p : QF V} (h : ∀ b, QThm S (imp (N b) (iff (g b) p))) : QThm S (iff (ex fun b => QF.and (N b) (g b)) (QF.and (ex N) p)) :=
  QThm.mp (q10_11 h) (byLogic% 1000 : QThm S (imp (.all fun b => imp (N b) (iff (g b) p)) (iff (ex fun b => QF.and (N b) (g b)) (QF.and (ex N) p))))
theorem is_T {p : QF V} (h : QThm S p) : QThm S (iff p T) := qiffI (QThm.mp T_thm (QL.t2_02 _ _)) (QThm.mp h (QL.t2_02 _ _))
/-! ## What is given -/
theorem given_c0 {a : Ty} {Ψ : V a → QF V} (r : Rep1 S Ψ) : QThm S (ex fun φ : V (Ty.pred1 a) => .all fun θ => iff (Ψ θ) (.app1 φ θ)) := r
theorem given_c1 [Fun k] {Ψ : V k.ty → QF V} (r : Rep1 S Ψ) (x : ∀ θ χ, QThm S (imp (Same k (Arg.app k θ) χ) (iff (Ψ χ) (Ψ θ)))) :
    QThm S (ex fun φ : V (Arg.cls k).ty => .all fun θ => iff (Ψ θ) (Arg.app (.cls k) φ (Arg.app k θ))) :=
  have l (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (E θ χ) (iff (Ψ χ) (Ψ θ)))
      (imp (ex fun φ : V (Ty.pred1 k.ty) => .all fun θ => iff (Ψ θ) (.app1 φ θ)) (ex fun φ : V (Ty.pred1 k.ty) => .all fun θ => iff (Ψ θ) (ex fun χ => QF.and (E θ χ) (.app1 φ χ)))))) := byLogic% 1500
  QThm.mp (QThm.mp r (QThm.mp (q11_11 x) (QThm.mp (q10_11 Fun.refl) (l fun θ χ => Same k (Arg.app k θ) χ)))) (q10_11_28 fun φ => qiffMpr (iff_all' _ _ fun θ => qiffIffCongr (iff_refl' _) (el_any _ _)))
theorem given_r00 {a b : Ty} {Ψ : V a → V b → QF V} (r : Rep2 S Ψ) : QThm S (ex fun φ : V (Ty.pred2 a b) => .all fun θ => .all fun η => iff (Ψ θ η) (.app2 φ θ η)) := r
theorem given_r10 {b : Ty} [Fun k] {Ψ : V k.ty → V b → QF V} (r : Rep2 S Ψ) (x : ∀ η θ χ, QThm S (imp (Same k (Arg.app k θ) χ) (iff (Ψ χ η) (Ψ θ η)))) :
    QThm S (ex fun φ : V (Arg.rel k (.ind b)).ty => .all fun θ => .all fun η => iff (Ψ θ η) (Arg.app (.rel k (.ind b)) φ (Arg.app k θ) η)) :=
  have l (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun η => .all fun θ => .all fun χ => imp (E θ χ) (iff (Ψ χ η) (Ψ θ η)))
      (imp (ex fun φ : V (Ty.pred2 k.ty b) => .all fun θ => .all fun η => iff (Ψ θ η) (.app2 φ θ η))
        (ex fun φ : V (Ty.pred2 k.ty b) => .all fun θ => .all fun η => iff (Ψ θ η) (ex fun χ => QF.and (E θ χ) (.app2 φ χ η)))))) := byLogic% 1500
  QThm.mp (QThm.mp r (QThm.mp (q10_11 fun η => q11_11 (x η)) (QThm.mp (q10_11 Fun.refl) (l fun θ χ => Same k (Arg.app k θ) χ))))
    (q10_11_28 fun φ => qiffMpr (iff_all' _ _ fun θ => iff_all' _ _ fun η => qiffIffCongr (iff_refl' _) (el_any _ _)))
theorem given_r01 {a : Ty} [Fun k] {Ψ : V a → V k.ty → QF V} (r : Rep2 S Ψ) (x : ∀ η θ χ, QThm S (imp (Same k (Arg.app k θ) χ) (iff (Ψ η χ) (Ψ η θ)))) :
    QThm S (ex fun φ : V (Arg.rel (.ind a) k).ty => .all fun η => .all fun θ => iff (Ψ η θ) (Arg.app (.rel (.ind a) k) φ η (Arg.app k θ))) :=
  have l (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun η => .all fun θ => .all fun χ => imp (E θ χ) (iff (Ψ η χ) (Ψ η θ)))
      (imp (ex fun φ : V (Ty.pred2 a k.ty) => .all fun η => .all fun θ => iff (Ψ η θ) (.app2 φ η θ))
        (ex fun φ : V (Ty.pred2 a k.ty) => .all fun η => .all fun θ => iff (Ψ η θ) (ex fun χ => QF.and (E θ χ) (.app2 φ η χ)))))) := byLogic% 1500
  QThm.mp (QThm.mp r (QThm.mp (q10_11 fun η => q11_11 (x η)) (QThm.mp (q10_11 Fun.refl) (l fun θ χ => Same k (Arg.app k θ) χ))))
    (q10_11_28 fun φ => qiffMpr (iff_all' _ _ fun η => iff_all' _ _ fun θ => qiffIffCongr (iff_refl' _) (el_any (Arg.app k θ) fun ζ => .app2 φ η ζ)))
theorem given_r11 [Fun k] [Fun l] {Ψ : V k.ty → V l.ty → QF V} (r : Rep2 S Ψ) (x : ∀ η θ χ, QThm S (imp (Same k (Arg.app k θ) χ) (iff (Ψ χ η) (Ψ θ η))))
    (y : ∀ η θ χ, QThm S (imp (Same l (Arg.app l θ) χ) (iff (Ψ η χ) (Ψ η θ)))) :
    QThm S (ex fun φ : V (Arg.rel k l).ty => .all fun θ => .all fun η => iff (Ψ θ η) (Arg.app (.rel k l) φ (Arg.app k θ) (Arg.app l η))) :=
  have l1 (φ : V (Ty.pred2 k.ty l.ty)) (E : V k.ty → V k.ty → QF V) (F : V l.ty → V l.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => F θ θ)
      (imp (.all fun η => .all fun θ => .all fun χ => imp (E θ χ) (iff (Ψ χ η) (Ψ θ η))) (imp (.all fun η => .all fun θ => .all fun χ => imp (F θ χ) (iff (Ψ η χ) (Ψ η θ)))
        (imp (.all fun θ => .all fun η => iff (Ψ θ η) (.app2 φ θ η)) (.all fun θ => .all fun η => iff (Ψ θ η) (ex fun χ => QF.and (E θ χ) (ex fun ζ => QF.and (F η ζ) (.app2 φ χ ζ))))))))) := byLogic% 1500
  QThm.mp (QThm.mp r (q10_11_28 fun φ => QThm.mp (q10_11 fun η => q11_11 (y η)) (QThm.mp (q10_11 fun η => q11_11 (x η)) (QThm.mp (q10_11 Fun.refl) (QThm.mp (q10_11 Fun.refl)
      (l1 φ (fun θ χ => Same k (Arg.app k θ) χ) fun θ χ => Same l (Arg.app l θ) χ))))))
    (q10_11_28 fun φ => qiffMpr (iff_all' _ _ fun θ => iff_all' _ _ fun η => qiffIffCongr (iff_refl' _) (qiffTrans (el_any _ _) (q10_11_281 fun ζ => qandIffCongr (iff_refl' _) (el_any _ _)))))
/-- a symbol with these values -/
theorem same_c {A : Sym V (.cls k)} {Ψ : V k.ty → QF V} (h : ∀ θ, QThm S (iff (A (Arg.app k θ)) (Ψ θ))) (g : QThm S (ex fun φ : V (Arg.cls k).ty => .all fun θ => iff (Ψ θ) (Arg.app (.cls k) φ (Arg.app k θ)))) :
    QThm S (ex fun φ => Same (.cls k) A φ) := QThm.mp g (q10_11_28 fun φ => qiffMpr (iff_all' _ _ fun θ => qiffIffCongr (h θ) (iff_refl' _)))
theorem same_r {A : Sym V (.rel k l)} {Ψ : V k.ty → V l.ty → QF V} (h : ∀ θ η, QThm S (iff (A (Arg.app k θ) (Arg.app l η)) (Ψ θ η)))
    (g : QThm S (ex fun φ : V (Arg.rel k l).ty => .all fun θ => .all fun η => iff (Ψ θ η) (Arg.app (.rel k l) φ (Arg.app k θ) (Arg.app l η)))) :
    QThm S (ex fun φ => Same (.rel k l) A φ) := QThm.mp g (q10_11_28 fun φ => qiffMpr (iff_all' _ _ fun θ => iff_all' _ _ fun η => qiffIffCongr (h θ η) (iff_refl' _)))
theorem same_letter [Fun k] (κ : V k.ty) : QThm S (ex fun φ => Same k (Arg.app k κ) φ) := QThm.mp (Fun.refl κ) (q10_24 (fun φ => Same k (Arg.app k κ) φ) κ)
/-! ## Relations -/
/-- X R Y for an R that is given: R of letters with the values of X and Y -/
theorem holds_ex' (X : Sym V k) (R : Sym V (.rel k l)) (Y : Sym V l) : QThm S (iff (symHolds X R Y) (ex fun φ => QF.and (Same (.rel k l) R φ) (Arg.app (.rel k l) φ X Y))) := Fun.el R _
theorem holds_let {X : Sym V k} {R : Sym V (.rel k l)} {Y : Sym V l} {p : QF V} (g : QThm S (ex fun φ => Same (.rel k l) R φ)) (h : ∀ φ, QThm S (imp (Same (.rel k l) R φ) (iff (Arg.app (.rel k l) φ X Y) p))) :
    QThm S (iff (symHolds X R Y) p) := qiffTrans (holds_ex' X R Y) (one_point g h)
theorem mem_let {X : Sym V k} {A : Sym V (.cls k)} {p : QF V} (g : QThm S (ex fun φ => Same (.cls k) A φ)) (h : ∀ φ, QThm S (imp (Same (.cls k) A φ) (iff (Arg.app (.cls k) φ X) p))) :
    QThm S (iff (symMem X A) p) := qiffTrans (mem_ex X A) (one_point g h)
/-! ## Descriptions -/
section
variable [Fun k] {Φ G : Sym V k → QF V} {N : V k.ty → QF V}
theorem unique_gen (hS : Low false S) (h : ∀ θ, QThm S (iff (Φ (Arg.app k θ)) (N θ))) (t : ∀ θ χ, QThm S (imp (N θ) (imp (Same k (Arg.app k θ) χ) (N χ))))
    (b : ∀ θ χ, QThm S (imp (N θ) (imp (N χ) (Same k (Arg.app k θ) χ)))) (θ : V k.ty) :
    QThm S (iff (.all fun χ => iff (Φ (Arg.app k χ)) (symEq (Arg.app k χ) (Arg.app k θ))) (N θ)) :=
  have l1 (P Q Nθ Nχ E E' : QF V) : QThm S (imp (iff P Nχ) (imp (iff Q E') (imp (imp Nθ (imp E Nχ)) (imp (imp Nθ (imp Nχ E)) (imp (imp E E') (imp (imp E' E) (imp Nθ (iff P Q)))))))) := byLogic% 1500
  have l2 (P Q Nθ E : QF V) : QThm S (imp (iff P Nθ) (imp (iff Q E) (imp E (imp (iff P Q) Nθ)))) := byLogic% 1500
  qiffI (qsyl (q10_1 (fun χ => iff (Φ (Arg.app k χ)) (symEq (Arg.app k χ) (Arg.app k θ))) θ) (QThm.mp (Fun.refl θ) (QThm.mp (same_letters hS θ θ) (QThm.mp (h θ) (l2 _ _ _ _)))))
    (q10_11_21 fun χ => QThm.mp (Fun.symm χ θ) (QThm.mp (Fun.symm θ χ) (QThm.mp (b θ χ) (QThm.mp (t θ χ) (QThm.mp (same_letters hS χ θ) (QThm.mp (h χ) (l1 _ _ _ _ _ _)))))))
theorem desc_gen (hS : Low false S) (h : ∀ θ, QThm S (iff (Φ (Arg.app k θ)) (N θ))) (t : ∀ θ χ, QThm S (imp (N θ) (imp (Same k (Arg.app k θ) χ) (N χ))))
    (b : ∀ θ χ, QThm S (imp (N θ) (imp (N χ) (Same k (Arg.app k θ) χ)))) : QThm S (iff (symDesc Φ G) (ex fun θ => QF.and (N θ) (G (Arg.app k θ)))) :=
  q10_11_281 fun θ => qandIffCongr (unique_gen hS h t b θ) (iff_refl' _)
theorem exists_gen (hS : Low false S) (h : ∀ θ, QThm S (iff (Φ (Arg.app k θ)) (N θ))) (t : ∀ θ χ, QThm S (imp (N θ) (imp (Same k (Arg.app k θ) χ) (N χ))))
    (b : ∀ θ χ, QThm S (imp (N θ) (imp (N χ) (Same k (Arg.app k θ) χ)))) : QThm S (iff (symE Φ) (ex N)) := q10_11_281 fun θ => unique_gen hS h t b θ
end
/-- the class with the values ψ, and the relation -/
theorem desc_c (hS : Low false S) {Φ G : Sym V (.cls k) → QF V} (ψ : V k.ty → QF V) (h : ∀ θ, QThm S (iff (Φ (Arg.app (.cls k) θ)) (.all fun t => iff (ψ t) (Arg.app (.cls k) θ (Arg.app k t))))) :
    QThm S (iff (symDesc Φ G) (ex fun θ => QF.and (.all fun t => iff (ψ t) (Arg.app (.cls k) θ (Arg.app k t))) (G (Arg.app (.cls k) θ)))) := desc_gen hS h (fun _ _ => all_trans _ _ _) fun _ _ => both1 _ _ _
theorem desc_r (hS : Low false S) {Φ G : Sym V (.rel k l) → QF V} (ψ : V k.ty → V l.ty → QF V)
    (h : ∀ θ, QThm S (iff (Φ (Arg.app (.rel k l) θ)) (.all fun t => .all fun u => iff (ψ t u) (Arg.app (.rel k l) θ (Arg.app k t) (Arg.app l u))))) :
    QThm S (iff (symDesc Φ G) (ex fun θ => QF.and (.all fun t => .all fun u => iff (ψ t u) (Arg.app (.rel k l) θ (Arg.app k t) (Arg.app l u))) (G (Arg.app (.rel k l) θ)))) := desc_gen hS h (fun _ _ => all_trans2 _ _ _) fun _ _ => both2 _ _ _
theorem ex1_c (hS : Low false S) {Φ : Sym V (.cls k) → QF V} (ψ : V k.ty → QF V) (h : ∀ θ, QThm S (iff (Φ (Arg.app (.cls k) θ)) (.all fun t => iff (ψ t) (Arg.app (.cls k) θ (Arg.app k t))))) :
    QThm S (iff (symE Φ) (ex fun θ => .all fun t => iff (ψ t) (Arg.app (.cls k) θ (Arg.app k t)))) := exists_gen hS h (fun _ _ => all_trans _ _ _) fun _ _ => both1 _ _ _
theorem ex1_r (hS : Low false S) {Φ : Sym V (.rel k l) → QF V} (ψ : V k.ty → V l.ty → QF V)
    (h : ∀ θ, QThm S (iff (Φ (Arg.app (.rel k l) θ)) (.all fun t => .all fun u => iff (ψ t u) (Arg.app (.rel k l) θ (Arg.app k t) (Arg.app l u))))) :
    QThm S (iff (symE Φ) (ex fun θ => .all fun t => .all fun u => iff (ψ t u) (Arg.app (.rel k l) θ (Arg.app k t) (Arg.app l u)))) := exists_gen hS h (fun _ _ => all_trans2 _ _ _) fun _ _ => both2 _ _ _
theorem flip1 (p q : V τ → QF V) : QThm S (iff (.all fun t => iff (p t) (q t)) (.all fun t => iff (q t) (p t))) := byLogic% 1000
theorem flip2 (p q : V τ → V σ → QF V) : QThm S (iff (.all fun t => .all fun u => iff (p t u) (q t u)) (.all fun t => .all fun u => iff (q t u) (p t u))) := byLogic% 1000
theorem matF1 {q : Bool} {a : Ty} : Built q fun _ : V a => Fm (V := V) := .neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
theorem matF2 {q : Bool} {a b : Ty} : Built2 q fun (_ : V a) (_ : V b) => Fm (V := V) := .neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
theorem none1 (p : V τ → QF V) : QThm S (iff (.all fun t => .neg (p t)) (.all fun t => iff (.neg T) (p t))) := byLogic% 1000
theorem none2 (p : V τ → V σ → QF V) : QThm S (iff (.all fun t => .all fun u => .neg (p t u)) (.all fun t => .all fun u => iff (.neg T) (p t u))) := byLogic% 1000
theorem every1 (p : V τ → QF V) : QThm S (iff (.all fun t => p t) (.all fun t => iff T (p t))) := byLogic% 1000
theorem every2 (p : V τ → V σ → QF V) : QThm S (iff (.all fun t => .all fun u => p t u) (.all fun t => .all fun u => iff T (p t u))) := byLogic% 1000
/-! ## Identity of individuals -/
theorem eqI_given (hS : Low false S) : QThm S (ex fun i : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (EqI x y) (.app2 i x y)) :=
  have l (p : V .ind → V .ind → QF V) (q : QF V) : QThm S (imp (ex fun i : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (QF.and q (.neg q)) (.app2 i x y))
      (ex fun i : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (QF.and (ex fun i : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (p x y) (.app2 i x y)) (p x y)) (.app2 i x y))) := byLogic% 1500
  QThm.mp (rep2_congr _ (fun _ _ => Fm) (fun _ _ => (byLogic% 100 : QThm S (iff (QF.and (.atom "p" []) (.neg (.atom "p" []))) Fm))) (rep2_built hS _ matF2)) (l (fun x y => Idn x y) _)
theorem rep_eqI1 (hS : Low false S) {a : Ty} {Ψ : V a → QF V} {Ψ' : V (Ty.pred2 .ind .ind) → V a → QF V} (r : ∀ i, Rep1 S (Ψ' i))
    (h : ∀ i x, QThm S (imp (.all fun x => .all fun y => iff (EqI x y) (.app2 i x y)) (iff (Ψ' i x) (Ψ x)))) : Rep1 S Ψ :=
  have l (N : V (Ty.pred2 .ind .ind) → QF V) : QThm S (imp (ex N) (imp (.all fun i => ex fun f : V (Ty.pred1 a) => .all fun x => iff (Ψ' i x) (.app1 f x)) (imp (.all fun i => .all fun x => imp (N i) (iff (Ψ' i x) (Ψ x)))
      (ex fun f : V (Ty.pred1 a) => .all fun x => iff (Ψ x) (.app1 f x))))) := byLogic% 1500
  QThm.mp (q11_11 h) (QThm.mp (q10_11 r) (QThm.mp (eqI_given hS) (l _)))
theorem rep_eqI2 (hS : Low false S) {a b : Ty} {Ψ : V a → V b → QF V} {Ψ' : V (Ty.pred2 .ind .ind) → V a → V b → QF V} (r : ∀ i, Rep2 S (Ψ' i))
    (h : ∀ i x y, QThm S (imp (.all fun x => .all fun y => iff (EqI x y) (.app2 i x y)) (iff (Ψ' i x y) (Ψ x y)))) : Rep2 S Ψ :=
  have l (N : V (Ty.pred2 .ind .ind) → QF V) : QThm S (imp (ex N) (imp (.all fun i => ex fun f : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (Ψ' i x y) (.app2 f x y))
      (imp (.all fun i => .all fun x => .all fun y => imp (N i) (iff (Ψ' i x y) (Ψ x y))) (ex fun f : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (Ψ x y) (.app2 f x y))))) := byLogic% 1500
  QThm.mp (q10_11 fun i => q11_11 (h i)) (QThm.mp (q10_11 r) (QThm.mp (eqI_given hS) (l _)))
theorem idn_symm (hS : Low false S) (x y : V .ind) : QThm S (imp (Idn x y) (Idn y x)) := qiffMp (spared_13_16 hS x y)
theorem idn_trans (x y z : V .ind) : QThm S (imp (Idn x y) (imp (Idn y z) (Idn x z))) := QThm.mp (q13_17 x y z) (QL.t3_3 _ _ _)
theorem idn_refl (x : V .ind) : QThm S (Idn x x) := q13_15 x
theorem eqI_symm (hS : Low false S) : QThm S (.all fun x => .all fun y => imp (EqI x y) (EqI (V := V) y x)) :=
  q11_11 fun x y => have l (j a b : QF V) : QThm S (imp (imp a b) (imp (QF.and j a) (QF.and j b))) := byLogic% 100
    QThm.mp (idn_symm hS x y) (l _ _ _)
theorem eqI_trans : QThm S (.all fun x => .all fun y => .all fun z => imp (EqI x y) (imp (EqI y z) (EqI (V := V) x z))) :=
  q10_11 fun x => q11_11 fun y z => have l (j a b c : QF V) : QThm S (imp (imp a (imp b c)) (imp (QF.and j a) (imp (QF.and j b) (QF.and j c)))) := byLogic% 1000
    QThm.mp (idn_trans x y z) (l _ _ _ _)
theorem eqI_refl : QThm S (.all fun x => .all fun y => .all fun z => imp (EqI x y) (EqI (V := V) z z)) :=
  q10_11 fun x => q11_11 fun y z => have l (j a b : QF V) : QThm S (imp b (imp (QF.and j a) (QF.and j b))) := byLogic% 1000
    QThm.mp (idn_refl z) (l _ _ _)
theorem idn_symm_all (hS : Low false S) : QThm S (.all fun x => .all fun y => imp (Idn x y) (Idn (V := V) y x)) := q11_11 (idn_symm hS)
theorem idn_trans_all : QThm S (.all fun x => .all fun y => .all fun z => imp (Idn x y) (imp (Idn y z) (Idn (V := V) x z))) := q10_11 fun x => q11_11 (idn_trans x)
theorem idn_refl_all : QThm S (.all fun x => Idn (V := V) x x) := q10_11 idn_refl
theorem eqI_idn : QThm S (.all fun x => .all fun y => imp (EqI x y) (Idn (V := V) x y)) := q11_11 fun _ _ => QL.t3_27 _ _
theorem idn_eqI : QThm S (.all fun u => .all fun x => .all fun y => imp (EqI u u) (imp (Idn x y) (EqI (V := V) x y))) :=
  have l (j a b : QF V) : QThm S (imp (QF.and j a) (imp b (QF.and j b))) := byLogic% 1000
  q10_11 fun _ => q11_11 fun _ _ => l _ _ _
theorem idn_cong1 (hS : Low false S) (φ : V (Ty.pred1 .ind)) : QThm S (.all fun x => .all fun y => imp (Idn x y) (iff (.app1 φ x) (.app1 φ y))) :=
  q11_11 fun x y => iff_of_imp (mono_rep _ (rep1_built hS _ (.app1 φ)) x y) (mono_rep_neg _ (rep1_built hS _ (.neg (.app1 φ))) x y)
theorem idn_cong2 (hS : Low false S) (ρ : V (Ty.pred2 .ind .ind)) : QThm S (.all fun z => .all fun x => .all fun y => imp (Idn x y) (iff (.app2 ρ x z) (.app2 ρ y z))) :=
  q10_11 fun z => q11_11 fun x y => iff_of_imp (mono_rep (fun x => .app2 ρ x z) (rep1_built hS _ (.left ρ z (Nat.le_refl _))) x y) (mono_rep_neg (fun x => .app2 ρ x z) (rep1_built hS _ (.neg (.left ρ z (Nat.le_refl _)))) x y)
theorem idn_cong2' (hS : Low false S) (ρ : V (Ty.pred2 .ind .ind)) : QThm S (.all fun z => .all fun x => .all fun y => imp (Idn x y) (iff (.app2 ρ z x) (.app2 ρ z y))) :=
  q10_11 fun z => q11_11 fun x y => iff_of_imp (mono_rep (fun x => .app2 ρ z x) (rep1_built hS _ (.right ρ z (Nat.le_refl _))) x y) (mono_rep_neg (fun x => .app2 ρ z x) (rep1_built hS _ (.neg (.right ρ z (Nat.le_refl _)))) x y)
theorem eqI_cong1 (hS : Low false S) (φ : V (Ty.pred1 .ind)) : QThm S (.all fun x => .all fun y => imp (EqI x y) (iff (.app1 φ x) (.app1 φ y))) :=
  QThm.mp (idn_cong1 hS φ) (QThm.mp eqI_idn (byLogic% 1000))
theorem eqI_cong2 (hS : Low false S) (ρ : V (Ty.pred2 .ind .ind)) : QThm S (.all fun z => .all fun x => .all fun y => imp (EqI x y) (iff (.app2 ρ x z) (.app2 ρ y z))) :=
  QThm.mp (idn_cong2 hS ρ) (QThm.mp eqI_idn (byLogic% 1000))
theorem eqI_cong2' (hS : Low false S) (ρ : V (Ty.pred2 .ind .ind)) : QThm S (.all fun z => .all fun x => .all fun y => imp (EqI x y) (iff (.app2 ρ z x) (.app2 ρ z y))) :=
  QThm.mp (idn_cong2' hS ρ) (QThm.mp eqI_idn (byLogic% 1000))
theorem ex_and_l (f : V τ → QF V) (q : QF V) : QThm S (iff (QF.and (ex f) q) (ex fun y => QF.and (f y) q)) := byLogic% 1000
theorem qandI2 {p q : QF V} (h : QThm S (imp p q)) (h' : QThm S (imp q p)) : QThm S (iff p q) := QThm.mp h' (QThm.mp h (byLogic% 1000 : QThm S (imp (imp p q) (imp (imp q p) (iff p q)))))
/-- that there is just one thing z with the values ψ, if C besides: that C, and that ψ is given. `a z x` is that z has x. -/
theorem one_with1 (a : V τ → V σ → QF V) (ψ : V σ → QF V) (C : QF V) :
    QThm S (iff (ex fun z => .all fun t => iff (QF.and (.all fun x => iff (ψ x) (a t x)) C) (.all fun x => iff (a t x) (a z x))) (QF.and (ex fun z => .all fun x => iff (ψ x) (a z x)) C)) :=
  have to (z : V τ) : QThm S (imp (iff (QF.and (.all fun x => iff (ψ x) (a z x)) C) (.all fun x => iff (a z x) (a z x))) (QF.and (.all fun x => iff (ψ x) (a z x)) C)) := byGuided% 200
  have back (z t : V τ) : QThm S (imp (QF.and (.all fun x => iff (ψ x) (a z x)) C) (iff (QF.and (.all fun x => iff (ψ x) (a t x)) C) (.all fun x => iff (a t x) (a z x)))) := byGuided% 200
  have gen (H : QF V) (p : V τ → QF V) : QThm S (imp (.all fun t => imp H (p t)) (imp H (.all p))) := byLogic% 1000
  qiffTrans (cg_ex fun z => qandI2 (qsyl (q10_1 _ z) (to z)) (QThm.mp (q10_11 (back z)) (gen _ _))) (qiffSymm (ex_and_l _ C))
theorem one_with2 (a : V τ → V σ → V υ → QF V) (ψ : V σ → V υ → QF V) (C : QF V) :
    QThm S (iff (ex fun z => .all fun t => iff (QF.and (.all fun x => .all fun y => iff (ψ x y) (a t x y)) C) (.all fun x => .all fun y => iff (a t x y) (a z x y))) (QF.and (ex fun z => .all fun x => .all fun y => iff (ψ x y) (a z x y)) C)) :=
  have to (z : V τ) : QThm S (imp (iff (QF.and (.all fun x => .all fun y => iff (ψ x y) (a z x y)) C) (.all fun x => .all fun y => iff (a z x y) (a z x y))) (QF.and (.all fun x => .all fun y => iff (ψ x y) (a z x y)) C)) := byGuided% 300
  have back (z t : V τ) : QThm S (imp (QF.and (.all fun x => .all fun y => iff (ψ x y) (a z x y)) C) (iff (QF.and (.all fun x => .all fun y => iff (ψ x y) (a t x y)) C) (.all fun x => .all fun y => iff (a t x y) (a z x y)))) := byGuided% 300
  have gen (H : QF V) (p : V τ → QF V) : QThm S (imp (.all fun t => imp H (p t)) (imp H (.all p))) := byLogic% 1000
  qiffTrans (cg_ex fun z => qandI2 (qsyl (q10_1 _ z) (to z)) (QThm.mp (q10_11 (back z)) (gen _ _))) (qiffSymm (ex_and_l _ C))
theorem and_of {A A' C : QF V} (h : QThm S (iff A A')) : QThm S (iff (QF.and A C) (QF.and A' C)) := cg_and h (iff_refl' _)
theorem and_all {A A' : QF V} (h : QThm S (iff A A')) : QThm S (iff A (QF.and A' T)) := qiffTrans h (qiffSymm (and_T _))
/-- xIy, if identity is given, and if it is not; and a proof in the two cases -/
theorem eqI_case1 (x y : V .ind) : QThm S (imp (IdG V) (iff (EqI x y) (Idn x y))) := (byLogic% 1000 : QThm S (imp (IdG V) (iff (QF.and (IdG V) (Idn x y)) (Idn x y))))
theorem eqI_case0 (x y : V .ind) : QThm S (imp (.neg (IdG V)) (iff (EqI x y) (.neg T))) := (byLogic% 1000 : QThm S (imp (.neg (IdG V)) (iff (QF.and (IdG V) (Idn x y)) (.neg T))))
theorem by_idG {g g0 g0' g1 g1' : QF V} (h0 : QThm S (imp (.neg (IdG V)) (iff g g0))) (n0 : QThm S (iff g0 g0')) (r0 : QThm S (imp (.neg (IdG V)) g0'))
    (h1 : QThm S (imp (IdG V) (iff g g1))) (n1 : QThm S (iff g1 g1')) (r1 : QThm S (imp (IdG V) g1')) : QThm S g :=
  have l (J : QF V) : QThm S (imp (imp (.neg J) (iff g g0)) (imp (iff g0 g0') (imp (imp (.neg J) g0') (imp (imp J (iff g g1)) (imp (iff g1 g1') (imp (imp J g1') g)))))) := byLogic% 3000
  QThm.mp r1 (QThm.mp n1 (QThm.mp h1 (QThm.mp r0 (QThm.mp n0 (QThm.mp h0 (l _))))))
/-- three steps to `p ⊃ (H ⊃ G)`, where H says what a letter in p is -/
theorem held_start {p q G : QF V} (h : QThm S (iff p q)) (r : QThm S (imp q G)) : QThm S (imp p G) := qsyl (qiffMp h) r
theorem held_let {H p q G : QF V} (h : QThm S (imp H (iff p q))) (r : QThm S (imp q G)) : QThm S (imp p (imp H G)) :=
  QThm.mp r (QThm.mp h (byLogic% 1000 : QThm S (imp (imp H (iff p q)) (imp (imp q G) (imp p (imp H G))))))
theorem held_end {q G g : QF V} (h : QThm S (iff G g)) (r : QThm S (imp q g)) : QThm S (imp q G) := qsyl r (qiffMpr h)
theorem idn_cong1_every (hS : Low false S) : QThm S (.all fun φ : V (Ty.pred1 .ind) => .all fun x => .all fun y => imp (Idn x y) (iff (.app1 φ x) (.app1 φ y))) := q10_11 fun φ => idn_cong1 hS φ
theorem idn_cong2_every (hS : Low false S) : QThm S (.all fun ρ : V (Ty.pred2 .ind .ind) => .all fun z => .all fun x => .all fun y => imp (Idn x y) (iff (.app2 ρ x z) (.app2 ρ y z))) := q10_11 fun ρ => idn_cong2 hS ρ
theorem idn_cong2'_every (hS : Low false S) : QThm S (.all fun ρ : V (Ty.pred2 .ind .ind) => .all fun z => .all fun x => .all fun y => imp (Idn x y) (iff (.app2 ρ z x) (.app2 ρ z y))) := q10_11 fun ρ => idn_cong2' hS ρ
theorem has_null2 (hS : Low false S) : QThm S (ex fun ρ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => .neg (.app2 ρ x y)) :=
  QThm.mp (rep2_built hS _ matF2) (byLogic% 1000 : QThm S (imp (ex fun ρ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (Fm (V := V)) (.app2 ρ x y)) (ex fun ρ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => .neg (.app2 ρ x y))))
theorem has_univ2 (hS : Low false S) : QThm S (ex fun ρ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => .app2 ρ x y) :=
  QThm.mp (rep2_built hS _ (.neg matF2)) (byLogic% 1000 : QThm S (imp (ex fun ρ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.neg (Fm (V := V))) (.app2 ρ x y)) (ex fun ρ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => .app2 ρ x y)))
/-- a function of classes or relations says the same of two that agree -/
theorem cong_letter1 (k : Arg) [Fun k] : QThm S (.all fun f : V (Arg.cls k).ty => .all fun c : V k.ty => .all fun b : V k.ty => imp (Same k (Arg.app k c) b) (iff (Arg.app (.cls k) f (Arg.app k b)) (Arg.app (.cls k) f (Arg.app k c)))) :=
  q10_11 fun f => q11_11 fun c b => app_un1 f c b
theorem cong_letterL (k l : Arg) [Fun k] : QThm S (.all fun f : V (Arg.rel k l).ty => .all fun c : V k.ty => .all fun b : V k.ty => .all fun y : V l.ty =>
    imp (Same k (Arg.app k c) b) (iff (Arg.app (.rel k l) f (Arg.app k b) (Arg.app l y)) (Arg.app (.rel k l) f (Arg.app k c) (Arg.app l y)))) :=
  q10_11 fun f => q11_11 fun c b => q10_11 fun y => app2_un1 f c b (Arg.app l y)
theorem cong_letterR (k l : Arg) [Fun l] : QThm S (.all fun f : V (Arg.rel k l).ty => .all fun c : V l.ty => .all fun b : V l.ty => .all fun x : V k.ty =>
    imp (Same l (Arg.app l c) b) (iff (Arg.app (.rel k l) f (Arg.app k x) (Arg.app l b)) (Arg.app (.rel k l) f (Arg.app k x) (Arg.app l c)))) :=
  q10_11 fun f => q11_11 fun c b => q10_11 fun x => app2_un2 f (Arg.app k x) c b
/-- a function ψ of which it is given that it says the same of identical individuals -/
theorem idn_ext {ψ : PM.Arg.Sym V (.ind .ind) → QF V} (h : PM.Kind.Ext S (PM.Arg.el (.ind .ind)) ψ) :
    QThm S (.all fun x => .all fun y => imp (Idn x y) (iff (ψ (PM.Arg.app (.ind .ind) x)) (ψ (PM.Arg.app (.ind .ind) y)))) := q11_11 fun x y => h _ _
/-- There are the null class, the universal class and the class ι‘x. -/
theorem has_null (hS : Low false S) : QThm S (ex fun φ : V (Ty.pred1 .ind) => .all fun x => .neg (.app1 φ x)) :=
  QThm.mp (rep1_built hS _ matF1) (byLogic% 1000 : QThm S (imp (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (Fm (V := V)) (.app1 φ x)) (ex fun φ : V (Ty.pred1 .ind) => .all fun x => .neg (.app1 φ x))))
theorem has_univ (hS : Low false S) : QThm S (ex fun φ : V (Ty.pred1 .ind) => .all fun x => .app1 φ x) :=
  QThm.mp (rep1_built hS _ (.neg matF1)) (byLogic% 1000 : QThm S (imp (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.neg (Fm (V := V))) (.app1 φ x)) (ex fun φ : V (Ty.pred1 .ind) => .all fun x => .app1 φ x)))
theorem has_unit (hS : Low false S) : QThm S (.all fun x => ex fun φ : V (Ty.pred1 .ind) => .all fun y => iff (EqI y x) (.app1 φ y)) :=
  q10_11 fun x => rep_eqI1 hS (Ψ' := fun i y => .app2 i y x) (fun i => rep1_built hS _ (.left i x (Nat.le_refl _))) fun i y => un_symm (qsyl (q10_1 _ y) (q10_1 (fun z => iff (EqI y z) (.app2 i y z)) x))
/-! ## A variable that is said to be identical with something, or to have certain values -/
theorem ex_swap (f : V τ → V σ → QF V) : QThm S (iff (ex fun z => ex fun y => f z y) (ex fun y => ex fun z => f z y)) := byLogic% 1000
theorem all_ex (f : V τ → V σ → QF V) (g : V τ → QF V) : QThm S (iff (.all fun z => imp (ex fun y => f z y) (g z)) (.all fun y => .all fun z => imp (f z y) (g z))) := byLogic% 1000
theorem imp_imp (a b g : QF V) : QThm S (iff (imp a (imp b g)) (imp (QF.and a b) g)) := byLogic% 1000
theorem and_imp (H r g : QF V) : QThm S (iff (imp (QF.and H r) g) (imp H (imp r g))) := byLogic% 1000
theorem with_T (H : QF V) : QThm S (iff H (QF.and H T)) := byLogic% 1000
theorem all_point {N N' G : V τ → QF V} {p : QF V} (e : QThm S (ex N')) (c : ∀ z, QThm S (iff (N z) (N' z))) (h : ∀ z, QThm S (imp (N' z) (iff (G z) p))) : QThm S (iff (.all fun z => imp (N z) (G z)) p) :=
  have l : QThm S (imp (ex N') (imp (.all fun z => iff (N z) (N' z)) (imp (.all fun z => imp (N' z) (iff (G z) p)) (iff (.all fun z => imp (N z) (G z)) p)))) := byLogic% 1000
  QThm.mp (q10_11 h) (QThm.mp (q10_11 c) (QThm.mp e l))
theorem idn_at1 (hS : Low false S) (φ : V (Ty.pred1 .ind)) (x y : V .ind) : QThm S (imp (Idn x y) (iff (.app1 φ x) (.app1 φ y))) := QThm.mp (idn_cong1 hS φ) (q11_1 (fun x y => imp (Idn x y) (iff (.app1 φ x) (.app1 φ y))) x y)
theorem idn_at2 (hS : Low false S) (ρ : V (Ty.pred2 .ind .ind)) (z x y : V .ind) : QThm S (imp (Idn x y) (iff (.app2 ρ x z) (.app2 ρ y z))) :=
  iff_of_imp (mono_rep (fun x => .app2 ρ x z) (rep1_built hS _ (.left ρ z (Nat.le_refl _))) x y) (mono_rep_neg (fun x => .app2 ρ x z) (rep1_built hS _ (.neg (.left ρ z (Nat.le_refl _)))) x y)
theorem idn_at2' (hS : Low false S) (ρ : V (Ty.pred2 .ind .ind)) (z x y : V .ind) : QThm S (imp (Idn x y) (iff (.app2 ρ z x) (.app2 ρ z y))) :=
  iff_of_imp (mono_rep (fun x => .app2 ρ z x) (rep1_built hS _ (.right ρ z (Nat.le_refl _))) x y) (mono_rep_neg (fun x => .app2 ρ z x) (rep1_built hS _ (.neg (.right ρ z (Nat.le_refl _)))) x y)
theorem idn_atI (hS : Low false S) (z x y : V .ind) : QThm S (imp (Idn x y) (iff (Idn x z) (Idn y z))) :=
  have l (a b c d : QF V) : QThm S (imp (imp a b) (imp (imp b (imp c d)) (imp (imp a (imp d c)) (imp a (iff c d))))) := byLogic% 1000
  QThm.mp (idn_trans x y z) (QThm.mp (idn_trans y x z) (QThm.mp (idn_symm hS x y) (l _ _ _ _)))
theorem idn_atI' (hS : Low false S) (z x y : V .ind) : QThm S (imp (Idn x y) (iff (Idn z x) (Idn z y))) :=
  have l (a b c d : QF V) : QThm S (imp (imp a b) (imp (imp c (imp a d)) (imp (imp d (imp b c)) (imp a (iff c d))))) := byLogic% 1000
  QThm.mp (idn_trans z y x) (QThm.mp (idn_trans z x y) (QThm.mp (idn_symm hS x y) (l _ _ _ _)))
theorem idn_atE (hS : Low false S) (z x y : V .ind) : QThm S (imp (Idn x y) (iff (EqI x z) (EqI y z))) := un_and (un_refl _) (idn_atI hS z x y)
theorem idn_atE' (hS : Low false S) (z x y : V .ind) : QThm S (imp (Idn x y) (iff (EqI z x) (EqI z y))) := un_and (un_refl _) (idn_atI' hS z x y)
theorem eqI_to (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
theorem eqI_to' (hS : Low false S) (x y : V .ind) : QThm S (imp (EqI x y) (Idn y x)) := qsyl (eqI_to x y) (idn_symm hS x y)
section
variable {G : V .ind → QF V} {p : QF V} (x : V .ind)
theorem ex_idn (h : ∀ z, QThm S (imp (Idn z x) (iff (G z) p))) : QThm S (iff (ex fun z => QF.and (Idn z x) (G z)) p) :=
  one_point (N := fun z => Idn z x) (QThm.mp (idn_refl x) (q10_24 (fun z => Idn z x) x)) h
theorem ex_idn' (h : ∀ z, QThm S (imp (Idn x z) (iff (G z) p))) : QThm S (iff (ex fun z => QF.and (Idn x z) (G z)) p) :=
  one_point (N := fun z => Idn x z) (QThm.mp (idn_refl x) (q10_24 (fun z => Idn x z) x)) h
theorem all_idn (h : ∀ z, QThm S (imp (Idn z x) (iff (G z) p))) : QThm S (iff (.all fun z => imp (Idn z x) (G z)) p) :=
  all_point (N := fun z => Idn z x) (N' := fun z => Idn z x) (QThm.mp (idn_refl x) (q10_24 (fun z => Idn z x) x)) (fun _ => iff_refl' _) h
theorem all_idn' (h : ∀ z, QThm S (imp (Idn x z) (iff (G z) p))) : QThm S (iff (.all fun z => imp (Idn x z) (G z)) p) :=
  all_point (N := fun z => Idn x z) (N' := fun z => Idn x z) (QThm.mp (idn_refl x) (q10_24 (fun z => Idn x z) x)) (fun _ => iff_refl' _) h
theorem ex_guard {N : V .ind → QF V} {e : QF V} (a : ∀ z, QThm S (imp (N z) e)) (b : QThm S (imp e (N x))) (h : ∀ z, QThm S (imp (N z) (iff (G z) p))) : QThm S (iff (ex fun z => QF.and (N z) (G z)) (QF.and e p)) :=
  have l : QThm S (imp (.all fun z => imp (N z) e) (imp (imp e (N x)) (imp (.all fun z => imp (N z) (iff (G z) p)) (iff (ex fun z => QF.and (N z) (G z)) (QF.and e p))))) := byLogic% 1000
  QThm.mp (q10_11 h) (QThm.mp b (QThm.mp (q10_11 a) l))
theorem all_guard {N : V .ind → QF V} {e : QF V} (a : ∀ z, QThm S (imp (N z) e)) (b : QThm S (imp e (N x))) (h : ∀ z, QThm S (imp (N z) (iff (G z) p))) : QThm S (iff (.all fun z => imp (N z) (G z)) (imp e p)) :=
  have l : QThm S (imp (.all fun z => imp (N z) e) (imp (imp e (N x)) (imp (.all fun z => imp (N z) (iff (G z) p)) (iff (.all fun z => imp (N z) (G z)) (imp e p))))) := byLogic% 1000
  QThm.mp (q10_11 h) (QThm.mp b (QThm.mp (q10_11 a) l))
theorem eqI_loop (hS : Low false S) (z x : V .ind) : QThm S (imp (EqI z x) (EqI x x)) :=
  have l (a b c : QF V) : QThm S (imp (imp a (iff b c)) (imp (imp b a) (imp b c))) := byLogic% 100
  QThm.mp (eqI_to z x) (QThm.mp (idn_atE hS x z x) (l _ _ _))
theorem eqI_loop' (hS : Low false S) (z x : V .ind) : QThm S (imp (EqI x z) (EqI x x)) :=
  have l (a b c : QF V) : QThm S (imp (imp a (iff b c)) (imp (imp b a) (imp b c))) := byLogic% 100
  QThm.mp (eqI_to' hS x z) (QThm.mp (idn_atE' hS x z x) (l _ _ _))
theorem ex_eqI (hS : Low false S) (h : ∀ z, QThm S (imp (EqI z x) (iff (G z) p))) : QThm S (iff (ex fun z => QF.and (EqI z x) (G z)) (QF.and (EqI x x) p)) := ex_guard x (fun z => eqI_loop hS z x) (QL.t2_08 _) h
theorem ex_eqI' (hS : Low false S) (h : ∀ z, QThm S (imp (EqI x z) (iff (G z) p))) : QThm S (iff (ex fun z => QF.and (EqI x z) (G z)) (QF.and (EqI x x) p)) := ex_guard x (fun z => eqI_loop' hS z x) (QL.t2_08 _) h
theorem all_eqI (hS : Low false S) (h : ∀ z, QThm S (imp (EqI z x) (iff (G z) p))) : QThm S (iff (.all fun z => imp (EqI z x) (G z)) (imp (EqI x x) p)) := all_guard x (fun z => eqI_loop hS z x) (QL.t2_08 _) h
theorem all_eqI' (hS : Low false S) (h : ∀ z, QThm S (imp (EqI x z) (iff (G z) p))) : QThm S (iff (.all fun z => imp (EqI x z) (G z)) (imp (EqI x x) p)) := all_guard x (fun z => eqI_loop' hS z x) (QL.t2_08 _) h
end
/-! ## One and only one -/
theorem imp_guarded (p u w : QF V) : QThm S (iff (imp p (.or (QF.and p u) (QF.and (.neg p) w))) (imp p u)) := byLogic% 1000
section
variable {P : V .ind → QF V}
theorem unit_idn (hS : Low false S) (c : ∀ u v, QThm S (imp (Idn u v) (iff (P u) (P v)))) :
    QThm S (iff (ex fun z => .all fun u => iff (P u) (Idn u z)) (QF.and (ex P) (.all fun x => .all fun y => imp (P x) (imp (P y) (Idn x y))))) :=
  have l (I : V .ind → V .ind → QF V) : QThm S (imp (.all fun u => .all fun v => imp (I u v) (iff (P u) (P v))) (imp (.all fun x => I x x) (imp (.all fun x => .all fun y => imp (I x y) (I y x))
      (imp (.all fun x => .all fun y => .all fun z => imp (I x y) (imp (I y z) (I x z)))
        (iff (ex fun z => .all fun u => iff (P u) (I u z)) (QF.and (ex P) (.all fun x => .all fun y => imp (P x) (imp (P y) (I x y))))))))) := byLogic% 3000
  QThm.mp idn_trans_all (QThm.mp (idn_symm_all hS) (QThm.mp idn_refl_all (QThm.mp (q11_11 c) (l _))))
theorem unit_idn' (hS : Low false S) (c : ∀ u v, QThm S (imp (Idn u v) (iff (P u) (P v)))) :
    QThm S (iff (ex fun z => .all fun u => iff (Idn u z) (P u)) (QF.and (ex P) (.all fun x => .all fun y => imp (P x) (imp (P y) (Idn x y))))) :=
  qiffTrans (q10_11_281 fun z => flip1 _ _) (unit_idn hS c)
theorem unit_eqI (hS : Low false S) (c : ∀ u v, QThm S (imp (EqI u v) (iff (P u) (P v)))) :
    QThm S (iff (ex fun z => .all fun u => iff (P u) (EqI u z)) (.or (QF.and (ex P) (.all fun x => .all fun y => imp (P x) (imp (P y) (EqI x y)))) (QF.and (.neg (ex P)) (ex fun z => .neg (EqI z z))))) :=
  have l (I : V .ind → V .ind → QF V) : QThm S (imp (.all fun u => .all fun v => imp (I u v) (iff (P u) (P v))) (imp (.all fun x => .all fun y => .all fun z => imp (I x y) (I z z)) (imp (.all fun x => .all fun y => imp (I x y) (I y x))
      (imp (.all fun x => .all fun y => .all fun z => imp (I x y) (imp (I y z) (I x z)))
        (iff (ex fun z => .all fun u => iff (P u) (I u z)) (.or (QF.and (ex P) (.all fun x => .all fun y => imp (P x) (imp (P y) (I x y)))) (QF.and (.neg (ex P)) (ex fun z => .neg (I z z))))))))) := byLogic% 3000
  QThm.mp eqI_trans (QThm.mp (eqI_symm hS) (QThm.mp eqI_refl (QThm.mp (q11_11 c) (l _))))
theorem unit_eqI' (hS : Low false S) (c : ∀ u v, QThm S (imp (EqI u v) (iff (P u) (P v)))) :
    QThm S (iff (ex fun z => .all fun u => iff (EqI u z) (P u)) (.or (QF.and (ex P) (.all fun x => .all fun y => imp (P x) (imp (P y) (EqI x y)))) (QF.and (.neg (ex P)) (ex fun z => .neg (EqI z z))))) :=
  qiffTrans (q10_11_281 fun z => flip1 _ _) (unit_eqI hS c)
end
/-- What is given as a function of θ and an idle letter is given as a function of θ (`rep_beside`): there is some letter of a class or a relation. -/
theorem rep_idle1 (hS : Low false S) {a b : Ty} (ho : (Ty.pred1 b).ord ≤ a.ord) {Ψ : V a → QF V} (r : Rep2 S fun (θ : V a) (_ : V (Ty.pred1 b)) => Ψ θ) : Rep1 S Ψ :=
  QThm.mp (rep1_built hS _ matF1 : Rep1 S fun _ : V b => Fm) (QThm.mp (q10_11 fun w => QThm.mp (rep_beside hS w ho r) (QL.t2_02 _ _)) (qiffMp (q10_23 _ _)))
theorem rep_idle2 (hS : Low false S) {a b c : Ty} (ho : (Ty.pred2 b c).ord ≤ a.ord) {Ψ : V a → QF V} (r : Rep2 S fun (θ : V a) (_ : V (Ty.pred2 b c)) => Ψ θ) : Rep1 S Ψ :=
  QThm.mp (rep2_built hS _ matF2 : Rep2 S fun (_ : V b) (_ : V c) => Fm) (QThm.mp (q10_11 fun w => QThm.mp (rep_beside hS w ho r) (QL.t2_02 _ _)) (qiffMp (q10_23 _ _)))
theorem all_swap (f : V τ → V σ → QF V) : QThm S (iff (.all fun z => .all fun y => f z y) (.all fun y => .all fun z => f z y)) := byLogic% 1000
/-- a proof under a supposition e, in parts -/
theorem split_and {e p q : QF V} (h : QThm S (imp e p)) (k : QThm S (imp e q)) : QThm S (imp e (QF.and p q)) := QThm.mp k (QThm.mp h (byLogic% 1000 : QThm S (imp (imp e p) (imp (imp e q) (imp e (QF.and p q))))))
theorem split_iff {e p q : QF V} (h : QThm S (imp e (imp p q))) (k : QThm S (imp e (imp q p))) : QThm S (imp e (iff p q)) := split_and h k
theorem split_imp {e p q : QF V} (h : QThm S (imp (QF.and e p) q)) : QThm S (imp e (imp p q)) := QThm.mp h (byLogic% 1000 : QThm S (imp (imp (QF.and e p) q) (imp e (imp p q))))
theorem split_ex {e q : QF V} {φ : V τ → QF V} (h : ∀ z, QThm S (imp e (imp (φ z) q))) : QThm S (imp e (imp (ex φ) q)) := QThm.mp (q10_11 h) (byLogic% 1000 : QThm S (imp (.all fun t => imp e (imp (φ t) q)) (imp e (imp (ex φ) q))))
theorem split_curry {e p p' q : QF V} (h : QThm S (imp e (imp p (imp p' q)))) : QThm S (imp e (imp (QF.and p p') q)) := QThm.mp h (byLogic% 1000 : QThm S (imp (imp e (imp p (imp p' q))) (imp e (imp (QF.and p p') q))))
/-- a thing with the property B, by one that is given, of which H says what its values are -/
theorem witness_by {e B' B'' : QF V} {H B : V τ → QF V} (g : QThm S (ex H)) (h : ∀ z, QThm S (imp (H z) (iff (B z) B'))) (n : QThm S (iff B' B'')) (r : QThm S (imp e B'')) : QThm S (imp e (ex B)) :=
  have s : QThm S (imp (ex H) (imp B' (ex B))) := QThm.mp (q10_11 h) (byLogic% 2000 : QThm S (imp (.all fun z => imp (H z) (iff (B z) B')) (imp (ex H) (imp B' (ex B)))))
  qsyl (qsyl r (qiffMpr n)) (QThm.mp g s)
theorem split_all {e : QF V} {φ : V τ → QF V} (h : ∀ z, QThm S (imp e (φ z))) : QThm S (imp e (.all φ)) := QThm.mp (q10_11 h) (byLogic% 1000 : QThm S (imp (.all fun t => imp e (φ t)) (imp e (.all φ))))
theorem rep_glue2 {τ : Ty} (P Q G : V τ → QF V) (C : V τ → V τ → V τ → QF V) : QThm S (imp (.all fun f => .all fun g => .all fun c => imp (P f) (imp (Q g) (imp (C f g c) (G c))))
    (imp (.all fun f => .all fun g => ex fun c => C f g c) (imp (ex P) (imp (ex Q) (ex G))))) := byGuided% 300
theorem rep_glue1 {τ : Ty} (P G : V τ → QF V) (C : V τ → V τ → QF V) : QThm S (imp (.all fun f => .all fun c => imp (P f) (imp (C f c) (G c)))
    (imp (.all fun f => ex fun c => C f c) (imp (ex P) (ex G)))) := byGuided% 300
/-- ψ . χ, and so on, is given if ψ is and χ is -/
theorem rep_and1 (hS : Low false S) {a : Ty} {ψ χ : V a → QF V} (h : Rep1 S ψ) (k : Rep1 S χ) : Rep1 S fun x => QF.and (ψ x) (χ x) :=
  have s (p q : V a → QF V) (f g c : V (Ty.pred1 a)) : QThm S (imp (.all fun x => iff (p x) (.app1 f x)) (imp (.all fun x => iff (q x) (.app1 g x))
      (imp (.all fun x => iff (QF.and (.app1 f x) (.app1 g x)) (.app1 c x)) (.all fun x => iff (QF.and (p x) (q x)) (.app1 c x))))) := byGuided% 200
  have c (f g : V (Ty.pred1 a)) : QThm S (ex fun c : V (Ty.pred1 a) => .all fun x => iff (QF.and (.app1 f x) (.app1 g x)) (.app1 c x)) := rep1_built hS _ (.neg (.or (.neg (.app1 f)) (.neg (.app1 g))))
  QThm.mp k (QThm.mp h (QThm.mp (q11_11 c) (QThm.mp (q11_11 fun f g => q10_11 (s ψ χ f g)) (rep_glue2 _ _ _ _))))
theorem rep_or1 (hS : Low false S) {a : Ty} {ψ χ : V a → QF V} (h : Rep1 S ψ) (k : Rep1 S χ) : Rep1 S fun x => .or (ψ x) (χ x) :=
  have s (p q : V a → QF V) (f g c : V (Ty.pred1 a)) : QThm S (imp (.all fun x => iff (p x) (.app1 f x)) (imp (.all fun x => iff (q x) (.app1 g x))
      (imp (.all fun x => iff (.or (.app1 f x) (.app1 g x)) (.app1 c x)) (.all fun x => iff (.or (p x) (q x)) (.app1 c x))))) := byGuided% 200
  have c (f g : V (Ty.pred1 a)) : QThm S (ex fun c : V (Ty.pred1 a) => .all fun x => iff (.or (.app1 f x) (.app1 g x)) (.app1 c x)) := rep1_built hS _ (.or (.app1 f) (.app1 g))
  QThm.mp k (QThm.mp h (QThm.mp (q11_11 c) (QThm.mp (q11_11 fun f g => q10_11 (s ψ χ f g)) (rep_glue2 _ _ _ _))))
theorem rep_neg1 (hS : Low false S) {a : Ty} {ψ : V a → QF V} (h : Rep1 S ψ) : Rep1 S fun x => .neg (ψ x) :=
  have s (p : V a → QF V) (f c : V (Ty.pred1 a)) : QThm S (imp (.all fun x => iff (p x) (.app1 f x)) (imp (.all fun x => iff (.neg (.app1 f x)) (.app1 c x)) (.all fun x => iff (.neg (p x)) (.app1 c x)))) := byGuided% 200
  have c (f : V (Ty.pred1 a)) : QThm S (ex fun c : V (Ty.pred1 a) => .all fun x => iff (.neg (.app1 f x)) (.app1 c x)) := rep1_built hS _ (.neg (.app1 f))
  QThm.mp h (QThm.mp (q10_11 c) (QThm.mp (q11_11 fun f c => s ψ f c) (rep_glue1 _ _ _)))
theorem rep_imp1 (hS : Low false S) {a : Ty} {ψ χ : V a → QF V} (h : Rep1 S ψ) (k : Rep1 S χ) : Rep1 S fun x => imp (ψ x) (χ x) := rep_or1 hS (rep_neg1 hS h) k
theorem rep_iff1 (hS : Low false S) {a : Ty} {ψ χ : V a → QF V} (h : Rep1 S ψ) (k : Rep1 S χ) : Rep1 S fun x => iff (ψ x) (χ x) := rep_and1 hS (rep_imp1 hS h k) (rep_imp1 hS k h)
end AnyKind
end WithoutRed
end PM
