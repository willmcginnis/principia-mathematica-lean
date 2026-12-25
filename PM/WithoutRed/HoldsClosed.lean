import PM.WithoutRed.HoldsStar40
import PM.WithoutRed.FromFacts
/-!
  The propositions of ✱40 and ✱41 on any class of classes or of relations that are theorems without the axioms of reducibility
  (docs/REDUCIBILITY_MAP_RELATIONS.md). They say what follows from x ∈ p‘κ, or that a sum or product is V or Λ; V and Λ are given in any case. For all but
  ✱40·8 and ✱40·81 it is enough that the restricted collection of matrices is granted (`Low false`), and so they are theorems on each of the three readings.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-- κ = Λ says that κ has no members, for a class κ of classes or of relations. -/
theorem none_any {τ : Ty} (hS : Low false S) (E : V τ → V τ → QF V) (N : V τ → QF V) (hN : ∀ θ, QThm S (iff (N θ) Fm)) (κ : V (Ty.pred1 τ)) :
    QThm S (iff (ex fun φ : V (Ty.pred1 τ) => QF.and (.all fun θ => iff (ex fun χ => QF.and (E χ θ) (.app1 κ χ)) (ex fun χ => QF.and (E χ θ) (.app1 φ χ)))
      (ex fun ψ : V (Ty.pred1 τ) => QF.and (.all fun θ => iff (N θ) (ex fun χ => QF.and (E χ θ) (.app1 ψ χ))) (ident φ ψ))) (.all fun θ => .neg (ex fun χ => QF.and (E χ θ) (.app1 κ χ)))) :=
  have l (p : V τ → QF V) : QThm S (imp (.all fun θ => iff (N θ) Fm) (iff (fiff p N) (.all fun θ => .neg (p θ)))) := byLogic% 10000
  have m (K K' : V (Ty.pred1 τ)) (θ : V τ) (I : QF V) : QThm S (imp (imp I (.all fun χ => iff (.app1 K χ) (.app1 K' χ))) (imp I (iff (ex fun χ => QF.and (E χ θ) (.app1 K χ)) (ex fun χ => QF.and (E χ θ) (.app1 K' χ))))) :=
    byLogic% 10000
  qiffTrans (mixEq1 (fun K θ => ex fun χ => QF.and (E χ θ) (.app1 K χ)) (fun θ => ex fun χ => QF.and (E χ θ) (.app1 κ χ)) N
    (fun K K' θ => QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app1 f χ) (rep1_built hS _ (.arg1 χ)) K K') (mono_rep_neg (fun f => .app1 f χ) (rep1_built hS _ (.neg (.arg1 χ))) K K')) (m K K' θ _))
    (given1 (fun K θ => ex fun χ => QF.and (E χ θ) (.app1 K χ)) κ)) (QThm.mp (q10_11 hN) (l _))
theorem rep_Fa {τ : Ty} (hS : Low false S) : Rep1 S fun _ : V τ => Fm (V := V) :=
  rep1_built hS _ (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))))
theorem rep_Ta {τ : Ty} (hS : Low false S) : Rep1 S fun _ : V τ => T (V := V) :=
  rep1_built hS _ (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
theorem nullK (hS : Low false S) (θ : V kK.ty) : QThm S (iff ((Λₖ : Sym V (.cls kK)) (lK θ)) Fm) := iff_neg' (mem_valK (A := 𝐕ₖ) (Ψ := fun _ => T (V := V))
  (fun θ => iff_T (QThm.mp (sK_refl θ) (qiffMpr (eqK_let hS θ θ)))) (fun _ _ => QThm.mp (iff_refl' _) (QL.t2_02 _ _)) (rep_Ta hS) θ)
theorem nullJ (hS : Low false S) (θ : V kJ.ty) : QThm S (iff ((Λₖ : Sym V (.cls kJ)) (lJ θ)) Fm) := iff_neg' (mem_valJ (A := 𝐕ₖ) (Ψ := fun _ => T (V := V))
  (fun θ => iff_T (QThm.mp (sJ_refl θ) (qiffMpr (eqJ_let hS θ θ)))) (fun _ _ => QThm.mp (iff_refl' _) (QL.t2_02 _ _)) (rep_Ta hS) θ)
theorem noneK (hS : Low false S) (κ : V (Arg.cls kK).ty) : QThm S (iff (lKK κ =ₖ Λₖ) (.all fun θ => .neg (lKK κ (lK θ)))) := none_any hS sK (fun θ => Λₖ (lK θ)) (nullK hS) κ
theorem noneJ (hS : Low false S) (κ : V (Arg.cls kJ).ty) : QThm S (iff (lJJ κ =ₖ Λₖ) (.all fun θ => .neg (lJJ κ (lJ θ)))) := none_any hS sJ (fun θ => Λₖ (lJ θ)) (nullJ hS) κ
/-- θ ∈ κ, for letters -/
theorem mKK (κ : V (Arg.cls kK).ty) (θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ lKK κ) (lKK κ (lK θ))) := byLogic% 1000
theorem mJJ (κ : V (Arg.cls kJ).ty) (θ : V kJ.ty) : QThm S (iff (lJ θ ∈ₖ lJJ κ) (lJJ κ (lJ θ))) := byLogic% 1000
/-- what R = V̇ and R = Λ̇ come to -/
theorem rep2_T (hS : Low false S) : Rep2 S fun _ _ : V .ind => T (V := V) :=
  rep2_built hS _ (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
theorem allJ_val (x y : V .ind) : QThm S (iff ((𝐕̇ₖ : Sym V kJ) x y) T) := iff_T (qandI (q13_15 x) (q13_15 y))
theorem nullJ_val (hS : Low false S) (x y : V .ind) : QThm S (iff ((Λ̇ₖ : Sym V kJ) x y) Fm) := iff_neg' (rel_val (A := 𝐕̇ₖ) (ψ := fun _ _ => T (V := V)) allJ_val (rep2_T hS) x y)
theorem is_allJ (hS : Low false S) (A : Sym V kJ) : QThm S (iff (A =ₖ 𝐕̇ₖ) (.all fun x : V .ind => .all fun y : V .ind => A x y)) :=
  have l (p v : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (v x y) T) (iff (fiff2 p v) (.all fun x => .all fun y => p x y))) := byLogic% 10000
  qiffTrans (relEq_rep_right hS (A : V .ind → V .ind → QF V) (𝐕̇ₖ : Sym V kJ) (rep2_congr _ _ allJ_val (rep2_T hS))) (QThm.mp (q11_11 allJ_val) (l _ _))
theorem is_nullJ (hS : Low false S) (A : Sym V kJ) : QThm S (iff (A =ₖ Λ̇ₖ) (.all fun x : V .ind => .all fun y : V .ind => .neg (A x y))) :=
  have l (p v : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (v x y) Fm) (iff (fiff2 p v) (.all fun x => .all fun y => .neg (p x y)))) := byLogic% 10000
  qiffTrans (relEq_rep_right hS (A : V .ind → V .ind → QF V) (Λ̇ₖ : Sym V kJ) (rep2_congr _ _ (nullJ_val hS)
    (rep2_built hS _ (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))))))) (QThm.mp (q11_11 (nullJ_val hS)) (l _ _))
section
variable (hS : Low false S)
include hS
omit hS in
/-- ✱40·12 `α ∈ κ . ⊃ . p‘κ ⊂ α` -/
theorem pred_40_12 (κ : V (Arg.cls kK).ty) (α : V kK.ty) : QThm S (imp (lK α ∈ₖ lKK κ) (pʻlKK κ ⊂ₖ lK α)) := byNorm%
omit hS in
/-- ✱40·14 `α ∈ κ . x ∈ p‘κ . ⊃ . x ∈ α` -/
theorem pred_40_14 (κ : V (Arg.cls kK).ty) (α : V kK.ty) (x : Sym V kI) : QThm S (imp (QF.and (lK α ∈ₖ lKK κ) (x ∈ₖ pʻlKK κ)) (x ∈ₖ lK α)) :=
  QThm.mp (qsyl (pred_40_12 κ α) (q10_1 (fun x : V .ind => imp (symMem (k := kI) x (pʻlKK κ)) (symMem (k := kI) x (lK α))) x)) (QL.t3_31 _ _ _)
/-- ✱40·2 `κ = Λ . ⊃ . p‘κ = V` -/
theorem pred_40_2 (κ : V (Arg.cls kK).ty) : QThm S (imp (lKK κ =ₖ Λₖ) (pʻlKK κ =ₖ 𝐕ₖ)) := byValues% [noneK hS, is_all hS, mKK] [] 10000
/-- ✱40·21 `κ = Λ . ⊃ . s‘κ = Λ` -/
theorem pred_40_21 (κ : V (Arg.cls kK).ty) : QThm S (imp (lKK κ =ₖ Λₖ) (sʻlKK κ =ₖ Λₖ)) := byValues% [noneK hS, is_null hS, mKK] [] 10000
/-- ✱40·22 `Λ ∈ κ . ⊃ . p‘κ = Λ` -/
theorem pred_40_22 (κ : V (Arg.cls kK).ty) : QThm S (imp (Λₖ ∈ₖ lKK κ) (pʻlKK κ =ₖ Λₖ)) := byFacts% hS
/-- ✱40·221 `V ∈ κ . ⊃ . s‘κ = V` -/
theorem pred_40_221 (κ : V (Arg.cls kK).ty) : QThm S (imp (𝐕ₖ ∈ₖ lKK κ) (sʻlKK κ =ₖ 𝐕ₖ)) := byFacts% hS
omit hS in
/-- ✱41·12 `R ∈ λ . ⊃ . ṗ‘λ ⪽ R` -/
theorem pred_41_12 (lam : V (Arg.cls kJ).ty) (R : V kJ.ty) : QThm S (imp (lJ R ∈ₖ lJJ lam) (ṗʻlJJ lam ⪽ₖ lJ R)) := byNorm%
omit hS in
/-- ✱41·14 `R ∈ λ . x(ṗ‘λ)y . ⊃ . xRy` -/
theorem pred_41_14 (lam : V (Arg.cls kJ).ty) (R : V kJ.ty) (x y : Sym V kI) : QThm S (imp (QF.and (lJ R ∈ₖ lJJ lam) (symHolds x (ṗʻlJJ lam) y)) (symHolds x (lJ R) y)) :=
  QThm.mp (qsyl (pred_41_12 lam R) (q11_1 (fun x y : V .ind => imp (symHolds (k := kI) (l := kI) x (ṗʻlJJ lam) y) (symHolds (k := kI) (l := kI) x (lJ R) y)) x y)) (QL.t3_31 _ _ _)
/-- ✱41·2 `λ = Λ . ⊃ . ṗ‘λ = V̇` -/
theorem pred_41_2 (lam : V (Arg.cls kJ).ty) : QThm S (imp (lJJ lam =ₖ Λₖ) (ṗʻlJJ lam =ₖ 𝐕̇ₖ)) := byValues% [noneJ hS, is_allJ hS, mJJ] [] 10000
/-- ✱41·21 `λ = Λ . ⊃ . ṡ‘λ = Λ̇` -/
theorem pred_41_21 (lam : V (Arg.cls kJ).ty) : QThm S (imp (lJJ lam =ₖ Λₖ) (ṡʻlJJ lam =ₖ Λ̇ₖ)) := byValues% [noneJ hS, is_nullJ hS, mJJ] [] 10000
/-- ✱41·22 `Λ̇ ∈ λ . ⊃ . ṗ‘λ = Λ̇` -/
theorem pred_41_22 (lam : V (Arg.cls kJ).ty) : QThm S (imp (Λ̇ₖ ∈ₖ lJJ lam) (ṗʻlJJ lam =ₖ Λ̇ₖ)) := byFacts% hS
/-- ✱41·221 `V̇ ∈ λ . ⊃ . ṡ‘λ = V̇` -/
theorem pred_41_221 (lam : V (Arg.cls kJ).ty) : QThm S (imp (𝐕̇ₖ ∈ₖ lJJ lam) (ṡʻlJJ lam =ₖ 𝐕̇ₖ)) := byFacts% hS
end
/-! ## ✱40·8 and ✱40·81: here R̆‘‘α has to be given for every member α of κ, which asks for apparent individuals in functions of an individual -/
/-- ✱40·8 `α ∈ κ . ⊃_α . R̆‘‘α ⊂ α : ⊃ . R̆‘‘s‘κ ⊂ s‘κ` -/
theorem individuals_40_8 (hS : ForIndividuals S) (R : V kJ.ty) (κ : V (Arg.cls kK).ty) :
    QThm S (imp (symAll fun α => imp (α ∈ₖ lKK κ) ((lJ R)̆ₖ ʻʻₖ α ⊂ₖ α)) ((lJ R)̆ₖ ʻʻₖ sʻlKK κ ⊂ₖ sʻlKK κ)) := byNorm% hS
/-- ✱40·81 `α ∈ κ . ⊃_α . R̆‘‘α ⊂ α : ⊃ . R̆‘‘p‘κ ⊂ p‘κ` -/
theorem individuals_40_81 (hS : ForIndividuals S) (R : V kJ.ty) (κ : V (Arg.cls kK).ty) :
    QThm S (imp (symAll fun α => imp (α ∈ₖ lKK κ) ((lJ R)̆ₖ ʻʻₖ α ⊂ₖ α)) ((lJ R)̆ₖ ʻʻₖ pʻlKK κ ⊂ₖ pʻlKK κ)) := byNorm% hS
theorem pred_40_8 (hS : Presupposes .individuals S) (R : V kJ.ty) (κ : V (Arg.cls kK).ty) :
    QThm S (imp (symAll fun α => imp (α ∈ₖ lKK κ) ((lJ R)̆ₖ ʻʻₖ α ⊂ₖ α)) ((lJ R)̆ₖ ʻʻₖ sʻlKK κ ⊂ₖ sʻlKK κ)) := individuals_40_8 hS.forIndividuals R κ
theorem pred_40_81 (hS : Presupposes .individuals S) (R : V kJ.ty) (κ : V (Arg.cls kK).ty) :
    QThm S (imp (symAll fun α => imp (α ∈ₖ lKK κ) ((lJ R)̆ₖ ʻʻₖ α ⊂ₖ α)) ((lJ R)̆ₖ ʻʻₖ pʻlKK κ ⊂ₖ pʻlKK κ)) := individuals_40_81 hS.forIndividuals R κ
end WithoutRed
end PM
