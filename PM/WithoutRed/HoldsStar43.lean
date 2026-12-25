import PM.WithoutRed.Operations
/-!
  ✱43 for predicative letters and relations between individuals: the propositions without a sum are theorems on the third reading of "predicative"
  (docs/REDUCIBILITY_MAP_RELATIONS.md), without the axioms of reducibility. `P = R | Q` is `P!(x, z) . ≡_{x,z} . (∃y) . xRy . yQz`, with apparent
  individuals only, and so it is enough that these are granted (`Presupposes .individuals`). ✱43·3 to ✱43·312, ✱43·41 and ✱43·411 are in
  PM/WithoutRed/HoldsStar43Classes.lean.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-- the values of a letter -/
abbrev vJ (R : V kJ.ty) : V .ind → V .ind → QF V := fun x y => .app2 R x y
section
variable (hS : Presupposes .individuals S)
include hS
theorem acts_L (R : V kJ.ty) : Acts S (symProdL (m := kI) (lJ R)) (opL (vJ R)) :=
  Acts.ofFun hS.low (F := symRProd (lJ R)) (fun Q x z => q10_11_281 fun y => qandIffCongr (hI R x y) (hI Q y z)) (cong_L _) (given% hS) fun _ => given% hS
theorem acts_R (R : V kJ.ty) : Acts S (symProdR (k := kI) (lJ R)) (opR (vJ R)) :=
  Acts.ofFun hS.low (F := fun P => symRProd P (lJ R)) (fun Q x z => q10_11_281 fun y => qandIffCongr (hI Q x y) (hI R y z)) (cong_R _) (given% hS) fun _ => given% hS
theorem acts_par (R T : V kJ.ty) : Acts S (lJ R ‖ₖ lJ T) (fun m => opL (vJ R) (opR (vJ T) m)) := (acts_L hS R).comp (acts_R hS T) (given% hS) fun _ => given% hS
omit hS in
theorem prod_let (P Q : V kJ.ty) (x z : V .ind) : QThm S (iff ((lJ P ❘ₖ lJ Q) x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z))) := q10_11_281 fun y => qandIffCongr (hI P x y) (hI Q y z)
theorem prod3 (R Q T : V kJ.ty) (x z : V .ind) : QThm S (iff ((lJ R ❘ₖ lJ Q ❘ₖ lJ T) x z) (ex fun w => QF.and (ex fun y => QF.and (.app2 R x y) (.app2 Q y w)) (.app2 T w z))) :=
  q10_11_281 fun w => qandIffCongr (rel_val (prod_let R Q) (given% hS) x w) (hI T w z)
/-- R | T as a factor: it is given, and has the values (∃y) . xRy . yTz. -/
theorem acts_L2 (R T : V kJ.ty) : Acts S (symProdL (m := kI) (lJ R ❘ₖ lJ T)) (opL (opL (vJ R) (vJ T))) :=
  Acts.ofFun hS.low (F := symRProd (lJ R ❘ₖ lJ T)) (fun Q x z => q10_11_281 fun y => qandIffCongr (rel_val (prod_let R T) (given% hS) x y) (hI Q y z)) (cong_L _) (given% hS) fun _ => given% hS
theorem acts_R2 (R T : V kJ.ty) : Acts S (symProdR (k := kI) (lJ R ❘ₖ lJ T)) (opR (opL (vJ R) (vJ T))) :=
  Acts.ofFun hS.low (F := fun P => symRProd P (lJ R ❘ₖ lJ T)) (fun Q x z => q10_11_281 fun y => qandIffCongr (hI Q x y) (rel_val (prod_let R T) (given% hS) y z)) (cong_R _) (given% hS) fun _ => given% hS
omit hS in
theorem lim_let (Q : V kJ.ty) (α : V kK.ty) (x y : V .ind) : QThm S (iff ((lJ Q ↾ₖ lK α) x y) (QF.and (.app2 Q x y) (.app1 α y))) := qandIffCongr (hI Q x y) (mI α y)
omit hS in
theorem lim_letL (R : V kJ.ty) (β : V kK.ty) (x y : V .ind) : QThm S (iff ((lK β ↿ₖ lJ R) x y) (QF.and (.app1 β x) (.app2 R x y))) := qandIffCongr (mI β x) (hI R x y)
theorem acts_Llim (Q : V kJ.ty) (α : V kK.ty) : Acts S (symProdL (m := kI) (lJ Q ↾ₖ lK α)) (opL fun x y => QF.and (.app2 Q x y) (.app1 α y)) :=
  Acts.ofFun hS.low (F := symRProd (lJ Q ↾ₖ lK α)) (fun P x z => q10_11_281 fun y => qandIffCongr (rel_val (lim_let Q α) (given% hS) x y) (hI P y z)) (cong_L _) (given% hS) fun _ => given% hS
theorem acts_Rlim (R : V kJ.ty) (β : V kK.ty) : Acts S (symProdR (k := kI) (lK β ↿ₖ lJ R)) (opR fun x y => QF.and (.app1 β x) (.app2 R x y)) :=
  Acts.ofFun hS.low (F := fun P => symRProd P (lK β ↿ₖ lJ R)) (fun P x z => q10_11_281 fun y => qandIffCongr (hI P x y) (rel_val (lim_letL R β) (given% hS) y z)) (cong_R _) (given% hS) fun _ => given% hS
/-! ## ✱43·1 to ✱43·122 -/
/-- ✱43·1 `P(R|)Q . ≡ . P = R | Q` -/
theorem pred_43_1 (P R Q : V kJ.ty) : QThm S (iff (symHolds (lJ P) (symProdL (lJ R)) (lJ Q)) (lJ P =ₖ lJ R ❘ₖ lJ Q)) :=
  qiffTrans ((acts_L hS R).holds P Q) (qiffSymm ((acts_L hS R).val P Q))
/-- ✱43·101 `P(|R)Q . ≡ . P = Q | R` -/
theorem pred_43_101 (P R Q : V kJ.ty) : QThm S (iff (symHolds (lJ P) (symProdR (lJ R)) (lJ Q)) (lJ P =ₖ lJ Q ❘ₖ lJ R)) :=
  qiffTrans ((acts_R hS R).holds P Q) (qiffSymm ((acts_R hS R).val P Q))
theorem is_prod3 (P R Q T : V kJ.ty) : QThm S (iff (lJ P =ₖ lJ R ❘ₖ lJ Q ❘ₖ lJ T) (Is (fun m => opL (vJ R) (opR (vJ T) m)) P Q)) :=
  qiffTrans (eq_iff2 hS.low (A := lJ P) (ψ := vJ P) (fun _ _ => iff_refl' _) (prod3 hS R Q T) (rep2_var P)) (byLogic% 10000)
/-- ✱43·102 `P(R ‖ S)Q . ≡ . P = R | Q | S` -/
theorem pred_43_102 (P R T Q : V kJ.ty) : QThm S (iff (symHolds (lJ P) (lJ R ‖ₖ lJ T) (lJ Q)) (lJ P =ₖ lJ R ❘ₖ lJ Q ❘ₖ lJ T)) :=
  qiffTrans ((acts_par hS R T).holds P Q) (qiffSymm (is_prod3 hS P R Q T))
/-- [T‘Q] . T‘Q = X, if X has the values f(Q) -/
theorem fn_eq {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (Q : V kJ.ty) {X : Sym V kJ} (k : ∀ P, QThm S (iff (lJ P =ₖ X) (Is f P Q))) : QThm S (symDesc (symFn A (lJ Q)) fun U => U =ₖ X) :=
  have l (m : V .ind → V .ind → QF V) (G : V kJ.ty → QF V) : QThm S (imp (.all fun θ => iff (G θ) (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)))
      (imp (ex fun θ : V kJ.ty => .all fun x => .all fun z => iff (m x z) (.app2 θ x z)) (ex fun θ : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)) (G θ)))) := byLogic% 10000
  QThm.mp (QThm.mp (h.each Q) (QThm.mp (q10_11 k) (l _ _))) (qiffMpr (h.desc hS.low Q _))
/-- ✱43·11 `R|‘Q = R | Q` -/
theorem pred_43_11 (R Q : V kJ.ty) : QThm S (symDesc (symProdL (lJ R) ʻₖ lJ Q) fun T => T =ₖ lJ R ❘ₖ lJ Q) := fn_eq hS (acts_L hS R) Q fun P => (acts_L hS R).val P Q
/-- ✱43·111 `|R‘Q = Q | R` -/
theorem pred_43_111 (R Q : V kJ.ty) : QThm S (symDesc (symProdR (lJ R) ʻₖ lJ Q) fun T => T =ₖ lJ Q ❘ₖ lJ R) := fn_eq hS (acts_R hS R) Q fun P => (acts_R hS R).val P Q
/-- ✱43·112 `(R ‖ S)‘Q = R | Q | S` -/
theorem pred_43_112 (R T Q : V kJ.ty) : QThm S (symDesc ((lJ R ‖ₖ lJ T) ʻₖ lJ Q) fun U => U =ₖ lJ R ❘ₖ lJ Q ❘ₖ lJ T) := fn_eq hS (acts_par hS R T) Q fun P => is_prod3 hS P R Q T
/-- ✱43·12 `E!R|‘Q` -/
theorem pred_43_12 (R Q : V kJ.ty) : QThm S (symE (symProdL (lJ R) ʻₖ lJ Q)) := (acts_L hS R).exists hS.low Q
/-- ✱43·121 `E!|R‘Q` -/
theorem pred_43_121 (R Q : V kJ.ty) : QThm S (symE (symProdR (lJ R) ʻₖ lJ Q)) := (acts_R hS R).exists hS.low Q
/-- ✱43·122 `E!(R ‖ S)‘Q` -/
theorem pred_43_122 (R T Q : V kJ.ty) : QThm S (symE ((lJ R ‖ₖ lJ T) ʻₖ lJ Q)) := (acts_par hS R T).exists hS.low Q
/-! ## ✱43·2 to ✱43·22: the associative law of | -/
/-- ✱43·2 `(R|) | (S|) = (R | S)|` -/
theorem pred_43_2 (R T : V kJ.ty) : QThm S (symProdL (lJ R) ❘ₖ symProdL (lJ T) =ₖ symProdL (m := kI) (lJ R ❘ₖ lJ T)) :=
  ((acts_L hS R).comp (acts_L hS T) (given% hS) fun _ => given% hS).eq (acts_L2 hS R T) fun _ _ _ => byLogic% 10000
/-- ✱43·201 `(|R) | (|S) = |(S | R)` -/
theorem pred_43_201 (R T : V kJ.ty) : QThm S (symProdR (lJ R) ❘ₖ symProdR (lJ T) =ₖ symProdR (k := kI) (lJ T ❘ₖ lJ R)) :=
  ((acts_R hS R).comp (acts_R hS T) (given% hS) fun _ => given% hS).eq (acts_R2 hS T R) fun _ _ _ => byLogic% 10000
/-- ✱43·202 `(|R) | (S|) = (S|) | (|R) = S ‖ R` -/
theorem pred_43_202 (R T : V kJ.ty) : QThm S (QF.and (symProdR (lJ R) ❘ₖ symProdL (lJ T) =ₖ symProdL (lJ T) ❘ₖ symProdR (lJ R)) (symProdL (lJ T) ❘ₖ symProdR (lJ R) =ₖ lJ T ‖ₖ lJ R)) :=
  qandI (((acts_R hS R).comp (acts_L hS T) (given% hS) fun _ => given% hS).eq (acts_par hS T R) fun _ _ _ => byLogic% 10000) ((acts_par hS T R).eq (acts_par hS T R) fun _ _ _ => iff_refl' _)
/-- ✱43·21 `(P ‖ Q) | (R|) = (P | R) ‖ Q` -/
theorem pred_43_21 (P Q R : V kJ.ty) : QThm S ((lJ P ‖ₖ lJ Q) ❘ₖ symProdL (lJ R) =ₖ (lJ P ❘ₖ lJ R) ‖ₖ lJ Q) :=
  ((acts_par hS P Q).comp (acts_L hS R) (given% hS) fun _ => given% hS).eq ((acts_L2 hS P R).comp (acts_R hS Q) (given% hS) fun _ => given% hS) fun _ _ _ => byLogic% 10000
/-- ✱43·211 `(R|) | (P ‖ Q) = (R | P) ‖ Q` -/
theorem pred_43_211 (R P Q : V kJ.ty) : QThm S (symProdL (lJ R) ❘ₖ (lJ P ‖ₖ lJ Q) =ₖ (lJ R ❘ₖ lJ P) ‖ₖ lJ Q) :=
  ((acts_L hS R).comp (acts_par hS P Q) (given% hS) fun _ => given% hS).eq ((acts_L2 hS R P).comp (acts_R hS Q) (given% hS) fun _ => given% hS) fun _ _ _ => byLogic% 10000
/-- ✱43·212 `(P ‖ Q) | (|R) = P ‖ (R | Q)` -/
theorem pred_43_212 (P Q R : V kJ.ty) : QThm S ((lJ P ‖ₖ lJ Q) ❘ₖ symProdR (lJ R) =ₖ lJ P ‖ₖ (lJ R ❘ₖ lJ Q)) :=
  ((acts_par hS P Q).comp (acts_R hS R) (given% hS) fun _ => given% hS).eq ((acts_L hS P).comp (acts_R2 hS R Q) (given% hS) fun _ => given% hS) fun _ _ _ => byLogic% 10000
/-- ✱43·213 `(|R) | (P ‖ Q) = P ‖ (Q | R)` -/
theorem pred_43_213 (R P Q : V kJ.ty) : QThm S (symProdR (lJ R) ❘ₖ (lJ P ‖ₖ lJ Q) =ₖ lJ P ‖ₖ (lJ Q ❘ₖ lJ R)) :=
  ((acts_R hS R).comp (acts_par hS P Q) (given% hS) fun _ => given% hS).eq ((acts_L hS P).comp (acts_R2 hS Q R) (given% hS) fun _ => given% hS) fun _ _ _ => byLogic% 10000
/-- ✱43·22 `(P ‖ Q) | (R ‖ S) = (P | R) ‖ (S | Q)` -/
theorem pred_43_22 (P Q R T : V kJ.ty) : QThm S ((lJ P ‖ₖ lJ Q) ❘ₖ (lJ R ‖ₖ lJ T) =ₖ (lJ P ❘ₖ lJ R) ‖ₖ (lJ T ❘ₖ lJ Q)) :=
  ((acts_par hS P Q).comp (acts_par hS R T) (given% hS) fun _ => given% hS).eq ((acts_L2 hS P R).comp (acts_R2 hS T Q) (given% hS) fun _ => given% hS) fun _ _ _ => byLogic% 10000
/-! ## ✱43·34 to ✱43·401, ✱43·48 to ✱43·5 -/
/-- ✱43·34 `R|‘R = |R‘R = R²` -/
theorem pred_43_34 (R : V kJ.ty) : QThm S (QF.and (symDesc (symProdL (lJ R) ʻₖ lJ R) fun T => symDesc (symProdR (lJ R) ʻₖ lJ R) fun U => T =ₖ U)
    (symDesc (symProdR (lJ R) ʻₖ lJ R) fun U => U =ₖ lJ R ❘ₖ lJ R)) :=
  qandI (byValues% [(acts_L hS R).desc hS.low R, (acts_R hS R).desc hS.low R, eqJ_let hS.low] [(acts_L hS R).each R] 10000) (fn_eq hS (acts_R hS R) R fun P => (acts_R hS R).val P R)
/-- D‘T‘P, for a T that belongs to an operation: it has the x for which (∃z) . f(P)(x, z). -/
theorem d_domfn {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (P : V kJ.ty) (r : Rep1 S fun x => ex fun z => f (vJ P) x z) (G : Sym V kK → QF V) :
    QThm S (iff (symDesc (symFnVia 𝐃ₖ (fun Q => Q) (A ʻₖ lJ P)) G) (ex fun θ => QF.and (.all fun x => iff (.app1 θ x) (ex fun z => f (vJ P) x z)) (G (lK θ)))) :=
  have l (θ : V kK.ty) (m : V .ind → V .ind → QF V) : QThm S (imp (ex fun M : V kJ.ty => .all fun x => .all fun z => iff (m x z) (.app2 M x z))
      (iff (ex fun M : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 M x z) (m x z)) (.all fun x => iff (.app1 θ x) (ex fun y => .app2 M x y))) (.all fun x => iff (.app1 θ x) (ex fun z => m x z)))) := byLogic% 10000
  desc_val hS.low (Φ := symFnVia 𝐃ₖ (fun Q => Q) (A ʻₖ lJ P)) (m := fun x => ex fun z => f (vJ P) x z)
    (fun θ => qiffTrans (qiffTrans (h.desc hS.low P _) (q10_11_281 fun M => qandIffCongr (iff_refl' _) (is_dom hS M θ))) (QThm.mp (h.each P) (l θ _))) r G
theorem d_cdomfn {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (P : V kJ.ty) (r : Rep1 S fun z => ex fun x => f (vJ P) x z) (G : Sym V kK → QF V) :
    QThm S (iff (symDesc (symFnVia ᗡₖ (fun Q => Q) (A ʻₖ lJ P)) G) (ex fun θ => QF.and (.all fun z => iff (.app1 θ z) (ex fun x => f (vJ P) x z)) (G (lK θ)))) :=
  have l (θ : V kK.ty) (m : V .ind → V .ind → QF V) : QThm S (imp (ex fun M : V kJ.ty => .all fun x => .all fun z => iff (m x z) (.app2 M x z))
      (iff (ex fun M : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 M x z) (m x z)) (.all fun z => iff (.app1 θ z) (ex fun x => .app2 M x z))) (.all fun z => iff (.app1 θ z) (ex fun x => m x z)))) := byLogic% 10000
  desc_val hS.low (Φ := symFnVia ᗡₖ (fun Q => Q) (A ʻₖ lJ P)) (m := fun z => ex fun x => f (vJ P) x z)
    (fun θ => qiffTrans (qiffTrans (h.desc hS.low P _) (q10_11_281 fun M => qandIffCongr (iff_refl' _) (is_cdom hS M θ))) (QThm.mp (h.each P) (l θ _))) r G
theorem img_is (R : V kJ.ty) (α γ : V kK.ty) : QThm S (iff (lJ R ʻʻₖ lK α =ₖ lK γ) (.all fun x => iff (ex fun y => QF.and (.app1 α y) (.app2 R x y)) (.app1 γ x))) :=
  eq_iff hS.low (img_rl R α) (mI' γ) (given% hS)
theorem conv_is (R : V kJ.ty) (α γ : V kK.ty) : QThm S (iff ((lJ R)̆ₖ ʻʻₖ lK α =ₖ lK γ) (.all fun y => iff (ex fun x => QF.and (.app1 α x) (.app2 R x y)) (.app1 γ y))) :=
  eq_iff hS.low (img_conv hS R α) (mI' γ) (given% hS)
/-- ✱43·4 `R‘‘D‘P = D‘R|‘P` -/
theorem pred_43_4 (R P : V kJ.ty) : QThm S (symDesc (𝐃ₖ ʻₖ lJ P) fun α => symDesc (symFnVia 𝐃ₖ (fun Q => Q) (symProdL (lJ R) ʻₖ lJ P)) fun γ => lJ R ʻʻₖ α =ₖ γ) :=
  byValues% [d_dom hS P, d_domfn hS (acts_L hS R) P (given% hS), img_is hS R]
    [(given% hS : Rep1 S fun x => ex fun y => .app2 P x y), (given% hS : Rep1 S fun x => ex fun z => ex fun y => QF.and (.app2 R x y) (.app2 P y z))] 10000
/-- ✱43·401 `R̆‘‘ᗡ‘P = ᗡ‘|R‘P` -/
theorem pred_43_401 (R P : V kJ.ty) : QThm S (symDesc (ᗡₖ ʻₖ lJ P) fun α => symDesc (symFnVia ᗡₖ (fun Q => Q) (symProdR (lJ R) ʻₖ lJ P)) fun γ => (lJ R)̆ₖ ʻʻₖ α =ₖ γ) :=
  byValues% [d_cdom hS P, d_cdomfn hS (acts_R hS R) P (given% hS), conv_is hS R]
    [(given% hS : Rep1 S fun y => ex fun x => .app2 P x y), (given% hS : Rep1 S fun z => ex fun x => ex fun y => QF.and (.app2 P x y) (.app2 R y z))] 10000
/-- If A‘P and B‘P have the same values under H, they are identical under H. -/
theorem fn_same {A B : Sym V (.rel kJ kJ)} {f g : Op V} (h : Acts S A f) (k : Acts S B g) (P : V kJ.ty) {H : QF V} (e : QThm S (imp H (fiff2 (f (vJ P)) (g (vJ P))))) :
    QThm S (imp H (symDesc (symFn A (lJ P)) fun T => symDesc (symFn B (lJ P)) fun U => T =ₖ U)) :=
  have l (H : QF V) (a b : V .ind → V .ind → QF V) : QThm S (imp (ex fun θ : V kJ.ty => .all fun x => .all fun z => iff (a x z) (.app2 θ x z)) (imp (ex fun θ : V kJ.ty => .all fun x => .all fun z => iff (b x z) (.app2 θ x z))
      (imp (imp H (fiff2 a b)) (imp H (ex fun T : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 T x z) (a x z)) (ex fun U : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 U x z) (b x z)) (sJ T U))))))) :=
    byLogic% 100000
  have m (T : V kJ.ty) := qiffTrans (k.desc hS.low P fun U => lJ T =ₖ U) (q10_11_281 fun U => qandIffCongr (iff_refl' _) (eqJ_let hS.low T U))
  qsyl (QThm.mp e (QThm.mp (k.each P) (QThm.mp (h.each P) (l H _ _)))) (qiffMpr (qiffTrans (h.desc hS.low P _) (q10_11_281 fun T => qandIffCongr (iff_refl' _) (m T))))
/-- D‘P ⊂ α and ᗡ‘P ⊂ β -/
theorem dom_in (P : V kJ.ty) (α : V kK.ty) : QThm S (imp (symDesc (𝐃ₖ ʻₖ lJ P) fun γ => γ ⊂ₖ lK α) (.all fun x => .all fun y => imp (.app2 P x y) (.app1 α x))) := byValues% [d_dom hS P, mI] [] 10000
theorem cdom_in (P : V kJ.ty) (β : V kK.ty) : QThm S (imp (symDesc (ᗡₖ ʻₖ lJ P) fun γ => γ ⊂ₖ lK β) (.all fun x => .all fun y => imp (.app2 P x y) (.app1 β y))) := byValues% [d_cdom hS P, mI] [] 10000
/-- ✱43·48 `D‘P ⊂ α . ⊃ . Q|‘P = (Q ↾ α)|‘P` -/
theorem pred_43_48 (Q P : V kJ.ty) (α : V kK.ty) : QThm S (imp (symDesc (𝐃ₖ ʻₖ lJ P) fun γ => γ ⊂ₖ lK α)
    (symDesc (symProdL (lJ Q) ʻₖ lJ P) fun T => symDesc (symProdL (lJ Q ↾ₖ lK α) ʻₖ lJ P) fun U => T =ₖ U)) :=
  fn_same hS (acts_L hS Q) (acts_Llim hS Q α) P (qsyl (dom_in hS P α) (byLogic% 10000))
/-- ✱43·481 `ᗡ‘P ⊂ β . ⊃ . |R‘P = |(β ↿ R)‘P` -/
theorem pred_43_481 (R P : V kJ.ty) (β : V kK.ty) : QThm S (imp (symDesc (ᗡₖ ʻₖ lJ P) fun γ => γ ⊂ₖ lK β)
    (symDesc (symProdR (lJ R) ʻₖ lJ P) fun T => symDesc (symProdR (lK β ↿ₖ lJ R) ʻₖ lJ P) fun U => T =ₖ U)) :=
  fn_same hS (acts_R hS R) (acts_Rlim hS R β) P (qsyl (cdom_in hS P β) (byLogic% 10000))
/-- (Q ↾ α) ‖ (β ↿ R) -/
theorem acts_parlim (Q R : V kJ.ty) (α β : V kK.ty) : Acts S ((lJ Q ↾ₖ lK α) ‖ₖ (lK β ↿ₖ lJ R))
    (fun m => opL (fun x y => QF.and (.app2 Q x y) (.app1 α y)) (opR (fun x y => QF.and (.app1 β x) (.app2 R x y)) m)) := (acts_Llim hS Q α).comp (acts_Rlim hS R β) (given% hS) fun _ => given% hS
/-- ✱43·5 `D‘P ⊂ α . ᗡ‘P ⊂ β . ⊃ . (Q ‖ R)‘P = {(Q ↾ α) ‖ (β ↿ R)}‘P` -/
theorem pred_43_5 (Q R P : V kJ.ty) (α β : V kK.ty) : QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ lJ P) fun γ => γ ⊂ₖ lK α) (symDesc (ᗡₖ ʻₖ lJ P) fun γ => γ ⊂ₖ lK β))
    (symDesc ((lJ Q ‖ₖ lJ R) ʻₖ lJ P) fun T => symDesc (((lJ Q ↾ₖ lK α) ‖ₖ (lK β ↿ₖ lJ R)) ʻₖ lJ P) fun U => T =ₖ U)) :=
  have l : QThm S (imp (QF.and (.all fun x => .all fun y => imp (.app2 P x y) (.app1 α x)) (.all fun x => .all fun y => imp (.app2 P x y) (.app1 β y)))
      (fiff2 (opL (vJ Q) (opR (vJ R) (vJ P))) (opL (fun x y => QF.and (.app2 Q x y) (.app1 α y)) (opR (fun x y => QF.and (.app1 β x) (.app2 R x y)) (vJ P))))) := byLogic% 100000
  fn_same hS (acts_par hS Q R) (acts_parlim hS Q R α β) P (qsyl (qandMono (dom_in hS P α) (cdom_in hS P β)) l)
end
end WithoutRed
end PM
