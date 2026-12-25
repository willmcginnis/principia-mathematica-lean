import PM.WithoutRed.HoldsStar43
/-!
  ✱43·3 to ✱43·312, ✱43·41 and ✱43·411 for predicative letters and relations between individuals: theorems on the third reading of "predicative", without the axioms of
  reducibility (docs/REDUCIBILITY_MAP_RELATIONS.md). Here formulas with apparent variables for relations or classes are admitted to comprehension, and so the condition
  is `Presupposes .presupposed`.

  ᗡ‘R| is a class of relations. That κ = ᗡ‘W is a function of κ and W, a class of relations and a relation between relations, and both presuppose the relations between
  individuals. `is_whole`: ᗡ‘R| and C‘R| are the class of all of these. D‘‘λ is a class of classes: see `rep_beside`.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-! ## ᗡ‘T and C‘T for a relation T between relations: classes of relations

  `sJJ κ χ` says that two classes of relations have the same members, among letters. -/
abbrev sJJ (κ χ : V (Arg.cls kJ).ty) : QF V := .all fun θ => iff (lJJ κ (lJ θ)) (lJJ χ (lJ θ))
abbrev lRR (W : V (Arg.rel kJ kJ).ty) : Sym V (.rel kJ kJ) := Arg.app (.rel kJ kJ) W
theorem lJJ_ext (κ : V (Arg.cls kJ).ty) (θ χ : V kJ.ty) : QThm S (imp (sJ χ θ) (iff (lJJ κ (lJ χ)) (lJJ κ (lJ θ)))) := byLogic% 10000
theorem eqJJ_let (hS : Low false S) (κ χ : V (Arg.cls kJ).ty) : QThm S (iff (lJJ κ =ₖ lJJ χ) (sJJ κ χ)) :=
  have m (K K' : V (Arg.cls kJ).ty) (θ : V kJ.ty) (I : QF V) : QThm S (imp (imp I (.all fun χ => iff (.app1 K χ) (.app1 K' χ))) (imp I (iff (lJJ K (lJ θ)) (lJJ K' (lJ θ))))) := byLogic% 10000
  mixEq1 (fun K θ => lJJ K (lJ θ)) (fun θ => lJJ κ (lJ θ)) (fun θ => lJJ χ (lJ θ))
    (fun K K' θ => QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app1 f χ) (rep1_built hS _ (.arg1 χ)) K K') (mono_rep_neg (fun f => .app1 f χ) (rep1_built hS _ (.neg (.arg1 χ))) K K')) (m K K' θ _))
    (given1 (fun K θ => lJJ K (lJ θ)) κ)
/-- two relations between relations with the same values among letters -/
abbrev sRR (W W' : V (Arg.rel kJ kJ).ty) : QF V := .all fun θ => .all fun η => iff (lRR W (lJ θ) (lJ η)) (lRR W' (lJ θ) (lJ η))
theorem hRR (W : V (Arg.rel kJ kJ).ty) (θ η : V kJ.ty) : QThm S (iff (symHolds (lJ θ) (lRR W) (lJ η)) (lRR W (lJ θ) (lJ η))) := byLogic% 10000
/-- κ is all of the relations between individuals. -/
abbrev Whole (κ : V (Arg.cls kJ).ty) : QF V := .all fun θ => lJJ κ (lJ θ)
section
variable (hS : Presupposes .presupposed S) {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f)
include hS h
/-- κ is the class C‘A, for C = ᗡ or C the relation of the field: it is all of the relations, since every Q has f(Q) to it. -/
theorem is_whole (C : Sym V (.rel kJ kJ) → Sym V (.cls kJ)) (B : V (Arg.rel kJ kJ).ty → V kJ.ty → QF V) (hC : ∀ W θ, QThm S (iff (C (lRR W) (lJ θ)) (B W θ)))
    (hB : ∀ W W' θ, QThm S (imp (sRR W W') (iff (B W θ) (B W' θ)))) (r : Rep2 S fun (κ : V (Arg.cls kJ).ty) W => .all fun θ => iff (lJJ κ (lJ θ)) (B W θ))
    (b : ∀ W θ, QThm S (imp (ex fun η => lRR W (lJ η) (lJ θ)) (B W θ))) (κ : V (Arg.cls kJ).ty) :
    QThm S (iff (symHolds (lJJ κ) (fun X Y => X =ₖ C Y : Sym V (.rel (.cls kJ) (.rel kJ kJ))) A) (Whole κ)) :=
  have m (K K' : V (Arg.cls kJ).ty) (θ : V kJ.ty) (I : QF V) : QThm S (imp (imp I (.all fun χ => iff (.app1 K χ) (.app1 K' χ))) (imp I (iff (lJJ K (lJ θ)) (lJJ K' (lJ θ))))) := byLogic% 10000
  have d (κ : V (Arg.cls kJ).ty) (W : V (Arg.rel kJ kJ).ty) : QThm S (iff (lJJ κ =ₖ C (lRR W)) (.all fun θ => iff (lJJ κ (lJ θ)) (B W θ))) :=
    qiffTrans (mixEq1 (fun K θ => lJJ K (lJ θ)) (fun θ => lJJ κ (lJ θ)) (fun θ => C (lRR W) (lJ θ))
      (fun K K' θ => QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app1 f χ) (rep1_built hS.low _ (.arg1 χ)) K K') (mono_rep_neg (fun f => .app1 f χ) (rep1_built hS.low _ (.neg (.arg1 χ))) K K')) (m K K' θ _))
      (given1 (fun K θ => lJJ K (lJ θ)) κ)) (iff_all' _ _ fun θ => iff_right_congr (hC W θ))
  have e2 : QThm S (ex fun W : V (Arg.rel kJ kJ).ty => .all fun θ => .all fun η => iff (A (lJ θ) (lJ η)) (lRR W (lJ θ) (lJ η))) :=
    have l (a : V kJ.ty → V kJ.ty → QF V) (W : V (Arg.rel kJ kJ).ty) : QThm S (imp (.all fun θ => .all fun χ => .all fun η => imp (sJ χ θ) (iff (a χ η) (a θ η))) (imp (.all fun θ => .all fun η => .all fun ζ => imp (sJ ζ η) (iff (a θ ζ) (a θ η)))
        (imp (.all fun θ => .all fun η => iff (a θ η) (.app2 W θ η)) (.all fun θ => .all fun η => iff (a θ η) (lRR W (lJ θ) (lJ η)))))) := byLogic% 100000
    have l' (a a' : V kJ.ty → V kJ.ty → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (a' θ η) (a θ η)) (imp (ex fun W : V (Arg.rel kJ kJ).ty => .all fun θ => .all fun η => iff (a θ η) (lRR W (lJ θ) (lJ η)))
        (ex fun W : V (Arg.rel kJ kJ).ty => .all fun θ => .all fun η => iff (a' θ η) (lRR W (lJ θ) (lJ η))))) := byLogic% 10000
    QThm.mp (QThm.mp h.rep (q10_11_28 fun W => QThm.mp (q10_11 fun θ => q11_11 fun η ζ => is_extR h.cong θ η ζ) (QThm.mp (q10_11 fun θ => q11_11 fun χ η => is_extL f θ χ η) (l (Is f) W))))
      (QThm.mp (q11_11 h.val) (l' _ _))
  have x1 (κ χ : V (Arg.cls kJ).ty) (W : V (Arg.rel kJ kJ).ty) : QThm S (imp (sJJ κ χ) (iff (lJJ κ =ₖ C (lRR W)) (lJJ χ =ₖ C (lRR W)))) :=
    have l (p q c : V kJ.ty → QF V) : QThm S (imp (.all fun θ => iff (p θ) (q θ)) (iff (.all fun θ => iff (p θ) (c θ)) (.all fun θ => iff (q θ) (c θ)))) := byLogic% 10000
    qimpIffTransL (d κ W) (qimpIffTransR (l _ _ _) (qiffSymm (d χ W)))
  have x2 (κ : V (Arg.cls kJ).ty) (W W' : V (Arg.rel kJ kJ).ty) : QThm S (imp (sRR W W') (iff (lJJ κ =ₖ C (lRR W)) (lJJ κ =ₖ C (lRR W')))) :=
    have l (p c c' : V kJ.ty → QF V) : QThm S (imp (.all fun θ => iff (c θ) (c' θ)) (iff (.all fun θ => iff (p θ) (c θ)) (.all fun θ => iff (p θ) (c' θ)))) := byLogic% 10000
    qimpIffTransL (d κ W) (qimpIffTransR (qsyl (q10_11_21 fun θ => hB W W' θ) (l _ _ _)) (qiffSymm (d κ W')))
  have t (χ : V (Arg.cls kJ).ty) (W : V (Arg.rel kJ kJ).ty) : QThm S (imp (sJJ κ χ) (imp (.all fun θ => .all fun η => iff (A (lJ θ) (lJ η)) (lRR W (lJ θ) (lJ η))) (iff (lJJ χ =ₖ C (lRR W)) (Whole κ)))) :=
    have some_ (θ : V kJ.ty) : QThm S (ex fun η => A (lJ η) (lJ θ)) :=
      have l (m : V .ind → V .ind → QF V) : QThm S (imp (ex fun η : V kJ.ty => .all fun x => .all fun z => iff (m x z) (.app2 η x z)) (ex fun η : V kJ.ty => .all fun x => .all fun z => iff (.app2 η x z) (m x z))) := byLogic% 10000
      QThm.mp (QThm.mp (h.each θ) (l _)) (qiffMpr (q10_11_281 fun η => h.val η θ))
    have l (p q c : V kJ.ty → QF V) (a w : V kJ.ty → V kJ.ty → QF V) (D : QF V) : QThm S (imp (iff D (.all fun θ => iff (q θ) (c θ))) (imp (.all fun θ => ex fun η => a η θ) (imp (.all fun θ => imp (ex fun η => w η θ) (c θ))
        (imp (.all fun θ => iff (p θ) (q θ)) (imp (.all fun θ => .all fun η => iff (a θ η) (w θ η)) (iff D (.all p))))))) := byLogic% 100000
    QThm.mp (q10_11 fun θ => b W θ) (QThm.mp (q10_11 some_) (QThm.mp (d χ W) (l _ _ _ _ _ _)))
  holdsOf (fun κ W => lJJ κ =ₖ C (lRR W)) sJJ sRR (sJJ κ) (fun W => .all fun θ => .all fun η => iff (A (lJ θ) (lJ η)) (lRR W (lJ θ) (lJ η))) (Whole κ)
    (fun _ => q10_11 fun _ => iff_refl' _) (fun _ => q11_11 fun _ _ => iff_refl' _) x1 x2 (QThm.mp (q10_11 fun _ => iff_refl' _) (q10_24 (sJJ κ) κ)) e2 (rep2_congr _ _ d r) t
theorem cdom_whole (κ : V (Arg.cls kJ).ty) : QThm S (iff (symHolds (lJJ κ) ᗡₖ A) (Whole κ)) :=
  is_whole hS h symCdomCls (fun W θ => ex fun η => lRR W (lJ η) (lJ θ)) (fun W θ => q10_11_281 fun η => hRR W η θ) (fun _ _ _ => byLogic% 10000) (given% hS) (fun _ _ => QL.t2_08 _) κ
theorem fld_whole (κ : V (Arg.cls kJ).ty) : QThm S (iff (symHolds (lJJ κ) 𝐂ₖ A) (Whole κ)) :=
  is_whole hS h symFldCls (fun W θ => ex fun η => .or (lRR W (lJ θ) (lJ η)) (lRR W (lJ η) (lJ θ))) (fun W θ => q10_11_281 fun η => iff_or' (hRR W θ η) (hRR W η θ))
    (fun W W' θ =>
      have l (w w' : V kJ.ty → V kJ.ty → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (w θ η) (w' θ η)) (iff (ex fun η => .or (w θ η) (w η θ)) (ex fun η => .or (w' θ η) (w' η θ)))) := byLogic% 10000
      l (fun θ η => lRR W (lJ θ) (lJ η)) fun θ η => lRR W' (lJ θ) (lJ η)) (given% hS)
    (fun W θ =>
      have l (w : V kJ.ty → V kJ.ty → QF V) : QThm S (imp (ex fun η => w η θ) (ex fun η => .or (w θ η) (w η θ))) := byLogic% 10000
      l fun θ η => lRR W (lJ θ) (lJ η)) κ
end
/-! ## ✱43·3 to ✱43·312 -/
/-- [ᗡ‘A] . G(ᗡ‘A), or with C, A belonging to an operation -/
theorem desc_whole (hS : Low false S) {Φ : Sym V (.cls kJ) → QF V} (h : ∀ κ, QThm S (iff (Φ (lJJ κ)) (Whole κ))) (G : Sym V (.cls kJ) → QF V) :
    QThm S (iff (symDesc Φ G) (ex fun κ => QF.and (Whole κ) (G (lJJ κ)))) :=
  have l (φ G : V (Arg.cls kJ).ty → QF V) (E : V (Arg.cls kJ).ty → V (Arg.cls kJ).ty → QF V) (c : V (Arg.cls kJ).ty → V kJ.ty → QF V) : QThm S (imp (.all fun κ => iff (φ κ) (.all (c κ)))
      (imp (.all fun κ => .all fun χ => iff (E κ χ) (.all fun θ => iff (c κ θ) (c χ θ)))
        (iff (ex fun κ => QF.and (.all fun χ => iff (φ χ) (E χ κ)) (G κ)) (ex fun κ => QF.and (.all (c κ)) (G κ))))) := byLogic% 100000
  QThm.mp (q11_11 (eqJJ_let hS)) (QThm.mp (q10_11 h) (l _ _ _ fun κ θ => lJJ κ (lJ θ)))
theorem some_whole (hS : Low false S) : QThm S (ex fun κ : V (Arg.cls kJ).ty => Whole κ) := QThm.mp (rep_Ta (S := S) (τ := kJ.ty) hS) (byLogic% 10000)
/-- a relation of individuals to relations, as a letter; P ↾ α is P, if α is all of the relations -/
abbrev lIJ (P : V (Arg.rel kI kJ).ty) : Sym V (.rel kI kJ) := Arg.app (.rel kI kJ) P
theorem lim_whole (P : V (Arg.rel kI kJ).ty) (κ χ : V (Arg.cls kJ).ty) : QThm S (imp (Whole κ) (imp (Whole χ) (QF.and (lIJ P ↾ₖ lJJ κ =ₖ lIJ P ↾ₖ lJJ χ) (lIJ P ↾ₖ lJJ χ =ₖ lIJ P)))) :=
  have a (κ : V (Arg.cls kJ).ty) (x : V .ind) (θ : V kJ.ty) : QThm S (iff ((lIJ P ↾ₖ lJJ κ) x (lJ θ)) (QF.and (lIJ P x (lJ θ)) (lJJ κ (lJ θ)))) :=
    qandIffCongr (show QThm S (iff (symHolds (k := kI) x (lIJ P) (lJ θ)) (lIJ P x (lJ θ))) from byLogic% 10000) (mJJ κ θ)
  have l (p : V .ind → V kJ.ty → QF V) (c d : V kJ.ty → QF V) (m m' : V .ind → V kJ.ty → QF V) (G : V (Arg.rel kI kJ).ty → V .ind → V kJ.ty → QF V) (I : V (Arg.rel kI kJ).ty → V (Arg.rel kI kJ).ty → QF V) :
      QThm S (imp (.all fun x => .all fun θ => iff (m x θ) (QF.and (p x θ) (c θ))) (imp (.all fun x => .all fun θ => iff (m' x θ) (QF.and (p x θ) (d θ)))
        (imp (.all fun x => .all fun θ => iff (p x θ) (G P x θ)) (imp (I P P) (imp (.all c) (imp (.all d) (QF.and
          (ex fun K => QF.and (.all fun x => .all fun θ => iff (m x θ) (G K x θ)) (ex fun K' => QF.and (.all fun x => .all fun θ => iff (m' x θ) (G K' x θ)) (I K K')))
          (ex fun K => QF.and (.all fun x => .all fun θ => iff (m' x θ) (G K x θ)) (ex fun K' => QF.and (.all fun x => .all fun θ => iff (p x θ) (G K' x θ)) (I K K')))))))))) := byLogic% 100000
  QThm.mp (q13_15 P) (QThm.mp (q11_11 fun _ _ => iff_refl' _) (QThm.mp (q11_11 (a χ)) (QThm.mp (q11_11 (a κ)) (l (fun x θ => lIJ P x (lJ θ)) (fun θ => lJJ κ (lJ θ)) (fun θ => lJJ χ (lJ θ)) _ _ (fun K x θ => lIJ K x (lJ θ)) ident))))
section
variable (hS : Presupposes .presupposed S) {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f)
include hS h
theorem in_cdom (P : V kJ.ty) : QThm S (symDesc (ᗡₖ ʻₖ A) fun γ => lJ P ∈ₖ γ) :=
  have l (c : V (Arg.cls kJ).ty → V kJ.ty → QF V) (m : V (Arg.cls kJ).ty → QF V) : QThm S (imp (.all fun κ => iff (m κ) (c κ P)) (imp (ex fun κ => .all (c κ)) (ex fun κ => QF.and (.all (c κ)) (m κ)))) := byLogic% 10000
  QThm.mp (QThm.mp (some_whole hS.low) (QThm.mp (q10_11 fun κ => mJJ κ P) (l (fun κ θ => lJJ κ (lJ θ)) _))) (qiffMpr (desc_whole hS.low (Φ := symFn ᗡₖ A) (cdom_whole hS h) _))
theorem lim_same (P : V (Arg.rel kI kJ).ty) : QThm S (QF.and (symDesc (ᗡₖ ʻₖ A) fun α => symDesc (𝐂ₖ ʻₖ A) fun β => lIJ P ↾ₖ α =ₖ lIJ P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ A) fun β => lIJ P ↾ₖ β =ₖ lIJ P)) :=
  have dc (κ : V (Arg.cls kJ).ty) := desc_whole hS.low (Φ := symFn 𝐂ₖ A) (fld_whole hS h) fun β => lIJ P ↾ₖ lJJ κ =ₖ lIJ P ↾ₖ β
  have l (w : V (Arg.cls kJ).ty → QF V) (a : V (Arg.cls kJ).ty → V (Arg.cls kJ).ty → QF V) (b : V (Arg.cls kJ).ty → QF V) : QThm S (imp (.all fun κ => .all fun χ => imp (w κ) (imp (w χ) (QF.and (a κ χ) (b χ))))
      (imp (ex w) (QF.and (ex fun κ => QF.and (w κ) (ex fun χ => QF.and (w χ) (a κ χ))) (ex fun χ => QF.and (w χ) (b χ))))) := byLogic% 10000
  QThm.mp (QThm.mp (some_whole hS.low) (QThm.mp (q11_11 (lim_whole P)) (l Whole _ _))) (qiffMpr (qandIffCongr
    (qiffTrans (desc_whole hS.low (Φ := symFn ᗡₖ A) (cdom_whole hS h) _) (q10_11_281 fun κ => qandIffCongr (iff_refl' _) (dc κ))) (desc_whole hS.low (Φ := symFn 𝐂ₖ A) (fld_whole hS h) _)))
end
section
variable (hS : Presupposes .presupposed S)
include hS
/-- ✱43·3 `(P) . P ∈ ᗡ‘R|` -/
theorem pred_43_3 (R : V kJ.ty) : QThm S (symAll fun P => symDesc (ᗡₖ ʻₖ symProdL (m := kI) (lJ R)) fun γ => P ∈ₖ γ) := q10_11 fun P => in_cdom hS (acts_L hS.individuals R) P
/-- ✱43·301 `(P) . P ∈ ᗡ‘|R` -/
theorem pred_43_301 (R : V kJ.ty) : QThm S (symAll fun P => symDesc (ᗡₖ ʻₖ symProdR (k := kI) (lJ R)) fun γ => P ∈ₖ γ) := q10_11 fun P => in_cdom hS (acts_R hS.individuals R) P
/-- ✱43·302 `(P) . P ∈ ᗡ‘(R ‖ S)` -/
theorem pred_43_302 (R T : V kJ.ty) : QThm S (symAll fun P => symDesc (ᗡₖ ʻₖ (lJ R ‖ₖ lJ T)) fun γ => P ∈ₖ γ) := q10_11 fun P => in_cdom hS (acts_par hS.individuals R T) P
/-- ✱43·31 `P ↾ ᗡ‘R| = P ↾ C‘R| = P` -/
theorem pred_43_31 (P : V (Arg.rel kI kJ).ty) (R : V kJ.ty) : QThm S (QF.and
    (symDesc (ᗡₖ ʻₖ symProdL (lJ R)) fun α => symDesc (𝐂ₖ ʻₖ symProdL (lJ R)) fun β => lIJ P ↾ₖ α =ₖ lIJ P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ symProdL (lJ R)) fun β => lIJ P ↾ₖ β =ₖ lIJ P)) :=
  lim_same hS (acts_L hS.individuals R) P
/-- ✱43·311 `P ↾ ᗡ‘|R = P ↾ C‘|R = P` -/
theorem pred_43_311 (P : V (Arg.rel kI kJ).ty) (R : V kJ.ty) : QThm S (QF.and
    (symDesc (ᗡₖ ʻₖ symProdR (lJ R)) fun α => symDesc (𝐂ₖ ʻₖ symProdR (lJ R)) fun β => lIJ P ↾ₖ α =ₖ lIJ P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ symProdR (lJ R)) fun β => lIJ P ↾ₖ β =ₖ lIJ P)) :=
  lim_same hS (acts_R hS.individuals R) P
/-- ✱43·312 `P ↾ ᗡ‘(R ‖ S) = P ↾ C‘(R ‖ S) = P` -/
theorem pred_43_312 (P : V (Arg.rel kI kJ).ty) (R T : V kJ.ty) : QThm S (QF.and
    (symDesc (ᗡₖ ʻₖ (lJ R ‖ₖ lJ T)) fun α => symDesc (𝐂ₖ ʻₖ (lJ R ‖ₖ lJ T)) fun β => lIJ P ↾ₖ α =ₖ lIJ P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ (lJ R ‖ₖ lJ T)) fun β => lIJ P ↾ₖ β =ₖ lIJ P)) :=
  lim_same hS (acts_par hS.individuals R T) P
end
/-! ## ✱43·41 and ✱43·411

  D‘‘λ is the class of the α for which (∃T) . T ∈ λ . α = D‘T. The apparent T is a relation, which a class α of individuals does not presuppose. But as a function of α
  and a relation W the formula is granted, and then, W being assigned, it is one of α (`rep_beside`). λ, a class of relations, is not needed for this. -/
/-- What some predicative function of θ and η gives, η being idle, some predicative function of θ gives. -/
theorem rep_beside (hS : Low false S) {a b : Ty} (w : V b) (ho : b.ord ≤ a.ord) {Ψ : V a → QF V} (r : Rep2 S fun (θ : V a) (_ : V b) => Ψ θ) : Rep1 S Ψ :=
  have l (g : V (Ty.pred2 a b)) : QThm S (imp (.all fun θ => .all fun η => iff (Ψ θ) (.app2 g θ η)) (imp (ex fun k : V (Ty.pred1 a) => .all fun θ => iff (.app2 g θ w) (.app1 k θ)) (ex fun k : V (Ty.pred1 a) => .all fun θ => iff (Ψ θ) (.app1 k θ)))) :=
    byLogic% 10000
  QThm.mp r (QThm.mp (q10_11 fun g => QThm.mp (rep1_built hS _ (.left g w ho)) (QThm.mp (l g) (QL.t2_04 _ _ _))) (qiffMp (q10_23 _ _)))
section
variable (hS : Presupposes .presupposed S)
include hS
/-- the θ that are x̂(∃z) . c(T, x, z) for a member T of λ -/
abbrev Doms (lam : V (Arg.cls kJ).ty) (c : V kJ.ty → V .ind → QF V) (θ : V kK.ty) : QF V := ex fun T => QF.and (lJJ lam (lJ T)) (.all fun x => iff (.app1 θ x) (c T x))
omit hS in
theorem doms_ext (lam : V (Arg.cls kJ).ty) (c : V kJ.ty → V .ind → QF V) (θ χ : V kK.ty) : QThm S (imp (sK χ θ) (iff (Doms lam c χ) (Doms lam c θ))) :=
  have l (p : V kJ.ty → QF V) : QThm S (imp (sK χ θ) (iff (ex fun T => QF.and (p T) (.all fun x => iff (.app1 χ x) (c T x))) (ex fun T => QF.and (p T) (.all fun x => iff (.app1 θ x) (c T x))))) := byLogic% 10000
  l _
theorem mem_doms (W : V kJ.ty) (lam : V (Arg.cls kJ).ty) (θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ 𝐃ₖ ʻʻₖ lJJ lam) (Doms lam (fun T x => ex fun y => .app2 T x y) θ)) :=
  mem_valK (A := 𝐃ₖ ʻʻₖ lJJ lam) (Ψ := Doms lam fun T x => ex fun y => .app2 T x y) (fun θ => q10_11_281 fun T => qandIffCongr (mJJ lam T) (is_dom hS.individuals T θ)) (fun θ χ => doms_ext _ _ θ χ)
    (rep_beside hS.low (a := kK.ty) W (Nat.le_refl _) (given% hS)) θ
theorem mem_cdoms (W : V kJ.ty) (lam : V (Arg.cls kJ).ty) (θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ ᗡₖ ʻʻₖ lJJ lam) (Doms lam (fun T y => ex fun x => .app2 T x y) θ)) :=
  mem_valK (A := ᗡₖ ʻʻₖ lJJ lam) (Ψ := Doms lam fun T y => ex fun x => .app2 T x y) (fun θ => q10_11_281 fun T => qandIffCongr (mJJ lam T) (is_cdom hS.individuals T θ)) (fun θ χ => doms_ext _ _ θ χ)
    (rep_beside hS.low (a := kK.ty) W (Nat.le_refl _) (given% hS)) θ
omit hS in
/-- T‘‘λ, T belonging to an operation -/
theorem mem_acts {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (lam : V (Arg.cls kJ).ty) (r : Rep1 S fun U => ex fun T => QF.and (lJJ lam (lJ T)) (Is f U T)) (U : V kJ.ty) :
    QThm S (iff (lJ U ∈ₖ A ʻʻₖ lJJ lam) (ex fun T => QF.and (lJJ lam (lJ T)) (Is f U T))) :=
  have l (p : V kJ.ty → QF V) (q : V kJ.ty → V kJ.ty → QF V) (U U' : V kJ.ty) : QThm S (imp (.all fun T => imp (sJ U' U) (iff (q U' T) (q U T))) (imp (sJ U' U) (iff (ex fun T => QF.and (p T) (q U' T)) (ex fun T => QF.and (p T) (q U T))))) := byLogic% 10000
  mem_valJ (A := A ʻʻₖ lJJ lam) (Ψ := fun U => ex fun T => QF.and (lJJ lam (lJ T)) (Is f U T)) (fun U => q10_11_281 fun T => qandIffCongr (mJJ lam T) (h.holds U T))
    (fun U U' => QThm.mp (q10_11 fun T => is_extL f U U' T) (l _ _ U U')) r U
omit hS in
/-- The two ways of forming the class: the images of the domains, and the domains of the products. n(θ, β) says that θ is the image of β, d that β is the domain of T. -/
theorem doms_first (p : V kJ.ty → QF V) (d : V kJ.ty → V .ind → QF V) (i : (V .ind → QF V) → V .ind → QF V) (c : V kJ.ty → V .ind → QF V) (hd : ∀ T, Rep1 S (d T))
    (hi : ∀ (T : V kJ.ty) (β : V kK.ty), QThm S (imp (.all fun x => iff (.app1 β x) (d T x)) (.all fun x => iff (i (fun x => .app1 β x) x) (c T x)))) (θ : V kK.ty) :
    QThm S (iff (ex fun β : V kK.ty => QF.and (ex fun T => QF.and (p T) (.all fun x => iff (.app1 β x) (d T x))) (.all fun x => iff (.app1 θ x) (i (fun x => .app1 β x) x)))
      (ex fun T => QF.and (p T) (.all fun x => iff (.app1 θ x) (c T x)))) :=
  have l (j : V kK.ty → V .ind → QF V) : QThm S (imp (.all fun T => .all fun β : V kK.ty => imp (.all fun x => iff (.app1 β x) (d T x)) (.all fun x => iff (j β x) (c T x)))
      (imp (.all fun T => ex fun β : V kK.ty => .all fun x => iff (d T x) (.app1 β x))
        (iff (ex fun β : V kK.ty => QF.and (ex fun T => QF.and (p T) (.all fun x => iff (.app1 β x) (d T x))) (.all fun x => iff (.app1 θ x) (j β x))) (ex fun T => QF.and (p T) (.all fun x => iff (.app1 θ x) (c T x)))))) := byLogic% 100000
  QThm.mp (q10_11 hd) (QThm.mp (q11_11 hi) (l _))
omit hS in
theorem doms_second (p : V kJ.ty → QF V) (m : V kJ.ty → V .ind → V .ind → QF V) (e : (V .ind → V .ind → QF V) → V .ind → QF V) (c : V kJ.ty → V .ind → QF V) (hm : ∀ T, Rep2 S (m T))
    (he : ∀ T U : V kJ.ty, QThm S (imp (.all fun x => .all fun z => iff (.app2 U x z) (m T x z)) (.all fun x => iff (e (fun x z => .app2 U x z) x) (c T x)))) (θ : V kK.ty) :
    QThm S (iff (ex fun U : V kJ.ty => QF.and (ex fun T => QF.and (p T) (.all fun x => .all fun z => iff (.app2 U x z) (m T x z))) (.all fun x => iff (.app1 θ x) (e (fun x z => .app2 U x z) x)))
      (ex fun T => QF.and (p T) (.all fun x => iff (.app1 θ x) (c T x)))) :=
  have l (j : V kJ.ty → V .ind → QF V) : QThm S (imp (.all fun T => .all fun U : V kJ.ty => imp (.all fun x => .all fun z => iff (.app2 U x z) (m T x z)) (.all fun x => iff (j U x) (c T x)))
      (imp (.all fun T => ex fun U : V kJ.ty => .all fun x => .all fun z => iff (m T x z) (.app2 U x z))
        (iff (ex fun U : V kJ.ty => QF.and (ex fun T => QF.and (p T) (.all fun x => .all fun z => iff (.app2 U x z) (m T x z))) (.all fun x => iff (.app1 θ x) (j U x))) (ex fun T => QF.and (p T) (.all fun x => iff (.app1 θ x) (c T x)))))) := byLogic% 100000
  QThm.mp (q10_11 hm) (QThm.mp (q11_11 he) (l _))
/-- θ R_∈ β for letters, R being a relation with the values n -/
theorem is_eps {R : Sym V kJ} (n : V .ind → V .ind → QF V) (h : ∀ x y : V .ind, QThm S (iff (symHolds (k := kI) (l := kI) x R y) (n x y))) (hr : Rep2 S fun (θ β : V kK.ty) => .all fun x => iff (.app1 θ x) (ex fun y => QF.and (.app1 β y) (n x y))) (θ β : V kK.ty) :
    QThm S (iff (symHolds (lK θ) (symEps R) (lK β)) (.all fun x => iff (.app1 θ x) (ex fun y => QF.and (.app1 β y) (n x y)))) :=
  rel_valKK (A := symEps R) (Ψ := fun θ β => .all fun x => iff (.app1 θ x) (ex fun y => QF.and (.app1 β y) (n x y)))
    (fun θ β => eq_iff hS.low (mI' θ) (fun x => q10_11_281 fun y => qandIffCongr (mI β y) (h x y)) (rep1_var θ)) (fun _ _ _ => byLogic% 10000) (fun _ _ _ => byLogic% 10000) hr θ β
/-- ✱43·41 `R‘‘‘D‘‘λ = D‘‘R|‘‘λ` -/
theorem pred_43_41 (R : V kJ.ty) (lam : V (Arg.cls kJ).ty) : QThm S (lJ R ʻʻʻₖ 𝐃ₖ ʻʻₖ lJJ lam =ₖ 𝐃ₖ ʻʻₖ symProdL (lJ R) ʻʻₖ lJJ lam) :=
  let c : V kJ.ty → V .ind → QF V := fun T x => ex fun z => ex fun y => QF.and (.app2 R x y) (.app2 T y z)
  eq_any1 sK (fun θ => (lJ R ʻʻʻₖ 𝐃ₖ ʻʻₖ lJJ lam) (lK θ)) (fun θ => (𝐃ₖ ʻʻₖ symProdL (lJ R) ʻʻₖ lJJ lam) (lK θ)) (Doms lam c)
    (fun θ => qiffTrans (q10_11_281 fun β => qandIffCongr (mem_doms hS R lam β) (is_eps hS (vJ R) (hI R) (given% hS) θ β))
      (doms_first _ (fun T x => ex fun y => .app2 T x y) (fun β x => ex fun y => QF.and (β y) (.app2 R x y)) c (fun _ => given% hS) (fun _ _ => byLogic% 10000) θ))
    (fun θ => qiffTrans (q10_11_281 fun U => qandIffCongr (mem_acts (acts_L hS.individuals R) lam (given% hS) U) (is_dom hS.individuals U θ))
      (doms_second _ (fun T => opL (vJ R) (vJ T)) (fun U x => ex fun z => U x z) c (acts_L hS.individuals R).each (fun _ _ => byLogic% 10000) θ))
    sK_refl (fun θ χ => doms_ext _ _ θ χ) (rep_beside hS.low (a := kK.ty) R (Nat.le_refl _) (given% hS))
/-- ✱43·411 `R̆‘‘‘ᗡ‘‘λ = ᗡ‘‘|R‘‘λ` -/
theorem pred_43_411 (R : V kJ.ty) (lam : V (Arg.cls kJ).ty) : QThm S ((lJ R)̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ lJJ lam =ₖ ᗡₖ ʻʻₖ symProdR (lJ R) ʻʻₖ lJJ lam) :=
  let c : V kJ.ty → V .ind → QF V := fun T z => ex fun x => ex fun y => QF.and (.app2 T x y) (.app2 R y z)
  eq_any1 sK (fun θ => ((lJ R)̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ lJJ lam) (lK θ)) (fun θ => (ᗡₖ ʻʻₖ symProdR (lJ R) ʻʻₖ lJJ lam) (lK θ)) (Doms lam c)
    (fun θ => qiffTrans (q10_11_281 fun β => qandIffCongr (mem_cdoms hS R lam β) (is_eps hS (fun z y => .app2 R y z) (conv_rl hS.individuals R) (given% hS) θ β))
      (doms_first _ (fun T y => ex fun x => .app2 T x y) (fun β z => ex fun y => QF.and (β y) (.app2 R y z)) c (fun _ => given% hS) (fun _ _ => byLogic% 10000) θ))
    (fun θ => qiffTrans (q10_11_281 fun U => qandIffCongr (mem_acts (acts_R hS.individuals R) lam (given% hS) U) (is_cdom hS.individuals U θ))
      (doms_second _ (fun T => opR (vJ R) (vJ T)) (fun U z => ex fun x => U x z) c (acts_R hS.individuals R).each (fun _ _ => byLogic% 10000) θ))
    sK_refl (fun θ χ => doms_ext _ _ θ χ) (rep_beside hS.low (a := kK.ty) R (Nat.le_refl _) (given% hS))
end
end WithoutRed
end PM
