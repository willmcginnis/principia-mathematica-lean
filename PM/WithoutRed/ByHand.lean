import PM.WithoutRed.Given
import PM.WithoutRed.Supplied
/-!
  Laws of ✱31 to ✱37 for predicative letters, proved by hand (docs/REDUCIBILITY_MAP_RELATIONS.md). For these the program of
  PM/WithoutRed/Spare.lean and that of PM/WithoutRed/Tableau.lean find no proof within their limits.

  Where matrices are granted: ✱31·51·52, since for each predicative relation there is its converse; ✱32·25·251, since
  both sides say that the relation sg (or gs) is given and that A has the values by which it is defined; ✱34·42 and ✱35·71, since the relation described in the premiss is
  that of the conclusion. Where apparent variables for individuals are granted besides in functions of individuals: ✱37·12.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b c d : Ty}

/-! ## Where matrices are granted -/
/-- a relation of a relation A, itself of a class to an individual, to a relation: such as sg. It is given, and its definition holds. -/
theorem holdsAR_iff (Ψ : ((V a → QF V) → V b → QF V) → (V c → V d → QF V) → QF V) (χ : V (Ty.pred2 (Ty.pred1 a) b)) (R : V c → V d → QF V) :
    QThm S (iff (relARHolds (relCIApp χ) Ψ R) (QF.and (relAR Ψ fun _ => T) (rel R fun θ => Ψ (relCIApp χ) (pf2 θ)))) := byLogic% 100000
/-- For each predicative relation there is its converse. -/
theorem conv_given (hS : Low false S) (a b : Ty) :
    QThm S (.all fun Q : V (Ty.pred2 b a) => ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.app2 Q y x) (.app2 P x y)) :=
  q10_11 fun Q => rep2_built hS (fun x y => .app2 Q y x) (.swap Q)
theorem rel_conv (F : V (Ty.pred1 (Ty.pred2 b a))) (P : V (Ty.pred2 a b)) :
    QThm S (iff (rel (pf2 P)̆ fun φ => .app1 F φ) (rel (fun y x => .app2 P x y) fun φ => .app1 F φ)) :=
  rel_congr (fun y x => (spared% q21_3 pred bare) P x y) fun _ => iff_refl' _
/-- ✱31·51 `(P) . fP̆ . ≡ . (P) . fP` -/
theorem pred_31_51 (hS : Low false S) (F : V (Ty.pred1 (Ty.pred2 b a))) :
    QThm S (iff (relAll fun P : V a → V b → QF V => rel P̆ fun φ => .app1 F φ) (relAll fun P => rel P fun φ => .app1 F φ)) :=
  have l : QThm S (imp (.all fun Q : V (Ty.pred2 b a) => ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.app2 Q y x) (.app2 P x y))
      (imp (.all fun Q : V (Ty.pred2 a b) => ex fun P : V (Ty.pred2 b a) => .all fun x => .all fun y => iff (.app2 Q y x) (.app2 P x y))
        (iff (.all fun P : V (Ty.pred2 a b) => rel (fun y x => .app2 P x y) fun φ => .app1 F φ) (.all fun P : V (Ty.pred2 b a) => rel (pf2 P) fun φ => .app1 F φ)))) :=
    byLogic% 100000
  qiffTrans (iff_all' _ _ fun P => rel_conv F P) (QThm.mp (conv_given hS b a) (QThm.mp (conv_given hS a b) l))
/-- ✱31·52 `(∃P) . fP̆ . ≡ . (∃P) . fP` -/
theorem pred_31_52 (hS : Low false S) (F : V (Ty.pred1 (Ty.pred2 b a))) :
    QThm S (iff (relEx fun P : V a → V b → QF V => rel P̆ fun φ => .app1 F φ) (relEx fun P => rel P fun φ => .app1 F φ)) :=
  have l : QThm S (imp (.all fun Q : V (Ty.pred2 b a) => ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.app2 Q y x) (.app2 P x y))
      (imp (.all fun Q : V (Ty.pred2 a b) => ex fun P : V (Ty.pred2 b a) => .all fun x => .all fun y => iff (.app2 Q y x) (.app2 P x y))
        (iff (ex fun P : V (Ty.pred2 a b) => rel (fun y x => .app2 P x y) fun φ => .app1 F φ) (ex fun P : V (Ty.pred2 b a) => rel (pf2 P) fun φ => .app1 F φ)))) :=
    byLogic% 100000
  qiffTrans (q10_11_281 fun P => rel_conv F P) (QThm.mp (conv_given hS b a) (QThm.mp (conv_given hS a b) l))
/-- the values of a relation of a class to an individual -/
abbrev val (W : V (Ty.pred2 (Ty.pred1 a) b)) (α : V (Ty.pred1 a)) (y : V b) : QF V := relCIApp W (pf α) y
/-- Identity with such a relation, that being a letter: formal equivalence -/
theorem eqCI_letter (hS : Low false S) (W : V (Ty.pred2 (Ty.pred1 a) b)) (Y : (V a → QF V) → V b → QF V) :
    QThm S (iff (relCIEq (relCIApp W) Y) (.all fun α => .all fun y => iff (val W α y) (Y (pf α) y))) :=
  mixEq2 val (val W) (fun θ y => Y (pf θ) y) (fun K K' θ y =>
    have h (E : QF V) : QThm S (imp (imp E (.all fun χ => iff (.app2 K χ y) (.app2 K' χ y))) (imp E (iff (val K θ y) (val K' θ y)))) := byLogic% 1000
    QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app2 f χ y) (rep1_built hS _ (.arg2 χ y)) K K')
      (mono_rep_neg (fun f => .app2 f χ y) (rep1_built hS _ (.neg (.arg2 χ y))) K K')) (h _)) (given2 val W)
/-- `AΨR . ≡ . A = Ψ‘R` for a relation Ψ of a relation A to R that says that A has the values N(R, α, y), such as sg and gs. Ψ need not be
    given: if it is not, both sides are false. -/
theorem holds_desc_AR (hS : Low false S) (Ψ : ((V a → QF V) → V b → QF V) → (V c → V d → QF V) → QF V)
    (N : V (Ty.pred2 c d) → V (Ty.pred1 a) → V b → QF V)
    (hN : ∀ χ θ, QThm S (iff (Ψ (relCIApp χ) (pf2 θ)) (.all fun α => .all fun y => iff (val χ α y) (N θ α y))))
    (hx : ∀ θ θ', QThm S (imp (fiff2 (pf2 θ) (pf2 θ')) (.all fun α => .all fun y => iff (N θ α y) (N θ' α y))))
    (R : V (Ty.pred2 c d)) (W : V (Ty.pred2 (Ty.pred1 a) b)) : QThm S (iff (relARHolds (relCIApp W) Ψ (pf2 R))
      (descCI (relDescFunAR Ψ (pf2 R)) fun T => relCIEq (relCIApp W) T)) :=
  let g : QF V := relAR Ψ fun _ => T
  have h1 (χ : V (Ty.pred2 (Ty.pred1 a) b)) : QThm S (iff (rel (pf2 R) fun θ => Ψ (relCIApp χ) (pf2 θ)) (.all fun α => .all fun y => iff (val χ α y) (N R α y))) :=
    have l (v : V (Ty.pred1 a) → V b → QF V) (B : V (Ty.pred2 c d) → QF V) : QThm S (imp (.all fun θ => iff (B θ) (.all fun α => .all fun y => iff (v α y) (N θ α y)))
        (imp (.all fun θ => imp (fiff2 (pf2 θ) (pf2 R)) (.all fun α => .all fun y => iff (N θ α y) (N R α y)))
          (iff (rel (pf2 R) B) (.all fun α => .all fun y => iff (v α y) (N R α y))))) := byLogic% 100000
    QThm.mp (q10_11 fun θ => hx θ R) (QThm.mp (q10_11 fun θ => hN χ θ) (l (val χ) _))
  have h2 (χ : V (Ty.pred2 (Ty.pred1 a) b)) : QThm S (iff (relARHolds (relCIApp χ) Ψ (pf2 R)) (QF.and g (.all fun α => .all fun y => iff (val χ α y) (N R α y)))) :=
    qiffTrans (holdsAR_iff Ψ χ (pf2 R)) (qandIffCongr (iff_refl' _) (h1 χ))
  have l (v : V (Ty.pred2 (Ty.pred1 a) b) → V (Ty.pred1 a) → V b → QF V) (m : V (Ty.pred1 a) → V b → QF V) (g : QF V) : QThm S (iff
      (QF.and g (.all fun α => .all fun y => iff (v W α y) (m α y)))
      (ex fun θ => QF.and (.all fun χ => iff (QF.and g (.all fun α => .all fun y => iff (v χ α y) (m α y))) (.all fun α => .all fun y => iff (v χ α y) (v θ α y)))
        (.all fun α => .all fun y => iff (v W α y) (v θ α y)))) := byLogic% 100000
  qiffTrans (h2 W) (qiffTrans (l val (N R) g) (qiffSymm (q10_11_281 fun θ => qandIffCongr
    (iff_all' _ _ fun χ => qiffIffCongr (h2 χ) (eqCI_letter hS χ (relCIApp θ))) (eqCI_letter hS W (relCIApp θ)))))
/-- ✱32·25 `A sg R . ≡ . A = sg‘R` -/
theorem pred_32_25 (hS : Low false S) (W : V (Ty.pred2 (Ty.pred1 a) b)) (R : V (Ty.pred2 a b)) :
    QThm S (iff (relARHolds (relCIApp W) sg (pf2 R)) (descCI (sg ʻ pf2 R) fun T => relCIEq (relCIApp W) T)) :=
  holds_desc_AR hS sg (fun θ α y => .all fun x => iff (.app1 α x) (.app2 θ x y))
    (fun χ θ => qiffTrans (eqCI_letter hS χ (pf2 θ)⃗) (iff_all' _ _ fun α => iff_all' _ _ fun y => iff_right_congr
      (qiffTrans (clsEq_rep hS (pf α) _ (rep1_var α)) (iff_all' _ _ fun x => iff_right_congr ((spared% q21_3 pred bare) θ x y)))))
    (fun _ _ => byLogic% 10000) R W
/-- ✱32·251 `A gs R . ≡ . A = gs‘R` -/
theorem pred_32_251 (hS : Low false S) (W : V (Ty.pred2 (Ty.pred1 b) a)) (R : V (Ty.pred2 a b)) :
    QThm S (iff (relARHolds (relCIApp W) gs (pf2 R)) (descCI (gs ʻ pf2 R) fun T => relCIEq (relCIApp W) T)) :=
  holds_desc_AR hS gs (fun θ α x => .all fun y => iff (.app1 α y) (.app2 θ x y))
    (fun χ θ => qiffTrans (eqCI_letter hS χ (pf2 θ)⃖) (iff_all' _ _ fun α => iff_all' _ _ fun x => iff_right_congr
      (qiffTrans (clsEq_rep hS (pf α) _ (rep1_var α)) (iff_all' _ _ fun y => iff_right_congr ((spared% q21_3 pred bare) θ x y)))))
    (fun _ _ => byLogic% 10000) R W
/-! ### Descriptions of a value of any type -/
/-- `ident_laws` at any type -/
abbrev LawsAt (E : V a → V a → QF V) : QF V :=
  QF.and (.all fun u => E u u) (.all fun y => .all fun c => .all fun u => imp (E y c) (iff (E u c) (E u y)))
theorem ident_laws_at (hS : Low false S) (a : Ty) : QThm S (LawsAt fun u v : V a => ident u v) :=
  have h1 (y c : V a) : QThm S (imp (ident y c) (ident c y)) := q10_11_21 fun φ => mono_rep_neg (fun x => .app1 φ x) (rep1_built hS _ (.neg (.app1 φ))) y c
  have h2 (y c u : V a) : QThm S (imp (imp (ident y c) (ident c y)) (imp (ident y c) (iff (ident u c) (ident u y)))) := byLogic% 1000
  qandI (q10_11 fun u => q13_15 u) (q10_11 fun y => q10_11 fun c => q10_11 fun u => QThm.mp (h1 y c) (h2 y c u))
theorem letter_iff (R : V (Ty.pred2 a b)) (x : V a) (y : V b) : QThm S (iff (relHolds x (pf2 R) y) (.app2 R x y)) := (spared% q21_3 pred bare) R x y
/-- `R‘z = P‘Q‘z`, written out -/
theorem desc_same (R : V (Ty.pred2 a c)) (P : V (Ty.pred2 a b)) (Q : V (Ty.pred2 b c)) (z : V c) :
    QThm S (iff (desc2 (pf2 R ʻ z) (pf2 P ʻ pf2 Q ʻ z) fun u v => ident u v)
      (ex fun u => QF.and (.all fun x => iff (.app2 R x z) (ident x u)) (ex fun v => QF.and
        (.all fun x => iff (ex fun w => QF.and (.all fun u => iff (.app2 Q u z) (ident u w)) (.app2 P x w)) (ident x v)) (ident u v)))) :=
  q10_11_281 fun _ => qandIffCongr (iff_all' _ _ fun x => qiffIffCongr (letter_iff R x z) (iff_refl' _)) (q10_11_281 fun _ => qandIffCongr
    (iff_all' _ _ fun x => qiffIffCongr (q10_11_281 fun w => qandIffCongr (iff_all' _ _ fun u => qiffIffCongr (letter_iff Q u z) (iff_refl' _)) (letter_iff P x w))
      (iff_refl' _)) (iff_refl' _))
/-- ✱34·42 `(z) . R‘z = P‘Q‘z . ⊃ . R = P | Q` -/
theorem pred_34_42 (hS : Low false S) (R : V (Ty.pred2 a c)) (P : V (Ty.pred2 a b)) (Q : V (Ty.pred2 b c)) :
    QThm S (imp (.all fun z => desc2 (pf2 R ʻ z) (pf2 P ʻ pf2 Q ʻ z) fun u v => ident u v) (relEq (pf2 R) (pf2 P ❘ pf2 Q))) :=
  have k (E : V a → V a → QF V) (F : V b → V b → QF V) : QThm S (imp (LawsAt E) (imp (LawsAt F) (imp
      (.all fun z => ex fun u => QF.and (.all fun x => iff (.app2 R x z) (E x u)) (ex fun v => QF.and
        (.all fun x => iff (ex fun w => QF.and (.all fun u => iff (.app2 Q u z) (F u w)) (.app2 P x w)) (E x v)) (E u v)))
      (.all fun x => .all fun z => iff (.app2 R x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z)))))) := byLogic% 100000
  qsyl (qiffMp (iff_all' _ _ fun z => desc_same R P Q z)) (qsyl (QThm.mp (ident_laws_at hS b) (QThm.mp (ident_laws_at hS a) (k _ _)))
    (qiffMpr (qiffTrans (relEq_rep hS (pf2 R) _ (rep2_var R)) (iff_all' _ _ fun x => iff_all' _ _ fun z => iff_right_congr
      (q10_11_281 fun y => qandIffCongr (letter_iff P x y) (letter_iff Q y z))))))
/-- ✱35·71 `y ∈ β . ⊃_y . R‘y = S‘y : ⊃ . R ↾ β = S ↾ β` -/
theorem pred_35_71 (hS : Low false S) (R T : V (Ty.pred2 a b)) (β : V (Ty.pred1 b)) :
    QThm S (imp (fimp (fun y => y ∈ pf β) fun y => desc2 (pf2 R ʻ y) (pf2 T ʻ y) fun u v => ident u v) (relEq (pf2 R ↾ pf β) (pf2 T ↾ pf β))) :=
  have k (E : V a → V a → QF V) : QThm S (imp (LawsAt E) (imp (.all fun y => imp (.app1 β y)
      (ex fun u => QF.and (.all fun x => iff (.app2 R x y) (E x u)) (ex fun v => QF.and (.all fun x => iff (.app2 T x y) (E x v)) (E u v))))
      (.all fun x => .all fun y => iff (QF.and (.app2 R x y) (.app1 β y)) (QF.and (.app2 T x y) (.app1 β y))))) := byLogic% 100000
  have e (R : V (Ty.pred2 a b)) (x : V a) (y : V b) : QThm S (iff ((pf2 R ↾ pf β) x y) (QF.and (.app2 R x y) (.app1 β y))) :=
    qandIffCongr (letter_iff R x y) ((spared% q20_3 pred bare) β y)
  qsyl (qiffMp (iff_all' _ _ fun y => qimpIffCongr ((spared% q20_3 pred bare) β y) (q10_11_281 fun _ => qandIffCongr
      (iff_all' _ _ fun x => qiffIffCongr (letter_iff R x y) (iff_refl' _)) (q10_11_281 fun _ => qandIffCongr
        (iff_all' _ _ fun x => qiffIffCongr (letter_iff T x y) (iff_refl' _)) (iff_refl' _)))))
    (qsyl (QThm.mp (ident_laws_at hS a) (k _)) (qiffMpr (qiffTrans (relEq_rep hS _ _ (rep2_congr _ _ (e R)
      (rep2_built hS _ (.neg (.or (.neg (.app2 R)) (.neg (.snd β))))))) (iff_all' _ _ fun x => iff_all' _ _ fun y => qiffIffCongr (e R x y) (e T x y)))))
/-! ## Where apparent variables for individuals are granted in functions of individuals: the classes R‘‘β are given, R_∈ need not be -/
/-- `mixEq2` with the second of the two relations given, by the function θ -/
theorem mixEq2_right {τ σ ρ : Ty} (EL : V τ → V σ → V ρ → QF V) (Ψ : V σ → V ρ → QF V) (θ : V τ)
    (mono : ∀ φ θ χ ζ, QThm S (imp (ident φ θ) (iff (EL φ χ ζ) (EL θ χ ζ)))) :
    QThm S (iff (ex fun φ => QF.and (.all fun χ => .all fun ζ => iff (Ψ χ ζ) (EL φ χ ζ))
      (ex fun θ' => QF.and (.all fun χ => .all fun ζ => iff (EL θ χ ζ) (EL θ' χ ζ)) (ident φ θ'))) (fiff2 Ψ (EL θ))) :=
  have l (E : V τ → V τ → QF V) : QThm S (imp (.all fun φ => E φ φ) (imp (.all fun φ => .all fun θ => .all fun χ => .all fun ζ => imp (E φ θ) (iff (EL φ χ ζ) (EL θ χ ζ)))
      (iff (ex fun φ => QF.and (.all fun χ => .all fun ζ => iff (Ψ χ ζ) (EL φ χ ζ))
        (ex fun θ' => QF.and (.all fun χ => .all fun ζ => iff (EL θ χ ζ) (EL θ' χ ζ)) (E φ θ'))) (fiff2 Ψ (EL θ))))) := byLogic% 100000
  QThm.mp (q10_11 fun φ => q10_11 fun θ => q11_11 fun χ ζ => mono φ θ χ ζ) (QThm.mp (q10_11 fun φ => q13_15 φ) (l fun φ θ => ident φ θ))
/-- ✱37·12 `(β) . R‘‘β = Q‘β . ≡ . R_∈ = Q`. Each side makes R_∈ given, by Q. Of the class R‘‘β it is asked only that it be given for every β. -/
theorem images_37_12 (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (hr' : ∀ β : V (Ty.pred1 .ind), Rep1 S fun x => ex fun y => QF.and (.app1 β y) (.app2 R x y))
    (Q : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) : QThm S (iff (clsAll fun β => descCls (relCCApp Q ʻ β) fun γ => clsEq (pf2 R ʻʻ β) γ) (relCCEq (pf2 R)₍∈₎ (relCCApp Q))) :=
  let W (χ β : V (Ty.pred1 .ind)) : QF V := relCCApp Q (pf χ) (pf β)
  have at_ (β : V (Ty.pred1 .ind)) (x : V .ind) : QThm S (iff ((pf2 R ʻʻ pf β) x) (ex fun y => QF.and (.app1 β y) (.app2 R x y))) :=
    q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (holds_letter R x y)
  have hr (β : V (Ty.pred1 .ind)) : Rep1 S (pf2 R ʻʻ pf β) := rep1_congr _ _ (at_ β) (hr' β)
  have im (β γ : V (Ty.pred1 .ind)) : QThm S (iff (clsEq (pf2 R ʻʻ pf β) (pf γ)) (fiff (fun x => ex fun y => QF.and (.app1 β y) (.app2 R x y)) (pf γ))) :=
    qiffTrans (clsEq_rep hS _ _ (hr β)) (iff_all' _ _ fun x => qiffIffCongr (at_ β x) (iff_refl' _))
  have e1 (β : V (Ty.pred1 .ind)) : QThm S (iff (descCls (relCCApp Q ʻ pf β) fun γ => clsEq (pf2 R ʻʻ pf β) γ) (.all fun χ => iff (Img (letter R) χ β) (W χ β))) :=
    have l (q : V (Ty.pred1 .ind) → QF V) : QThm S (imp (ex fun γ : V (Ty.pred1 .ind) => fiff (fun x => ex fun y => QF.and (.app1 β y) (.app2 R x y)) (pf γ))
        (iff (ex fun γ => QF.and (.all fun χ => iff (q χ) (fiff (pf χ) (pf γ))) (fiff (fun x => ex fun y => QF.and (.app1 β y) (.app2 R x y)) (pf γ)))
          (.all fun χ => iff (Img (letter R) χ β) (q χ)))) := byLogic% 100000
    qiffTrans (q10_11_281 fun γ => qandIffCongr (iff_all' _ _ fun χ => qiffIffCongr (holdsCCApp Q χ β) (clsEq_rep hS (pf χ) (pf γ) (rep1_var χ))) (im β γ))
      (QThm.mp (hr' β) (l fun χ => W χ β))
  have e2 : QThm S (iff (relCCEq (pf2 R)₍∈₎ (relCCApp Q)) (.all fun α => .all fun β => iff (Img (letter R) α β) (W α β))) :=
    qiffTrans (mixEq2_right (fun K α β => relCCApp K (pf α) (pf β)) (fun α β => (pf2 R)₍∈₎ (pf α) (pf β)) Q fun K K' _ _ =>
        have h : QThm S (imp (ident K K') (.all fun χ => .all fun ζ => iff (.app2 K χ ζ) (.app2 K' χ ζ))) := q10_11_21 fun χ => q10_11_21 fun ζ =>
          iff_of_imp (mono_rep (fun f => .app2 f χ ζ) (rep1_built hS _ (.arg2 χ ζ)) K K')
            (mono_rep_neg (fun f => .app2 f χ ζ) (rep1_built hS _ (.neg (.arg2 χ ζ))) K K')
        qsyl h (byLogic% 100000))
      (iff_all' _ _ fun α => iff_all' _ _ fun β => qiffIffCongr (eps_iff (holds_letter R) hS α β) (iff_refl' _))
  have sw (A : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) : QThm S (iff (.all fun β => .all fun χ => A χ β) (.all fun α => .all fun β => A α β)) := byLogic% 1000
  qiffTrans (iff_all' _ _ e1) (qiffTrans (sw fun χ β => iff (Img (letter R) χ β) (W χ β)) (qiffSymm e2))
theorem individuals_37_12 (hS : ForIndividuals S) (R : V (Ty.pred2 .ind .ind)) (Q : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) :
    QThm S (iff (clsAll fun β => descCls (relCCApp Q ʻ β) fun γ => clsEq (pf2 R ʻʻ β) γ) (relCCEq (pf2 R)₍∈₎ (relCCApp Q))) := images_37_12 hS.low R (fun _ => given% hS) Q
end WithoutRed
end PM
