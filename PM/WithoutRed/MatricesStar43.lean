import PM.WithoutRed.FarRelations
/-!
  Propositions of ✱43 that are no theorems when comprehension is granted for matrices only, whatever functions of individuals are granted
  (docs/REDUCIBILITY_MAP_RELATIONS.md). Where the argument may presuppose apparent individuals, or classes and relations of them, they are theorems
  (PM/WithoutRed/HoldsStar43.lean, PM/WithoutRed/HoldsStar43Classes.lean).

  One structure serves for all: the relations of m to m alone are far out, and nothing else is. Let I be identity among individuals. `P = I | Q`, as a
  function of P and Q, is then not in the end the same, for it is true of P and Q if both are the relation of m to m, and false if one is that and
  the other that of m + 1 to m + 1. So by ✱38·01 I| is not given, nor is |I by ✱38·02, and there is no I|‘Q. And I ‖ I, which is (I|) | `(|I)`, is
  the null relation: it holds between no P and Q. If N is the null relation among individuals, N| and |N are given, and N ‖ N holds
  between N and every Q. D, ᗡ and C are given too.

  For ✱43·202 let J be the relation of 2n to 2n + 1 and of 2n + 1 to 2n. Then J| and |J are given, and their product is not.
-/
namespace PM
namespace WithoutRed
open QF
open PStruct (Given Lacks given_app rel_of_given)
open Arg (Sym)
open Far (I K L)
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V))
open Far
include hS
/-- ✱43·1 `P(R|)Q . ≡ . P = R | Q` -/
theorem not_43_1_functions : ¬ ∀ (V : Ty → Type) (P R Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (iff (symHolds (Arg.app L P) (symProdL (Arg.app L R)) (Arg.app L Q)) (Arg.app L P =ₖ Arg.app L R ❘ₖ Arg.app L Q)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 Id2 (symGiven_app _ _))
  lacks_IL.no_rel (((struct W).holds_iff.mp t).mpr ((eq_vals2 fitW (vals_app Id2) id_id).mpr (Is2.refl _)))
/-- ✱43·101 `P(|R)Q . ≡ . P = Q | R` -/
theorem not_43_101_functions : ¬ ∀ (V : Ty → Type) (P R Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (iff (symHolds (Arg.app L P) (symProdR (Arg.app L R)) (Arg.app L Q)) (Arg.app L P =ₖ Arg.app L Q ❘ₖ Arg.app L R)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 Id2 (symGiven_app _ _))
  lacks_IR.no_rel (((struct W).holds_iff.mp t).mpr ((eq_vals2 fitW (vals_app Id2) id_id).mpr (Is2.refl _)))
/-- ✱43·102 `P(R ‖ S)Q . ≡ . P = R | Q | S` -/
theorem not_43_102_functions : ¬ ∀ (V : Ty → Type) (P R T Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (iff (symHolds (Arg.app L P) (Arg.app L R ‖ₖ Arg.app L T) (Arg.app L Q)) (Arg.app L P =ₖ Arg.app L R ❘ₖ Arg.app L Q ❘ₖ Arg.app L T)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 Id2 Id2 (symGiven_app _ _))
  holds_none par_id _ _ (((struct W).holds_iff.mp t).mpr ((eq_vals2 fitW (vals_app Id2) (id_id.comp fitW (vals_app Id2))).mpr (comp_id _).symm))
/-- ✱43·11 `R|‘Q = R | Q` -/
theorem not_43_11_functions : ¬ ∀ (V : Ty → Type) (R Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (symDesc (symProdL (Arg.app L R) ʻₖ Arg.app L Q) fun T => T =ₖ Arg.app L R ❘ₖ Arg.app L Q) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 (symGiven_app _ _))
  no_fn_far fitW lacks_IL t
/-- ✱43·111 `|R‘Q = Q | R` -/
theorem not_43_111_functions : ¬ ∀ (V : Ty → Type) (R Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (symDesc (symProdR (Arg.app L R) ʻₖ Arg.app L Q) fun T => T =ₖ Arg.app L Q ❘ₖ Arg.app L R) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 (symGiven_app _ _))
  no_fn_far fitW lacks_IR t
/-- ✱43·112 `(R ‖ S)‘Q = R | Q | S` -/
theorem not_43_112_functions : ¬ ∀ (V : Ty → Type) (R T Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (symDesc ((Arg.app L R ‖ₖ Arg.app L T) ʻₖ Arg.app L Q) fun U => U =ₖ Arg.app L R ❘ₖ Arg.app L Q ❘ₖ Arg.app L T) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 Id2 (symGiven_app _ _))
  no_desc_far (Φ := (Arg.app L Id2 ‖ₖ Arg.app L Id2) ʻₖ Arg.app L Id2) fitW (fun _ => holds_none par_id _ _) t
/-- ✱43·12 `E!R|‘Q` -/
theorem not_43_12_functions : ¬ ∀ (V : Ty → Type) (R Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (symE (symProdL (Arg.app L R) ʻₖ Arg.app L Q)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 (symGiven_app _ _))
  no_E (Φ := symProdL (m := I) (Arg.app L Id2) ʻₖ Arg.app L Id2) fitW (fun θ => lacks_IL.no_rel (X := Arg.app L θ) (Y := Arg.app L Id2)) t
/-- ✱43·121 `E!|R‘Q` -/
theorem not_43_121_functions : ¬ ∀ (V : Ty → Type) (R Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (symE (symProdR (Arg.app L R) ʻₖ Arg.app L Q)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 (symGiven_app _ _))
  no_E (Φ := symProdR (k := I) (Arg.app L Id2) ʻₖ Arg.app L Id2) fitW (fun _ => lacks_IR.no_rel) t
/-- ✱43·122 `E!(R ‖ S)‘Q` -/
theorem not_43_122_functions : ¬ ∀ (V : Ty → Type) (R T Q : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L Q))), QThm (Sf V) (symE ((Arg.app L R ‖ₖ Arg.app L T) ʻₖ Arg.app L Q)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 Id2 (symGiven_app _ _))
  no_E (Φ := (Arg.app L Id2 ‖ₖ Arg.app L Id2) ʻₖ Arg.app L Id2) fitW (fun _ => holds_none par_id _ _) t
/-- ✱43·2 `(R|) | (S|) = (R | S)|` -/
theorem not_43_2_functions : ¬ ∀ (V : Ty → Type) (R T : V L.ty), QThm (Sf V) (symProdL (Arg.app L R) ❘ₖ symProdL (Arg.app L T) =ₖ symProdL (m := I) (Arg.app L R ❘ₖ Arg.app L T)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2)
  no_eq_right (X := symProdL (m := I) (Arg.app L Id2) ❘ₖ symProdL (Arg.app L Id2)) (Y := symProdL (m := I) (Arg.app L Id2 ❘ₖ Arg.app L Id2)) fitW (lacks_L id_id) t
/-- ✱43·201 `(|R) | (|S) = |(S | R)` -/
theorem not_43_201_functions : ¬ ∀ (V : Ty → Type) (R T : V L.ty), QThm (Sf V) (symProdR (Arg.app L R) ❘ₖ symProdR (Arg.app L T) =ₖ symProdR (k := I) (Arg.app L T ❘ₖ Arg.app L R)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2)
  no_eq_right fitW (lacks_R id_id) t
/-- ✱43·202 `(|R) | (S|) = (S|) | (|R) = S ‖ R` -/
theorem not_43_202_functions : ¬ ∀ (V : Ty → Type) (R T : V L.ty), QThm (Sf V) (QF.and (symProdR (Arg.app L R) ❘ₖ symProdL (Arg.app L T) =ₖ symProdL (Arg.app L T) ❘ₖ symProdR (Arg.app L R)) (symProdL (Arg.app L T) ❘ₖ symProdR (Arg.app L R) =ₖ Arg.app L T ‖ₖ Arg.app L R)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ J2 J2)
  no_eq fitW lacks_JJ ((struct W).holds_and.mp t).1
/-- ✱43·21 `(P ‖ Q) | (R|) = (P | R) ‖ Q` -/
theorem not_43_21_functions : ¬ ∀ (V : Ty → Type) (P Q R : V L.ty), QThm (Sf V) ((Arg.app L P ‖ₖ Arg.app L Q) ❘ₖ symProdL (Arg.app L R) =ₖ (Arg.app L P ❘ₖ Arg.app L R) ‖ₖ Arg.app L Q) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Nu2 Nu2 Id2)
  prod_none (.inr lacks_IL) _ _ ((eq_at fitW t Nu2 Nu2).mpr (par_null ((vals_app Nu2).comp fitW (vals_app Id2)) (vals_app Nu2) (comp_nl (Is2.refl _) _) (Is2.refl _)))
/-- ✱43·211 `(R|) | (P ‖ Q) = (R | P) ‖ Q` -/
theorem not_43_211_functions : ¬ ∀ (V : Ty → Type) (R P Q : V L.ty), QThm (Sf V) (symProdL (Arg.app L R) ❘ₖ (Arg.app L P ‖ₖ Arg.app L Q) =ₖ (Arg.app L R ❘ₖ Arg.app L P) ‖ₖ Arg.app L Q) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Nu2 Nu2)
  prod_none (.inl lacks_IL) _ _ ((eq_at fitW t Nu2 Nu2).mpr (par_null ((vals_app Id2).comp fitW (vals_app Nu2)) (vals_app Nu2) (comp_nr (Is2.refl _) _) (Is2.refl _)))
/-- ✱43·212 `(P ‖ Q) | (|R) = P ‖ (R | Q)` -/
theorem not_43_212_functions : ¬ ∀ (V : Ty → Type) (P Q R : V L.ty), QThm (Sf V) ((Arg.app L P ‖ₖ Arg.app L Q) ❘ₖ symProdR (Arg.app L R) =ₖ Arg.app L P ‖ₖ (Arg.app L R ❘ₖ Arg.app L Q)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Nu2 Nu2 Id2)
  prod_none (.inr lacks_IR) _ _ ((eq_at fitW t Nu2 Nu2).mpr (par_null (vals_app Nu2) ((vals_app Id2).comp fitW (vals_app Nu2)) (Is2.refl _) (comp_nr (Is2.refl _) _)))
/-- ✱43·213 `(|R) | (P ‖ Q) = P ‖ (Q | R)` -/
theorem not_43_213_functions : ¬ ∀ (V : Ty → Type) (R P Q : V L.ty), QThm (Sf V) (symProdR (Arg.app L R) ❘ₖ (Arg.app L P ‖ₖ Arg.app L Q) =ₖ Arg.app L P ‖ₖ (Arg.app L Q ❘ₖ Arg.app L R)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Nu2 Nu2)
  prod_none (.inl lacks_IR) _ _ ((eq_at fitW t Nu2 Nu2).mpr (par_null (vals_app Nu2) ((vals_app Nu2).comp fitW (vals_app Id2)) (Is2.refl _) (comp_nl (Is2.refl _) _)))
/-- ✱43·22 `(P ‖ Q) | (R ‖ S) = (P | R) ‖ (S | Q)` -/
theorem not_43_22_functions : ¬ ∀ (V : Ty → Type) (P Q R T : V L.ty), QThm (Sf V) ((Arg.app L P ‖ₖ Arg.app L Q) ❘ₖ (Arg.app L R ‖ₖ Arg.app L T) =ₖ (Arg.app L P ❘ₖ Arg.app L R) ‖ₖ (Arg.app L T ❘ₖ Arg.app L Q)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Nu2 Nu2 Id2 Nu2)
  (struct W).holds_ex.mp ((eq_at fitW t Nu2 Nu2).mpr (par_null ((vals_app Nu2).comp fitW (vals_app Id2)) ((vals_app Nu2).comp fitW (vals_app Nu2)) (comp_nl (Is2.refl _) _) (comp_nl (Is2.refl _) _))) fun ⟨_, c⟩ =>
    holds_none (fun _ _ => prod_none (.inl lacks_IL) _ _) _ _ ((struct W).holds_and.mp c).2
/-- ✱43·3 `(P) . P ∈ ᗡ‘R|` -/
theorem not_43_3_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty), QThm (Sf V) (symAll fun P => symDesc (ᗡₖ ʻₖ symProdL (m := I) (Arg.app L R)) fun γ => P ∈ₖ γ) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2)
  no_desc_far fitW (fun _ => lacks_IL.no_rel_right) (t Nu2)
/-- ✱43·301 `(P) . P ∈ ᗡ‘|R` -/
theorem not_43_301_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty), QThm (Sf V) (symAll fun P => symDesc (ᗡₖ ʻₖ symProdR (k := I) (Arg.app L R)) fun γ => P ∈ₖ γ) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2)
  no_desc_far fitW (fun _ => lacks_IR.no_rel_right) (t Nu2)
/-- ✱43·302 `(P) . P ∈ ᗡ‘(R ‖ S)` -/
theorem not_43_302_functions : ¬ ∀ (V : Ty → Type) (R T : V L.ty), QThm (Sf V) (symAll fun P => symDesc (ᗡₖ ʻₖ (Arg.app L R ‖ₖ Arg.app L T)) fun γ => P ∈ₖ γ) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2)
  desc_get fitW (t Nu2) fun ⟨_, a, b⟩ => none_mem fitW none_cdom par_id a Nu2 b
/-- ✱43·31 `P ↾ ᗡ‘R| = P ↾ C‘R| = P` -/
theorem not_43_31_functions : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel I L).ty) (_ : QThm (Sf V) (symGiven (Arg.app (.rel I L) P))) (R : V L.ty), QThm (Sf V) (QF.and (symDesc (ᗡₖ ʻₖ symProdL (Arg.app L R)) fun α => symDesc (𝐂ₖ ʻₖ symProdL (Arg.app L R)) fun β => Arg.app (.rel I L) P ↾ₖ α =ₖ Arg.app (.rel I L) P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ symProdL (Arg.app L R)) fun β => Arg.app (.rel I L) P ↾ₖ β =ₖ Arg.app (.rel I L) P)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ allIL (symGiven_app _ _) Id2)
  no_desc_far fitW (fun _ => lacks_IL.no_rel_right) ((struct W).holds_and.mp t).1
/-- ✱43·311 `P ↾ ᗡ‘|R = P ↾ C‘|R = P` -/
theorem not_43_311_functions : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel I L).ty) (_ : QThm (Sf V) (symGiven (Arg.app (.rel I L) P))) (R : V L.ty), QThm (Sf V) (QF.and (symDesc (ᗡₖ ʻₖ symProdR (Arg.app L R)) fun α => symDesc (𝐂ₖ ʻₖ symProdR (Arg.app L R)) fun β => Arg.app (.rel I L) P ↾ₖ α =ₖ Arg.app (.rel I L) P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ symProdR (Arg.app L R)) fun β => Arg.app (.rel I L) P ↾ₖ β =ₖ Arg.app (.rel I L) P)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ allIL (symGiven_app _ _) Id2)
  no_desc_far fitW (fun _ => lacks_IR.no_rel_right) ((struct W).holds_and.mp t).1
/-- ✱43·312 `P ↾ ᗡ‘(R ‖ S) = P ↾ C‘(R ‖ S) = P` -/
theorem not_43_312_functions : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel I L).ty) (_ : QThm (Sf V) (symGiven (Arg.app (.rel I L) P))) (R T : V L.ty), QThm (Sf V) (QF.and (symDesc (ᗡₖ ʻₖ (Arg.app L R ‖ₖ Arg.app L T)) fun α => symDesc (𝐂ₖ ʻₖ (Arg.app L R ‖ₖ Arg.app L T)) fun β => Arg.app (.rel I L) P ↾ₖ α =ₖ Arg.app (.rel I L) P ↾ₖ β) (symDesc (𝐂ₖ ʻₖ (Arg.app L R ‖ₖ Arg.app L T)) fun β => Arg.app (.rel I L) P ↾ₖ β =ₖ Arg.app (.rel I L) P)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ allIL (symGiven_app _ _) Id2 Id2)
  desc_get fitW ((struct W).holds_and.mp t).2 fun ⟨_, a, b⟩ => none_mem fitW none_fld par_id a Nu2
    ((struct W).holds_and.mp ((eq_at (k := I) (l := L) fitW b (num 0) Nu2).mpr ((val2 (k := I) (l := L) allIL (num 0) Nu2).mpr fun c => c trivial))).2
/-- ✱43·34 `R|‘R = |R‘R = R²` -/
theorem not_43_34_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L R))), QThm (Sf V) (QF.and (symDesc (symProdL (Arg.app L R) ʻₖ Arg.app L R) fun T => symDesc (symProdR (Arg.app L R) ʻₖ Arg.app L R) fun U => T =ₖ U) (symDesc (symProdR (Arg.app L R) ʻₖ Arg.app L R) fun U => U =ₖ Arg.app L R ❘ₖ Arg.app L R)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 (symGiven_app _ _))
  no_fn_far fitW lacks_IL ((struct W).holds_and.mp t).1
/-- ✱43·4 `R‘‘D‘P = D‘R|‘P` -/
theorem not_43_4_functions : ¬ ∀ (V : Ty → Type) (R P : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L P))), QThm (Sf V) (symDesc (𝐃ₖ ʻₖ Arg.app L P) fun α => symDesc (symFnVia 𝐃ₖ (fun Q => Q) (symProdL (Arg.app L R) ʻₖ Arg.app L P)) fun γ => Arg.app L R ʻʻₖ α =ₖ γ) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Nu2 (symGiven_app _ _))
  desc_get fitW t fun ⟨_, _, t⟩ => no_desc_far fitW (fun _ => no_fn_far fitW lacks_IL) t
/-- ✱43·401 `R̆‘‘ᗡ‘P = ᗡ‘|R‘P` -/
theorem not_43_401_functions : ¬ ∀ (V : Ty → Type) (R P : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L P))), QThm (Sf V) (symDesc (ᗡₖ ʻₖ Arg.app L P) fun α => symDesc (symFnVia ᗡₖ (fun Q => Q) (symProdR (Arg.app L R) ʻₖ Arg.app L P)) fun γ => (Arg.app L R)̆ₖ ʻʻₖ α =ₖ γ) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Nu2 (symGiven_app _ _))
  desc_get fitW t fun ⟨_, _, t⟩ => no_desc_far fitW (fun _ => no_fn_far fitW lacks_IR) t
/-- ✱43·41 `R‘‘‘D‘‘λ = D‘‘R|‘‘λ` -/
theorem not_43_41_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (lam : V (Arg.cls L).ty), QThm (Sf V) (Arg.app L R ʻʻʻₖ 𝐃ₖ ʻʻₖ Arg.app (.cls L) lam =ₖ 𝐃ₖ ʻʻₖ symProdL (Arg.app L R) ʻʻₖ Arg.app (.cls L) lam) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 justN)
  (struct W).holds_ex.mp ((eq_at1 fitW t _).mp (null_there W_D (fun α R => cls_is fitW α (holds_dm R)) (fun h _ => Eqv.ex fun _ => h _ _) (fun _ => Eqv.of ⟨fun ⟨_, h⟩ => h, fun h => h.elim⟩) (vals_app Id2)))
    fun ⟨_, c⟩ => no_image lacks_IL _ _ ((struct W).holds_and.mp c).1
/-- ✱43·411 `R̆‘‘‘ᗡ‘‘λ = ᗡ‘‘|R‘‘λ` -/
theorem not_43_411_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (lam : V (Arg.cls L).ty), QThm (Sf V) ((Arg.app L R)̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ Arg.app (.cls L) lam =ₖ ᗡₖ ʻʻₖ symProdR (Arg.app L R) ʻʻₖ Arg.app (.cls L) lam) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 justN)
  have u : holds (((Arg.app L Id2)̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ Arg.app (.cls L) justN) (Arg.app K (cl fitW no1))) :=
    null_there W_convD (fun α R => cls_is fitW α (holds_cd R)) (fun h _ => Eqv.ex fun _ => h _ _) (fun _ => Eqv.of ⟨fun ⟨_, h⟩ => h, fun h => h.elim⟩) (r := fun x y => y = x) fun x y => (vals_app Id2).rel fitW y x
  (struct W).holds_ex.mp ((eq_at1 fitW t _).mp u) fun ⟨_, c⟩ => no_image lacks_IR _ _ ((struct W).holds_and.mp c).1
/-- ✱43·48 `D‘P ⊂ α . ⊃ . Q|‘P = (Q ↾ α)|‘P` -/
theorem not_43_48_functions : ¬ ∀ (V : Ty → Type) (Q P : V L.ty) (α : V K.ty), QThm (Sf V) (imp (symDesc (𝐃ₖ ʻₖ Arg.app L P) fun γ => γ ⊂ₖ Arg.app K α) (symDesc (symProdL (Arg.app L Q) ʻₖ Arg.app L P) fun T => symDesc (symProdL (Arg.app L Q ↾ₖ Arg.app K α) ʻₖ Arg.app L P) fun U => T =ₖ U)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Nu2 allW)
  no_fn_far fitW lacks_IL ((struct W).holds_imp.mp t dom_null)
/-- ✱43·481 `ᗡ‘P ⊂ β . ⊃ . |R‘P = |(β ↿ R)‘P` -/
theorem not_43_481_functions : ¬ ∀ (V : Ty → Type) (R P : V L.ty) (β : V K.ty), QThm (Sf V) (imp (symDesc (ᗡₖ ʻₖ Arg.app L P) fun γ => γ ⊂ₖ Arg.app K β) (symDesc (symProdR (Arg.app L R) ʻₖ Arg.app L P) fun T => symDesc (symProdR (Arg.app K β ↿ₖ Arg.app L R) ʻₖ Arg.app L P) fun U => T =ₖ U)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Nu2 allW)
  no_fn_far fitW lacks_IR ((struct W).holds_imp.mp t cdom_null)
/-- ✱43·5 `D‘P ⊂ α . ᗡ‘P ⊂ β . ⊃ . (Q ‖ R)‘P = {(Q ↾ α) ‖ (β ↿ R)}‘P` -/
theorem not_43_5_functions : ¬ ∀ (V : Ty → Type) (Q R P : V L.ty) (α β : V K.ty), QThm (Sf V) (imp (QF.and (symDesc (𝐃ₖ ʻₖ Arg.app L P) fun γ => γ ⊂ₖ Arg.app K α) (symDesc (ᗡₖ ʻₖ Arg.app L P) fun γ => γ ⊂ₖ Arg.app K β)) (symDesc ((Arg.app L Q ‖ₖ Arg.app L R) ʻₖ Arg.app L P) fun T => symDesc (((Arg.app L Q ↾ₖ Arg.app K α) ‖ₖ (Arg.app K β ↿ₖ Arg.app L R)) ʻₖ Arg.app L P) fun U => T =ₖ U)) := fun h =>
  have t := Far.sound fitW (hS _) (h _ Id2 Id2 Nu2 allW allW)
  no_desc_far (Φ := (Arg.app L Id2 ‖ₖ Arg.app L Id2) ʻₖ Arg.app L Nu2) fitW (fun _ => holds_none par_id _ _) ((struct W).holds_imp.mp t ((struct W).holds_and.mpr ⟨dom_null, cdom_null⟩))
end
end WithoutRed
end PM
