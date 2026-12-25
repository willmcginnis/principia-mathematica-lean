import PM.WithoutRed.MatricesStar40
import PM.WithoutRed.NotGivenBoth
/-!
  Relations of relations of individuals in the structures of PM/WithoutRed/Far.lean, for ✱43 (docs/REDUCIBILITY_MAP_RELATIONS.md): what R| and |R come to
  there (`acts_L`, `acts_R`), and in the structure in which the relations of m to m alone are far out, which of them are given (`given_acts`) and
  which are not (`lacks_id`, `lacks_JJ`).
-/
namespace PM
namespace WithoutRed
open QF
open PStruct (Given Lacks given_app rel_of_given)
open Arg (Sym)
namespace Far
variable {F : Out} {k l m : Arg}

/-! ## Relations of individuals, and the operations of ✱38 on them -/
theorem Is2.refl (ρ : Nat → Nat → Prop) : Is2 ρ ρ := fun _ _ => Eqv.refl _
theorem pair_inj {m n : Nat} (h : Is2 (pair m m) (pair n n)) : m = n := @Decidable.of_not_not _ (Nat.decEq m n) fun c => (h m m).mpr (fun k => c k.1) ⟨rfl, rfl⟩
/-- r | s -/
def comp (r s : Nat → Nat → Prop) : Nat → Nat → Prop := fun x z => ∃ y, r x y ∧ s y z
theorem comp_is {r r' s s' : Nat → Nat → Prop} (h : Is2 r r') (k : Is2 s s') : Is2 (comp r s) (comp r' s') := fun x z => Eqv.ex fun y => (h x y).and (k y z)
/-- the relation X has the values r. -/
def Vals (X : Sym (den F) L) (r : Nat → Nat → Prop) : Prop := ∀ x y : den F .ind, holds (X x y) ↔ ¬¬ r x.1 y.1
/-- the relation A of relations is that of f(Q) to Q. -/
def Acts (A : Sym (den F) (.rel L L)) (f : (Nat → Nat → Prop) → Nat → Nat → Prop) : Prop := ∀ P Q, holds (A (Arg.app L P) (Arg.app L Q)) ↔ Is2 (f Q.1) P.1
section
variable (hF : Fit F)
include hF
theorem Vals.given {X : Sym (den F) L} {r : Nat → Nat → Prop} (h : Vals X r) : Given (M := struct F) L X (re hF r) := given2.mpr h
omit hF in
theorem vals_app (R : den F L.ty) : Vals (Arg.app L R) R.1 := fun x y => val2 (k := I) (l := I) R x y
theorem Vals.rel {X : Sym (den F) L} {r : Nat → Nat → Prop} (h : Vals X r) (x y : den F .ind) : holds (symHolds (k := I) (l := I) x X y) ↔ ¬¬ r x.1 y.1 :=
  (rel_of_given (h.given hF) (given_app I x) (given_app I y)).trans (h x y)
theorem Vals.comp {X Y : Sym (den F) L} {r s : Nat → Nat → Prop} (h : Vals X r) (k : Vals Y s) : Vals (X ❘ₖ Y) (comp r s) := fun x z =>
  (holds_ex' (P := fun y : den F .ind => r x.1 y.1 ∧ s y.1 z.1) fun y => holds_and' (h.rel hF x y) (k.rel hF y z)).trans (ex_num (P := fun y => r x.1 y ∧ s y z.1))
theorem eq_vals2 {X Y : Sym (den F) L} {r s : Nat → Nat → Prop} (h : Vals X r) (k : Vals Y s) : holds (X =ₖ Y) ↔ Is2 r s :=
  (eq_far hF).trans ⟨fun c x y => Eqv.of_nn ⟨fun p n => c fun ⟨_, g, g'⟩ => (k (num x) (num y)).mp ((g' (num x) (num y)).mpr ((g (num x) (num y)).mp ((h (num x) (num y)).mpr p))) n,
      fun p n => c fun ⟨_, g, g'⟩ => (h (num x) (num y)).mp ((g (num x) (num y)).mpr ((g' (num x) (num y)).mp ((k (num x) (num y)).mpr p))) n⟩,
    fun e c => c ⟨re hF r, h.given hF, given2.mpr fun x y => (k x y).trans (e x.1 y.1).nn.symm⟩⟩
theorem acts_L {X : Sym (den F) L} {r : Nat → Nat → Prop} (h : Vals X r) : Acts (symProdL (m := I) X) (comp r) := fun P Q =>
  (eq_vals2 hF (vals_app P) (h.comp hF (vals_app Q))).trans ⟨Is2.symm, Is2.symm⟩
theorem acts_R {X : Sym (den F) L} {r : Nat → Nat → Prop} (h : Vals X r) : Acts (symProdR (k := I) X) (fun q => comp q r) := fun P Q =>
  (eq_vals2 hF (vals_app P) ((vals_app Q).comp hF h)).trans ⟨Is2.symm, Is2.symm⟩
/-- Relations identical have the same values. -/
theorem eq_at {X Y : Sym (den F) (.rel k l)} (h : holds (X =ₖ Y)) (θ : den F k.ty) (η : den F l.ty) : holds (X (Arg.app k θ) (Arg.app l η)) ↔ holds (Y (Arg.app k θ) (Arg.app l η)) :=
  ⟨fun p => (struct F).stable _ fun c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c ((b θ η).mpr ((a θ η).mp p)),
   fun p => (struct F).stable _ fun c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c ((a θ η).mpr ((b θ η).mp p))⟩
theorem eq_at1 {X Y : Sym (den F) (.cls k)} (h : holds (X =ₖ Y)) (θ : den F k.ty) : holds (X (Arg.app k θ)) ↔ holds (Y (Arg.app k θ)) :=
  ⟨fun p => (struct F).stable _ fun c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c ((b θ).mpr ((a θ).mp p)),
   fun p => (struct F).stable _ fun c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c ((a θ).mpr ((b θ).mp p))⟩
/-- Where a description is of something, the thing has both properties. -/
theorem desc_get [Plain k] {Φ G : Sym (den F) k → QF (den F)} (h : holds (symDesc Φ G)) : ¬¬ ∃ θ, holds (Φ (Arg.app k θ)) ∧ holds (G (Arg.app k θ)) := fun c =>
  (struct F).holds_ex.mp h fun ⟨θ, h⟩ => have ⟨a, b⟩ := (struct F).holds_and.mp h
    c ⟨θ, ((struct F).holds_iff.mp (a θ)).mpr ((eq_far hF).mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩), b⟩
end
/-- A relative product with a factor that is not given holds between nothing. -/
theorem prod_none {X : Sym (den F) (.rel k l)} {Y : Sym (den F) (.rel l m)} (h : Lacks (M := struct F) (.rel k l) X ∨ Lacks (M := struct F) (.rel l m) Y) (P : Sym (den F) k) (Q : Sym (den F) m) :
    ¬ holds ((X ❘ₖ Y) P Q) := fun c => (struct F).holds_ex.mp c fun ⟨_, c⟩ => have c := (struct F).holds_and.mp c; h.elim (fun h => h.no_rel c.1) fun h => h.no_rel c.2
theorem prod_some {X : Sym (den F) (.rel k l)} {Y : Sym (den F) (.rel l m)} (gX : ¬¬ ∃ ρ, Given (M := struct F) (.rel k l) X ρ) (gY : ¬¬ ∃ ρ, Given (M := struct F) (.rel l m) Y ρ)
    (P : den F k.ty) (Q : den F m.ty) : holds ((X ❘ₖ Y) (Arg.app k P) (Arg.app m Q)) ↔ ¬¬ ∃ T, holds (X (Arg.app k P) (Arg.app l T)) ∧ holds (Y (Arg.app l T) (Arg.app m Q)) :=
  (struct F).holds_ex.trans ⟨fun h c => gX fun ⟨_, gX⟩ => gY fun ⟨_, gY⟩ => h fun ⟨T, h⟩ => have h := (struct F).holds_and.mp h
      c ⟨T, (rel_of_given gX (given_app _ _) (given_app _ _)).mp h.1, (rel_of_given gY (given_app _ _) (given_app _ _)).mp h.2⟩,
    fun h c => gX fun ⟨_, gX⟩ => gY fun ⟨_, gY⟩ => h fun ⟨T, h⟩ => c ⟨T, (struct F).holds_and.mpr
      ⟨(rel_of_given gX (given_app _ _) (given_app _ _)).mpr h.1, (rel_of_given gY (given_app _ _) (given_app _ _)).mpr h.2⟩⟩⟩
/-- What holds between nothing holds between nothing described. -/
theorem holds_none {R : Sym (den F) (.rel k l)} (h : ∀ θ η, ¬ holds (R (Arg.app k θ) (Arg.app l η))) (X : Sym (den F) k) (Y : Sym (den F) l) : ¬ holds (symHolds X R Y) := fun c =>
  PStruct.holds_rel.mp c fun ⟨_, _, _, _, _, _, c⟩ => h _ _ c

/-! ## The relations of m to m alone far out -/
def W : Out := out nil (Tail (fun _ => False) fun m => pair m m) nil
theorem fitW : Fit W := out_fit nil_down (tail_down _ _) nil_down (fun _ => nil_same)
  (fun x y => Tail.none (P := fun ρ : Nat → Nat → Prop => ρ x y) (fun _ e => e.elim) fun _ _ h k => h.1.symm.trans k.1) (fun _ => nil_same) fun _ _ _ h => h.elim
abbrev Id2 : den W L.ty := re fitW fun x y => x = y
abbrev Nu2 : den W L.ty := re fitW no2
abbrev far2 (m : Nat) : den W L.ty := re fitW (pair m m)
theorem beyond_far2 {n m : Nat} (h : n ≤ m) : Beyond (F := W) (a := L.ty) n (far2 m) := .inr ⟨m, h, rfl⟩
/-- If f(Q) is Q for every far Q, the relation of f(Q) to Q is not given. -/
theorem lacks_id {A : Sym (den W) (.rel L L)} {f : (Nat → Nat → Prop) → Nat → Nat → Prop} (h : Acts A f) (e : ∀ m, Is2 (f (pair m m)) (pair m m)) : Lacks (M := struct W) (.rel L L) A := fun ρ g =>
  (ok2 ρ).both fun ⟨n, far⟩ =>
    have k := (far (far2 n) (far2 n) (far2 n) (far2 (n + 1)) (beyond_far2 (Nat.le_refl n)) (beyond_far2 (Nat.le_refl n)) (beyond_far2 (Nat.le_refl n)) (beyond_far2 (Nat.le_succ n))).nn.mp
      ((given2.mp g _ _).mp ((h _ _).mpr (e _)))
    absurd (pair_inj ((e _).symm.trans ((h _ _).mp ((given2.mp g _ _).mpr k)))) (Nat.succ_ne_self n)
/-- What at most one far relation has, the others in the end have not. -/
theorem W_once {P : (Nat → Nat → Prop) → Prop} (h : ∀ m m', P (pair m m) → P (pair m' m') → m = m') : ¬¬ ∃ n, ∀ x x' : den W L.ty, Beyond n x → Beyond n x' → Eqv (P x.1) (P x'.1) :=
  Beyond.of (F := W) (a := L.ty) (P := P) (Tail.none (fun _ e => e.elim) h)
/-- The relation of f(Q) to Q is given, if f(Q) is the same for no two far Q and is no far relation for a far Q. -/
theorem given_acts {A : Sym (den W) (.rel L L)} {f : (Nat → Nat → Prop) → Nat → Nat → Prop} (h : Acts A f) (e : ∀ {q q'}, Is2 q q' → Is2 (f q) (f q'))
    (i : (∀ m n, Is2 (f (pair m m)) (f (pair n n)) → m = n) ∨ ∀ q, Is2 (f q) no2) (o : ∀ m n, ¬ Is2 (f (pair n n)) (pair m m)) : ¬¬ ∃ ρ, Given (M := struct W) (.rel L L) A ρ :=
  there2.mpr fun c => c ((show Local2 (Same (F := W)) (Beyond (a := L.ty)) (Same (F := W)) (Beyond (a := L.ty)) fun P Q => Is2 (f Q.1) P.1 from
    ⟨fun p q => Eqv.of ⟨fun k => (e (Is2.of_same q)).symm.trans (k.trans (Is2.of_same p)), fun k => (e (Is2.of_same q)).trans (k.trans (Is2.of_same p).symm)⟩,
     fun Q => W_once (P := fun p => Is2 (f Q.1) p) fun _ _ k k' => pair_inj (k.symm.trans k'),
     fun P => i.elim (fun i => W_once (P := fun q => Is2 (f q) P.1) fun _ _ k k' => i _ _ (k.trans k'.symm)) fun i c => c ⟨0, fun _ _ _ _ => Eqv.of
       ⟨fun k => (i _).trans ((i _).symm.trans k), fun k => (i _).trans ((i _).symm.trans k)⟩⟩,
     fun c => c ⟨0, fun _ _ _ _ hP hP' hQ hQ' => hP.elim (·.elim) fun ⟨_, _, a⟩ => hP'.elim (·.elim) fun ⟨_, _, a'⟩ => hQ.elim (·.elim) fun ⟨_, _, b⟩ => hQ'.elim (·.elim) fun ⟨_, _, b'⟩ =>
       ⟨fun _ k => o _ _ (b' ▸ a' ▸ k), fun _ k => o _ _ (b ▸ a ▸ k)⟩⟩⟩).congr fun P Q => Eqv.of (h P Q).symm)
/-! ## What is given and what is not -/
theorem comp_id (q : Nat → Nat → Prop) : Is2 (comp (fun x y => x = y) q) q := fun x _ => Eqv.of ⟨fun ⟨_, h, k⟩ => h ▸ k, fun h => ⟨x, rfl, h⟩⟩
theorem id_comp (q : Nat → Nat → Prop) : Is2 (comp q fun x y => x = y) q := fun _ z => Eqv.of ⟨fun ⟨_, h, k⟩ => k ▸ h, fun h => ⟨z, h, rfl⟩⟩
theorem comp_nl {r : Nat → Nat → Prop} (h : Is2 r no2) (q : Nat → Nat → Prop) : Is2 (comp r q) no2 := (comp_is h (Is2.refl q)).trans fun _ _ => Eqv.of ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩
theorem comp_nr {r : Nat → Nat → Prop} (h : Is2 r no2) (q : Nat → Nat → Prop) : Is2 (comp q r) no2 := (comp_is (Is2.refl q) h).trans fun _ _ => Eqv.of ⟨fun ⟨_, _, h⟩ => h, fun h => h.elim⟩
/-- I | I is I. -/
theorem id_id : Vals (Arg.app L Id2 ❘ₖ Arg.app L Id2) fun x y => x = y := fun x y => (((vals_app Id2).comp fitW (vals_app Id2)) x y).trans (comp_id _ x.1 y.1).nn
theorem lacks_L {X : Sym (den W) L} (h : Vals X fun x y => x = y) : Lacks (M := struct W) (.rel L L) (symProdL (m := I) X) := lacks_id (acts_L fitW h) fun _ => comp_id _
theorem lacks_R {X : Sym (den W) L} (h : Vals X fun x y => x = y) : Lacks (M := struct W) (.rel L L) (symProdR (k := I) X) := lacks_id (acts_R fitW h) fun _ => id_comp _
theorem lacks_IL : Lacks (M := struct W) (.rel L L) (symProdL (m := I) (Arg.app L Id2)) := lacks_L (vals_app Id2)
theorem lacks_IR : Lacks (M := struct W) (.rel L L) (symProdR (k := I) (Arg.app L Id2)) := lacks_R (vals_app Id2)
/-- I ‖ I holds between nothing. -/
theorem par_id (P Q : den W L.ty) : ¬ holds ((Arg.app L Id2 ‖ₖ Arg.app L Id2) (Arg.app L P) (Arg.app L Q)) := prod_none (.inl lacks_IL) _ _
theorem not_far_null {ρ : Nat → Nat → Prop} (h : Is2 ρ no2) {m : Nat} : ¬ Is2 ρ (pair m m) := fun k => (k m m).mp (fun p => (h m m).mpr id p) ⟨rfl, rfl⟩
/-- If X and Y are null relations, X ‖ Y holds between N and N. -/
theorem par_null {X Y : Sym (den W) L} {r s : Nat → Nat → Prop} (hX : Vals X r) (hY : Vals Y s) (hr : Is2 r no2) (hs : Is2 s no2) : holds ((X ‖ₖ Y) (Arg.app L Nu2) (Arg.app L Nu2)) :=
  (prod_some (given_acts (acts_L fitW hX) (comp_is (Is2.refl r)) (.inr (comp_nl hr)) fun _ _ => not_far_null (comp_nl hr _))
    (given_acts (acts_R fitW hY) (fun h => comp_is h (Is2.refl s)) (.inr (comp_nr hs)) fun _ _ => not_far_null (comp_nr hs _)) _ _).mpr
    fun c => c ⟨Nu2, (acts_L fitW hX _ _).mpr (comp_nl hr _), (acts_R fitW hY _ _).mpr (comp_nr hs _)⟩
theorem W_fn (Φ : (Nat → Nat → Prop) → Nat → Prop) (e : ∀ {R R' : den W L.ty}, Same R R' → Is (Φ R.1) (Φ R'.1)) (i : ∀ m n, Is (Φ (pair m m)) (Φ (pair n n)) → m = n) :
    Local2 (Same (F := W)) (Beyond (a := K.ty)) (Same (F := W)) (Beyond (a := L.ty)) fun α R => Is (Φ R.1) α.1 :=
  ⟨fun h k => Eqv.of (Is.congr (e k) (Is.of_same h)), fun _ c => c ⟨0, fun _ _ h => h.elim⟩, fun α => W_once (P := fun q => Is (Φ q) α.1) fun m n h k => i m n (h.trans k.symm),
   fun c => c ⟨0, fun _ _ _ _ h => h.elim⟩⟩
theorem one_of {Φ : (Nat → Nat → Prop) → Nat → Prop} (h : ∀ m x, Φ (pair m m) x ↔ x = m) (m n : Nat) (k : Is (Φ (pair m m)) (Φ (pair n n))) : m = n :=
  @Decidable.of_not_not _ (Nat.decEq m n) fun c => k.at_ ((h m m).mpr rfl) fun k => c ((h n m).mp k)
theorem W_D : ¬¬ ∃ ρ, Given (M := struct W) (.rel K L) 𝐃ₖ ρ := (el_T fitW _).mp ((givenD fitW).mpr fun c => c (W_fn dm dm_same (one_of fun m _ => ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨m, h, rfl⟩⟩)))
theorem W_convD : ¬¬ ∃ ρ, Given (M := struct W) (.rel K L) ᗡₖ ρ := (el_T fitW _).mp ((givenConvD fitW).mpr fun c => c (W_fn cd cd_same (one_of fun m _ => ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨m, rfl, h⟩⟩)))
abbrev allW : den W K.ty := cl fitW all1'
/-- D‘N and ᗡ‘N are there, and contained in V. -/
theorem dom_null : holds (symDesc (𝐃ₖ ʻₖ Arg.app L Nu2) fun γ => γ ⊂ₖ Arg.app K allW) := desc_there fitW W_D (fun α => cls_is fitW α (holds_dm Nu2)) ((sub_ind fitW).mpr fun _ _ n => n trivial)
theorem cdom_null : holds (symDesc (ᗡₖ ʻₖ Arg.app L Nu2) fun γ => γ ⊂ₖ Arg.app K allW) := desc_there fitW W_convD (fun α => cls_is fitW α (holds_cd Nu2)) ((sub_ind fitW).mpr fun _ _ n => n trivial)
/-- The converse domain and the field of a relation that holds between nothing have no members. -/
theorem none_mem (hF : Fit F) {Cl : Sym (den F) (.rel k l) → Sym (den F) (.cls m)} (hC : ∀ η : den F (Arg.rel k l).ty, (∀ X Y, ¬ holds (Arg.app (.rel k l) η (Arg.app k X) (Arg.app l Y))) → ∀ Z, ¬ holds (Cl (Arg.app (.rel k l) η) (Arg.app m Z)))
    {Y : Sym (den F) (.rel k l)} (h : ∀ X Z, ¬ holds (Y (Arg.app k X) (Arg.app l Z))) {θ : den F (Arg.cls m).ty}
    (t : holds (symHolds (k := .cls m) (l := .rel k l) (Arg.app (.cls m) θ) (fun α R => symEq α (Cl R)) Y)) (Z : den F m.ty) : ¬ holds (Arg.app m Z ∈ₖ Arg.app (.cls m) θ) := fun c =>
  PStruct.holds_rel.mp t fun ⟨_, _, η, _, gX, gY, e⟩ => hC η (fun X Z k => h X Z ((given2.mp gY X Z).mpr ((val2 η X Z).mp k))) Z ((eq_at1 hF e Z).mp ((gX Z).mp ((PStruct.mem_of_given (given_app _ θ) (given_app _ Z)).mp c)))
theorem none_cdom (η : den F (Arg.rel k l).ty) (h : ∀ X Y, ¬ holds (Arg.app (.rel k l) η (Arg.app k X) (Arg.app l Y))) (Z : den F l.ty) : ¬ holds (QF.symCdomCls (Arg.app (.rel k l) η) (Arg.app l Z)) := fun c =>
  (struct F).holds_ex.mp c fun ⟨_, c⟩ => holds_none h _ _ c
theorem none_fld (η : den F (Arg.rel k k).ty) (h : ∀ X Y, ¬ holds (Arg.app (.rel k k) η (Arg.app k X) (Arg.app k Y))) (Z : den F k.ty) : ¬ holds (QF.symFldCls (Arg.app (.rel k k) η) (Arg.app k Z)) := fun c =>
  (struct F).holds_ex.mp c fun ⟨_, c⟩ => c ⟨holds_none h _ _, holds_none h _ _⟩
/-- every individual to every relation -/
abbrev allIL : den W (Ty.pred2 .ind L.ty) := ⟨fun _ _ => True, fun _ => (Local1.const True).fst⟩
/-- no E!R‘Y -/
theorem no_E [Plain k] (hF : Fit F) {Φ : Sym (den F) k → QF (den F)} (h : ∀ θ, ¬ holds (Φ (Arg.app k θ))) : ¬ holds (symE Φ) := fun c =>
  (struct F).holds_ex.mp c fun ⟨θ, k⟩ => h θ (((struct F).holds_iff.mp (k θ)).mpr ((eq_far hF).mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩))

/-! ## J, for ✱43·202 -/
def sw : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => sw n + 2
theorem sw_sw : (n : Nat) → sw (sw n) = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => congrArg (· + 2) (sw_sw n)
theorem sw_ne : (n : Nat) → sw n ≠ n
  | 0 => fun h => nomatch h
  | 1 => fun h => nomatch h
  | n + 2 => fun h => sw_ne n (Nat.succ.inj (Nat.succ.inj h))
theorem sw_le : (n : Nat) → n ≤ sw n + 1
  | 0 => Nat.zero_le _
  | 1 => Nat.le_refl _
  | n + 2 => Nat.add_le_add_right (sw_le n) 2
def swR : Nat → Nat → Prop := fun x y => y = sw x
abbrev J2 : den W L.ty := re fitW swR
theorem sw_inj {m n : Nat} (h : sw m = sw n) : m = n := (sw_sw m).symm.trans ((congrArg sw h).trans (sw_sw n))
theorem L_at (q : Nat → Nat → Prop) (x z : Nat) : comp swR q x z ↔ q (sw x) z := ⟨fun ⟨_, h, k⟩ => h ▸ k, fun h => ⟨_, rfl, h⟩⟩
theorem R_at (q : Nat → Nat → Prop) (x z : Nat) : comp q swR x z ↔ q x (sw z) := ⟨fun ⟨y, h, k⟩ => (show sw z = y from k ▸ sw_sw y) ▸ h, fun h => ⟨sw z, h, (sw_sw z).symm⟩⟩
/-- Pairs in one and not in the other -/
theorem Is2.go {ρ σ : Nat → Nat → Prop} (h : Is2 ρ σ) {x y : Nat} (k : ρ x y) : ¬¬ σ x y := (h x y).nn.mp fun n => n k
theorem nn_eq {m n : Nat} (h : ¬¬ m = n) : m = n := @Decidable.of_not_not _ (Nat.decEq m n) h
theorem given_JL : ¬¬ ∃ ρ, Given (M := struct W) (.rel L L) (symProdL (m := I) (Arg.app L J2)) ρ := given_acts (acts_L fitW (vals_app J2)) (comp_is (Is2.refl _))
  (.inl fun m _ h => nn_eq fun c => h.go ((L_at _ (sw m) m).mpr ⟨sw_sw m, rfl⟩) fun k => c ((L_at _ _ _).mp k).2)
  fun m _ h => h.symm.go ⟨rfl, rfl⟩ fun k => have k := (L_at _ m m).mp k; sw_ne m (k.1.trans k.2.symm)
theorem given_JR : ¬¬ ∃ ρ, Given (M := struct W) (.rel L L) (symProdR (k := I) (Arg.app L J2)) ρ := given_acts (acts_R fitW (vals_app J2)) (fun h => comp_is h (Is2.refl _))
  (.inl fun m _ h => nn_eq fun c => h.go ((R_at _ m (sw m)).mpr ⟨rfl, sw_sw m⟩) fun k => c ((R_at _ _ _).mp k).1)
  fun m _ h => h.symm.go ⟨rfl, rfl⟩ fun k => have k := (R_at _ m m).mp k; sw_ne m (k.2.trans k.1.symm)
/-- `(|J) | (J|)` holds between the relation of 2n + 1 to 2n + 1 and that of 2n to 2n, and between no far relation and itself. -/
theorem lacks_JJ : Lacks (M := struct W) (.rel L L) (symProdR (k := I) (Arg.app L J2) ❘ₖ symProdL (m := I) (Arg.app L J2)) := fun ρ g => (ok2 ρ).both fun ⟨n, far⟩ =>
  have at_ (P Q : den W L.ty) := (given2.mp g P Q).symm.trans (prod_some given_JR given_JL P Q)
  have k := (far (far2 (sw (n + 1))) (far2 (n + 1)) (far2 (n + 1)) (far2 (n + 1)) (beyond_far2 (Nat.le_of_succ_le_succ (sw_le (n + 1)))) (beyond_far2 (Nat.le_succ n)) (beyond_far2 (Nat.le_succ n)) (beyond_far2 (Nat.le_succ n))).nn.mp
    ((at_ _ _).mpr fun c => c ⟨re fitW (comp swR (pair (n + 1) (n + 1))), (acts_R fitW (vals_app J2) _ _).mpr fun x z => Eqv.of ((R_at _ x z).trans ((L_at _ x (sw z)).trans
      ⟨fun h => ⟨(sw_sw x).symm.trans (congrArg sw h.1), (sw_sw z).symm.trans (congrArg sw h.2)⟩, fun h => ⟨(congrArg sw h.1).trans (sw_sw _), (congrArg sw h.2).trans (sw_sw _)⟩⟩)),
      (acts_L fitW (vals_app J2) _ _).mpr (Is2.refl _)⟩)
  (at_ _ _).mp k fun ⟨_, h1, h2⟩ => have h1 := (acts_R fitW (vals_app J2) _ _).mp h1; have h2 := (acts_L fitW (vals_app J2) _ _).mp h2
    h1.symm.go (x := n + 1) (y := n + 1) ⟨rfl, rfl⟩ fun k => h2.symm.go ((R_at _ _ _).mp k) fun k => sw_ne (n + 1) ((L_at _ _ _).mp k).1

/-! ## The class of N alone, for ✱43·41 and ✱43·411 -/
abbrev justN : den W (Ty.pred1 L.ty) := ⟨fun T => Is2 T no2, fun _ => ⟨fun h => Eqv.of ⟨fun k => (Is2.of_same h).symm.trans k, fun k => (Is2.of_same h).trans k⟩,
  W_once (P := fun q => Is2 q no2) fun _ _ h _ => ((h _ _).mpr id ⟨rfl, rfl⟩).elim⟩⟩
/-- the image of a class, in terms of members -/
theorem vals_img (hF : Fit F) {X : Sym (den F) L} {r : Nat → Nat → Prop} (h : Vals X r) (β : den F K.ty) (x : den F .ind) : holds ((X ʻʻₖ Arg.app K β) x) ↔ ¬¬ im r β.1 x.1 :=
  (holds_ex' fun y => holds_and' (mem1 (k := I) β y) (h.rel hF x y)).trans (ex_num (P := fun y => β.1 y ∧ r x.1 y))
theorem eps_given {X : Sym (den W) L} {r : Nat → Nat → Prop} (h : Vals X r) : ¬¬ ∃ ρ, Given (M := struct W) (.rel K K) (symEps X) ρ := there2.mpr fun c => c
  ((still (a := K.ty) (b := K.ty) (g := fun α β : den W K.ty => Is (im r β.1) α.1) (fun _ _ h => h) (fun _ _ h => h) fun h k => Eqv.of (Is.congr (im_same r k) (Is.of_same h))).congr fun α β =>
    Eqv.of (cls_is fitW α (vals_img fitW h β)).symm)
/-- If Ψ, like D and ᗡ, assigns Λ to N, then Λ ∈ Ψ‘‘{N} and Λ is its image by any relation. -/
theorem null_there {Ψ : Sym (den W) (.rel K L)} {Φ : (Nat → Nat → Prop) → Nat → Prop} (g : ¬¬ ∃ ρ, Given (M := struct W) (.rel K L) Ψ ρ) (h : ∀ α R, holds (Ψ (Arg.app K α) (Arg.app L R)) ↔ Is (Φ R.1) α.1)
    (e : ∀ {q q' : Nat → Nat → Prop}, Is2 q q' → Is (Φ q) (Φ q')) (n : Is (Φ no2) no1) {X : Sym (den W) L} {r : Nat → Nat → Prop} (hX : Vals X r) :
    holds ((X ʻʻʻₖ Ψ ʻʻₖ Arg.app (.cls L) justN) (Arg.app K (cl fitW no1))) := (struct W).stable _ fun c => g fun ⟨_, g⟩ => Far.eps_given hX fun ⟨_, g'⟩ =>
  have m (α : den W K.ty) : holds ((Ψ ʻʻₖ Arg.app (.cls L) justN) (Arg.app K α)) ↔ ¬¬ Is no1 α.1 := (holds_ex' (P := fun T : den W L.ty => Is2 T.1 no2 ∧ Is (Φ T.1) α.1) fun T =>
      holds_and' (mem1 (k := L) justN T) (((rel_of_given g (given_app K α) (given_app L T)).trans (h α T)).trans ⟨fun h c => c h, Is.stable⟩)).trans
    ⟨fun h c => h fun ⟨_, a, b⟩ => c (n.symm.trans ((e a).symm.trans b)), fun h c => h fun h => c ⟨Nu2, Is2.refl _, n.trans h⟩⟩
  have gm : Given (M := struct W) (.cls K) (Ψ ʻʻₖ Arg.app (.cls L) justN) ⟨fun α => Is no1 α, fun _ => ⟨fun h => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same h)), fun c => c ⟨0, fun _ _ h => h.elim⟩⟩⟩ := given1.mpr m
  c ((struct W).holds_ex.mpr fun c => c ⟨cl fitW no1, (struct W).holds_and.mpr ⟨(PStruct.mem_of_given gm (given_app K _)).mpr ((m _).mpr fun c => c fun _ => Eqv.refl _),
    (rel_of_given g' (given_app K _) (given_app K _)).mpr ((cls_is fitW _ (vals_img fitW hX _)).mpr fun _ => Eqv.of ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩)⟩⟩)
end Far

end WithoutRed
end PM
