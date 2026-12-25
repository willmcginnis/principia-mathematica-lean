import PM.WithoutRed.FailsStar41
/-!
  ✱42 for predicative letters and individuals: the propositions that fail on each of the three readings of "predicative"
  (docs/REDUCIBILITY_MAP_RELATIONS.md). ✱42·21 fails too, on the third reading, but not in this structure, where every relation between relations is
  given that regards only their values: see PM/WithoutRed/FailsSupports.lean.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
variable {r : Reading}
/-! ## Classes of classes of classes, and relations between relations -/
theorem lists_flat (f : Nat → den false r K.ty) : Lists (s := false) (r := r) (sʻArg.app (.cls (.cls K)) (Fam (k := .cls K) fun _ => Fam (k := K) f)) f := fun θ => (mem_sum_just (k := K) _ θ).trans (lists_fam f θ)
theorem lists_flatR (f : Nat → den false r J.ty) : Lists2 (s := false) (r := r) (sʻArg.app (.cls (.cls J)) (Fam (k := .cls J) fun _ => Fam (k := J) f)) f := fun θ => (mem_sum_just (k := J) _ θ).trans (lists2_fam f θ)
section
variable {k : Arg} [Fn k]
/-- the relation of fₙ to itself, for every n -/
def Diag (f : Nat → den false r k.ty) : den false r (Arg.rel k k).ty := mk2 k k fun θ η => ∃ n, Given (M := struct false r) k (Arg.app k θ) (f n) ∧ Given (M := struct false r) k (Arg.app k η) (f n)
theorem rel_diag (f : Nat → den false r k.ty) (θ η : den false r k.ty) : holds (symHolds (Arg.app k θ) (Arg.app (.rel k k) (Diag f)) (Arg.app k η)) ↔
    ¬¬ ∃ n, Given (M := struct false r) k (Arg.app k θ) (f n) ∧ Given (M := struct false r) k (Arg.app k η) (f n) := (rel_let _ θ η).trans <| (PStruct.holds_el k _ _).trans
  ⟨fun h c => h fun ⟨_, e, h⟩ => (PStruct.holds_el k _ _).mp h fun ⟨_, e', h⟩ => h fun ⟨n, h, h'⟩ => c ⟨n, e.trans h, e'.trans h'⟩,
   fun h c => c ⟨θ, given_app k θ, (PStruct.holds_el k _ _).mpr fun c => c ⟨η, given_app k η, h⟩⟩⟩
/-- C‘P for a relation P with these values consists of the fₙ. -/
theorem mem_fld {P : Sym (den false r) (.rel k k)} {f : Nat → den false r k.ty} (h : ∀ θ η, holds (symHolds (Arg.app k θ) P (Arg.app k η)) ↔
    ¬¬ ∃ n, Given (M := struct false r) k (Arg.app k θ) (f n) ∧ Given (M := struct false r) k (Arg.app k η) (f n)) (θ : den false r k.ty) :
    holds (Arg.app k θ ∈ₖ symFldCls P) ↔ ¬¬ ∃ n, Given (M := struct false r) k (Arg.app k θ) (f n) :=
  have rg : Reg (M := struct false r) k (symFldCls P) := Reg.ex fun η => (reg_rel P (Arg.app k η)).or (reg_relR P (Arg.app k η))
  (mem_reg rg θ).trans (holds_ex.trans ⟨fun a c => a fun ⟨η, a⟩ => a ⟨fun a => (h θ η).mp a fun ⟨n, a, _⟩ => c ⟨n, a⟩, fun a => (h η θ).mp a fun ⟨n, _, a⟩ => c ⟨n, a⟩⟩,
    fun a c => a fun ⟨n, a⟩ => c ⟨θ, fun k => k.1 ((h θ θ).mpr fun c => c ⟨n, a, a⟩)⟩⟩)
omit [Fn k] in
theorem even_field : Even (s := false) (r := r) (k := .cls k) (l := .rel k k) (symFldCls (k := k)) := even_cls fun _ => Reg.ex fun _ => (reg_relM _ _).or (reg_relM _ _)
omit [Fn k] in
/-- The members of a class given by α are those of α. -/
theorem mem_same {X : Sym (den false r) (.cls k)} {α : den false r (Ty.pred1 k.ty)} (g : Given (M := struct false r) (.cls k) X α) (θ : den false r k.ty) :
    holds (Arg.app k θ ∈ₖ Arg.app (.cls k) α) ↔ holds (Arg.app k θ ∈ₖ X) := (mem_let α θ).trans ((g θ).symm.trans (mem_of_given g (given_app k θ)).symm)
end
theorem desc_two {k : Arg} {Φ G : Sym (den false r) k → QF (den false r)} (h : holds (symDesc Φ G)) : ¬¬ ∃ θ, holds (Φ (Arg.app k θ)) ∧ holds (G (Arg.app k θ)) := fun c =>
  holds_ex.mp h fun ⟨θ, h⟩ => have h := holds_and.mp h; c ⟨θ, (holds_iff.mp (h.1 θ)).mpr (eq_let.mpr fun c => c (given_app _ _)), h.2⟩
/-- If C‘P consists of the relations of aₙ to everything, then ṡ‘C‘P is not given, and C‘ṡ‘C‘P does not exist. -/
theorem no_step {P : den false r (Arg.rel J J).ty} (h : ∀ θ, holds (rl θ ∈ₖ symFldCls (Arg.app (.rel J J) P)) ↔ ¬¬ ∃ n, Given (M := struct false r) J (rl θ) (on n)) {G : Sym (den false r) K → QF (den false r)} :
    ¬ holds (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel J J) P)) G) := fun a => desc_some a fun ⟨_, a⟩ => desc_fun (k := .cls J) (l := .rel J J) even_field a fun ⟨α, g, a⟩ =>
  (lacks_rsum fun θ => (mem_same (k := J) g θ).trans (h θ) : Lacks (M := struct false r) J (ṡʻcr α)).no_rel_right a
/-- The same one step up: C‘P consists of the relations of these relations to themselves. -/
abbrev H : Arg := .rel J J
abbrev selves (n : Nat) : den false r H.ty := Diag (k := J) fun _ => on n
theorem no_step2 {G : Sym (den false r) K → QF (den false r)} : ¬ holds (s := false) (r := r) (symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel H H) (Diag (k := H) selves)))) G) := fun a =>
  desc_some a fun ⟨_, a⟩ => desc_two (k := .cls J) a fun ⟨β, a, b⟩ => desc_fun (k := .cls H) (l := .rel H H) even_field a fun ⟨α, g, a⟩ =>
    have m (P : den false r H.ty) : holds (Arg.app H P ∈ₖ Arg.app (.cls H) α) ↔ ¬¬ ∃ n, Given (M := struct false r) H (Arg.app H P) (selves n) := (mem_same (k := H) g P).trans (mem_fld (k := H) (rel_diag (k := H) selves) P)
    have ⟨ρ, gρ⟩ := given_reg2 (s := false) (r := r) (k := J) (l := J) (R := ṡʻArg.app (.cls H) α) (fun Y => Reg.ex fun P => (reg_const _).and (reg_rel (Arg.app H P) Y)) (fun X => Reg.ex fun P => (reg_const _).and (reg_relR (Arg.app H P) X))
    have v (θ η : den false r J.ty) : holds (symHolds (rl θ) (ṡʻArg.app (.cls H) α) (rl η)) ↔ ¬¬ ∃ n, Given (M := struct false r) J (rl θ) (on n) ∧ Given (M := struct false r) J (rl η) (on n) :=
      (rel_of_given gρ (given_app J θ) (given_app J η)).trans (holds_ex.trans
        ⟨fun a c => a fun ⟨P, a⟩ => have a := holds_and.mp a; (m P).mp a.1 fun ⟨n, e⟩ => (rel_diag (k := J) (fun _ => on n) θ η).mp ((reg_relM (k := J) (l := J) (rl θ) (rl η) _ _ e).mp a.2) fun ⟨_, a⟩ => c ⟨n, a⟩,
         fun a c => a fun ⟨n, a⟩ => c ⟨selves n, holds_and.mpr ⟨(m _).mpr fun c => c ⟨n, given_app H _⟩, (rel_diag (k := J) (fun _ => on n) θ η).mpr fun c => c ⟨0, a⟩⟩⟩⟩)
    have ⟨_, gC⟩ := given_reg2 (s := false) (r := r) (k := .cls J) (l := H) (R := 𝐂ₖ) (fun Y => reg_eq (symFldCls Y)) (fun X => even_field.reg X)
    holds_eq.mp ((rel_of_given gC (given_app (.cls J) β) gρ).mp a) fun ⟨_, g1, g2⟩ => (lacks_rsum fun θ => (mem_same (k := J) (g2.trans g1.symm) θ).trans (mem_fld (k := J) (fun θ η =>
      (((rel_let ρ θ η).trans (gρ θ η).symm).trans (rel_of_given gρ (given_app J θ) (given_app J η)).symm).trans (v θ η)) θ) : Lacks (M := struct false r) J (ṡʻcr β)).no_rel_right b
/-! A relation of individuals to classes, the converse of `Enum f` -/
theorem ok2_num' {A : Dom} (hA : A.pt = false) (f : A.T → Nat → Prop) : Ok2 r (dom false r .ind) A fun (y : Pt) θ => f θ (num y) := by
  unfold Ok2; rw [hA]; exact fun _ θ => inv_num (f θ)
def EnumC (f : Nat → den false r K.ty) : den false r (Arg.rel I K).ty :=
  ⟨fun (y : Pt) θ => Given (M := struct false r) K (cl θ) (f (num y)), fun _ => ok2_num' (Fn.pt (k := K) false r) fun θ n => Given (M := struct false r) K (cl θ) (f n)⟩
theorem conv_enum (f : Nat → den false r K.ty) : Given (M := struct false r) (.rel K I) (Arg.app (.rel I K) (EnumC f))̆ₖ (Enum (k := K) f) := fun θ y =>
  (rel_let (k := I) (l := K) (EnumC f) y θ).trans <| (PStruct.holds_el K _ _).trans <| ((PStruct.holds_el K _ _).trans Iff.rfl).symm
theorem lists_conv (f : Nat → den false r K.ty) : Lists ((Arg.app (.rel I K) (EnumC f))̆ₖ ʻʻₖ cl allI) f := fun θ =>
  have hr : Reg (M := struct false r) K ((Arg.app (.rel I K) (EnumC f))̆ₖ ʻʻₖ cl allI) := Reg.ex fun y : den false r .ind => (reg_const _).and (reg_rel (l := I) _ y)
  have e (y : den false r .ind) : holds (symHolds (k := K) (l := I) (cl θ) (Arg.app (.rel I K) (EnumC f))̆ₖ y) ↔ holds (symHolds (k := K) (l := I) (cl θ) (rk (Enum (k := K) f)) y) :=
    ((rel_of_given (conv_enum f) (given_app K θ) (given_app I y)).trans (conv_enum f θ y)).trans (rel_let (k := K) (l := I) _ θ y).symm
  (mem_reg hr θ).trans <| (holds_ex.trans (not_congr (not_congr (exists_congr fun y => holds_and.trans (and_congr Iff.rfl (e y)))))).trans <|
    (not_congr (not_congr (exists_congr fun y => and_congr Iff.rfl (rel_enum (k := K) f θ y)))).trans
      ⟨fun a c => a fun ⟨_, _, e⟩ => e fun e => c ⟨_, e⟩, fun a c => a fun ⟨n, e⟩ => c ⟨(.b n : Pt), in_let (α := allI) trivial, fun c => c e⟩⟩
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## ✱42 -/
/-- ✱42·1 `s‘s‘‘κ = s‘s‘κ`: κ has one member, the class of the classes of one aₙ alone. The other side is that sum, and is not given. -/
theorem fails_42_1 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls K)).ty), QThm (Sf V) (sʻ𝐬ₖ ʻʻₖ Arg.app (.cls (.cls K)) κ =ₖ sʻsʻArg.app (.cls (.cls K)) κ) := fun h =>
  (lacks_sum (lists_flat oneA)).no_eq_right (sound_contexts (hS _) (h (den false r) (Fam (k := .cls K) fun _ => ones)))
/-- ✱42·11 `p‘p‘‘κ = p‘s‘κ` -/
theorem fails_42_11 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls K)).ty), QThm (Sf V) (pʻ𝐩ₖ ʻʻₖ Arg.app (.cls (.cls K)) κ =ₖ pʻsʻArg.app (.cls (.cls K)) κ) := fun h =>
  (lacks_product (lists_flat butA)).no_eq_right (sound_contexts (hS _) (h (den false r) (Fam (k := .cls K) fun _ => buts)))
/-- ✱42·12 `ṡ‘ṡ‘‘λ = ṡ‘s‘λ` -/
theorem fails_42_12 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls (.cls J)).ty), QThm (Sf V) (ṡʻ𝐬̇ₖ ʻʻₖ Arg.app (.cls (.cls J)) lam =ₖ ṡʻsʻArg.app (.cls (.cls J)) lam) := fun h =>
  (lacks_rsum (lists_flatR on)).no_eq_right (sound_contexts (hS _) (h (den false r) (Fam (k := .cls J) fun _ => onesR)))
/-- ✱42·13 `ṗ‘ṗ‘‘λ = ṗ‘s‘λ` -/
theorem fails_42_13 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls (.cls J)).ty), QThm (Sf V) (ṗʻ𝐩̇ₖ ʻʻₖ Arg.app (.cls (.cls J)) lam =ₖ ṗʻsʻArg.app (.cls (.cls J)) lam) := fun h =>
  (lacks_rproduct (lists_flatR fun n => cyl (butA n))).no_eq_right (sound_contexts (hS _) (h (den false r) (Fam (k := .cls J) fun _ => butsR)))
/-- ✱42·2 `C‘ṡ‘C‘P = s‘C‘‘C‘P = F‘‘C‘P = F²⃗‘P`: C‘P consists of the relations of aₙ to everything, and its sum is not given. -/
theorem fails_42_2 : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel J J).ty), QThm (Sf V) (symGiven (Arg.app (.rel J J) P)) → QThm (Sf V) (QF.and (QF.and
    (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel J J) P)) fun γ => symDesc (𝐂ₖ ʻₖ Arg.app (.rel J J) P) fun α => γ =ₖ sʻ𝐂ₖ ʻʻₖ α)
    (symDesc (𝐂ₖ ʻₖ Arg.app (.rel J J) P) fun α => symDesc (𝐂ₖ ʻₖ Arg.app (.rel J J) P) fun β => sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ β))
    (symDesc (𝐂ₖ ʻₖ Arg.app (.rel J J) P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ Arg.app (.rel J J) P) fun γ => 𝐅ₖ ʻʻₖ α =ₖ γ)) := fun h =>
  no_step (mem_fld (k := J) (rel_diag (k := J) on)) (holds_and.mp (holds_and.mp (sound_contexts (hS _) (h (den false r) (Diag (k := J) on) (symGiven_app _ _)))).1).1
/-- ✱42·22, a chain of eight descriptions, of which the fourth is `C‘ṡ‘C‘ṡ‘C‘P`: P holds between P₀, P₁, … and themselves, Pₙ between the relation of aₙ to everything and itself.
    So C‘ṡ‘C‘P consists of the relations of aₙ to everything. -/
theorem fails_42_22 : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel H H).ty), QThm (Sf V) (symGiven (Arg.app (.rel H H) P)) → QThm (Sf V) (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun α => symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun β => sʻsʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ sʻ𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel H H) P)) fun γ => sʻ𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ sʻ𝐂ₖ ʻʻₖ γ)) (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel H H) P)) fun γ => symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel H H) P))) fun δ => sʻ𝐂ₖ ʻʻₖ γ =ₖ δ)) (symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel H H) P))) fun δ => symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun α => δ =ₖ sʻ𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α)) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun α => symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun β => sʻ𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ 𝐅ₖ ʻʻₖ β)) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel H H) P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ Arg.app (.rel H H) P) fun γ => 𝐅ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ γ)) (symDesc (𝐅²ₖ⃗ₖ ʻₖ Arg.app (.rel H H) P) fun γ => symDesc (𝐅³ₖ⃗ₖ ʻₖ Arg.app (.rel H H) P) fun δ => 𝐅ₖ ʻʻₖ γ =ₖ δ)) := fun h =>
  have h := holds_and.mp (holds_and.mp (holds_and.mp (holds_and.mp (holds_and.mp (sound_contexts (hS _) (h (den false r) (Diag (k := H) selves) (symGiven_app _ _)))).1).1).1).1
  desc_two h.2 fun ⟨_, _, a⟩ => no_step2 a
/-- ✱42·3 `s‘s‘‘R⃗‘‘α = s‘R‘‘α` -/
theorem fails_42_3 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (α : V K.ty), QThm (Sf V) (sʻ𝐬ₖ ʻʻₖ (rk R)⃗ₖ ʻʻₖ cl α =ₖ sʻrk R ʻʻₖ cl α) := fun h =>
  (lacks_sum (allI_lists oneA)).no_eq_right (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneA) allI))
/-- ✱42·31 `s‘s‘‘R⃖‘‘α = s‘R̆‘‘α` -/
theorem fails_42_31 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel I K).ty) (α : V K.ty), QThm (Sf V) (sʻ𝐬ₖ ʻʻₖ (Arg.app (.rel I K) R)⃖ₖ ʻʻₖ cl α =ₖ sʻ(Arg.app (.rel I K) R)̆ₖ ʻʻₖ cl α) := fun h =>
  (lacks_sum (lists_conv oneA)).no_eq_right (sound_contexts (hS _) (h (den false r) (EnumC oneA) allI))
end
end WithoutRed
end PM
