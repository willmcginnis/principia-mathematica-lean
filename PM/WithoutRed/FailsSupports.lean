import PM.WithoutRed.Supports
import PM.WithoutRed.SumsNotGiven
/-!
  ✱41·32, ✱41·33 and ✱42·21 for predicative letters and relations between individuals: they fail on the third reading of "predicative"
  (docs/REDUCIBILITY_MAP_RELATIONS.md). What is not given is here a class of relations, or a relation between relations.

  dᵢ is the relation of the number i to itself alone. ✱41·32 is `Cnv‘‘ṗ‘‘κ = ṗ‘‘Cnv‘‘‘κ`. κ consists of the class of d₀ alone, that of d₂ alone, that of d₄ alone, and
  so on. The class ṗ‘‘Cnv‘‘‘κ would have d₀, d₂, d₄, … for its members, and in the structure of PM/WithoutRed/Supports.lean no such class is given; every product here is
  one of a class with one member, and is given. In ✱42·21 the sum ṡ‘C‘P would be the relation of d₀ to itself, d₂ to itself, and so on.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
/-! ## Kinds of which every class is given that regards the values only -/
namespace PStruct
variable {M : PStruct} {k l : Arg}
/-- every function of things of the kind k is there -/
def All1 (M : PStruct) (k : Arg) : Prop := ∀ P : M.den k.ty → Prop, ∃ φ : M.den (Ty.pred1 k.ty), ∀ θ, M.ap1 φ θ ↔ P θ
def All2 (M : PStruct) (k l : Arg) : Prop := ∀ P : M.den k.ty → M.den l.ty → Prop, ∃ φ : M.den (Ty.pred2 k.ty l.ty), ∀ θ η, M.ap2 φ θ η ↔ P θ η
theorem nn_stable (p : QF M.den) : M.holds p ↔ ¬¬ M.holds p := ⟨fun h c => c h, M.stable p⟩
theorem All1.given (h : All1 M k) {α : Sym M.den (.cls k)} (r : Reg k α) : ∃ φ, Given (.cls k) α φ :=
  have ⟨φ, e⟩ := h fun θ => M.holds (α (Arg.app k θ))
  ⟨φ, given_cls fun θ χ g => (r θ χ g).trans ((nn_stable _).trans (not_congr (not_congr (e χ).symm)))⟩
theorem All2.given (h : All2 M k l) {R : Sym M.den (.rel k l)} (r1 : ∀ Y, Reg k fun X => R X Y) (r2 : ∀ X, Reg l (R X)) : ∃ ρ, Given (.rel k l) R ρ :=
  have ⟨φ, e⟩ := h fun θ η => M.holds (R (Arg.app k θ) (Arg.app l η))
  ⟨φ, given_rel fun θ χ η ζ g g' => ((r1 _ θ χ g).trans (r2 _ η ζ g')).trans ((nn_stable _).trans (not_congr (not_congr (e χ ζ).symm)))⟩
theorem All1.mem (h : All1 M k) {α : Sym M.den (.cls k)} (r : Reg k α) (θ : M.den k.ty) : M.holds (Arg.app k θ ∈ₖ α) ↔ M.holds (α (Arg.app k θ)) :=
  have ⟨_, g⟩ := h.given r
  mem_of_given g (given_app _ _)
theorem All2.rel (h : All2 M k l) {R : Sym M.den (.rel k l)} (r1 : ∀ Y, Reg k fun X => R X Y) (r2 : ∀ X, Reg l (R X)) (θ : M.den k.ty) (η : M.den l.ty) :
    M.holds (symHolds (Arg.app k θ) R (Arg.app l η)) ↔ M.holds (R (Arg.app k θ) (Arg.app l η)) :=
  have ⟨_, g⟩ := h.given r1 r2
  rel_of_given g (given_app _ _) (given_app _ _)
section
variable [M.Leibniz]
/-- θ = X, X being given by φ -/
theorem eq_given' {X : Sym M.den k} {θ φ : M.den k.ty} (g : Given k X φ) : M.holds (Arg.app k θ =ₖ X) ↔ ¬¬ Given k (Arg.app k θ) φ :=
  holds_eq.trans ⟨fun h c => h fun ⟨_, h1, h2⟩ => c (h1.trans (h2.both g)), fun h c => h fun h => c ⟨φ, h, g⟩⟩
theorem desc_both {Φ G : Sym M.den k → QF M.den} (h : M.holds (symDesc Φ G)) : ¬¬ ∃ θ, M.holds (Φ (Arg.app k θ)) ∧ M.holds (G (Arg.app k θ)) := fun c =>
  M.holds_ex.mp h fun ⟨θ, h⟩ => have h := M.holds_and.mp h
    c ⟨θ, (M.holds_iff.mp (h.1 θ)).mpr (holds_eq.mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩), h.2⟩
/-- X = FY as a function of Y, for an F whose values regard those of Y -/
theorem reg_eqF {F : Sym M.den l → Sym M.den k} (h : ∀ θ χ, Given l (Arg.app l θ) χ → ∀ φ, Given k (F (Arg.app l θ)) φ ↔ Given k (F (Arg.app l χ)) φ) (X : Sym M.den k) : Reg l fun Y => X =ₖ F Y :=
  fun θ χ e => holds_eq.trans ((not_congr (not_congr (exists_congr fun φ => and_congr Iff.rfl (h θ χ e φ)))).trans holds_eq.symm)
end
end PStruct
namespace Supports
open Exchange (Corr even_ne_odd)
open PStruct
abbrev I : Arg := .ind .ind
abbrev J : Arg := .rel I I
abbrev F : Arg := .cls J
abbrev H : Arg := .rel J J
theorem all1 {k : Arg} (h : (dom k.ty).low = false) : All1 struct k := fun P => make1 k.ty 0 P fun _ c => Bool.noConfusion (h.symm.trans c)
theorem all2 {k l : Arg} (h : (dom k.ty).low = false ∨ (dom l.ty).low = false) : All2 struct k l := fun P => make2 k.ty l.ty 0 P fun _ c c' =>
  h.elim (fun h => Bool.noConfusion (h.symm.trans c)) fun h => Bool.noConfusion (h.symm.trans c')
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
abbrev lj (θ : den J.ty) : Sym den J := Arg.app J θ
/-- what a relation between individuals says -/
abbrev vj (θ : den J.ty) (x y : Nat) : Prop := struct.ap2 (a := .ind) (b := .ind) θ x y
theorem hj (θ : den J.ty) (x y : Nat) : holds (symHolds (k := I) (l := I) (x : den .ind) (lj θ) (y : den .ind)) ↔ ¬¬ vj θ x y :=
  rel_of_given (M := struct) (k := I) (l := I) (X := (x : den .ind)) (Y := (y : den .ind)) (χ := (x : den .ind)) (η := (y : den .ind)) (given_app J θ) rfl rfl
theorem vj_rel {e : Corr} {θ η : den J.ty} (h : (dom J.ty).rel e θ η) (x y : Nat) : vj θ x y ↔ vj η (e.to x) (e.to y) :=
  app2 (A := points) (B := points) (some id) (some id) 0 (fits .ind) (fits .ind) rfl h rfl rfl
/-! ## The relation of i to itself alone -/
theorem pos_one (x i : Nat) : pos x [i] = 0 ↔ x = i := by
  show (bif Nat.beq x i then 0 else 0 + 1) = 0 ↔ x = i
  cases h : Nat.beq x i with
  | true => exact ⟨fun _ => Nat.eq_of_beq_eq_true h, fun _ => rfl⟩
  | false => exact ⟨fun k => (nomatch k), fun k => by rw [k, beq_self] at h; exact Bool.noConfusion h⟩
def d (i : Nat) : den J.ty := (([i], fun a b _ => a = 0 ∧ b = 0) : List Nat × (Nat → Nat → Bool → Prop))
theorem d_val (i x y : Nat) : vj (d i) x y ↔ x = i ∧ y = i := and_congr (pos_one x i) (pos_one y i)
/-- θ has the values of dᵢ. -/
def IsD (θ : den J.ty) (i : Nat) : Prop := ∀ x y : Nat, ¬¬ vj θ x y ↔ (x = i ∧ y = i)
theorem isD_given {θ : den J.ty} {i : Nat} : Given (M := struct) J (lj θ) (d i) ↔ IsD θ i :=
  have s (x y : Nat) : ¬¬ vj (d i) x y ↔ (x = i ∧ y = i) := (nn (d_val i x y)).trans ⟨fun h => ⟨Decidable.byContradiction fun c => h fun h => c h.1, Decidable.byContradiction fun c => h fun h => c h.2⟩, fun h c => c h⟩
  ⟨fun h x y => (h x y).trans (s x y), fun h x y => (h x y).trans (s x y).symm⟩
theorem isD_d (i : Nat) : IsD (d i) i := isD_given.mp (given_app J _)
theorem isD_one {θ : den J.ty} {i j : Nat} (h : IsD θ i) (k : IsD θ j) : i = j := ((k i i).mp ((h i i).mpr ⟨rfl, rfl⟩)).1
theorem isD_stable {θ : den J.ty} {i : Nat} (h : ¬¬ IsD θ i) : IsD θ i := fun x y =>
  ⟨fun a => ⟨Decidable.byContradiction fun c => h fun h => c ((h x y).mp a).1, Decidable.byContradiction fun c => h fun h => c ((h x y).mp a).2⟩, fun a c => h fun h => (h x y).mpr a c⟩
theorem isD_rel {e : Corr} {θ η : den J.ty} (h : (dom J.ty).rel e θ η) (i : Nat) : IsD θ i ↔ IsD η (e.to i) :=
  have inj {x y : Nat} (k : e.to x = e.to y) : x = y := (e.of_to x).symm.trans ((congrArg e.of k).trans (e.of_to y))
  ⟨fun k x y => by
    have a := (nn (vj_rel h (e.of x) (e.of y))).symm.trans (k (e.of x) (e.of y))
    rw [e.to_of, e.to_of] at a
    exact a.trans ⟨fun b => ⟨(e.to_of x).symm.trans (congrArg e.to b.1), (e.to_of y).symm.trans (congrArg e.to b.2)⟩, fun b => ⟨(congrArg e.of b.1).trans (e.of_to i), (congrArg e.of b.2).trans (e.of_to i)⟩⟩,
   fun k x y => (nn (vj_rel h x y)).trans ((k _ _).trans ⟨fun b => ⟨inj b.1, inj b.2⟩, fun b => ⟨congrArg e.to b.1, congrArg e.to b.2⟩⟩)⟩
theorem isD_congr {θ η : den J.ty} (h : Given (M := struct) J (lj θ) η) {i : Nat} : IsD θ i ↔ IsD η i :=
  ⟨fun k x y => (h x y).symm.trans (k x y), fun k x y => (h x y).trans (k x y)⟩
/-! ## d₀, d₂, d₄, …: neither their class is given, nor the relation of each to itself -/
theorem swap_even (n : Nat) : ∃ e : Corr, n ≤ e.deg ∧ e.to (2 * n) = 2 * n + 1 :=
  have h1 : n ≤ 2 * n := Nat.le_trans (Nat.le_add_right n n) (Nat.le_of_eq (Nat.two_mul n).symm)
  ⟨.swap n (2 * n) (2 * n + 1) h1 (Nat.le_succ_of_le h1), Nat.le_refl n, ite_eq_left (c := 2 * n = 2 * n) rfl⟩
theorem lacks_class {X : Sym den F} (h : ∀ θ, holds (X (lj θ)) ↔ ¬¬ ∃ i, IsD θ (2 * i)) : Lacks (M := struct) F X := fun φ g =>
  have ⟨n, k⟩ := prop1 φ rfl
  have ⟨e, he, e1⟩ := swap_even n
  (holds_el J _ _).mp ((g (d (2 * n))).mp ((h _).mpr fun c => c ⟨n, isD_d _⟩)) fun ⟨χ, a, b⟩ =>
    have ⟨(η : den J.ty), r⟩ := (dom J.ty).total e χ
    have o : IsD η (2 * n + 1) := e1 ▸ (isD_rel r (2 * n)).mp ((isD_congr a).mp (isD_d _))
    (h η).mp ((g η).mpr ((holds_el J _ _).mpr fun c => c ⟨η, given_app J η, (nn (k e he χ η r)).mp b⟩)) fun ⟨i, q⟩ => even_ne_odd i n (isD_one q o)
theorem lacks_rel {X : Sym den H} (h : ∀ θ η, holds (X (lj θ) (lj η)) ↔ ¬¬ ∃ i, IsD θ (2 * i) ∧ IsD η (2 * i)) : Lacks (M := struct) H X := fun φ g =>
  have ⟨n, k⟩ := prop2 φ rfl rfl
  have ⟨e, he, e1⟩ := swap_even n
  (holds_el J _ _).mp ((g (d (2 * n)) (d (2 * n))).mp ((h _ _).mpr fun c => c ⟨n, isD_d _, isD_d _⟩)) fun ⟨χ, a, b⟩ => (holds_el J _ _).mp b fun ⟨ζ, _, b⟩ =>
    have ⟨(η : den J.ty), r⟩ := (dom J.ty).total e χ
    have ⟨(ξ : den J.ty), r'⟩ := (dom J.ty).total e ζ
    have o : IsD η (2 * n + 1) := e1 ▸ (isD_rel r (2 * n)).mp ((isD_congr a).mp (isD_d _))
    (h η ξ).mp ((g η ξ).mpr ((holds_el J _ _).mpr fun c => c ⟨η, given_app J η, (holds_el J _ _).mpr fun c => c ⟨ξ, given_app J ξ, (nn (k e he χ η ζ ξ r r')).mp b⟩⟩)) fun ⟨i, q, _⟩ => even_ne_odd i n (isD_one q o)
/-! ## The class of dᵢ alone -/
abbrev lf (L : den F.ty) : Sym den F := Arg.app F L
/-- the members of X are the relations with the values of dᵢ. -/
def Just (X : Sym den F) (i : Nat) : Prop := ∀ θ, holds (X (lj θ)) ↔ IsD θ i
theorem fixes {e : Corr} {i : Nat} (h : i + 1 ≤ e.deg) : e.to i = i := e.fixed i h
theorem some_just (i : Nat) : ∃ L : den F.ty, Just (lf L) i :=
  have ⟨L, h⟩ := make1 J.ty 0 (fun θ => IsD θ i) fun _ _ => ⟨i + 1, fun e he x y r => (isD_rel r i).trans (by rw [fixes he])⟩
  ⟨L, fun θ => (holds_el J _ _).trans ⟨fun a => isD_stable fun c => a fun ⟨χ, g, a⟩ => a fun a => c ((isD_congr g).mpr ((h χ).mp a)), fun a c => c ⟨θ, given_app J θ, fun c => c ((h θ).mpr a)⟩⟩⟩
theorem just_mem {L : den F.ty} {i : Nat} (h : Just (lf L) i) (θ : den J.ty) : holds (lj θ ∈ₖ lf L) ↔ IsD θ i := (mem_of_given (given_app F L) (given_app J θ)).trans (h θ)
theorem just_congr {L L' : den F.ty} (g : Given (M := struct) F (lf L) L') {i : Nat} : Just (lf L) i ↔ Just (lf L') i := ⟨fun h θ => (g θ).symm.trans (h θ), fun h θ => (g θ).trans (h θ)⟩
theorem just_given {X : Sym den F} {L : den F.ty} {i : Nat} (h : Just X i) (k : Just (lf L) i) : Given (M := struct) F X L := fun θ => (h θ).trans (k θ).symm
theorem just_eq {X : Sym den F} {i : Nat} (h : Just X i) (L : den F.ty) : holds (lf L =ₖ X) ↔ ¬¬ Just (lf L) i :=
  have ⟨_, k⟩ := some_just i
  (eq_given' (just_given h k)).trans (nn ⟨fun g θ => (g θ).trans (k θ), fun j => just_given j k⟩)
/-- ṗ‘λ and ṡ‘λ, for the class λ of dᵢ alone -/
theorem product_just {L : den F.ty} {i : Nat} (h : Just (lf L) i) : Given (M := struct) J (ṗʻlf L) (d i) := fun x y =>
  ⟨fun a => (hj (d i) x y).mp (holds_imp.mp (a (d i)) ((just_mem h _).mpr (isD_d i))), fun a θ => holds_imp.mpr fun m => (hj θ x y).mpr (((just_mem h θ).mp m x y).mpr ((isD_d i x y).mp a))⟩
theorem sum_just {L : den F.ty} {i : Nat} (h : Just (lf L) i) : Given (M := struct) J (ṡʻlf L) (d i) := fun x y =>
  ⟨fun a c => holds_ex.mp a fun ⟨θ, a⟩ => have a := holds_and.mp a; (isD_d i x y).mpr (((just_mem h θ).mp a.1 x y).mp ((hj θ x y).mp a.2)) c, fun a => holds_ex.mpr fun c => c ⟨d i, holds_and.mpr ⟨(just_mem h _).mpr (isD_d i), (hj (d i) x y).mpr a⟩⟩⟩
/-! ## Cnv is given, and Cnv‘‘λ is λ for that class -/
theorem holds_cnv (θ η : den J.ty) : holds ((𝐂𝐧𝐯ₖ : Sym den (.rel J J)) (lj θ) (lj η)) ↔ ∀ x y : Nat, ¬¬ vj θ x y ↔ ¬¬ vj η y x :=
  ⟨fun h x y => (hj θ x y).symm.trans ((holds_iff.mp (h (x : den .ind) (y : den .ind))).trans (hj η y x)), fun h (x y : Nat) => holds_iff.mpr ((hj θ x y).trans ((h x y).trans (hj η y x).symm))⟩
theorem given_cnv : ∃ ρ, Given (M := struct) (.rel J J) 𝐂𝐧𝐯ₖ ρ :=
  have ⟨ρ, h⟩ := make2 J.ty J.ty 0 (fun θ η => ∀ x y : Nat, ¬¬ vj θ x y ↔ ¬¬ vj η y x) fun _ _ _ => ⟨0, fun e _ θ θ' η η' r r' =>
    ⟨fun a x y => by have a := (nn (vj_rel r (e.of x) (e.of y))).symm.trans ((a (e.of x) (e.of y)).trans (nn (vj_rel r' (e.of y) (e.of x)))); rw [e.to_of, e.to_of] at a; exact a,
     fun a x y => (nn (vj_rel r x y)).trans ((a _ _).trans (nn (vj_rel r' y x)).symm)⟩⟩
  ⟨ρ, given_rel fun θ χ η ζ g g' => (holds_cnv θ η).trans
    ⟨fun a c => c ((h χ ζ).mpr fun x y => (g x y).symm.trans ((a x y).trans (g' y x))), fun a x y =>
      have s {p q : Prop} (h : ¬¬ (¬¬ p ↔ ¬¬ q)) : ¬¬ p ↔ ¬¬ q := ⟨fun a c => h fun h => h.mp a c, fun a c => h fun h => h.mpr a c⟩
      (g x y).trans ((s fun c => a fun a => c ((h χ ζ).mp a x y)).trans (g' y x).symm)⟩⟩
theorem cnv_just {L : den F.ty} {i : Nat} (h : Just (lf L) i) : Just (𝐂𝐧𝐯ₖ ʻʻₖ lf L) i := fun θ =>
  have ⟨_, g⟩ := given_cnv
  holds_ex.trans ⟨fun a => isD_stable fun c => a fun ⟨η, a⟩ => have a := holds_and.mp a
      have b := (holds_cnv θ η).mp ((rel_of_given g (given_app J θ) (given_app J η)).mp a.2)
      c fun x y => (b x y).trans (((just_mem h η).mp a.1 y x).trans And.comm),
    fun a c => c ⟨d i, holds_and.mpr ⟨(just_mem h _).mpr (isD_d i), (rel_of_given g (given_app J θ) (given_app J (d i))).mpr ((holds_cnv θ _).mpr fun x y =>
      (a x y).trans (And.comm.trans (isD_d i y x).symm))⟩⟩⟩
/-! ## κ, and Cnv‘‘‘κ, consist of the class of d₀ alone, that of d₂ alone, and so on -/
def Evens (A : Sym den (.cls F)) : Prop := ∀ L : den F.ty, holds (lf L ∈ₖ A) ↔ ¬¬ ∃ i, Just (lf L) (2 * i)
theorem some_evens : ∃ κ : den (Arg.cls F).ty, Evens (Arg.app (.cls F) κ) :=
  have ⟨κ, h⟩ := all1 (k := F) rfl fun L => ∃ i, Just (lf L) (2 * i)
  ⟨κ, fun L => (mem_of_given (given_app (.cls F) κ) (given_app F L)).trans ((holds_el F _ _).trans
    ⟨fun a c => a fun ⟨_, g, a⟩ => a fun a => have ⟨i, a⟩ := (h _).mp a; c ⟨i, (just_congr g).mpr a⟩, fun a c => a fun a => c ⟨L, given_app F L, fun c => c ((h L).mpr a)⟩⟩)⟩
theorem cnv_evens {A : Sym den (.cls F)} (h : Evens A) : Evens (𝐂𝐧𝐯ₖ ʻʻʻₖ A) := fun L =>
  have eps (L B : den F.ty) : holds (symHolds (lf L) (symEps 𝐂𝐧𝐯ₖ) (lf B)) ↔ holds (lf L =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ lf B) :=
    (all2 (k := F) (l := F) (.inl rfl)).rel (R := symEps 𝐂𝐧𝐯ₖ) (fun _ => reg_eq _) (fun X => reg_eqF (k := F) (l := F) (F := fun β => 𝐂𝐧𝐯ₖ ʻʻₖ β) (fun B B' g _ =>
      have e (θ : den J.ty) : holds ((𝐂𝐧𝐯ₖ ʻʻₖ lf B) (lj θ)) ↔ holds ((𝐂𝐧𝐯ₖ ʻʻₖ lf B') (lj θ)) := holds_ex.trans ((nn (exists_congr fun _ => holds_and.trans ((and_congr (reg_el (k := F) _ B B' g) Iff.rfl).trans holds_and.symm))).trans holds_ex.symm)
      ⟨fun g θ => (e θ).symm.trans (g θ), fun g θ => (e θ).trans (g θ)⟩) X) L B
  ((all1 (k := F) rfl).mem (α := 𝐂𝐧𝐯ₖ ʻʻʻₖ A) (Reg.ex fun B => (reg_const _).and (reg_rel _ (lf B))) L).trans (holds_ex.trans
    ⟨fun a c => a fun ⟨B, a⟩ => have a := holds_and.mp a; (h B).mp a.1 fun ⟨i, j⟩ => (just_eq (cnv_just j) L).mp ((eps L B).mp a.2) fun k => c ⟨i, k⟩,
     fun a c => a fun ⟨i, j⟩ => c ⟨L, holds_and.mpr ⟨(h L).mpr fun c => c ⟨i, j⟩, (eps L L).mpr ((just_eq (cnv_just j) L).mpr fun c => c j)⟩⟩⟩)
/-- For ṗ or ṡ, whose value for the class of dᵢ alone is dᵢ, the class of its values for these classes is not given. -/
theorem lacks_values {G : Sym den F → Sym den J} (hG : ∀ {L : den F.ty} {i : Nat}, Just (lf L) i → Given (M := struct) J (G (lf L)) (d i))
    (hr : ∀ L L', Given (M := struct) F (lf L) L' → ∀ φ, Given (M := struct) J (G (lf L)) φ ↔ Given (M := struct) J (G (lf L')) φ) {A : Sym den (.cls F)} (h : Evens A) :
    Lacks (M := struct) F ((fun X Y => X =ₖ G Y : Sym den (.rel J F)) ʻʻₖ A) := lacks_class fun θ =>
  have at_ (L : den F.ty) : holds (symHolds (lj θ) (fun X Y => X =ₖ G Y : Sym den (.rel J F)) (lf L)) ↔ holds (lj θ =ₖ G (lf L)) :=
    (all2 (k := J) (l := F) (.inr rfl)).rel (R := fun X Y => X =ₖ G Y) (fun Y => reg_eq (G Y)) (fun X => reg_eqF hr X) θ L
  holds_ex.trans ⟨fun a c => a fun ⟨L, a⟩ => have a := holds_and.mp a; (h L).mp a.1 fun ⟨i, j⟩ => (eq_given' (hG j)).mp ((at_ L).mp a.2) fun g => c ⟨i, isD_given.mp g⟩,
    fun a c => a fun ⟨i, k⟩ => have ⟨L, j⟩ := some_just (2 * i)
      c ⟨L, holds_and.mpr ⟨(h L).mpr fun c => c ⟨i, j⟩, (at_ L).mpr ((eq_given' (hG j)).mpr fun c => c (isD_given.mpr k))⟩⟩⟩
theorem same_values {X Y : Sym den J} (h : ∀ x y : den .ind, holds (X x y) ↔ holds (Y x y)) (φ : den J.ty) : Given (M := struct) J X φ ↔ Given (M := struct) J Y φ :=
  ⟨fun g x y => (h x y).symm.trans (g x y), fun g x y => (h x y).trans (g x y)⟩
/-! ## Relations between relations: that of dᵢ to itself alone -/
abbrev lh (R : den H.ty) : Sym den H := Arg.app H R
def IsH (R : den H.ty) (i : Nat) : Prop := ∀ θ η, holds (symHolds (lj θ) (lh R) (lj η)) ↔ (IsD θ i ∧ IsD η i)
theorem some_isH (i : Nat) : ∃ R : den H.ty, IsH R i :=
  have ⟨R, h⟩ := make2 J.ty J.ty 0 (fun θ η => IsD θ i ∧ IsD η i) fun _ _ _ => ⟨i + 1, fun e he _ _ _ _ r r' => and_congr ((isD_rel r i).trans (by rw [fixes he])) ((isD_rel r' i).trans (by rw [fixes he]))⟩
  ⟨R, fun θ η => (rel_of_given (given_app H R) (given_app J θ) (given_app J η)).trans ((holds_el J _ _).trans
    ⟨fun a => have a : ¬¬ (IsD θ i ∧ IsD η i) := fun c => a fun ⟨_, g, a⟩ => (holds_el J _ _).mp a fun ⟨_, g', a⟩ => a fun a => have a := (h _ _).mp a; c ⟨(isD_congr g).mpr a.1, (isD_congr g').mpr a.2⟩
      ⟨isD_stable fun c => a fun a => c a.1, isD_stable fun c => a fun a => c a.2⟩,
     fun a c => c ⟨θ, given_app J θ, (holds_el J _ _).mpr fun c => c ⟨η, given_app J η, fun c => c ((h θ η).mpr a)⟩⟩⟩)⟩
theorem isH_congr {R R' : den H.ty} (g : Given (M := struct) H (lh R) R') {i : Nat} : IsH R i ↔ IsH R' i := forall_congr' fun _ => forall_congr' fun _ =>
  have s := reg_el (k := H) _ R R' g
  ⟨fun a => s.symm.trans a, fun a => s.trans a⟩
/-- P, the relation of each of these to itself for even i, and C‘P -/
theorem some_diag : ∃ P : den (Arg.rel H H).ty, ∀ R R' : den H.ty, holds (symHolds (lh R) (Arg.app (.rel H H) P) (lh R')) ↔ ¬¬ ∃ i, IsH R (2 * i) ∧ IsH R' (2 * i) :=
  have ⟨P, h⟩ := all2 (k := H) (l := H) (.inl rfl) fun R R' => ∃ i, IsH R (2 * i) ∧ IsH R' (2 * i)
  ⟨P, fun R R' => (rel_of_given (given_app (.rel H H) P) (given_app H R) (given_app H R')).trans ((holds_el H _ _).trans
    ⟨fun a c => a fun ⟨_, g, a⟩ => (holds_el H _ _).mp a fun ⟨_, g', a⟩ => a fun a => have ⟨i, a⟩ := (h _ _).mp a; c ⟨i, (isH_congr g).mpr a.1, (isH_congr g').mpr a.2⟩,
     fun a c => a fun a => c ⟨R, given_app H R, (holds_el H _ _).mpr fun c => c ⟨R', given_app H R', fun c => c ((h R R').mpr a)⟩⟩⟩)⟩
/-- If C‘P consists of these relations between relations, C‘ṡ‘C‘P does not exist. -/
theorem no_field {P : den (Arg.rel H H).ty} (h : ∀ R R' : den H.ty, holds (symHolds (lh R) (Arg.app (.rel H H) P) (lh R')) ↔ ¬¬ ∃ i, IsH R (2 * i) ∧ IsH R' (2 * i)) {G : Sym den F → QF den} :
    ¬ holds (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel H H) P)) G) := fun a => desc_some a fun ⟨_, a⟩ => desc_both (k := .cls H) a fun ⟨W, a, b⟩ =>
  have c1 : holds (Arg.app (.cls H) W =ₖ symFldCls (Arg.app (.rel H H) P)) := ((all2 (k := .cls H) (l := .rel H H) (.inl rfl)).rel (R := 𝐂ₖ) (fun _ => reg_eq _) (fun X => reg_eqF (k := .cls H) (l := .rel H H) (F := symFldCls)
    (fun Q Q' g _ =>
      have e (R : den H.ty) : holds (symFldCls (Arg.app (.rel H H) Q) (lh R)) ↔ holds (symFldCls (Arg.app (.rel H H) Q') (lh R)) := Reg.ex (k := .rel H H) (G := fun R' Q => .or (symHolds (lh R) Q (Arg.app H R')) (symHolds (Arg.app H R') Q (lh R)))
        (fun _ => (reg_el _).or (reg_el _)) Q Q' g
      ⟨fun g θ => (e θ).symm.trans (g θ), fun g θ => (e θ).trans (g θ)⟩) X) W P).mp a
  holds_eq.mp c1 fun ⟨_, g1, g2⟩ =>
    have m (R : den H.ty) : holds (lh R ∈ₖ Arg.app (.cls H) W) ↔ ¬¬ ∃ i, IsH R (2 * i) := (mem_of_given (given_app (.cls H) W) (given_app H R)).trans (((g1 R).trans (g2 R).symm).trans (holds_ex.trans
      ⟨fun a c => a fun ⟨R', a⟩ => a ⟨fun a => (h R R').mp a fun ⟨i, a⟩ => c ⟨i, a.1⟩, fun a => (h R' R).mp a fun ⟨i, a⟩ => c ⟨i, a.2⟩⟩, fun a c => a fun ⟨i, a⟩ => c ⟨R, fun k => k.1 ((h R R).mpr fun c => c ⟨i, a, a⟩)⟩⟩))
    (lacks_rel fun θ η => holds_ex.trans ⟨fun a c => a fun ⟨R, a⟩ => have a := holds_and.mp a; (m R).mp a.1 fun ⟨i, j⟩ => c ⟨i, (j θ η).mp a.2⟩,
      fun a c => a fun ⟨i, a⟩ => have ⟨R, j⟩ := some_isH (2 * i); c ⟨R, holds_and.mpr ⟨(m R).mpr fun c => c ⟨i, j⟩, (j θ η).mpr a⟩⟩⟩ : Lacks (M := struct) H (ṡʻArg.app (.cls H) W)).no_rel_right b
end Supports

open PStruct (given_app)
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, UpToOne (Sf V))
include hS
/-- ✱41·32 `Cnv‘‘ṗ‘‘κ = ṗ‘‘Cnv‘‘‘κ` -/
theorem notWithin_41_32 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls (.rel (.ind .ind) (.ind .ind)))).ty), QThm (Sf V)
    (𝐂𝐧𝐯ₖ ʻʻₖ 𝐩̇ₖ ʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ =ₖ 𝐩̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ) := fun h =>
  have ⟨κ, e⟩ := Supports.some_evens
  (Supports.lacks_values (G := symRProduct) Supports.product_just (fun L L' g => Supports.same_values fun _ _ => PStruct.Reg.all (k := Supports.F) (fun _ => (PStruct.reg_el _).imp (PStruct.reg_const _)) L L' g)
    (Supports.cnv_evens e)).no_eq_right (Supports.sound (hS _) (h Supports.den κ))
/-- ✱41·33 `Cnv‘‘ṡ‘‘κ = ṡ‘‘Cnv‘‘‘κ` -/
theorem notWithin_41_33 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls (.rel (.ind .ind) (.ind .ind)))).ty), QThm (Sf V)
    (𝐂𝐧𝐯ₖ ʻʻₖ 𝐬̇ₖ ʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ =ₖ 𝐬̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ) := fun h =>
  have ⟨κ, e⟩ := Supports.some_evens
  (Supports.lacks_values (G := symRSum) Supports.sum_just (fun L L' g => Supports.same_values fun _ _ => PStruct.Reg.ex (k := Supports.F) (fun _ => (PStruct.reg_el _).and (PStruct.reg_const _)) L L' g)
    (Supports.cnv_evens e)).no_eq_right (Supports.sound (hS _) (h Supports.den κ))
/-- ✱42·21, a chain of descriptions of which the third is `C‘‘C‘ṡ‘C‘P`: C‘P consists of the relations of d₀ to itself alone, d₂ to itself alone, and so on, and ṡ‘C‘P is not given. -/
theorem notWithin_42_21 : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel Supports.H Supports.H).ty), QThm (Sf V) (symGiven (Arg.app (.rel Supports.H Supports.H) P)) → QThm (Sf V) (QF.and (QF.and (QF.and (symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun β => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P)) fun γ => 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P)) fun γ => symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => 𝐂ₖ ʻʻₖ γ =ₖ 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α)) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun γ => 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) := fun h =>
  have ⟨P, e⟩ := Supports.some_diag
  have h := (Supports.holds_and.mp (Supports.holds_and.mp (Supports.holds_and.mp (Supports.sound (hS _) (h Supports.den P (symGiven_app _ _)))).1).1).2
  PStruct.desc_both h fun ⟨_, _, a⟩ => Supports.no_field e a
end
end WithoutRed
end PM
