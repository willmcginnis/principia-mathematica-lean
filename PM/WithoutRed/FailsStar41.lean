import PM.WithoutRed.FailsStar40
/-!
  ✱41 for predicative letters and classes of relations between individuals: the propositions that fail on each of the three readings of
  "predicative" (docs/REDUCIBILITY_MAP_RELATIONS.md). ✱41·1 to ✱41·27 repeat ✱40·1 to ✱40·27 for relations, and fail likewise: for a class α used
  there the relation is that of every α to everything (`Exchange.cyl`).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
variable {r : Reading}
abbrev J : Arg := .rel I I
/-- the relation that every α has to everything -/
def cyl (α : den false r K.ty) : den false r J.ty := ⟨fun x _ => (struct false r).ap1 (a := .ind) α (x : Pt), fun _ c => prop1 α fun ⟨n, h⟩ => c ⟨n, fun e he x x' _ _ hx _ => h e he x x' hx⟩⟩
theorem in_letR {R : den false r J.ty} {x y : Pt} (h : (struct false r).ap2 (a := .ind) (b := .ind) R x y) : holds (symHolds (k := I) (l := I) (x : den false r .ind) (rl R) (y : den false r .ind)) := (rl_pt R x y).mpr fun c => c h
theorem out_letR {R : den false r J.ty} {x y : Pt} (h : ¬ (struct false r).ap2 (a := .ind) (b := .ind) R x y) : ¬ holds (symHolds (k := I) (l := I) (x : den false r .ind) (rl R) (y : den false r .ind)) := fun k => (rl_pt R x y).mp k h
abbrev onesR : den false r (Arg.cls J).ty := Fam (k := J) fun n => cyl (oneA n)
abbrev butsR : den false r (Arg.cls J).ty := Fam (k := J) fun n => cyl (butA n)
abbrev oneButsR : den false r (Arg.cls J).ty := Fam (k := J) fun n => cyl (oneBut n)
abbrev justR : den false r (Arg.cls J).ty := Fam (k := J) fun _ => cyl (oneA 0)
abbrev pairsR : den false r (Arg.cls J).ty := Fam (k := J) fun n => cyl (pairA n)
section
variable {κ : Sym (den false r) (.cls J)}
theorem lacks_rsum (h : Lists2 κ fun n => cyl (oneA n)) : Lacks (M := struct false r) J (ṡʻκ) := missing2 .c fun n =>
  ⟨fun _ k => (h.sum .c .c).mp k fun ⟨_, k⟩ => k (fun k => nomatch k), fun _ => (h.sum (.a n) .c).mpr fun c => c ⟨n, fun c => c rfl⟩⟩
theorem lacks_rproduct (h : Lists2 κ fun n => cyl (butA n)) : Lacks (M := struct false r) J (ṗʻκ) := missing2 .c fun n =>
  ⟨fun k _ => (h.product (.a n) .c).mp k n (fun k => k rfl), fun k => (k ((h.product .c .c).mpr fun _ c => c (fun h => nomatch h))).elim⟩
theorem lacks_rpairs (h : Lists2 κ fun n => cyl (pairA n)) : Lacks (M := struct false r) J (ṡʻκ) := missing2 .c fun n =>
  ⟨fun _ k => (h.sum .c .c).mp k fun ⟨_, k⟩ => k (fun k => k ⟨nofun, nofun⟩), fun _ => (h.sum (.a n) .c).mpr fun c => c ⟨n, fun c => c fun k => k.2 rfl⟩⟩
theorem given_justR (h : Lists2 κ fun _ => cyl (oneA 0)) : Given (M := struct false r) J (ṡʻκ) (cyl (oneA 0)) := fun x y =>
  (h.sum x y).trans ⟨fun k c => k fun ⟨_, k⟩ => k c, fun k c => c ⟨0, k⟩⟩
theorem given_oneButR (h : Lists2 κ fun n => cyl (oneBut n)) : Given (M := struct false r) J (ṗʻκ) (cyl oneB) := fun x y =>
  (h.product x y).trans ⟨fun k => k 0, fun k n c => k fun (k : (x : Pt) = .b 0) => c (k ▸ b_oneBut n)⟩
theorem given_pairsR (h : Lists2 κ fun n => cyl (pairA n)) : Given (M := struct false r) J (ṗʻκ) (cyl (oneA 0)) := fun x y =>
  (h.product x y).trans ⟨fun k c => k 0 fun k => k ⟨c, c⟩, fun k _ c => k fun k => c fun k' => k'.1 k⟩
end
theorem in_givenR {R : Sym (den false r) J} {ρ : den false r J.ty} (g : Given (M := struct false r) J R ρ) {x y : Pt} (h : (struct false r).ap2 (a := .ind) (b := .ind) ρ x y) :
    holds (symHolds (k := I) (l := I) (x : den false r .ind) R (y : den false r .ind)) := (rel_of_given g (given_app I (x : den false r .ind)) (given_app I (y : den false r .ind))).mpr ((g x y).mpr fun c => c h)
theorem lists_twiceR {κ : Sym (den false r) (.cls J)} {f : Nat → den false r J.ty} (h : Lists2 κ f) : Lists2 (κ ∪ₖ κ) f := fun θ => (mem_twice κ θ).trans (h θ)
theorem subR_at {R T : Sym (den false r) J} (h : holds (R ⪽ₖ T)) (x y : Pt) (k : holds (symHolds (k := I) (l := I) (x : den false r .ind) R (y : den false r .ind))) :
    holds (symHolds (k := I) (l := I) (x : den false r .ind) T (y : den false r .ind)) := holds_imp.mp (h x y) k
theorem all_ofR {κ : Sym (den false r) (.cls J)} {f : Nat → den false r J.ty} (h : Lists2 κ f) {G : Sym (den false r) J → QF (den false r)} (hG : Reg (M := struct false r) J G)
    (k : ∀ n, holds (G (rl (f n)))) {θ : den false r J.ty} (m : holds (rl θ ∈ₖ κ)) : holds (G (rl θ)) := (struct false r).stable _ fun c =>
  (h θ).mp m fun ⟨n, g⟩ => c ((hG _ _ g).mpr (k n))
theorem reg_inR (x y : Pt) : Reg (M := struct false r) J fun R => symHolds (k := I) (l := I) (x : den false r .ind) R (y : den false r .ind) := reg_el _
theorem reg_subR (T : Sym (den false r) J) : Reg (M := struct false r) J fun R => T ⪽ₖ R := Reg.all fun x : den false r .ind => Reg.all fun y : den false r .ind => (reg_const _).imp (reg_inR x y)
theorem lists_oneBut_interR : Lists2 (s := false) (r := r) (cr oneButsR ∩ₖ cr butsR) fun n => cyl (butA n) := fun θ => (mem_inter _ _ θ).trans ⟨fun h => (mem_fam (k := J)).mp h.2,
  fun h => ⟨(mem_fam (k := J)).mpr fun c => h fun ⟨n, h⟩ => c ⟨n + 1, h⟩, (mem_fam (k := J)).mpr h⟩⟩
theorem lists_just_interR : Lists2 (s := false) (r := r) (cr justR ∩ₖ cr onesR) fun _ => cyl (oneA 0) := fun θ => (mem_inter _ _ θ).trans ⟨fun h => (mem_fam (k := J)).mp h.1,
  fun h => ⟨(mem_fam (k := J)).mpr h, (mem_fam (k := J)).mpr fun c => h fun ⟨_, h⟩ => c ⟨0, h⟩⟩⟩
/-- V̇ holds between any two individuals, and Λ̇ between none. -/
theorem holds_allR (x y : den false r .ind) : holds ((𝐕̇ₖ : Sym (den false r) J) x y) :=
  holds_and.mpr ⟨(holds_ident (s := false) (r := r) (x := x) (y := x)).mpr fun c => c rfl, (holds_ident (s := false) (r := r) (x := y) (y := y)).mpr fun c => c rfl⟩
theorem given_allR : Given (M := struct false r) J (𝐕̇ₖ : Sym (den false r) J) (cyl (univ false r .ind)) := fun x y => ⟨fun _ c => c trivial, fun _ => holds_allR x y⟩
theorem not_nullR (x y : Pt) : ¬ holds ((Λ̇ₖ : Sym (den false r) J) (x : den false r .ind) (y : den false r .ind)) := fun h => h (in_givenR given_allR trivial)
theorem given_nullR : Given (M := struct false r) J Λ̇ₖ (cyl noneI) := fun x y => ⟨fun h => (not_nullR x y h).elim, fun h => (h id).elim⟩
/-- x ∈ α ⊃ x ∈ β, for the relations made from them -/
theorem cyl_sub {α β : den false r K.ty} (h : ∀ x : Pt, (struct false r).ap1 (a := .ind) α x → (struct false r).ap1 (a := .ind) β x) : holds (rl (cyl α) ⪽ₖ rl (cyl β)) := fun x y =>
  holds_imp.mpr fun k => (rl_pt _ x y).mpr fun c => (rl_pt _ x y).mp k fun k => c (h x k)
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## ✱41·1 to ✱41·27: the relations are those of the members of the classes used for ✱40·1 to ✱40·27 to everything -/
/-- ✱41·1 `x(ṗ‘λ)y . ≡ : R ∈ λ . ⊃_R . xRy` -/
theorem fails_41_1 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (x y : Sym V I), QThm (Sf V) (symGiven x) → QThm (Sf V) (symGiven y) →
    QThm (Sf V) (iff (symHolds x (ṗʻcr lam) y) (symAll fun R => imp (R ∈ₖ cr lam) (symHolds x R y))) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_rel ((holds_iff.mp (sound_contexts (hS _) (h (den false r) butsR (.c : Pt) (.c : Pt) (symGiven_app I _) (symGiven_app I _)))).mpr fun _ =>
    holds_imp.mpr (all_ofR (lists2_fam _) (reg_inR .c .c) fun n => in_letR (R := cyl (butA n)) (show ¬ Pt.c = .a n from fun h => nomatch h)))
/-- ✱41·11 `x(ṡ‘λ)y . ≡ . (∃R) . R ∈ λ . xRy` -/
theorem fails_41_11 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (x y : Sym V I), QThm (Sf V) (iff (symHolds x (ṡʻcr lam) y) (symEx fun R => QF.and (R ∈ₖ cr lam) (symHolds x R y))) := fun h =>
  (lacks_rsum (lists2_fam _)).no_rel ((holds_iff.mp (sound_contexts (hS _) (h (den false r) onesR (.a 0 : Pt) (.c : Pt)))).mpr (holds_ex.mpr fun c => c ⟨cyl (oneA 0), holds_and.mpr ⟨fam_mem (k := J) _ 0, in_letR rfl⟩⟩))
/-- ✱41·13 `R ∈ λ . ⊃ . R ⪽ ṡ‘λ` -/
theorem fails_41_13 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (R : V J.ty), QThm (Sf V) (imp (rl R ∈ₖ cr lam) (rl R ⪽ₖ ṡʻcr lam)) := fun h =>
  (lacks_rsum (lists2_fam _)).no_rel (subR_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) onesR (cyl (oneA 0)))) (fam_mem (k := J) _ 0)) (.a 0) .c (in_letR rfl))
/-- ✱41·141 `R ∈ λ . xRy . ⊃ . x(ṡ‘λ)y` -/
theorem fails_41_141 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (R : V J.ty) (x y : Sym V I), QThm (Sf V) (imp (QF.and (rl R ∈ₖ cr lam) (symHolds x (rl R) y)) (symHolds x (ṡʻcr lam) y)) := fun h =>
  (lacks_rsum (lists2_fam _)).no_rel (holds_imp.mp (sound_contexts (hS _) (h (den false r) onesR (cyl (oneA 0)) (.a 0 : Pt) (.c : Pt))) (holds_and.mpr ⟨fam_mem (k := J) _ 0, in_letR rfl⟩))
/-- ✱41·15 `S ⪽ ṗ‘λ . ≡ : R ∈ λ . ⊃_R . S ⪽ R` -/
theorem fails_41_15 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (T : V J.ty), QThm (Sf V) (iff (rl T ⪽ₖ ṗʻcr lam) (symAll fun R => imp (R ∈ₖ cr lam) (rl T ⪽ₖ R))) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_rel (subR_at ((holds_iff.mp (sound_contexts (hS _) (h (den false r) butsR (cyl oneB)))).mpr fun _ => holds_imp.mpr
    (all_ofR (lists2_fam _) (reg_subR _) fun n => cyl_sub (α := oneB) (β := butA n) fun x (k : x = .b 0) => show ¬ x = .a n from k ▸ fun h => nomatch h)) (.b 0) .c (in_letR rfl))
/-- ✱41·151 `ṡ‘λ ⪽ S . ≡ : R ∈ λ . ⊃_R . R ⪽ S` -/
theorem fails_41_151 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (T : V J.ty), QThm (Sf V) (iff (ṡʻcr lam ⪽ₖ rl T) (symAll fun R => imp (R ∈ₖ cr lam) (R ⪽ₖ rl T))) := fun h =>
  out_letR (R := cyl noneI) id (subR_at (holds_imp.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) onesR (cyl noneI)))).mp
    (fun _ _ => holds_imp.mpr fun k => ((lacks_rsum (lists2_fam _)).no_rel k).elim) (cyl (oneA 0))) (fam_mem (k := J) _ 0)) (.a 0) .c (in_letR rfl))
/-- ✱41·16 `λ ⊂ μ . ⊃ . ṗ‘μ ⪽ ṗ‘λ` -/
theorem fails_41_16 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (imp (cr lam ⊂ₖ cr μ) (ṗʻcr μ ⪽ₖ ṗʻcr lam)) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_rel (subR_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) butsR oneButsR)) (sub_intro (k := J) fun _ k =>
    mem_fam.mpr fun c => mem_fam.mp k fun ⟨n, k⟩ => c ⟨n + 1, k⟩)) (.b 0) .c (in_givenR (given_oneButR (lists2_fam _)) rfl))
/-- ✱41·161 `λ ⊂ μ . ⊃ . ṡ‘λ ⪽ ṡ‘μ` -/
theorem fails_41_161 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (imp (cr lam ⊂ₖ cr μ) (ṡʻcr lam ⪽ₖ ṡʻcr μ)) := fun h =>
  (lacks_rsum (lists2_fam _)).no_rel (subR_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) justR onesR)) (sub_intro (k := J) fun _ k =>
    mem_fam.mpr fun c => mem_fam.mp k fun ⟨_, k⟩ => c ⟨0, k⟩)) (.a 0) .c (in_givenR (given_justR (lists2_fam _)) rfl))
/-- ✱41·17 `ṗ‘λ ⊍ ṗ‘μ ⪽ ṗ‘(λ ∩ μ)` -/
theorem fails_41_17 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (ṗʻcr lam ⊍ₖ ṗʻcr μ ⪽ₖ ṗʻ(cr lam ∩ₖ cr μ)) := fun h =>
  have g := given_oneButR (r := r) (lists2_fam fun n => cyl (oneBut n))
  have g' : Given (M := struct false r) J (ṗʻcr oneButsR ⊍ₖ ṗʻcr butsR) (cyl oneB) := fun x y =>
    ⟨fun h c => h ⟨fun h => (g x y).mp ((rel_of_given g (given_app I (x : den false r .ind)) (given_app I (y : den false r .ind))).mp h) c, (lacks_rproduct (lists2_fam _)).no_rel⟩,
     fun h c => c.1 ((rel_of_given g (given_app I (x : den false r .ind)) (given_app I (y : den false r .ind))).mpr ((g x y).mpr h))⟩
  (lacks_rproduct lists_oneBut_interR).no_rel (subR_at (sound_contexts (hS _) (h (den false r) oneButsR butsR)) (.b 0) .c (in_givenR g' rfl))
/-- ✱41·171 `ṡ‘λ ⊍ ṡ‘μ = ṡ‘(λ ∪ μ)` -/
theorem fails_41_171 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (ṡʻcr lam ⊍ₖ ṡʻcr μ =ₖ ṡʻ(cr lam ∪ₖ cr μ)) := fun h =>
  (lacks_rsum (lists_twiceR (lists2_fam _))).no_eq_right (sound_contexts (hS _) (h (den false r) onesR onesR))
/-- ✱41·18 `ṗ‘(λ ∪ μ) = ṗ‘λ ∩̇ ṗ‘μ` -/
theorem fails_41_18 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (ṗʻ(cr lam ∪ₖ cr μ) =ₖ ṗʻcr lam ∩̇ₖ ṗʻcr μ) := fun h =>
  (lacks_rproduct (lists_twiceR (lists2_fam _))).no_eq (sound_contexts (hS _) (h (den false r) butsR butsR))
/-- ✱41·181 `ṡ‘(λ ∩ μ) ⪽ ṡ‘λ ∩̇ ṡ‘μ` -/
theorem fails_41_181 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (ṡʻ(cr lam ∩ₖ cr μ) ⪽ₖ ṡʻcr lam ∩̇ₖ ṡʻcr μ) := fun h =>
  PStruct.holds_rel.mp (subR_at (sound_contexts (hS _) (h (den false r) justR onesR)) (.a 0) .c (in_givenR (given_justR lists_just_interR) rfl)) fun ⟨_, _, _, _, _, _, k⟩ =>
    (lacks_rsum (lists2_fam _)).no_rel (holds_and.mp k).2
/-- ✱41·19 `x(ṡ‘λ)y . ≡ :. R ∈ λ . ⊃_R . R ⪽ S : ⊃_S . xSy` -/
theorem fails_41_19 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (x y : Sym V I), QThm (Sf V) (iff (symHolds x (ṡʻcr lam) y) (symAll fun T => imp (symAll fun R => imp (R ∈ₖ cr lam) (R ⪽ₖ T)) (symHolds x T y))) := fun h =>
  (lacks_rsum (lists2_fam _)).no_rel ((holds_iff.mp (sound_contexts (hS _) (h (den false r) onesR (.a 0 : Pt) (.c : Pt)))).mpr fun _ => holds_imp.mpr fun k =>
    subR_at (holds_imp.mp (k (cyl (oneA 0))) (fam_mem (k := J) _ 0)) (.a 0) .c (in_letR rfl))
/-- ✱41·23 `∃!λ . ⊃ . ṗ‘λ ⪽ ṡ‘λ` -/
theorem fails_41_23 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (imp (∃!ₖ cr lam) (ṗʻcr lam ⪽ₖ ṡʻcr lam)) := fun h =>
  (lacks_rpairs (lists2_fam _)).no_rel (subR_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) pairsR)) (holds_ex.mpr fun c => c ⟨cyl (pairA 0), fam_mem (k := J) _ 0⟩)) (.a 0) .c
    (in_givenR (given_pairsR (lists2_fam _)) rfl))
/-- ✱41·24 `∃!λ : R ∈ λ . ⊃_R . S ⪽ R : ⊃ . S ⪽ ṡ‘λ` -/
theorem fails_41_24 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (T : V J.ty), QThm (Sf V) (imp (QF.and (∃!ₖ cr lam) (symAll fun R => imp (R ∈ₖ cr lam) (rl T ⪽ₖ R))) (rl T ⪽ₖ ṡʻcr lam)) := fun h =>
  (lacks_rpairs (lists2_fam _)).no_rel (subR_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) pairsR (cyl (oneA 0)))) (holds_and.mpr
    ⟨holds_ex.mpr fun c => c ⟨cyl (pairA 0), fam_mem (k := J) _ 0⟩, fun _ => holds_imp.mpr (all_ofR (lists2_fam _) (reg_subR _) fun n => cyl_sub (α := oneA 0) (β := pairA n) fun _ k c => c.1 k)⟩)) (.a 0) .c (in_letR rfl))
/-- ✱41·25 `x(ṡ‘λ)y . ≡ . ∃!λ ∩ R̂(xRy)` -/
theorem fails_41_25 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (x y : Sym V I), QThm (Sf V) (iff (symHolds x (ṡʻcr lam) y) (∃!ₖ cr lam ∩ₖ fun R => symHolds x R y)) := fun h =>
  (lacks_rsum (lists2_fam _)).no_rel ((holds_iff.mp (sound_contexts (hS _) (h (den false r) onesR (.a 0 : Pt) (.c : Pt)))).mpr (holds_ex.mpr fun c =>
    c ⟨cyl (oneA 0), (mem_inter _ _ _).mpr ⟨fam_mem (k := J) _ 0, (mem_reg (reg_inR (.a 0) .c) _).mpr (in_letR rfl)⟩⟩))
/-- ✱41·26 `∃̇!ṡ‘λ . ≡ . (∃R) . R ∈ λ . ∃̇!R` -/
theorem fails_41_26 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (iff (∃̇!ₖ ṡʻcr lam) (symEx fun R => QF.and (R ∈ₖ cr lam) (∃̇!ₖ R))) := fun h =>
  holds_ex.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) onesR))).mpr (holds_ex.mpr fun c => c ⟨cyl (oneA 0), holds_and.mpr
    ⟨fam_mem (k := J) _ 0, holds_ex.mpr fun c => c ⟨(.a 0 : Pt), holds_ex.mpr fun c => c ⟨(.c : Pt), in_letR rfl⟩⟩⟩⟩)) fun ⟨_, k⟩ => holds_ex.mp k fun ⟨_, k⟩ => (lacks_rsum (lists2_fam _)).no_rel k
/-- ✱41·27 `P ∩̇ ṡ‘λ = Λ̇ . ≡ : R ∈ λ . ⊃_R . P ∩̇ R = Λ̇` -/
theorem fails_41_27 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty) (P : V J.ty), QThm (Sf V) (iff (rl P ∩̇ₖ ṡʻcr lam =ₖ Λ̇ₖ) (symAll fun R => imp (R ∈ₖ cr lam) (rl P ∩̇ₖ R =ₖ Λ̇ₖ))) := fun h =>
  holds_eq.mp (holds_imp.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) onesR (cyl (oneA 0))))).mp (eq_same (φ := cyl noneI) (fun _ _ =>
    ⟨fun k => ((lacks_rsum (lists2_fam _)).no_rel (holds_and.mp k).2).elim, fun h => (h id).elim⟩) given_nullR) (cyl (oneA 0))) (fam_mem (k := J) _ 0)) fun ⟨_, h1, h2⟩ =>
      not_nullR (.a 0) .c ((h2 _ _).mpr ((h1 _ _).mp (holds_and.mpr ⟨in_letR (x := .a 0) (y := .c) rfl, in_letR (x := .a 0) (y := .c) rfl⟩)))
end

namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
variable {r : Reading}
/-! ## Operations on relations, as functions of a relation or of a class -/
abbrev allV : den false r K.ty := univ false r .ind
abbrev full : den false r J.ty := allR false r
abbrev nil : den false r J.ty := cyl noneI
abbrev on (n : Nat) : den false r J.ty := cyl (oneA n)
theorem even_op (F : Sym (den false r) J → Sym (den false r) J) (h : ∀ x y, Reg (M := struct false r) J fun Y => F Y (x : den false r .ind) (y : den false r .ind)) : Even (s := false) (r := r) (k := J) (l := J) F :=
  even_rel (k := I) (m := I) h
/-- α ↿ R, R ↾ α and R ⥏ α, α being V, are R. -/
theorem lim_all (R : den false r J.ty) : Given (M := struct false r) J (cl allV ↿ₖ rl R) R := fun x y =>
  holds_and.trans ⟨fun h => (rl_pt R x y).mp h.2, fun h => ⟨in_let trivial, (rl_pt R x y).mpr h⟩⟩
theorem lim_allR (R : den false r J.ty) : Given (M := struct false r) J (rl R ↾ₖ cl allV) R := fun x y =>
  holds_and.trans ⟨fun h => (rl_pt R x y).mp h.1, fun h => ⟨(rl_pt R x y).mpr h, in_let trivial⟩⟩
theorem lim_fld (R : den false r J.ty) : Given (M := struct false r) J (rl R ⥏ₖ cl allV) R := fun x y =>
  holds_and.trans ⟨fun h => (rl_pt R x y).mp (holds_and.mp h.1).2, fun h => ⟨holds_and.mpr ⟨in_let trivial, (rl_pt R x y).mpr h⟩, in_let trivial⟩⟩
theorem lists_on (F : Sym (den false r) J → Sym (den false r) J) (h : Even (s := false) (r := r) (k := J) (l := J) F) (g : ∀ n, Given (M := struct false r) J (F (rl (on n))) (on n)) :
    Lists2 ((fun X Y => X =ₖ F Y : Sym (den false r) (.rel J J)) ʻʻₖ cr onesR) on := mem_fun_fam (k := J) (l := J) h g
/-- D‘R, ᗡ‘R and the relative product, for letters -/
theorem dom_cyl (α : den false r K.ty) : Given (M := struct false r) K (symDomCls (rl (cyl α))) α := fun x => holds_ex.trans
  ⟨fun h c => h fun ⟨(y : Pt), h⟩ => (rl_pt _ x y).mp h c, fun h c => c ⟨(.c : Pt), (rl_pt _ x .c).mpr h⟩⟩
theorem even_dom : Even (s := false) (r := r) (k := K) (l := J) (symDomCls (k := I) (l := I)) := even_cls fun _ => Reg.ex fun _ => reg_relM (k := I) (l := I) _ _
theorem prod_pt (R T : den false r J.ty) (x z : Pt) : holds ((rl R ❘ₖ rl T) (x : den false r .ind) (z : den false r .ind)) ↔
    ¬¬ ∃ y : Pt, ¬¬ (struct false r).ap2 (a := .ind) (b := .ind) R x y ∧ ¬¬ (struct false r).ap2 (a := .ind) (b := .ind) T y z :=
  holds_ex.trans (not_congr (not_congr (exists_congr fun y => holds_and.trans (and_congr (rl_pt R x y) (rl_pt T y z)))))
theorem even_prodL (R : Sym (den false r) J) : Even (s := false) (r := r) (k := J) (l := J) (symRProd R) :=
  even_op (symRProd R) fun _ _ => Reg.ex fun _ => (reg_const _).and (reg_relM (k := I) (l := I) _ _)
theorem even_prodR (T : Sym (den false r) J) : Even (s := false) (r := r) (k := J) (l := J) fun R => symRProd R T :=
  even_op (fun R => symRProd R T) fun _ _ => Reg.ex fun _ => (reg_relM (k := I) (l := I) _ _).and (reg_const _)
/-- The relative product with the relation of all to all -/
theorem on_full (α : den false r K.ty) : Given (M := struct false r) J (rl (cyl α) ❘ₖ rl full) (cyl α) := fun x z => (prod_pt _ _ x z).trans
  ⟨fun h c => h fun ⟨_, h, _⟩ => h c, fun h c => c ⟨(.c : Pt), h, fun c => c trivial⟩⟩
/-- the class of the relation of all to all alone -/
abbrev fullR : den false r (Arg.cls J).ty := Fam (k := J) fun _ => full
/-- The relation of all but aₙ to b₍ₙ₊₁₎, and of b₀ to b₀ -/
def meetB (n : Nat) : den false r J.ty := ⟨fun x y => ¬ (¬ ¬ (¬¬ ¬ (x : Pt) = .a n → ¬ (y : Pt) = .b (n + 1)) ∧ ¬ ¬ (¬¬ (x : Pt) = .b 0 → ¬ (y : Pt) = .b 0)), fun _ c =>
  have h1 : Inv2 (dom false r .ind) (dom false r .ind) fun x y : Pt => ¬ (¬¬ ¬ x = .a n → ¬ y = .b (n + 1)) :=
    Inv2.and (f := fun x _ : Pt => ¬ x = .a n) (g := fun _ y : Pt => y = .b (n + 1)) (fun c => inv2_eq (s := false) (r := r) (d := .a n) nofun fun ⟨m, h⟩ => c ⟨m, fun e he x x' y y' hx hy => not_congr (h e he x x' y y' hx hy)⟩)
      (inv2_eq (s := false) (r := r) (d := .b (n + 1)) nofun).flip
  have h2 : Inv2 (dom false r .ind) (dom false r .ind) fun x y : Pt => ¬ (¬¬ x = .b 0 → ¬ y = .b 0) := (inv2_eq (s := false) (r := r) (d := .b 0) nofun).and (inv2_eq (s := false) (r := r) (d := .b 0) nofun).flip
  h1 fun ⟨m1, h1⟩ => h2 fun ⟨m2, h2⟩ => c ⟨m1 + m2, fun e he x x' y y' hx hy => not_congr (not_congr (not_congr (and_congr
    (not_congr ⟨fun u => (h1 e (Nat.le_trans (Nat.le_add_right _ _) he) x x' y y' hx hy).mp (fun c => c u) |> fun u c => u fun u => u c, fun u => (h1 e (Nat.le_trans (Nat.le_add_right _ _) he) x x' y y' hx hy).mpr (fun c => c u) |> fun u c => u fun u => u c⟩)
    (not_congr ⟨fun u => (h2 e (Nat.le_trans (Nat.le_add_left _ _) he) x x' y y' hx hy).mp (fun c => c u) |> fun u c => u fun u => u c, fun u => (h2 e (Nat.le_trans (Nat.le_add_left _ _) he) x x' y y' hx hy).mpr (fun c => c u) |> fun u c => u fun u => u c⟩))))⟩⟩
theorem meet_iff (n : Nat) (x y : Pt) : ¬¬ (struct false r).ap2 (a := .ind) (b := .ind) (meetB n) x y ↔ ¬¬ ((¬ x = .a n ∧ y = .b (n + 1)) ∨ (x = .b 0 ∧ y = .b 0)) :=
  ⟨fun h c => h fun h => h ⟨fun h => h fun k k' => k fun k => c (.inl ⟨k, k'⟩), fun h => h fun k k' => k fun k => c (.inr ⟨k, k'⟩)⟩,
   fun h c => h fun h => c fun k => h.elim (fun h => k.1 fun u => u (fun c => c h.1) h.2) fun h => k.2 fun u => u (fun c => c h.1) h.2⟩
/-- The product of these relations is that of b₀ to b₀ alone. -/
def twoB : den false r J.ty := ⟨fun x y => ¬ (¬¬ (x : Pt) = .b 0 → ¬ (y : Pt) = .b 0), fun _ => (inv2_eq (s := false) (r := r) (d := .b 0) nofun).and (inv2_eq (s := false) (r := r) (d := .b 0) nofun).flip⟩
theorem given_meet {κ : Sym (den false r) (.cls J)} (h : Lists2 κ meetB) : Given (M := struct false r) J (ṗʻκ) twoB := fun x y => (h.product x y).trans
  ⟨fun k c => (meet_iff 0 x y).mp (k 0) fun
      | .inl ⟨_, e⟩ => (meet_iff 1 x y).mp (k 1) fun
        | .inl ⟨_, e'⟩ => (show ¬ (1 : Nat) = 2 by decide) (b_inj (e.symm.trans e'))
        | .inr ⟨_, e'⟩ => (show ¬ (1 : Nat) = 0 by decide) (b_inj (e.symm.trans e'))
      | .inr ⟨e, e'⟩ => c fun k => k (fun c => c e) e',
   fun k n => (meet_iff n x y).mpr fun c => k fun k => k fun a b => a fun a => c (.inr ⟨a, b⟩)⟩
theorem meet_full (n : Nat) : Given (M := struct false r) J (rl (meetB n) ❘ₖ rl full) (cyl (butA n)) := fun x z => (prod_pt _ _ x z).trans
  ⟨fun h c => h fun ⟨y, h, _⟩ => (meet_iff n x y).mp h fun
      | .inl h => c h.1
      | .inr h => c (show ¬ x = .a n from h.1 ▸ fun h => nomatch h),
   fun h c => h fun h => c ⟨.b (n + 1), (meet_iff n x _).mpr fun c => c (.inl ⟨h, rfl⟩), fun c => c trivial⟩⟩
/-- s‘λ|,,‘‘μ for the λ of the relations fₙ and the μ of the relation of all to all alone -/
theorem lists_prods {f g : Nat → den false r J.ty} (h : ∀ n, Given (M := struct false r) J (rl (f n) ❘ₖ rl full) (g n)) :
    Lists2 (sʻopLeft (opImg (k := J) (l := J) (m := J) symRProd) (cr (Fam (k := J) f)) ʻʻₖ cr fullR) g := fun θ => (mem_double (k := J) (l := J) (m := J) even_prodR even_prodL _ _ θ).trans
  ⟨fun a c => a fun ⟨_, _, a, b, e⟩ => (mem_fam (k := J)).mp a fun ⟨n, a⟩ => (mem_fam (k := J)).mp b fun ⟨_, b⟩ =>
      (eq_given ((even_prodR _ _ _ a _).mpr ((even_prodL _ _ _ b _).mpr (h n)))).mp e fun e => c ⟨n, e⟩,
   fun a c => a fun ⟨n, e⟩ => c ⟨f n, full, fam_mem (k := J) f n, fam_mem (k := J) (fun _ => full) 0, (eq_given (h n)).mpr fun c => c e⟩⟩
theorem lists2_enum (f : Nat → den false r J.ty) : Lists2 (Arg.app (.rel J I) (Enum (k := J) f) ʻʻₖ cl allI) f := fun θ => (mem_enum (k := J) f _ θ).trans
  ⟨fun h c => h fun ⟨_, _, e⟩ => c ⟨_, e⟩, fun h c => h fun ⟨n, e⟩ => c ⟨(.b n : Pt), in_let (α := allI) trivial, e⟩⟩
theorem union_twice (R : den false r J.ty) : Given (M := struct false r) J (rl R ⊍ₖ rl R) R := fun x y =>
  ⟨fun h => (rl_pt R x y).mp ((struct false r).stable _ fun c => h ⟨c, c⟩), fun h c => c.1 ((rl_pt R x y).mpr h)⟩
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## ✱41·3 to ✱41·6 -/
/-- ✱41·3 `Cnv‘ṗ‘λ = ṗ‘Cnv‘‘λ`: ṗ‘λ is not given, and so Cnv‘ṗ‘λ does not exist. -/
theorem fails_41_3 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (𝐂𝐧𝐯ₖ ʻₖ ṗʻcr lam) fun T => T =ₖ ṗʻ𝐂𝐧𝐯ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) butsR))
/-- ✱41·31 `Cnv‘ṡ‘λ = ṡ‘Cnv‘‘λ` -/
theorem fails_41_31 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (𝐂𝐧𝐯ₖ ʻₖ ṡʻcr lam) fun T => T =ₖ ṡʻ𝐂𝐧𝐯ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rsum (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) onesR))
/-- ✱41·34 `ṡ‘α↿‘‘λ = α ↿ ṡ‘λ`: α is V. -/
theorem fails_41_34 : ¬ ∀ (V : Ty → Type) (α : V K.ty) (lam : V (Arg.cls J).ty), QThm (Sf V) (ṡʻsymLimDomL (cl α) ʻʻₖ cr lam =ₖ cl α ↿ₖ ṡʻcr lam) := fun h =>
  (lacks_rsum (lists_on (fun R => cl allV ↿ₖ R) (even_op _ fun _ _ => (reg_const _).and (reg_relM (k := I) (l := I) _ _)) fun _ => lim_all _)).no_eq (sound_contexts (hS _) (h (den false r) allV onesR))
/-- ✱41·341 `ṡ‘↾α‘‘λ = (ṡ‘λ) ↾ α` -/
theorem fails_41_341 : ¬ ∀ (V : Ty → Type) (α : V K.ty) (lam : V (Arg.cls J).ty), QThm (Sf V) (ṡʻsymLimCdomR (cl α) ʻʻₖ cr lam =ₖ (ṡʻcr lam) ↾ₖ cl α) := fun h =>
  (lacks_rsum (lists_on (fun R => R ↾ₖ cl allV) (even_op _ fun _ _ => (reg_relM (k := I) (l := I) _ _).and (reg_const _)) fun _ => lim_allR _)).no_eq (sound_contexts (hS _) (h (den false r) allV onesR))
/-- ✱41·342 `ṡ‘⥏α‘‘λ = (ṡ‘λ) ⥏ α` -/
theorem fails_41_342 : ¬ ∀ (V : Ty → Type) (α : V K.ty) (lam : V (Arg.cls J).ty), QThm (Sf V) (ṡʻsymLimFldR (cl α) ʻʻₖ cr lam =ₖ (ṡʻcr lam) ⥏ₖ cl α) := fun h =>
  (lacks_rsum (lists_on (fun R => R ⥏ₖ cl allV) (even_op _ fun _ _ => ((reg_const _).and (reg_relM (k := I) (l := I) _ _)).and (reg_const _)) fun _ => lim_fld _)).no_eq (sound_contexts (hS _) (h (den false r) allV onesR))
/-- ✱41·35 `ṡ‘M↾‘‘κ = M ↾ s‘κ`: M is the relation of all to all. The one side holds between c and a₀, the other between none. -/
theorem fails_41_35 : ¬ ∀ (V : Ty → Type) (M : V J.ty) (κ : V (Arg.cls K).ty), QThm (Sf V) (ṡʻsymLimCdomL (rl M) ʻʻₖ cc κ =ₖ rl M ↾ₖ sʻcc κ) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem (holds_and.mp ((eq_vals2 (k := I) (l := I) (sound_contexts (hS _) (h (den false r) full ones)) (.c : Pt) (.a 0 : Pt)).mp (holds_ex.mpr fun c =>
    have ⟨ρ, g⟩ : ∃ ρ, Given (M := struct false r) J (rl full ↾ₖ cl (oneA 0)) ρ := ⟨⟨fun _ y => (y : Pt) = .a 0, fun _ => (inv2_eq (s := false) (r := r) (d := .a 0) nofun).flip⟩, fun x y =>
      holds_and.trans ⟨fun h => (mem_pt (oneA 0) y).mp h.2, fun h => ⟨(rl_pt _ x y).mpr fun c => c trivial, (mem_pt (oneA 0) y).mpr h⟩⟩⟩
    c ⟨ρ, holds_and.mpr ⟨(mem_fun (k := J) (l := K) (F := fun β => rl full ↾ₖ β) (even_rel (k := I) (m := I) fun _ _ => (reg_const _).and (reg_memR (k := I) _)) _ ρ).mpr fun c =>
      c ⟨oneA 0, fam_mem (k := K) _ 0, eq_same (given_app J ρ) g⟩, (rel_let (k := I) (l := I) ρ (.c : Pt) (.a 0 : Pt)).mpr ((g (.c : Pt) (.a 0 : Pt)).mp (holds_and.mpr ⟨(rl_pt _ .c (.a 0)).mpr fun c => c trivial, in_let rfl⟩))⟩⟩))).2
/-- ✱41·351 `ṡ‘↿M‘‘κ = (s‘κ) ↿ M` -/
theorem fails_41_351 : ¬ ∀ (V : Ty → Type) (M : V J.ty) (κ : V (Arg.cls K).ty), QThm (Sf V) (ṡʻsymLimDomR (rl M) ʻʻₖ cc κ =ₖ (sʻcc κ) ↿ₖ rl M) := fun h =>
  have l : Lists2 (s := false) (r := r) (symLimDomR (rl full) ʻʻₖ cc ones) on := mem_fun_fam (k := J) (l := K) (F := fun α => α ↿ₖ rl full)
    (even_rel (k := I) (m := I) fun _ _ => (reg_memR (k := I) _).and (reg_const _)) fun n x y => holds_and.trans ⟨fun h => (mem_pt (oneA n) x).mp h.1, fun h => ⟨(mem_pt (oneA n) x).mpr h, (rl_pt _ x y).mpr fun c => c trivial⟩⟩
  (lacks_rsum l).no_eq (sound_contexts (hS _) (h (den false r) full ones))
/-- ✱41·4 `D‘ṗ‘λ ⊂ p‘D‘‘λ` -/
theorem fails_41_4 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (𝐃ₖ ʻₖ ṗʻcr lam) fun γ => γ ⊂ₖ pʻ𝐃ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) butsR))
/-- ✱41·41 `ᗡ‘ṗ‘λ ⊂ p‘ᗡ‘‘λ` -/
theorem fails_41_41 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (ᗡₖ ʻₖ ṗʻcr lam) fun γ => γ ⊂ₖ pʻᗡₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) butsR))
/-- ✱41·42 `C‘ṗ‘λ ⊂ p‘C‘‘λ` -/
theorem fails_41_42 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (𝐂ₖ ʻₖ ṗʻcr lam) fun γ => γ ⊂ₖ pʻ𝐂ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rproduct (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) butsR))
/-- ✱41·43 `D‘ṡ‘λ = s‘D‘‘λ` -/
theorem fails_41_43 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (𝐃ₖ ʻₖ ṡʻcr lam) fun γ => γ =ₖ sʻ𝐃ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rsum (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) onesR))
/-- ✱41·44 `ᗡ‘ṡ‘λ = s‘ᗡ‘‘λ` -/
theorem fails_41_44 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (ᗡₖ ʻₖ ṡʻcr lam) fun γ => γ =ₖ sʻᗡₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rsum (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) onesR))
/-- ✱41·45 `C‘ṡ‘λ = s‘C‘‘λ` -/
theorem fails_41_45 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc (𝐂ₖ ʻₖ ṡʻcr lam) fun γ => γ =ₖ sʻ𝐂ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_rsum (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) onesR))
/-- ✱41·5 `ṗ‘λ | ṗ‘μ ⪽ ṗ‘s‘λ|,,‘‘μ`: b₀ has the first relation to everything, and the second is not given. -/
theorem fails_41_5 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (ṗʻcr lam ❘ₖ ṗʻcr μ ⪽ₖ ṗʻsʻopLeft (opImg (k := J) (l := J) (m := J) symRProd) (cr lam) ʻʻₖ cr μ) := fun h =>
  have g1 := given_meet (r := r) (lists2_fam meetB)
  have g2 : Given (M := struct false r) J (ṗʻcr fullR) full := fun x y => ((lists2_fam fun _ => full).product x y).trans ⟨fun _ c => c trivial, fun _ _ c => c trivial⟩
  have g : Given (M := struct false r) J (ṗʻcr (Fam (k := J) meetB) ❘ₖ ṗʻcr fullR) (cyl oneB) := fun x z => holds_ex.trans
    ⟨fun h c => h fun ⟨(y : Pt), h⟩ => (g1 x y).mp ((rel_of_given g1 (given_app I x) (given_app I (y : den false r .ind))).mp (holds_and.mp h).1) fun k => k fun a => (a c).elim,
     fun h c => c ⟨(.b 0 : Pt), holds_and.mpr ⟨(rel_of_given g1 (given_app I x) (given_app I (.b 0 : Pt))).mpr ((g1 x (.b 0 : Pt)).mpr fun c => c fun k => k h rfl), in_givenR (x := .b 0) (y := z) g2 trivial⟩⟩⟩
  (lacks_rproduct (lists_prods meet_full)).no_rel (subR_at (sound_contexts (hS _) (h (den false r) (Fam (k := J) meetB) fullR)) (.b 0) .c (in_givenR g rfl))
/-- ✱41·51 `ṡ‘λ | ṡ‘μ = ṡ‘s‘λ|,,‘‘μ` -/
theorem fails_41_51 : ¬ ∀ (V : Ty → Type) (lam μ : V (Arg.cls J).ty), QThm (Sf V) (ṡʻcr lam ❘ₖ ṡʻcr μ =ₖ ṡʻsʻopLeft (opImg (k := J) (l := J) (m := J) symRProd) (cr lam) ʻʻₖ cr μ) := fun h =>
  (lacks_rsum (lists_prods fun n => on_full (oneA n))).no_eq_right (sound_contexts (hS _) (h (den false r) onesR fullR))
/-- ✱41·52 `α ↿ ṡ‘λ ⪽ Q . ≡ : P ∈ λ . ⊃_P . α ↿ P ⪽ Q`: Q is empty. -/
theorem fails_41_52 : ¬ ∀ (V : Ty → Type) (α : V K.ty) (lam : V (Arg.cls J).ty) (Q : V J.ty), QThm (Sf V) (iff (cl α ↿ₖ ṡʻcr lam ⪽ₖ rl Q) (symAll fun P => imp (P ∈ₖ cr lam) (cl α ↿ₖ P ⪽ₖ rl Q))) := fun h =>
  out_letR (R := nil) id (subR_at (holds_imp.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) allV onesR nil))).mp (fun _ _ => holds_imp.mpr fun k =>
    (PStruct.holds_rel.mp k fun ⟨_, _, _, _, _, _, k⟩ => (lacks_rsum (lists2_fam _)).no_rel (holds_and.mp k).2).elim) (on 0)) (fam_mem (k := J) _ 0)) (.a 0) .c (in_givenR (lim_all _) rfl))
/-- ✱41·6 `y ∈ β . ⊃_y . P‘y = Q‘y ⊍ R‘y : ⊃ . ṡ‘P‘‘β = ṡ‘Q‘‘β ⊍ ṡ‘R‘‘β`: P, Q and R are one relation. -/
theorem fails_41_6 : ¬ ∀ (V : Ty → Type) (P Q R : V (Arg.rel J I).ty) (β : V K.ty), QThm (Sf V) (imp (symAll fun y => imp (y ∈ₖ cl β) (symDesc (Arg.app (.rel J I) P ʻₖ y) fun T => symDesc (Arg.app (.rel J I) Q ʻₖ y) fun U => symDesc (Arg.app (.rel J I) R ʻₖ y) fun W => T =ₖ U ⊍ₖ W))
    (ṡʻArg.app (.rel J I) P ʻʻₖ cl β =ₖ ṡʻArg.app (.rel J I) Q ʻʻₖ cl β ⊍ₖ ṡʻArg.app (.rel J I) R ʻʻₖ cl β)) := fun h =>
  (lacks_rsum (lists2_enum on)).no_eq (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := J) on) (Enum (k := J) on) (Enum (k := J) on) allI)) fun y => holds_imp.mpr fun _ =>
    enum_desc (k := J) on y (enum_desc (k := J) on y (enum_desc (k := J) on y (eq_same (given_app J _) (union_twice _)))))
end
end WithoutRed
end PM
