import PM.WithoutRed.FailsStar41
/-!
  ✱43 for predicative letters and relations between individuals: the propositions that fail on each of the three readings of "predicative"
  (docs/REDUCIBILITY_MAP_RELATIONS.md). They are the six in which a sum ṡ‘λ, s‘D‘‘λ or s‘ᗡ‘‘λ stands.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
variable {r : Reading}
/-! ## The relation of all to all as a factor -/
theorem full_on (n : Nat) : Given (M := struct false r) J (rl full ❘ₖ rl (on n)) full := fun x z => (prod_pt _ _ x z).trans
  ⟨fun _ c => c trivial, fun _ c => c ⟨(.a n : Pt), fun c => c trivial, fun c => c rfl⟩⟩
/-- the relation of everything to aₙ -/
def to (n : Nat) : den false r J.ty := ⟨fun _ y => (y : Pt) = .a n, fun _ => (inv2_eq (s := false) (r := r) (d := .a n) nofun).flip⟩
theorem to_full (n : Nat) : Given (M := struct false r) J (rl (to n) ❘ₖ rl full) full := fun x z => (prod_pt _ _ x z).trans
  ⟨fun _ c => c trivial, fun _ c => c ⟨(.a n : Pt), fun c => c rfl, fun c => c trivial⟩⟩
theorem cdom_to (n : Nat) : Given (M := struct false r) K (symCdomCls (rl (to n))) (oneA n) := fun y => holds_ex.trans
  ⟨fun h c => h fun ⟨(x : Pt), h⟩ => (rl_pt _ x y).mp h c, fun h c => c ⟨(.c : Pt), (rl_pt _ .c y).mpr h⟩⟩
theorem even_cdom : Even (s := false) (r := r) (k := K) (l := J) (symCdomCls (k := I) (l := I)) := even_cls fun _ => Reg.ex fun _ => reg_relM (k := I) (l := I) _ _
abbrev tos : den false r (Arg.cls J).ty := Fam (k := J) to
theorem lists_doms : Lists (s := false) (r := r) (𝐃ₖ ʻʻₖ cr onesR) oneA := mem_fun_fam (k := K) (l := J) even_dom fun n => dom_cyl (oneA n)
theorem lists_cdoms : Lists (s := false) (r := r) (ᗡₖ ʻʻₖ cr tos) oneA := mem_fun_fam (k := K) (l := J) even_cdom cdom_to
/-- Q ↾ Λ and Λ ↿ R, as factors, give the empty relation. -/
theorem limit_none (Q T : den false r J.ty) (x z : Pt) : ¬ holds (((rl Q ↾ₖ cl noneI) ❘ₖ rl T) (x : den false r .ind) (z : den false r .ind)) := fun h => holds_ex.mp h fun ⟨_, h⟩ =>
  PStruct.holds_rel.mp (holds_and.mp h).1 fun ⟨_, _, y, _, _, _, h⟩ => out_let (α := noneI) (x := (y : Pt)) id (holds_and.mp h).2
theorem none_limit (T R : den false r J.ty) (x z : Pt) : ¬ holds ((rl T ❘ₖ (cl noneI ↿ₖ rl R)) (x : den false r .ind) (z : den false r .ind)) := fun h => holds_ex.mp h fun ⟨_, h⟩ =>
  PStruct.holds_rel.mp (holds_and.mp h).2 fun ⟨_, y, _, _, _, _, h⟩ => out_let (α := noneI) (x := (y : Pt)) id (holds_and.mp h).1
/-- F ↾ λ, F being X = GY, at a member of λ -/
theorem lim_at {G : Sym (den false r) J → Sym (den false r) J} (h : Even (s := false) (r := r) (k := J) (l := J) G) (lam : den false r (Arg.cls J).ty) (θ η : den false r J.ty) :
    holds (((fun X Y => X =ₖ G Y : Sym (den false r) (.rel J J)) ↾ₖ cr lam) (rl θ) (rl η)) ↔ holds (rl θ =ₖ G (rl η)) ∧ holds (rl η ∈ₖ cr lam) :=
  holds_and.trans (and_congr (rel_fun h θ η) Iff.rfl)
theorem eq_at {X Y : Sym (den false r) J} (h : holds (X =ₖ Y)) (x y : Pt) : holds (X (x : den false r .ind) (y : den false r .ind)) ↔ holds (Y (x : den false r .ind) (y : den false r .ind)) := eq_vals2 (k := I) (l := I) h x y
theorem full_at (x y : Pt) : holds (s := false) (r := r) (rl full (x : den false r .ind) (y : den false r .ind)) := fun c => c trivial
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## The propositions of ✱43 with a sum -/
/-- ✱43·42 `ṡ‘R|‘‘λ = R | ṡ‘λ`: R is the relation of all to all. The one side is V̇, the other has no factor ṡ‘λ. -/
theorem fails_43_42 : ¬ ∀ (V : Ty → Type) (R : V J.ty) (lam : V (Arg.cls J).ty), QThm (Sf V) (ṡʻsymProdL (rl R) ʻʻₖ cr lam =ₖ rl R ❘ₖ ṡʻcr lam) := fun h =>
  holds_ex.mp ((eq_at (sound_contexts (hS _) (h (den false r) full onesR)) .c .c).mp (holds_ex.mpr fun c => c ⟨full, holds_and.mpr
    ⟨(mem_fun_fam (k := J) (l := J) (F := symRProd (rl full)) (even_prodL _) full_on full).mpr fun c => c ⟨0, given_app J _⟩, in_letR (x := .c) (y := .c) trivial⟩⟩)) fun ⟨_, k⟩ => (lacks_rsum (lists2_fam _)).no_rel (holds_and.mp k).2
/-- ✱43·421 `ṡ‘|R‘‘λ = (ṡ‘λ) | R` -/
theorem fails_43_421 : ¬ ∀ (V : Ty → Type) (R : V J.ty) (lam : V (Arg.cls J).ty), QThm (Sf V) (ṡʻsymProdR (rl R) ʻʻₖ cr lam =ₖ (ṡʻcr lam) ❘ₖ rl R) := fun h =>
  (lacks_rsum (lists_on (fun P => P ❘ₖ rl full) (even_prodR _) fun n => on_full (oneA n))).no_eq (sound_contexts (hS _) (h (den false r) full onesR))
/-- ✱43·43 `(R ‖ S)‘ṡ‘λ = ṡ‘(R ‖ S)‘‘λ` -/
theorem fails_43_43 : ¬ ∀ (V : Ty → Type) (R T : V J.ty) (lam : V (Arg.cls J).ty), QThm (Sf V) (symDesc ((rl R ‖ₖ rl T) ʻₖ ṡʻcr lam) fun U => ṡʻ(rl R ‖ₖ rl T) ʻʻₖ cr lam =ₖ U) := fun h =>
  (lacks_rsum (lists2_fam _)).no_fn (sound_contexts (hS _) (h (den false r) full full onesR))
/-- ✱43·49 `s‘D‘‘λ ⊂ α . ⊃ . (Q|) ↾ λ = {(Q ↾ α)|} ↾ λ`: α is empty. Since s‘D‘‘λ is not given, the premiss is true. -/
theorem fails_43_49 : ¬ ∀ (V : Ty → Type) (Q : V J.ty) (lam : V (Arg.cls J).ty) (α : V K.ty), QThm (Sf V) (imp (sʻ𝐃ₖ ʻʻₖ cr lam ⊂ₖ cl α) (symProdL (m := I) (rl Q) ↾ₖ cr lam =ₖ symProdL (rl Q ↾ₖ cl α) ↾ₖ cr lam)) := fun h =>
  have e := (eq_vals2 (k := J) (l := J) (holds_imp.mp (sound_contexts (hS _) (h (den false r) full onesR noneI)) (sub_intro (k := I) fun _ k => ((lacks_sum lists_doms).no_mem k).elim)) full (on 0)).mp
    ((lim_at (G := symRProd (rl full)) (even_prodL _) _ _ _).mpr ⟨(eq_given (full_on 0)).mpr fun c => c (given_app J _), fam_mem (k := J) on 0⟩)
  limit_none full (on 0) .c .c ((eq_at ((lim_at (G := symRProd (rl full ↾ₖ cl noneI)) (even_prodL _) _ _ _).mp e).1 .c .c).mp (full_at .c .c))
/-- ✱43·491 `s‘ᗡ‘‘λ ⊂ β . ⊃ . (|R) ↾ λ = {|(β ↿ R)} ↾ λ`, with β for the α of the print of 1910: β is empty. -/
theorem fails_43_491 : ¬ ∀ (V : Ty → Type) (R : V J.ty) (lam : V (Arg.cls J).ty) (β : V K.ty), QThm (Sf V) (imp (sʻᗡₖ ʻʻₖ cr lam ⊂ₖ cl β) (symProdR (k := I) (rl R) ↾ₖ cr lam =ₖ symProdR (cl β ↿ₖ rl R) ↾ₖ cr lam)) := fun h =>
  have e := (eq_vals2 (k := J) (l := J) (holds_imp.mp (sound_contexts (hS _) (h (den false r) full tos noneI)) (sub_intro (k := I) fun _ k => ((lacks_sum lists_cdoms).no_mem k).elim)) full (to 0)).mp
    ((lim_at (G := fun P => P ❘ₖ rl full) (even_prodR _) _ _ _).mpr ⟨(eq_given (to_full 0)).mpr fun c => c (given_app J _), fam_mem (k := J) to 0⟩)
  none_limit (to 0) full .c .c ((eq_at ((lim_at (G := fun P => P ❘ₖ (cl noneI ↿ₖ rl full)) (even_prodR _) _ _ _).mp e).1 .c .c).mp (full_at .c .c))
/-- ✱43·51 `s‘D‘‘λ ⊂ α . s‘ᗡ‘‘λ ⊂ β . ⊃ . (Q ‖ R) ↾ λ = {(Q ↾ α) ‖ (β ↿ R)} ↾ λ`: α is empty, and β universal. -/
theorem fails_43_51 : ¬ ∀ (V : Ty → Type) (Q R : V J.ty) (lam : V (Arg.cls J).ty) (α β : V K.ty), QThm (Sf V) (imp (QF.and (sʻ𝐃ₖ ʻʻₖ cr lam ⊂ₖ cl α) (sʻᗡₖ ʻʻₖ cr lam ⊂ₖ cl β)) ((rl Q ‖ₖ rl R) ↾ₖ cr lam =ₖ ((rl Q ↾ₖ cl α) ‖ₖ (cl β ↿ₖ rl R)) ↾ₖ cr lam)) := fun h =>
  have e := (eq_vals2 (k := J) (l := J) (holds_imp.mp (sound_contexts (hS _) (h (den false r) full full onesR noneI allV)) (holds_and.mpr ⟨sub_intro (k := I) fun _ k => ((lacks_sum lists_doms).no_mem k).elim, fun _ => holds_imp.mpr fun _ => in_let trivial⟩)) full (on 0)).mp
    (holds_and.mpr ⟨(rel_reg (k := J) (l := J) (R := rl full ‖ₖ rl full) (fun _ => Reg.ex fun _ => (reg_rel _ _).and (reg_const _)) (fun _ => Reg.ex fun _ => (reg_const _).and (reg_relR _ _)) full (on 0)).mpr
      (holds_ex.mpr fun c => c ⟨on 0, holds_and.mpr ⟨(rel_fun (k := J) (l := J) (F := symRProd (rl full)) (even_prodL _) full (on 0)).mpr ((eq_given (full_on 0)).mpr fun c => c (given_app J _)),
        (rel_fun (k := J) (l := J) (F := fun P => P ❘ₖ rl full) (even_prodR _) (on 0) (on 0)).mpr ((eq_given (on_full (oneA 0))).mpr fun c => c (given_app J _))⟩⟩), fam_mem (k := J) on 0⟩)
  holds_ex.mp ((rel_reg (k := J) (l := J) (R := (rl full ↾ₖ cl noneI) ‖ₖ (cl allV ↿ₖ rl full)) (fun _ => Reg.ex fun _ => (reg_rel _ _).and (reg_const _)) (fun _ => Reg.ex fun _ => (reg_const _).and (reg_relR _ _)) full (on 0)).mp
    (holds_and.mp e).1) fun ⟨M, k⟩ => limit_none full M .c .c ((eq_at ((rel_fun (k := J) (l := J) (F := symRProd (rl full ↾ₖ cl noneI)) (even_prodL _) full M).mp (holds_and.mp k).1) .c .c).mp (full_at .c .c))
end
end WithoutRed
end PM
