import PM.WithoutRed.FailsStar41
/-!
  ✱40·35, ✱40·36 and ✱40·37 for predicative letters and individuals: they fail on each of the three readings of "predicative"
  (docs/REDUCIBILITY_MAP_RELATIONS.md).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
variable {r : Reading}
/-! ## Images by a relation between individuals

  Where the bₙ are not exchanged (s = false), R‘‘X is given for a given R whatever individuals X has: what is far out has the relation R to one as to another. So
  the sum of R‘‘‘κ would always be given. The refutations of ✱40·35 to ✱40·37 are in the structure in which the bₙ are exchanged (s = true), where no class of every
  other bₙ is given. -/
theorem lacks_even {X : Sym (den true r) K} (h1 : ∀ n, holds (X (.b (2 * n) : Pt))) (h2 : ∀ n, ¬ holds (X (.b (2 * n + 1) : Pt))) : Lacks (M := struct true r) K X := fun φ g =>
  odd_of_even φ (fun n => (g (.b (2 * n) : Pt)).mp (h1 n)) fun ⟨n, h⟩ => h2 n ((g (.b (2 * n + 1) : Pt)).mpr h)
theorem same_b {m n : Nat} : ¬¬ SameB (.b m) (.b n) ↔ m = n := ⟨fun h => b_inj (pt_stable fun c => h fun h => c (sameB_b h).symm), fun h c => c (h ▸ sameB_self m)⟩
/-- the class of b₂ₙ alone, and all but b₍₂ₙ₊₁₎ -/
abbrev evenB (n : Nat) : den true r K.ty := atB (.b (2 * n))
def notB (n : Nat) : den true r K.ty := ⟨fun x => ¬ SameB x (.b (2 * n + 1)), fun _ => (prop1 (atB (s := true) (r := r) (.b (2 * n + 1)))).not⟩
theorem even_imgT (R : Sym (den true r) J) : Even (s := true) (r := r) (k := K) (l := K) (symImg R) := even_cls fun _ => Reg.ex fun _ => (reg_memR (k := I) _).and (reg_const _)
theorem lacks_evens {κ : Sym (den true r) (.cls K)} (h : Lists κ fun n => onB (evenB n)) : Lacks (M := struct true r) K (sʻκ) :=
  lacks_even (fun n => (h.sum _).mpr fun c => c ⟨n, fun c => c ⟨trivial, same_b.mpr rfl⟩⟩) fun m k => (h.sum _).mp k fun ⟨n, k⟩ => k fun k => even_ne_odd n m (same_b.mp k.2).symm
theorem lacks_notB {κ : Sym (den true r) (.cls K)} (h : Lists κ fun n => onB (notB n)) : Lacks (M := struct true r) K (pʻκ) :=
  lacks_even (fun m => (h.product _).mpr fun n c => c ⟨trivial, fun c => c fun k => even_ne_odd m n (same_b.mp fun c => c k)⟩) fun m k => (h.product _).mp k m fun k => k.2 fun k => k (sameB_self _)
/-! For ✱40·37: the relation of b₀ to a₀ and of each bₙ to every other; its image of a₀ and b₍₂ₙ₊₁₎ is all the b's but b₍₂ₙ₊₁₎. -/
theorem Inv2.both {A B : Dom} {f g : A.T → B.T → Prop} (h : Inv2 A B f) (k : Inv2 A B g) : Inv2 A B fun x y => f x y ∧ g x y := fun c => h fun ⟨n, h⟩ => k fun ⟨m, k⟩ =>
  c ⟨n + m, fun e he x x' y y' hx hy =>
    have h := h e (Nat.le_trans (Nat.le_add_right _ _) he) x x' y y' hx hy
    have k := k e (Nat.le_trans (Nat.le_add_left _ _) he) x x' y y' hx hy
    ⟨fun u c => u fun u => h.mp (fun c => c u.1) fun a => k.mp (fun c => c u.2) fun b => c ⟨a, b⟩, fun u c => u fun u => h.mpr (fun c => c u.1) fun a => k.mpr (fun c => c u.2) fun b => c ⟨a, b⟩⟩⟩
theorem Inv2.not {A B : Dom} {f : A.T → B.T → Prop} (h : Inv2 A B f) : Inv2 A B fun x y => ¬ f x y := fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he x x' y y' hx hy => not_congr (h e he x x' y y' hx hy)⟩
theorem Inv2.either {A B : Dom} {f g : A.T → B.T → Prop} (h : Inv2 A B f) (k : Inv2 A B g) : Inv2 A B fun x y => ¬ (¬ f x y ∧ ¬ g x y) := (h.not.both k.not).not
def others' : den true r J.ty := ⟨fun x y => ¬ (¬ ((x : Pt) = .b 0 ∧ (y : Pt) = .a 0) ∧ ¬ ((Limit.IsB x ∧ Limit.IsB y) ∧ ¬ SameB x y)), fun _ =>
  ((inv2_eq (s := true) (r := r) (d := .b 0) nofun).both (inv2_eq (s := true) (r := r) (d := .a 0) nofun).flip).either
    ((Inv2.both (fun c => c ⟨0, fun e _ _ _ _ _ hx _ => not_congr (not_congr (rel_isB (e.at true) hx))⟩) (fun c => c ⟨0, fun e _ _ _ _ _ _ hy => not_congr (not_congr (rel_isB (e.at true) hy))⟩)).both
      (prop2 (eqB (s := true) (r := r))).not)⟩
def withA (n : Nat) : den true r K.ty := ⟨fun x => ¬ (¬ (x : Pt) = .a 0 ∧ ¬ SameB x (.b (2 * n + 1))), fun _ c =>
  inv_eq (s := true) (r := r) (d := .a 0) nofun fun ⟨n₁, h⟩ => prop1 (atB (s := true) (r := r) (.b (2 * n + 1))) fun ⟨n₂, k⟩ => c ⟨n₁ + n₂, fun e he x y hx =>
    have h := h e (Nat.le_trans (Nat.le_add_right _ _) he) x y hx
    have k := k e (Nat.le_trans (Nat.le_add_left _ _) he) x y hx
    not_congr (not_congr (not_congr (and_congr ⟨fun u v => h.mpr (fun c => c v) u, fun u v => h.mp (fun c => c v) u⟩ ⟨fun u v => k.mpr (fun c => c v) u, fun u v => k.mp (fun c => c v) u⟩)))⟩⟩
theorem img_withA (n : Nat) : Given (M := struct true r) K (rl others' ʻʻₖ cl (withA n)) (onB (notB n)) := fun (x : Pt) => holds_ex.trans
  ⟨fun h c => h fun ⟨(y : Pt), h⟩ => have h := holds_and.mp h
    (mem_pt (withA n) y).mp h.1 fun m => (rel_pt others' x y).mp h.2 fun h => h ⟨fun ⟨e, _⟩ => c (e ▸ ⟨trivial, fun c => c fun k => even_ne_odd 0 n (same_b.mp fun c => c k)⟩),
      fun h => m ⟨fun e => (show Limit.IsB (.a 0) from e ▸ h.1.2), fun k => c ⟨h.1.1, fun c => c fun k' => h.2 (sameB_b (sameB_symm.mp k) ▸ k')⟩⟩⟩,
   fun h c => h fun h => c ⟨(.b (2 * n + 1) : Pt), holds_and.mpr ⟨(mem_pt (withA n) _).mpr fun c => c fun k => k.2 (sameB_self _), (rel_pt others' x _).mpr fun c => c fun k => k.2 ⟨⟨h.1, trivial⟩, fun k => h.2 fun c => c k⟩⟩⟩⟩
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR reg_el desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V))
include hS
/-! ## ✱40·35 to ✱40·37 -/
/-- ✱40·35 `p‘R‘‘‘κ = x̂(β ∈ κ . ⊃_β . x ∈ R‘‘β)`: R is the equality of b's, and κ has all but bₘ for every odd m. -/
theorem fails_40_35 : ¬ ∀ (V : Ty → Type) (R : V J.ty) (κ : V (Arg.cls K).ty), QThm (Sf V)
    (pʻrl R ʻʻʻₖ cc κ =ₖ fun x => symAll fun β => imp (β ∈ₖ cc κ) (x ∈ₖ rl R ʻʻₖ β)) := fun h =>
  (lacks_notB (mem_fun_fam (k := K) (l := K) (even_imgT (rl eqB)) fun n => given_onB (notB n))).no_eq (Exchange.sound (hS _) (h (den true r) eqB (Fam (k := K) notB)))
/-- ✱40·36 `s‘R‘‘‘κ = x̂{(∃β) . β ∈ κ . x ∈ R‘‘β}`: κ has the class of bₘ alone for every even m. -/
theorem fails_40_36 : ¬ ∀ (V : Ty → Type) (R : V J.ty) (κ : V (Arg.cls K).ty), QThm (Sf V)
    (sʻrl R ʻʻʻₖ cc κ =ₖ fun x => symEx fun β => QF.and (β ∈ₖ cc κ) (x ∈ₖ rl R ʻʻₖ β)) := fun h =>
  (lacks_evens (mem_fun_fam (k := K) (l := K) (even_imgT (rl eqB)) fun n => given_onB (evenB n))).no_eq (Exchange.sound (hS _) (h (den true r) eqB (Fam (k := K) evenB)))
/-- ✱40·37 `R‘‘p‘κ ⊂ p‘R‘‘‘κ`: p‘κ is the class of a₀ alone, and given; its image has b₀. -/
theorem fails_40_37 : ¬ ∀ (V : Ty → Type) (R : V J.ty) (κ : V (Arg.cls K).ty), QThm (Sf V) (rl R ʻʻₖ pʻcc κ ⊂ₖ pʻrl R ʻʻʻₖ cc κ) := fun h =>
  have g : Given (M := struct true r) K (pʻcc (Fam (k := K) withA)) ⟨fun x => (x : Pt) = .a 0, fun _ => inv_eq nofun⟩ := fun (x : Pt) => ((lists_fam withA).product x).trans
    ⟨fun k c => k 0 fun k0 => k0 ⟨c, fun e => k 1 fun k1 => k1 ⟨c, fun e' => (show ¬ (1 : Nat) = 3 by decide) (b_inj ((sameB_b (sameB_symm.mp e)).symm.trans (sameB_b (sameB_symm.mp e'))))⟩⟩, fun k _ c => k fun k => c fun u => u.1 k⟩
  have g' : Given (M := struct true r) K (rl others' ʻʻₖ pʻcc (Fam (k := K) withA)) ⟨fun x => (x : Pt) = .b 0, fun _ => inv_eq nofun⟩ := fun (x : Pt) => holds_ex.trans
    ⟨fun a c => a fun ⟨(y : Pt), a⟩ => have a := holds_and.mp a
      (g y).mp ((mem_of_given g (given_app I (y : den true r .ind))).mp a.1) fun (e : y = .a 0) => (rel_pt others' x y).mp a.2 fun a => a ⟨fun a => c a.1, fun a => (show Limit.IsB (.a 0) from e ▸ a.1.2)⟩,
     fun a c => a fun (e : x = .b 0) => c ⟨(.a 0 : Pt), holds_and.mpr ⟨(mem_of_given g (given_app I (.a 0 : Pt))).mpr ((g (.a 0 : Pt)).mpr fun c => c rfl), (rel_pt others' x (.a 0)).mpr fun c => c fun k => k.1 ⟨e, rfl⟩⟩⟩⟩
  (lacks_notB (mem_fun_fam (k := K) (l := K) (even_imgT (rl others')) img_withA)).no_mem (holds_imp.mp (Exchange.sound (hS _) (h (den true r) others' (Fam (k := K) withA)) (.b 0 : Pt))
    ((mem_of_given g' (given_app I (.b 0 : Pt))).mpr ((g' (.b 0 : Pt)).mpr fun c => c rfl)))
end
end WithoutRed
end PM
