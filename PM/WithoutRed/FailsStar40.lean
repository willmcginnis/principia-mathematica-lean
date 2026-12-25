import PM.WithoutRed.SumsNotGiven
/-!
  ✱40 for predicative letters and classes of classes of individuals: the propositions that fail on each of the three readings of
  "predicative". docs/REDUCIBILITY_MAP_RELATIONS.md says
  what the readings are.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
namespace Exchange
open Limit (Pt)
open PStruct
variable {r : Reading}
/-! ## The letters: a class of classes, a class, a relation of classes to individuals, a relation of individuals -/
section
variable {V : Ty → Type}
abbrev cc (κ : V (Arg.cls K).ty) : Sym V (.cls K) := Arg.app (.cls K) κ
abbrev cl (α : V K.ty) : Sym V K := Arg.app K α
abbrev rk (R : V (Arg.rel K I).ty) : Sym V (.rel K I) := Arg.app (.rel K I) R
abbrev rl (R : V (Arg.rel I I).ty) : Sym V (.rel I I) := Arg.app (.rel I I) R
end
/-! ## The classes used -/
/-- the class of aₙ alone, all but aₙ, b₀ alone, and a₀ and aₙ -/
def oneA (n : Nat) : den false r K.ty := ⟨fun x => (x : Pt) = .a n, fun _ => inv_eq nofun⟩
def butA (n : Nat) : den false r K.ty := ⟨fun x => ¬ (x : Pt) = .a n, fun _ => (inv_eq (d := .a n) nofun).not⟩
def oneB : den false r K.ty := ⟨fun x => (x : Pt) = .b 0, fun _ => inv_eq nofun⟩
def pairA (n : Nat) : den false r K.ty := ⟨fun x => ¬ (¬ (x : Pt) = .a 0 ∧ ¬ (x : Pt) = .a n), fun _ c =>
  inv_eq (s := false) (r := r) (d := .a 0) nofun fun ⟨n₁, h⟩ => inv_eq (s := false) (r := r) (d := .a n) nofun fun ⟨n₂, k⟩ =>
    c ⟨n₁ + n₂, fun e' he x y hx => not_congr (not_congr (not_congr (and_congr
      (not_congr ⟨fun u => pt_stable ((h e' (Nat.le_trans (Nat.le_add_right _ _) he) x y hx).mp fun c => c u), fun u => pt_stable ((h e' (Nat.le_trans (Nat.le_add_right _ _) he) x y hx).mpr fun c => c u)⟩)
      (not_congr ⟨fun u => pt_stable ((k e' (Nat.le_trans (Nat.le_add_left _ _) he) x y hx).mp fun c => c u), fun u => pt_stable ((k e' (Nat.le_trans (Nat.le_add_left _ _) he) x y hx).mpr fun c => c u)⟩))))⟩⟩
def noneI : den false r K.ty := empty false r .ind
/-- aₙ is a member of the class of aₙ alone, and so on. -/
theorem in_let {α : den false r K.ty} {x : Pt} (h : (struct false r).ap1 (a := .ind) α x) : holds (symMem (k := I) (x : den false r .ind) (cl α)) := (mem_pt α x).mpr fun c => c h
theorem out_let {α : den false r K.ty} {x : Pt} (h : ¬ (struct false r).ap1 (a := .ind) α x) : ¬ holds (symMem (k := I) (x : den false r .ind) (cl α)) := fun k => (mem_pt α x).mp k h
/-- the classes of the class κ, a class of classes of one aₙ, and so on: κ itself -/
abbrev ones : den false r (Arg.cls K).ty := Fam (k := K) oneA
abbrev buts : den false r (Arg.cls K).ty := Fam (k := K) butA
/-- b₀ alone, and all but aₙ for every n -/
def oneBut : Nat → den false r K.ty
  | 0 => oneB
  | n + 1 => butA n
abbrev oneButs : den false r (Arg.cls K).ty := Fam (k := K) oneBut
abbrev just : den false r (Arg.cls K).ty := Fam (k := K) fun _ => oneA 0
abbrev pairs : den false r (Arg.cls K).ty := Fam (k := K) pairA
theorem b_oneBut : ∀ n, (struct false r).ap1 (a := .ind) (oneBut n) (.b 0 : Pt)
  | 0 => rfl
  | _ + 1 => fun h => nomatch h
/-! ## Sums and products that are not given -/
section
variable {κ : Sym (den false r) (.cls K)}
theorem lacks_sum (h : Lists κ oneA) : Lacks (M := struct false r) K (sʻκ) := missing fun n =>
  ⟨fun _ k => (h.sum .c).mp k fun ⟨_, k⟩ => k (fun k => nomatch k), fun _ => (h.sum (.a n)).mpr fun c => c ⟨n, fun c => c rfl⟩⟩
theorem lacks_product (h : Lists κ butA) : Lacks (M := struct false r) K (pʻκ) := missing fun n =>
  ⟨fun k _ => (h.product (.a n)).mp k n (fun k => k rfl), fun k => (k ((h.product .c).mpr fun _ c => c (fun h => nomatch h))).elim⟩
theorem lacks_pairs (h : Lists κ pairA) : Lacks (M := struct false r) K (sʻκ) := missing fun n =>
  ⟨fun _ k => (h.sum .c).mp k fun ⟨_, k⟩ => k (fun k => k ⟨nofun, nofun⟩), fun _ => (h.sum (.a n)).mpr fun c => c ⟨n, fun c => c fun k => k.2 rfl⟩⟩
theorem given_just (h : Lists κ fun _ => oneA 0) : Given (M := struct false r) K (sʻκ) (oneA 0) := fun x =>
  (h.sum x).trans ⟨fun k c => k fun ⟨_, k⟩ => k c, fun k c => c ⟨0, k⟩⟩
theorem given_oneBut (h : Lists κ oneBut) : Given (M := struct false r) K (pʻκ) oneB := fun x =>
  (h.product x).trans ⟨fun k => k 0, fun k n c => k fun (k : (x : Pt) = .b 0) => c (k ▸ b_oneBut n)⟩
theorem given_pairs (h : Lists κ pairA) : Given (M := struct false r) K (pʻκ) (oneA 0) := fun x =>
  (h.product x).trans ⟨fun k c => k 0 fun k => k ⟨c, c⟩, fun k _ c => k fun k => c fun k' => k'.1 k⟩
end
theorem in_given {α : Sym (den false r) K} {φ : den false r K.ty} (g : Given (M := struct false r) K α φ) {x : Pt} (h : (struct false r).ap1 (a := .ind) φ x) :
    holds (symMem (k := I) (x : den false r .ind) α) := (mem_of_given g (given_app I (x : den false r .ind))).mpr ((g x).mpr fun c => c h)
theorem lists_twice {κ : Sym (den false r) (.cls K)} {f : Nat → den false r K.ty} (h : Lists κ f) : Lists (κ ∪ₖ κ) f := fun θ => (mem_twice κ θ).trans (h θ)
theorem sub_intro {k : Arg} {α β : Sym (den false r) (.cls k)} (h : ∀ θ, holds (Arg.app k θ ∈ₖ α) → holds (Arg.app k θ ∈ₖ β)) : holds (α ⊂ₖ β) := fun θ => holds_imp.mpr (h θ)
theorem sub_at {α β : Sym (den false r) K} (h : holds (α ⊂ₖ β)) (x : Pt) (k : holds (symMem (k := I) (x : den false r .ind) α)) : holds (symMem (k := I) (x : den false r .ind) β) := holds_imp.mp (h x) k
/-- What every member of a class of classes has, given that the fₙ have it. -/
theorem all_of {κ : Sym (den false r) (.cls K)} {f : Nat → den false r K.ty} (h : Lists κ f) {G : Sym (den false r) K → QF (den false r)} (hG : Reg (M := struct false r) K G)
    (k : ∀ n, holds (G (cl (f n)))) {θ : den false r K.ty} (m : holds (cl θ ∈ₖ κ)) : holds (G (cl θ)) := (struct false r).stable _ fun c =>
  (h θ).mp m fun ⟨n, g⟩ => c ((hG _ _ g).mpr (k n))
theorem reg_in (x : Pt) : Reg (M := struct false r) K fun α => symMem (k := I) (x : den false r .ind) α := fun _ _ g => (mem_pt _ x).trans ((g x).trans (mem_pt _ x).symm)
theorem reg_sub (β : Sym (den false r) K) : Reg (M := struct false r) K fun α => β ⊂ₖ α := Reg.all fun x : den false r .ind => (reg_const _).imp (reg_in x)
theorem lists_oneBut_inter : Lists (s := false) (r := r) (cc oneButs ∩ₖ cc buts) butA := fun θ => (mem_inter _ _ θ).trans ⟨fun h => (mem_fam (k := K)).mp h.2,
  fun h => ⟨(mem_fam (k := K)).mpr fun c => h fun ⟨n, h⟩ => c ⟨n + 1, h⟩, (mem_fam (k := K)).mpr h⟩⟩
theorem lists_just_inter : Lists (s := false) (r := r) (cc just ∩ₖ cc ones) fun _ => oneA 0 := fun θ => (mem_inter _ _ θ).trans ⟨fun h => (mem_fam (k := K)).mp h.1,
  fun h => ⟨(mem_fam (k := K)).mpr h, (mem_fam (k := K)).mpr fun c => h fun ⟨_, h⟩ => c ⟨0, h⟩⟩⟩
/-- V has every individual for a member, and Λ none. -/
theorem given_all : Given (M := struct false r) K (𝐕ₖ : Sym (den false r) K) (univ false r .ind) := fun x =>
  ⟨fun _ c => c trivial, fun _ => (holds_ident (s := false) (r := r) (x := x) (y := x)).mpr fun c => c rfl⟩
theorem in_univ (x : Pt) : holds (symMem (k := I) (x : den false r .ind) (𝐕ₖ : Sym (den false r) K)) := in_given given_all trivial
theorem not_null (x : Pt) : ¬ holds ((Λₖ : Sym (den false r) K) (x : den false r .ind)) := fun h => h (in_univ x)
theorem given_null : Given (M := struct false r) K Λₖ (noneI (r := r)) := fun (x : Pt) => ⟨fun h => (not_null x h).elim, fun h => (h id).elim⟩
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## ✱40·1 to ✱40·19 -/
/-- ✱40·1 `x ∈ p‘κ . ≡ : α ∈ κ . ⊃_α . x ∈ α`: κ has all but aₙ for every n, and x is c. -/
theorem fails_40_1 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (x : Sym V I), QThm (Sf V) (symGiven x) →
    QThm (Sf V) (iff (x ∈ₖ pʻcc κ) (symAll fun α => imp (α ∈ₖ cc κ) (x ∈ₖ α))) := fun h =>
  (lacks_product (lists_fam butA)).no_mem ((holds_iff.mp (sound_contexts (hS _) (h (den false r) buts (.c : Pt) (symGiven_app I _)))).mpr fun _ =>
    holds_imp.mpr (all_of (lists_fam butA) (reg_in .c) fun _ => in_let (fun h => nomatch h)))
/-- ✱40·11 `x ∈ s‘κ . ≡ . (∃α) . α ∈ κ . x ∈ α`: κ has the class of aₙ alone for every n, and x is a₀. -/
theorem fails_40_11 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (x : Sym V I),
    QThm (Sf V) (iff (x ∈ₖ sʻcc κ) (symEx fun α => QF.and (α ∈ₖ cc κ) (x ∈ₖ α))) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem ((holds_iff.mp (sound_contexts (hS _) (h (den false r) ones (.a 0 : Pt)))).mpr
    (holds_ex.mpr fun c => c ⟨oneA 0, holds_and.mpr ⟨fam_mem _ 0, in_let rfl⟩⟩))
/-- ✱40·13 `α ∈ κ . ⊃ . α ⊂ s‘κ` -/
theorem fails_40_13 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (α : V K.ty), QThm (Sf V) (imp (cl α ∈ₖ cc κ) (cl α ⊂ₖ sʻcc κ)) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) ones (oneA 0))) (fam_mem _ 0)) (.a 0) (in_let rfl))
/-- ✱40·141 `α ∈ κ . x ∈ α . ⊃ . x ∈ s‘κ` -/
theorem fails_40_141 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (α : V K.ty) (x : Sym V I),
    QThm (Sf V) (imp (QF.and (cl α ∈ₖ cc κ) (x ∈ₖ cl α)) (x ∈ₖ sʻcc κ)) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem (holds_imp.mp (sound_contexts (hS _) (h (den false r) ones (oneA 0) (.a 0 : Pt))) (holds_and.mpr ⟨fam_mem _ 0, in_let rfl⟩))
/-- ✱40·15 `β ⊂ p‘κ . ≡ : γ ∈ κ . ⊃_γ . β ⊂ γ`: β is the class of b₀ alone. -/
theorem fails_40_15 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (β : V K.ty),
    QThm (Sf V) (iff (cl β ⊂ₖ pʻcc κ) (symAll fun γ => imp (γ ∈ₖ cc κ) (cl β ⊂ₖ γ))) := fun h =>
  (lacks_product (lists_fam butA)).no_mem (sub_at ((holds_iff.mp (sound_contexts (hS _) (h (den false r) buts oneB))).mpr fun _ => holds_imp.mpr
    (all_of (lists_fam butA) (reg_sub _) fun _ (x : Pt) => holds_imp.mpr fun k => (mem_pt _ x).mpr fun c => (mem_pt oneB x).mp k fun (k : x = .b 0) => c (show ¬ x = _ from k ▸ fun h => nomatch h))) (.b 0) (in_let rfl))
/-- ✱40·151 `s‘κ ⊂ β . ≡ : γ ∈ κ . ⊃_γ . γ ⊂ β`: β is empty. -/
theorem fails_40_151 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (β : V K.ty),
    QThm (Sf V) (iff (sʻcc κ ⊂ₖ cl β) (symAll fun γ => imp (γ ∈ₖ cc κ) (γ ⊂ₖ cl β))) := fun h =>
  out_let (α := noneI) id (sub_at (holds_imp.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) ones noneI))).mp
    (sub_intro fun _ k => ((lacks_sum (lists_fam oneA)).no_mem k).elim) (oneA 0)) (fam_mem _ 0)) (.a 0) (in_let rfl))
/-- ✱40·16 `κ ⊂ λ . ⊃ . p‘λ ⊂ p‘κ`: λ has besides the class of b₀ alone, which is then p‘λ. -/
theorem fails_40_16 : ¬ ∀ (V : Ty → Type) (κ l : V (Arg.cls K).ty), QThm (Sf V) (imp (cc κ ⊂ₖ cc l) (pʻcc l ⊂ₖ pʻcc κ)) := fun h =>
  (lacks_product (lists_fam butA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) buts oneButs)) (sub_intro (k := K) fun _ k =>
    mem_fam.mpr fun c => mem_fam.mp k fun ⟨n, k⟩ => c ⟨n + 1, k⟩)) (.b 0) (in_given (given_oneBut (lists_fam oneBut)) rfl))
/-- ✱40·161 `κ ⊂ λ . ⊃ . s‘κ ⊂ s‘λ`: κ has the class of a₀ alone only. -/
theorem fails_40_161 : ¬ ∀ (V : Ty → Type) (κ l : V (Arg.cls K).ty), QThm (Sf V) (imp (cc κ ⊂ₖ cc l) (sʻcc κ ⊂ₖ sʻcc l)) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) just ones)) (sub_intro (k := K) fun _ k =>
    mem_fam.mpr fun c => mem_fam.mp k fun ⟨_, k⟩ => c ⟨0, k⟩)) (.a 0) (in_given (given_just (lists_fam _)) rfl))
/-- ✱40·17 `p‘κ ∪ p‘λ ⊂ p‘(κ ∩ λ)` -/
theorem fails_40_17 : ¬ ∀ (V : Ty → Type) (κ l : V (Arg.cls K).ty), QThm (Sf V) (pʻcc κ ∪ₖ pʻcc l ⊂ₖ pʻ(cc κ ∩ₖ cc l)) := fun h =>
  have g := given_oneBut (r := r) (lists_fam oneBut)
  have g' : Given (M := struct false r) K (pʻcc oneButs ∪ₖ pʻcc buts) oneB := fun (x : Pt) =>
    ⟨fun h c => h ⟨fun h => (g x).mp ((mem_of_given g (given_app I (x : den false r .ind))).mp h) c, (lacks_product (lists_fam butA)).no_mem⟩,
     fun h c => c.1 ((mem_of_given g (given_app I (x : den false r .ind))).mpr ((g x).mpr h))⟩
  (lacks_product (lists_oneBut_inter)).no_mem (sub_at (sound_contexts (hS _) (h (den false r) oneButs buts)) (.b 0) (in_given g' rfl))
/-- ✱40·171 `s‘κ ∪ s‘λ = s‘(κ ∪ λ)` -/
theorem fails_40_171 : ¬ ∀ (V : Ty → Type) (κ l : V (Arg.cls K).ty), QThm (Sf V) (sʻcc κ ∪ₖ sʻcc l =ₖ sʻ(cc κ ∪ₖ cc l)) := fun h =>
  (lacks_sum (lists_twice (lists_fam oneA))).no_eq_right (sound_contexts (hS _) (h (den false r) ones ones))
/-- ✱40·18 `p‘(κ ∪ λ) = p‘κ ∩ p‘λ` -/
theorem fails_40_18 : ¬ ∀ (V : Ty → Type) (κ l : V (Arg.cls K).ty), QThm (Sf V) (pʻ(cc κ ∪ₖ cc l) =ₖ pʻcc κ ∩ₖ pʻcc l) := fun h =>
  (lacks_product (lists_twice (lists_fam butA))).no_eq (sound_contexts (hS _) (h (den false r) buts buts))
/-- ✱40·181 `s‘(κ ∩ λ) ⊂ s‘κ ∩ s‘λ` -/
theorem fails_40_181 : ¬ ∀ (V : Ty → Type) (κ l : V (Arg.cls K).ty), QThm (Sf V) (sʻ(cc κ ∩ₖ cc l) ⊂ₖ sʻcc κ ∩ₖ sʻcc l) := fun h =>
  of_inter (sub_at (sound_contexts (hS _) (h (den false r) just ones)) (.a 0) (in_given (given_just (lists_just_inter)) rfl)) fun ⟨_, _, k⟩ =>
    (lacks_sum (lists_fam oneA)).no_mem k
/-- ✱40·19 `x ∈ s‘κ . ≡ :. γ ∈ κ . ⊃_γ . γ ⊂ β : ⊃_β . x ∈ β` -/
theorem fails_40_19 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (x : Sym V I),
    QThm (Sf V) (iff (x ∈ₖ sʻcc κ) (symAll fun β => imp (symAll fun γ => imp (γ ∈ₖ cc κ) (γ ⊂ₖ β)) (x ∈ₖ β))) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem ((holds_iff.mp (sound_contexts (hS _) (h (den false r) ones (.a 0 : Pt)))).mpr fun _ => holds_imp.mpr fun k =>
    sub_at (holds_imp.mp (k (oneA 0)) (fam_mem _ 0)) (.a 0) (in_let rfl))
/-! ## ✱40·23 to ✱40·27 -/
/-- ✱40·23 `∃!κ . ⊃ . p‘κ ⊂ s‘κ`: κ has the class of a₀ and aₙ for every n. -/
theorem fails_40_23 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty), QThm (Sf V) (imp (∃!ₖ cc κ) (pʻcc κ ⊂ₖ sʻcc κ)) := fun h =>
  (lacks_pairs (lists_fam pairA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) pairs)) (holds_ex.mpr fun c => c ⟨pairA 0, fam_mem _ 0⟩)) (.a 0)
    (in_given (given_pairs (lists_fam pairA)) rfl))
/-- ✱40·24 `∃!κ : γ ∈ κ . ⊃_γ . β ⊂ γ : ⊃ . β ⊂ s‘κ` -/
theorem fails_40_24 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (β : V K.ty),
    QThm (Sf V) (imp (QF.and (∃!ₖ cc κ) (symAll fun γ => imp (γ ∈ₖ cc κ) (cl β ⊂ₖ γ))) (cl β ⊂ₖ sʻcc κ)) := fun h =>
  (lacks_pairs (lists_fam pairA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) pairs (oneA 0))) (holds_and.mpr
    ⟨holds_ex.mpr fun c => c ⟨pairA 0, fam_mem _ 0⟩, fun _ => holds_imp.mpr (all_of (lists_fam pairA) (reg_sub _) fun _ (x : Pt) => holds_imp.mpr fun k =>
      (mem_pt _ x).mpr fun c => (mem_pt (oneA 0) x).mp k fun k => c fun c => c.1 k)⟩)) (.a 0) (in_let rfl))
/-- ✱40·25 `x ∈ s‘κ . ≡ . ∃!κ ∩ α̂(x ∈ α)` -/
theorem fails_40_25 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (x : Sym V I),
    QThm (Sf V) (iff (x ∈ₖ sʻcc κ) (∃!ₖ cc κ ∩ₖ fun α => x ∈ₖ α)) := fun h =>
  (lacks_sum (lists_fam oneA)).no_mem ((holds_iff.mp (sound_contexts (hS _) (h (den false r) ones (.a 0 : Pt)))).mpr (holds_ex.mpr fun c =>
    c ⟨oneA 0, (mem_inter _ _ _).mpr ⟨fam_mem _ 0, (mem_reg (reg_in (.a 0)) _).mpr (in_let rfl)⟩⟩))
/-- ✱40·26 `∃!s‘κ . ≡ . (∃α) . α ∈ κ . ∃!α` -/
theorem fails_40_26 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty), QThm (Sf V) (iff (∃!ₖ sʻcc κ) (symEx fun α => QF.and (α ∈ₖ cc κ) (∃!ₖ α))) := fun h =>
  holds_ex.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) ones))).mpr (holds_ex.mpr fun c => c ⟨oneA 0, holds_and.mpr
    ⟨fam_mem _ 0, holds_ex.mpr fun c => c ⟨(.a 0 : Pt), in_let rfl⟩⟩⟩)) fun ⟨_, k⟩ => (lacks_sum (lists_fam oneA)).no_mem k
/-- ✱40·27 `α ∩ s‘κ = Λ . ≡ : γ ∈ κ . ⊃_γ . α ∩ γ = Λ`: α is the class of a₀ alone. -/
theorem fails_40_27 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls K).ty) (α : V K.ty),
    QThm (Sf V) (iff (cl α ∩ₖ sʻcc κ =ₖ Λₖ) (symAll fun γ => imp (γ ∈ₖ cc κ) (cl α ∩ₖ γ =ₖ Λₖ))) := fun h =>
  holds_eq.mp (holds_imp.mp ((holds_iff.mp (sound_contexts (hS _) (h (den false r) ones (oneA 0)))).mp (eq_same (φ := noneI) (fun _ =>
    ⟨fun k => ((lacks_sum (lists_fam oneA)).no_mem (holds_and.mp k).2).elim, fun h => (h id).elim⟩) (given_null)) (oneA 0)) (fam_mem _ 0)) fun ⟨_, h1, h2⟩ =>
      not_null (.a 0) ((h2 _).mpr ((h1 _).mp (holds_and.mpr ⟨in_let (x := .a 0) rfl, in_let (x := .a 0) rfl⟩)))
end

namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR desc_some no_desc)
variable {r : Reading}
/-! ## A relation of classes to individuals, and the class of the classes that have it to the members of β -/
/-- If the numbers of the members of β are g0, g1, g2, …, the classes with the relation `Enum f` to them are f(g0), f(g1), … -/
theorem lists_enum {f : Nat → den false r K.ty} {β : Sym (den false r) K} {P : Nat → Prop} (hβ : ∀ y : Pt, holds (symMem (k := I) (y : den false r .ind) β) ↔ ¬¬ P (num y))
    (g : Nat → Nat) (h1 : ∀ n, P (g n)) (h2 : ∀ m, P m → ∃ n, g n = m) : Lists (rk (Enum (k := K) f) ʻʻₖ β) fun n => f (g n) := fun θ => (mem_enum (k := K) f β θ).trans
  ⟨fun h c => h fun ⟨y, h, e⟩ => (hβ y).mp h fun h => have ⟨n, h⟩ := h2 _ h; c ⟨n, show Given (M := struct false r) K (cl θ) (f (g n)) from h.symm ▸ e⟩, fun h c => h fun ⟨n, e⟩ => c ⟨(.b (g n) : Pt), (hβ (.b (g n))).mpr fun c => c (h1 n), e⟩⟩
/-- every individual, those of number 0, those of another number -/
abbrev allI : den false r K.ty := Nums fun _ => True
abbrev noughts : den false r K.ty := Nums fun n => n = 0
abbrev others : den false r K.ty := Nums fun n => n ≠ 0
theorem in_nums (P : Nat → Prop) (y : Pt) : holds (s := false) (r := r) (symMem (k := I) (y : den false r .ind) (cl (Nums P))) ↔ ¬¬ P (num y) := mem_pt _ y
theorem in_pair {α β : Sym (den false r) K} {φ : den false r K.ty} (g : Given (M := struct false r) K (α ∩ₖ β) φ) (y : Pt) :
    holds (symMem (k := I) (y : den false r .ind) (α ∩ₖ β)) ↔ holds (symMem (k := I) (y : den false r .ind) α) ∧ holds (symMem (k := I) (y : den false r .ind) β) :=
  (mem_of_given g (given_app I (y : den false r .ind))).trans holds_and
theorem in_either {α β : Sym (den false r) K} {φ : den false r K.ty} (g : Given (M := struct false r) K (α ∪ₖ β) φ) (y : Pt) :
    holds (symMem (k := I) (y : den false r .ind) (α ∪ₖ β)) ↔ ¬ (¬ holds (symMem (k := I) (y : den false r .ind) α) ∧ ¬ holds (symMem (k := I) (y : den false r .ind) β)) :=
  have h := mem_of_given g (given_app I (y : den false r .ind))
  h
theorem given_twice (α : den false r K.ty) : Given (M := struct false r) K (cl α ∪ₖ cl α) α := fun (y : Pt) =>
  ⟨fun h => (mem_pt α y).mp ((struct false r).stable _ fun c => h ⟨c, c⟩), fun h c => c.1 ((mem_pt α y).mpr h)⟩
theorem all_twice (y : Pt) : holds (s := false) (r := r) (symMem (k := I) (y : den false r .ind) (cl allI ∪ₖ cl allI)) ↔ ¬¬ True := ⟨fun _ c => c trivial, fun _ => (in_either (given_twice allI) y).mpr fun c => c.1 (in_let (α := allI) trivial)⟩
/-- α ∩ β for classes given by numbers -/
theorem given_cap (P Q : Nat → Prop) : Given (M := struct false r) K (cl (Nums P) ∩ₖ cl (Nums Q)) (Nums fun n => ¬ (P n → ¬ Q n)) := fun (y : Pt) =>
  holds_and.trans ⟨fun h c => (mem_pt _ y).mp h.1 fun p => (mem_pt _ y).mp h.2 fun q => c fun k => k p q,
    fun h => ⟨(mem_pt _ y).mpr fun c => h fun k => k fun p => (c p).elim, (mem_pt _ y).mpr fun c => h fun k => k fun _ => c⟩⟩
theorem in_cap (P Q : Nat → Prop) (y : Pt) : holds (s := false) (r := r) (symMem (k := I) (y : den false r .ind) (cl (Nums P) ∩ₖ cl (Nums Q))) ↔ ¬¬ ¬ (P (num y) → ¬ Q (num y)) :=
  (mem_of_given (given_cap P Q) (given_app I (y : den false r .ind))).trans (given_cap P Q y)
theorem allI_lists (f : Nat → den false r K.ty) : Lists (rk (Enum (k := K) f) ʻʻₖ cl allI) f := lists_enum (in_nums _) id (fun _ => trivial) fun m _ => ⟨m, rfl⟩
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## ✱40·3 to ✱40·451 -/
/-- ✱40·3 `p‘R‘‘(α ∪ β) = p‘R‘‘α ∩ p‘R‘‘β`: R is the relation of the class of all but aₙ to the individuals of number n. -/
theorem fails_40_3 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (α β : V K.ty), QThm (Sf V) (pʻrk R ʻʻₖ (cl α ∪ₖ cl β) =ₖ pʻrk R ʻʻₖ cl α ∩ₖ pʻrk R ʻʻₖ cl β) := fun h =>
  (lacks_product (lists_enum (P := fun _ => True) all_twice id (fun _ => trivial) fun m _ => ⟨m, rfl⟩)).no_eq (sound_contexts (hS _) (h (den false r) (Enum (k := K) butA) allI allI))
/-- ✱40·31 `s‘R‘‘(α ∪ β) = s‘R‘‘α ∪ s‘R‘‘β`: likewise with the class of aₙ alone. -/
theorem fails_40_31 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (α β : V K.ty), QThm (Sf V) (sʻrk R ʻʻₖ (cl α ∪ₖ cl β) =ₖ sʻrk R ʻʻₖ cl α ∪ₖ sʻrk R ʻʻₖ cl β) := fun h =>
  (lacks_sum (lists_enum (P := fun _ => True) all_twice id (fun _ => trivial) fun m _ => ⟨m, rfl⟩)).no_eq (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneA) allI allI))
/-- ✱40·32 `p‘R‘‘α ∪ p‘R‘‘β ⊂ p‘R‘‘(α ∩ β)`: the class of b₀ alone has the relation to the individuals of number 0, and these are not in β. -/
theorem fails_40_32 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (α β : V K.ty), QThm (Sf V) (pʻrk R ʻʻₖ cl α ∪ₖ pʻrk R ʻʻₖ cl β ⊂ₖ pʻrk R ʻʻₖ (cl α ∩ₖ cl β)) := fun h =>
  have ex (m : Nat) (h : m ≠ 0) : ∃ n, n + 1 = m := match m, h with
    | 0, h => (h rfl).elim
    | n + 1, _ => ⟨n, rfl⟩
  have g := given_oneBut (r := r) (allI_lists oneBut)
  have l : Lists (s := false) (r := r) (rk (Enum (k := K) oneBut) ʻʻₖ cl others) butA := lists_enum (f := oneBut) (in_nums _) (· + 1) (fun _ h => nomatch h) ex
  have g' : Given (M := struct false r) K (pʻrk (Enum (k := K) oneBut) ʻʻₖ cl allI ∪ₖ pʻrk (Enum (k := K) oneBut) ʻʻₖ cl others) oneB := fun x =>
    ⟨fun h c => h ⟨fun h => (g x).mp ((mem_of_given g (given_app I (x : den false r .ind))).mp h) c, (lacks_product l).no_mem⟩, fun h c => c.1 ((mem_of_given g (given_app I (x : den false r .ind))).mpr ((g x).mpr h))⟩
  (lacks_product (lists_enum (f := oneBut) (P := fun n => n ≠ 0) (fun y => (in_cap _ _ y).trans ⟨fun h c => h fun k => k fun _ => c, fun h c => c fun k => k trivial fun e => h fun h => h e⟩)
    (· + 1) (fun _ h => nomatch h) ex)).no_mem (sub_at (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneBut) allI others)) (.b 0) (in_given g' rfl))
/-- ✱40·33 `s‘R‘‘(α ∩ β) ⊂ s‘R‘‘α ∩ s‘R‘‘β`: α has the individuals of number 0 only. -/
theorem fails_40_33 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (α β : V K.ty), QThm (Sf V) (sʻrk R ʻʻₖ (cl α ∩ₖ cl β) ⊂ₖ sʻrk R ʻʻₖ cl α ∩ₖ sʻrk R ʻʻₖ cl β) := fun h =>
  have l : Lists (s := false) (r := r) (rk (Enum (k := K) oneA) ʻʻₖ (cl noughts ∩ₖ cl allI)) fun _ => oneA 0 := lists_enum (f := oneA) (P := fun n => n = 0)
    (fun y => (in_cap _ _ y).trans ⟨fun h c => h fun k => k fun e => (c e).elim, fun h c => h fun h => c fun k => k h trivial⟩) (fun _ => 0) (fun _ => rfl) fun _ h => ⟨0, h.symm⟩
  of_inter (sub_at (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneA) noughts allI)) (.a 0) (in_given (given_just l) rfl)) fun ⟨_, _, k⟩ => (lacks_sum (allI_lists oneA)).no_mem k
/-- ✱40·4 `E!!R‘‘β . ⊃ . s‘R‘‘β = x̂{(∃y) . y ∈ β . x ∈ R‘y}` -/
theorem fails_40_4 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (β : V K.ty), QThm (Sf V) (imp (E‼ₖ rk R ʻʻ cl β)
    (sʻrk R ʻʻₖ cl β =ₖ fun x => symEx fun y => QF.and (y ∈ₖ cl β) (symDesc (rk R ʻₖ y) fun α => x ∈ₖ α))) := fun h =>
  (lacks_sum (allI_lists oneA)).no_eq (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneA) allI)) fun y => holds_imp.mpr fun _ => enum_exists (k := K) oneA y)
/-- ✱40·41 `E!!R‘‘β . ⊃ . p‘R‘‘β = x̂(y ∈ β . ⊃_y . x ∈ R‘y)` -/
theorem fails_40_41 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (β : V K.ty), QThm (Sf V) (imp (E‼ₖ rk R ʻʻ cl β)
    (pʻrk R ʻʻₖ cl β =ₖ fun x => symAll fun y => imp (y ∈ₖ cl β) (symDesc (rk R ʻₖ y) fun α => x ∈ₖ α))) := fun h =>
  (lacks_product (allI_lists butA)).no_eq (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) butA) allI)) fun y => holds_imp.mpr fun _ => enum_exists (k := K) butA y)
/-- ✱40·42 `(x) . R‘x = P‘x ∪ Q‘x . ⊃ . s‘R‘‘α = s‘(P‘‘α ∪ Q‘‘α) = s‘P‘‘α ∪ s‘Q‘‘α`: R, P and Q are one relation. -/
theorem fails_40_42 : ¬ ∀ (V : Ty → Type) (R P Q : V (Arg.rel K I).ty) (α : V K.ty), QThm (Sf V) (imp
    (symAll fun x => symDesc (rk R ʻₖ x) fun ρ => symDesc (rk P ʻₖ x) fun π => symDesc (rk Q ʻₖ x) fun σ => ρ =ₖ π ∪ₖ σ)
    (QF.and (sʻrk R ʻʻₖ cl α =ₖ sʻ(rk P ʻʻₖ cl α ∪ₖ rk Q ʻʻₖ cl α)) (sʻ(rk P ʻʻₖ cl α ∪ₖ rk Q ʻʻₖ cl α) =ₖ sʻrk P ʻʻₖ cl α ∪ₖ sʻrk Q ʻʻₖ cl α))) := fun h =>
  (lacks_sum (allI_lists oneA)).no_eq (holds_and.mp (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneA) (Enum (k := K) oneA) (Enum (k := K) oneA) allI)) fun x =>
    enum_desc (k := K) oneA x (enum_desc (k := K) oneA x (enum_desc (k := K) oneA x (eq_same (given_app K _) (given_twice _)))))).1
/-- ✱40·43 `E!!R‘‘β . ⊃ :. s‘R‘‘β ⊂ α . ≡ : y ∈ β . ⊃_y . R‘y ⊂ α`: α is empty. -/
theorem fails_40_43 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (β α : V K.ty), QThm (Sf V) (imp (E‼ₖ rk R ʻʻ cl β)
    (iff (sʻrk R ʻʻₖ cl β ⊂ₖ cl α) (symAll fun y => imp (y ∈ₖ cl β) (symDesc (rk R ʻₖ y) fun γ => γ ⊂ₖ cl α)))) := fun h =>
  holds_ex.mp (holds_imp.mp ((holds_iff.mp (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) oneA) allI noneI)) fun y => holds_imp.mpr fun _ => enum_exists (k := K) oneA y)).mp
    (sub_intro (k := I) fun _ k => ((lacks_sum (allI_lists oneA)).no_mem k).elim) (.a 0 : Pt)) (in_let trivial)) fun ⟨θ, k⟩ =>
      have k := holds_and.mp k
      have e := (holds_iff.mp (k.1 (oneA 0))).mp ((rel_enum (k := K) oneA (oneA 0) (.a 0)).mpr fun c => c (given_app K _))
      eq_let.mp e fun e => out_let (α := noneI) id (sub_at k.2 (.a 0) ((mem_pt θ _).mpr ((e _).mp fun c => c rfl)))
/-- ✱40·44 `E!!R‘‘β . ⊃ :. α ⊂ p‘R‘‘β . ≡ : y ∈ β . ⊃_y . α ⊂ R‘y`: α is the class of b₀ alone. -/
theorem fails_40_44 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel K I).ty) (β α : V K.ty), QThm (Sf V) (imp (E‼ₖ rk R ʻʻ cl β)
    (iff (cl α ⊂ₖ pʻrk R ʻʻₖ cl β) (symAll fun y => imp (y ∈ₖ cl β) (symDesc (rk R ʻₖ y) fun γ => cl α ⊂ₖ γ)))) := fun h =>
  (lacks_product (allI_lists butA)).no_mem (sub_at ((holds_iff.mp (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) butA) allI oneB)) fun y =>
    holds_imp.mpr fun _ => enum_exists (k := K) butA y)).mpr fun y => holds_imp.mpr fun _ => enum_desc (k := K) butA y (sub_b _)) (.b 0) (in_let rfl))
where
  sub_b (n : Nat) : holds (s := false) (r := r) (cl oneB ⊂ₖ cl (butA n)) := fun (x : Pt) => holds_imp.mpr fun k =>
    (mem_pt _ x).mpr fun c => (mem_pt oneB x).mp k fun (k : x = .b 0) => c (show ¬ x = _ from k ▸ fun h => nomatch h)
/-- ✱40·45 `y ∈ β . ⊃_y . R‘y ⊂ S‘y : ⊃ . s‘R‘‘β ⊂ s‘S‘‘β`: R‘y is the class of a₀ alone, S‘y that of a₀ and aₙ, n being the number of y. -/
theorem fails_40_45 : ¬ ∀ (V : Ty → Type) (R T : V (Arg.rel K I).ty) (β : V K.ty), QThm (Sf V) (imp
    (symAll fun y => imp (y ∈ₖ cl β) (symDesc (rk R ʻₖ y) fun ρ => symDesc (rk T ʻₖ y) fun σ => ρ ⊂ₖ σ)) (sʻrk R ʻʻₖ cl β ⊂ₖ sʻrk T ʻʻₖ cl β)) := fun h =>
  (lacks_pairs (allI_lists pairA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) fun _ => oneA 0) (Enum (k := K) pairA) allI)) fun y =>
    holds_imp.mpr fun _ => enum_desc (k := K) _ y (enum_desc (k := K) pairA y fun x => holds_imp.mpr fun k => (mem_pt _ x).mpr fun c => (mem_pt (oneA 0) x).mp k fun k => c fun c => c.1 k))
      (.a 0) (in_given (given_just (allI_lists _)) rfl))
/-- ✱40·451 `y ∈ β . ⊃_y . R‘y ⊂ S‘y : ⊃ . p‘R‘‘β ⊂ p‘S‘‘β`: R‘y is the class of b₀ alone, S‘y that of all but aₙ. -/
theorem fails_40_451 : ¬ ∀ (V : Ty → Type) (R T : V (Arg.rel K I).ty) (β : V K.ty), QThm (Sf V) (imp
    (symAll fun y => imp (y ∈ₖ cl β) (symDesc (rk R ʻₖ y) fun ρ => symDesc (rk T ʻₖ y) fun σ => ρ ⊂ₖ σ)) (pʻrk R ʻʻₖ cl β ⊂ₖ pʻrk T ʻʻₖ cl β)) := fun h =>
  (lacks_product (allI_lists butA)).no_mem (sub_at (holds_imp.mp (sound_contexts (hS _) (h (den false r) (Enum (k := K) fun _ => oneB) (Enum (k := K) butA) allI)) fun y =>
    holds_imp.mpr fun _ => enum_desc (k := K) _ y (enum_desc (k := K) butA y (fails_40_44.sub_b r _)))
      (.b 0) (in_given (φ := oneB) (fun x => ((allI_lists fun _ => oneB).product x).trans ⟨fun h => h 0, fun h _ => h⟩) rfl))
end

namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR desc_some no_desc)
variable {r : Reading}
section
variable {V : Ty → Type}
abbrev cr (lam : V (Arg.cls (.rel I I)).ty) : Sym V (.cls (.rel I I)) := Arg.app (.cls (.rel I I)) lam
end
/-- the universal relation between individuals, and the relation of aₙ to itself alone -/
def allR (s : Bool) (r : Reading) : den s r (Arg.rel I I).ty := ⟨fun _ _ => True, fun _ c => c ⟨0, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩
theorem Inv2.and {A B : Dom} {f g : A.T → B.T → Prop} (h : Inv2 A B f) (k : Inv2 A B g) : Inv2 A B fun x y => ¬ (¬¬ f x y → ¬ g x y) := fun c =>
  h fun ⟨n, h⟩ => k fun ⟨m, k⟩ => c ⟨n + m, fun e he x x' y y' hx hy => by
    have h := h e (Nat.le_trans (Nat.le_add_right _ _) he) x x' y y' hx hy
    have k := k e (Nat.le_trans (Nat.le_add_left _ _) he) x x' y y' hx hy
    exact ⟨fun u c => u fun u => c fun a => u fun a' b => k.mp (fun c => c b) (a (h.mp a')), fun u c => u fun u => c fun a => u fun a' b => k.mpr (fun c => c b) (a (h.mpr a'))⟩⟩
theorem Inv2.flip {A B : Dom} {f : A.T → B.T → Prop} (h : Inv2 A B f) : Inv2 B A fun y x => f x y := fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he _ _ _ _ hy hx => h e he _ _ _ _ hx hy⟩
def diagA (n : Nat) : den false r (Arg.rel I I).ty := ⟨fun x y => ¬ (¬¬ (x : Pt) = .a n → ¬ (y : Pt) = .a n), fun _ => (inv2_eq (s := false) (r := r) (d := .a n) nofun).and (inv2_eq (s := false) (r := r) (d := .a n) nofun).flip⟩
theorem diag_iff (n : Nat) (x y : Pt) : ¬¬ (struct false r).ap2 (a := .ind) (b := .ind) (diagA n) x y ↔ x = .a n ∧ y = .a n :=
  ⟨fun h => ⟨pt_stable fun c => h fun k => k fun a => (a c).elim, pt_stable fun c => h fun k => k fun _ => c⟩, fun h c => c fun k => k (fun c => c h.1) h.2⟩
theorem rl_pt (R : den false r (Arg.rel I I).ty) (x y : Pt) : holds (symHolds (k := I) (l := I) (x : den false r .ind) (rl R) (y : den false r .ind)) ↔ ¬¬ (struct false r).ap2 (a := .ind) (b := .ind) R x y := rel_pt R x y
/-- C‘P, D‘P and ᗡ‘P, for the relation P of aₙ to itself -/
theorem fld_diag (n : Nat) : Given (M := struct false r) K (symFldCls (rl (diagA n))) (oneA n) := fun (x : Pt) => holds_ex.trans
  ⟨fun h c => h fun ⟨(y : Pt), h⟩ => h ⟨fun h => c ((diag_iff n x y).mp ((rl_pt _ x y).mp h)).1, fun h => c ((diag_iff n y x).mp ((rl_pt _ y x).mp h)).2⟩,
   fun h c => h fun (h : x = .a n) => c ⟨x, fun k => k.1 ((rl_pt _ x x).mpr ((diag_iff n x x).mpr ⟨h, h⟩))⟩⟩
theorem even_fld : Even (s := false) (r := r) (k := K) (l := .rel I I) (symFldCls (k := I)) := even_cls fun _ => Reg.ex fun _ => (reg_relM (k := I) (l := I) _ _).or (reg_relM (k := I) (l := I) _ _)
theorem lists_flds : Lists (s := false) (r := r) (𝐂ₖ ʻʻₖ cr (Fam (k := .rel I I) diagA)) oneA := mem_fun_fam (k := K) (l := .rel I I) even_fld fld_diag
/-! ## κ‘s image by the relation of all to all, and by ♀y -/
theorem even_img (R : Sym (den false r) (.rel I I)) : Even (s := false) (r := r) (k := K) (l := K) (symImg R) := even_cls fun _ => Reg.ex fun _ => (reg_memR (k := I) _).and (reg_const _)
theorem given_isD' {d : Pt} (hd : d ≠ .c) (y : Pt) : Given (M := struct false r) (.rel I I) (opRight (k := I) (l := I) (m := I) (fun _ _ => (d : den false r .ind)) y) (isD d hd) :=
  given_rel fun u u' _ _ hu _ => (holds_is u d).trans ((show (u : Pt) = u' from hu) ▸ ⟨fun h c => c h, fun h => pt_stable h⟩)
end Exchange

open PStruct (Given Lacks Reg given_app holds_eq mem_of_given rel_of_given given_cls given_rel reg_const reg_mem reg_eq reg_eqR reg_rel reg_relR desc_some no_desc)
open Exchange
open Limit (Pt)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-! ## ✱40·38 to ✱40·71 -/
/-- ✱40·38 `R‘‘s‘κ = s‘R‘‘‘κ`: R is the relation of all to all. The one side has no member, and the other is V. -/
theorem fails_40_38 : ¬ ∀ (V : Ty → Type) (R : V (Arg.rel I I).ty) (κ : V (Arg.cls K).ty), QThm (Sf V) (rl R ʻʻₖ sʻcc κ =ₖ sʻrl R ʻʻʻₖ cc κ) := fun h =>
  holds_eq.mp (sound_contexts (hS _) (h (den false r) (allR false r) ones)) fun ⟨_, h1, h2⟩ =>
    holds_ex.mp ((h1 (.c : Pt)).mpr ((h2 (.c : Pt)).mp (holds_ex.mpr fun c => c ⟨univ false r .ind, holds_and.mpr
      ⟨(mem_fun (k := K) (l := K) (even_img _) _ _).mpr fun c => c ⟨oneA 0, fam_mem _ 0, eq_same (given_app K _) fun (x : Pt) =>
        ⟨fun _ c => c trivial, fun _ => holds_ex.mpr fun c => c ⟨(.a 0 : Pt), holds_and.mpr ⟨in_let rfl, (rl_pt _ x _).mpr fun c => c trivial⟩⟩⟩⟩, in_let trivial⟩⟩))) fun ⟨_, k⟩ =>
      (lacks_sum (lists_fam oneA)).no_mem (holds_and.mp k).1
/-- ✱40·56 `s‘C‘‘λ = F‘‘λ`: λ has the relation of aₙ to itself for every n. -/
theorem fails_40_56 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls (.rel I I)).ty), QThm (Sf V) (sʻ𝐂ₖ ʻʻₖ cr lam =ₖ 𝐅ₖ ʻʻₖ cr lam) := fun h =>
  (lacks_sum lists_flds).no_eq (sound_contexts (hS _) (h (den false r) (Fam (k := .rel I I) diagA)))
/-- ✱40·57 `s‘C‘‘λ = s‘(D‘‘λ ∪ ᗡ‘‘λ) = s‘D‘‘λ ∪ s‘ᗡ‘‘λ` -/
theorem fails_40_57 : ¬ ∀ (V : Ty → Type) (lam : V (Arg.cls (.rel I I)).ty), QThm (Sf V) (QF.and (sʻ𝐂ₖ ʻʻₖ cr lam =ₖ sʻ(𝐃ₖ ʻʻₖ cr lam ∪ₖ ᗡₖ ʻʻₖ cr lam))
    (sʻ(𝐃ₖ ʻʻₖ cr lam ∪ₖ ᗡₖ ʻʻₖ cr lam) =ₖ sʻ𝐃ₖ ʻʻₖ cr lam ∪ₖ sʻᗡₖ ʻʻₖ cr lam)) := fun h =>
  (lacks_sum lists_flds).no_eq (holds_and.mp (sound_contexts (hS _) (h (den false r) (Fam (k := .rel I I) diagA)))).1
/-- ✱40·7 `s‘α♀,,‘‘β = ẑ{(∃x, y) . x ∈ α . y ∈ β . z = x ♀ y}`: x ♀ y = c for all x and y, and α and β are universal. -/
theorem fails_40_7 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α β : V K.ty, QThm (Sf V)
    (sʻopLeft (opImg op) (cl α) ʻʻₖ cl β =ₖ fun z => symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ cl α) (y ∈ₖ cl β)) (z =ₖ op x y)) := fun h =>
  have is (z : Pt) : holds (s := false) (r := r) (symEx (k := I) fun x => symEx (k := I) fun y => QF.and (QF.and (x ∈ₖ cl (univ false r .ind)) (y ∈ₖ cl (univ false r .ind))) (symEq (k := I) z pc)) ↔ z = .c :=
    ⟨fun h => pt_stable fun c => holds_ex.mp h fun ⟨_, h⟩ => holds_ex.mp h fun ⟨_, h⟩ => c ((holds_is z .c).mp (holds_and.mp h).2),
     fun h => holds_ex.mpr fun c => c ⟨pc, holds_ex.mpr fun c => c ⟨pc, holds_and.mpr ⟨holds_and.mpr ⟨in_let trivial, in_let trivial⟩, (holds_is z .c).mpr h⟩⟩⟩⟩
  (missing fun n => ⟨fun h => (nomatch (is (.a n)).mp h), fun h => (h ((is .c).mpr rfl)).elim⟩ : Lacks (M := struct false r) K _).no_eq_right
    (sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) (univ false r .ind) (univ false r .ind)))
/-- ✱40·71 `s‘♀,,y‘‘κ = (s‘κ) ♀,, y = ♀y‘‘s‘κ`: x ♀ y = a₀ for all x and y. -/
theorem fails_40_71 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I) (κ : V (Arg.cls K).ty) (y : Sym V I), QThm (Sf V) (QF.and
    (sʻopRight (opImg op) y ʻʻₖ cc κ =ₖ opImg op (sʻcc κ) y) (opImg op (sʻcc κ) y =ₖ opRight op y ʻʻₖ sʻcc κ)) := fun h =>
  let a0 : den false r .ind := (.a 0 : Pt)
  holds_eq.mp (holds_and.mp (sound_contexts (hS _) (h (den false r) (fun _ _ => a0) ones pc))).1 fun ⟨_, h1, h2⟩ =>
    holds_ex.mp ((h2 a0).mpr ((h1 a0).mp (holds_ex.mpr fun c => c ⟨oneA 0, holds_and.mpr
      ⟨(mem_fun (k := K) (l := K) (F := fun α => opImg (fun _ _ => a0) α pc) (even_img _) _ _).mpr fun c => c ⟨oneA 0, fam_mem _ 0, eq_same (given_app K _) fun (x : Pt) => holds_ex.trans
        ⟨fun h c => h fun ⟨_, h⟩ => (rel_of_given (given_isD' (d := .a 0) nofun .c) (given_app I (x : den false r .ind)) (given_app I _)).mp (holds_and.mp h).2 |> (given_isD' (d := .a 0) nofun .c x pc).mp <| c,
         fun h c => c ⟨a0, holds_and.mpr ⟨in_let rfl, (rel_of_given (given_isD' (d := .a 0) nofun .c) (given_app I (x : den false r .ind)) (given_app I a0)).mpr ((given_isD' (d := .a 0) nofun .c x a0).mpr h)⟩⟩⟩⟩,
       in_let rfl⟩⟩))) fun ⟨_, k⟩ => (lacks_sum (lists_fam oneA)).no_mem (holds_and.mp k).1
end
end WithoutRed
end PM
