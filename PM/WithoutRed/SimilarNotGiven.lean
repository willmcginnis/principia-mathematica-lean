import PM.WithoutRed.Blocks
import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Reads
/-!
  "sm" need not be a predicative relation between classes of individuals on the wording of page 57 of the Introduction, in a calculus whose functions have one or two arguments (docs/REDUCIBILITY_MAP_RELATIONS.md).

  In the structure of PM/WithoutRed/Blocks.lean no predicative function φ!(α, β) agrees with (∃R) . R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R at all classes of individuals (`not_given`). For take a block with a number at which φ no longer
  tells it from itself shifted. Its a's are similar to its d's, by the relation of aₖ to dₖ. After the shift these are the a's without a₀, and the d's with a₀. A relation R of the structure pairs a late aₖ with nothing but dₖ, since
  R does not change when k is exchanged with another late number. So R would pair the a's from a₁ on, below some n, with a₀ and the d's below n; and these are two more (`pigeon`).

  This is a result about a calculus with functions of one and two arguments. If the rule of page 57 is applied to functions of three arguments too, "sm" is given: a relation S on which nothing depends, as third argument, brings
  apparent relations with it, and may then be held constant. And by the count of orders on page 56 it is given in any case, since its apparent relation is of no higher order than α and β. Both are proved in
  PM/WithoutRed/ThreePlaces.lean.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type}
/-- z correlates α and β, as it comes out of ✱73·02 -/
abbrev Pairing (z : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and (QF.and (.all fun y => imp (ex fun x => .app2 z x y) (.all fun x => .all fun x' => imp (.app2 z x y) (imp (.app2 z x' y) (AnyKind.EqI x x'))))
    (.all fun x => imp (ex fun y => .app2 z x y) (.all fun y => .all fun y' => imp (.app2 z x y) (imp (.app2 z x y') (AnyKind.EqI y y')))))
    (.all fun x => iff (.app1 α x) (ex fun y => .app2 z x y))) (.all fun y => iff (.app1 β y) (ex fun x => .app2 z x y))
abbrev SimForm (V : Ty → Type) : QF V := ex fun M : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) => .all fun α => .all fun β =>
  iff (ex fun z => Pairing z α β) (Arg.app (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) M (Arg.app (.cls (.ind .ind)) α) (Arg.app (.cls (.ind .ind)) β))
end
open Lean Meta Elab Term in
/-- `spelled% hS p` is a proof that p is equivalent to what it reads as when the contextual definitions are written out. -/
elab "spelled% " hS:term:max p:term:max : term => do
  let get (h : Syntax) (ty : Option Expr) : TermElabM Expr := do
    let h ← elabTermEnsuringType h ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars h
  let c ← SpareRed.formsCtx (← get hS none)
  let p ← openAbbrevs (← get p (some (mkApp (mkConst ``QF) c.V)))
  let ((_, h), _) ← ((SpareRed.ByForms.norm p).run c).run {}
  return h
/-- That "sm" is given says that some predicative function agrees with it. -/
theorem sim_form {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) : QThm S (imp (SimGiven V) (SimForm V)) :=
  qiffMp (spelled% hS (SimGiven V))
namespace Blocks
theorem iff_congr' {p q p' q' : Prop} (h : p ↔ p') (k : q ↔ q') : (p ↔ q) ↔ (p' ↔ q') := ⟨fun i => h.symm.trans (i.trans k), fun i => h.trans (i.trans k.symm)⟩
theorem pt_ext {x y : Pt} (h : x.1 = y.1) (k : x.2 = y.2) : x = y := (congrArg (fun l => (l, x.2)) h).trans (congrArg (Prod.mk y.1) k)
abbrev S57 : Sys den := sysWithin .presupposed
theorem S57.is : Presupposes .presupposed S57 := presupposes_within _
/-! ## Identity is given -/
def same : Rl := ⟨fun x y : Pt => x = y, fun _ => ⟨fun _ _ q => q ⟨0, fun u _ _ _ _ _ e e' => not_congr (not_congr
  ⟨fun h => e.symm.trans ((congrArg (mv u).to h).trans e'), fun h => ((mv u).of_eq e).symm.trans ((congrArg (mv u).of h).trans ((mv u).of_eq e'))⟩)⟩, fun _ _ h => nomatch h⟩⟩
theorem ident_given : holds (IdentGiven den) := holds_ex.mpr fun c => c ⟨same, fun _ _ => holds_iff.mpr (holds_ident.trans ⟨fun h k => k h, pt_stable⟩)⟩
theorem holds_eqI {x y : Pt} : holds (AnyKind.EqI (V := den) x y) ↔ x = y := holds_and.trans ⟨fun h => holds_ident.mp h.2, fun h => ⟨ident_given, holds_ident.mpr h⟩⟩
/-! ## The a's and the d's of a block -/
def isA (w : W) : Prop := ∃ k, w = .a k
def isD (w : W) : Prop := ∃ k, w = .d k
theorem small_a {n : Nat} {s : Mv} (h : Small n s) : ∀ w, isA w ↔ isA (s.to w)
  | .a k => ⟨fun _ => have ⟨j, _, e, _⟩ := h k; ⟨j, e⟩, fun _ => ⟨k, rfl⟩⟩
  | .d k => ⟨fun ⟨_, e⟩ => (nomatch e), fun ⟨_, e'⟩ => have ⟨_, _, _, e, _⟩ := h k; nomatch e.symm.trans e'⟩
  | .f k => ⟨fun ⟨_, e⟩ => (nomatch e), fun ⟨_, e'⟩ => have ⟨_, _, _, _, e, _⟩ := h k; nomatch e.symm.trans e'⟩
theorem small_d {n : Nat} {s : Mv} (h : Small n s) : ∀ w, isD w ↔ isD (s.to w)
  | .d k => ⟨fun _ => have ⟨j, _, _, e, _⟩ := h k; ⟨j, e⟩, fun _ => ⟨k, rfl⟩⟩
  | .a k => ⟨fun ⟨_, e⟩ => (nomatch e), fun ⟨_, e'⟩ => have ⟨_, _, e, _⟩ := h k; nomatch e.symm.trans e'⟩
  | .f k => ⟨fun ⟨_, e⟩ => (nomatch e), fun ⟨_, e'⟩ => have ⟨_, _, _, _, e, _⟩ := h k; nomatch e.symm.trans e'⟩
/-- partners -/
def mates (v w : W) : Prop := ∃ k, v = .a k ∧ w = .d k
theorem small_mates {n : Nat} {s : Mv} (h : Small n s) (v w : W) : mates v w ↔ mates (s.to v) (s.to w) :=
  ⟨fun ⟨k, e, e'⟩ => have ⟨j, _, a, d, _⟩ := h k; ⟨j, (congrArg s.to e).trans a, (congrArg s.to e').trans d⟩,
   fun ⟨k, e, e'⟩ =>
    have ⟨i, hi⟩ := (small_a h v).mpr ⟨k, e⟩
    have ⟨j, _, a, d, _⟩ := h i
    have ej : j = k := a_inj (a.symm.trans ((congrArg s.to hi).symm.trans e))
    ⟨i, hi, s.inj (e'.trans ((congrArg W.d ej).symm.trans d.symm))⟩⟩
/-- a class of members of the block l, kept by small moves -/
def inBlock (l : Nat) (P : W → Prop) (h : ∀ n s, Small n s → ∀ w, P w ↔ P (s.to w)) : Cl := ⟨fun x : Pt => x.1 = l ∧ P x.2, fun _ _ q => q ⟨l + 1, fun u hu x y e => not_congr (not_congr (by
  subst e
  exact ⟨fun ⟨a, b⟩ => ⟨a, (h _ _ (hu x.1 (a ▸ Nat.lt_succ_self _)) x.2).mp b⟩, fun ⟨a, b⟩ => ⟨a, (h _ _ (hu x.1 ((show x.1 = l from a) ▸ Nat.lt_succ_self _)) x.2).mpr b⟩⟩))⟩⟩
def rowA (l : Nat) : Cl := inBlock l isA fun _ _ => small_a
def rowD (l : Nat) : Cl := inBlock l isD fun _ _ => small_d
def pairs (l : Nat) : Rl := ⟨fun x y : Pt => (x.1 = l ∧ y.1 = l) ∧ mates x.2 y.2, fun _ => ⟨fun _ _ q => q ⟨l + 1, fun u hu x x' y y' e e' => not_congr (not_congr (by
  subst e e'
  have two {x y : Pt} (a : x.1 = l) (b : y.1 = l) : mates x.2 y.2 ↔ mates ((mv u).to x).2 ((mv u).to y).2 := by
    have := small_mates (hu l (Nat.lt_succ_self _)) x.2 y.2
    show mates x.2 y.2 ↔ mates ((u x.1).to x.2) ((u y.1).to y.2)
    rw [a, b]
    exact this
  exact ⟨fun ⟨a, b⟩ => ⟨a, (two a.1 a.2).mp b⟩, fun ⟨a, b⟩ => ⟨a, (two (show x.1 = l from a.1) (show y.1 = l from a.2)).mpr b⟩⟩))⟩, fun _ _ h => nomatch h⟩⟩
abbrev Mem (c : Cl) (x : Pt) : Prop := ¬¬ struct.ap1 (a := .ind) c x
abbrev Rel (r : Rl) (x y : Pt) : Prop := ¬¬ struct.ap2 (a := .ind) (b := .ind) r x y
/-- what it comes to that r correlates c and c' -/
theorem holds_pairing {r : Rl} {c c' : Cl} : holds (Pairing (V := den) r c c') ↔
    ((((∀ x x' y, Rel r x y → Rel r x' y → x = x') ∧ ∀ x y y', Rel r x y → Rel r x y' → y = y') ∧ ∀ x, Mem c x ↔ ¬¬ ∃ y, Rel r x y) ∧ ∀ y, Mem c' y ↔ ¬¬ ∃ x, Rel r x y) := by
  refine holds_and.trans (and_congr (holds_and.trans (and_congr (holds_and.trans (and_congr ?_ ?_)) ?_)) ?_)
  · exact ⟨fun h x x' y a b => holds_eqI.mp (holds_imp.mp (holds_imp.mp (holds_imp.mp (h y) (holds_ex.mpr fun c => c ⟨x, a⟩) x x') a) b),
      fun h y => holds_imp.mpr fun _ x x' => holds_imp.mpr fun a => holds_imp.mpr fun b => holds_eqI.mpr (h x x' y a b)⟩
  · exact ⟨fun h x y y' a b => holds_eqI.mp (holds_imp.mp (holds_imp.mp (holds_imp.mp (h x) (holds_ex.mpr fun c => c ⟨y, a⟩) y y') a) b),
      fun h x => holds_imp.mpr fun _ y y' => holds_imp.mpr fun a => holds_imp.mpr fun b => holds_eqI.mpr (h x y y' a b)⟩
  · exact forall_congr' fun x => holds_iff.trans (iff_congr' Iff.rfl holds_ex)
  · exact forall_congr' fun y => holds_iff.trans (iff_congr' Iff.rfl holds_ex)
/-- The a's of a block are similar to its d's. -/
theorem before (l : Nat) : holds (ex fun z => Pairing (V := den) z (rowA l) (rowD l)) := holds_ex.mpr fun c => c ⟨pairs l, holds_pairing.mpr
  ⟨⟨⟨fun x x' y a b => pt_stable fun c => a fun a => b fun b => c (by
      have ⟨⟨a1, _⟩, k, a3, a4⟩ := a
      have ⟨⟨b1, _⟩, k', b3, b4⟩ := b
      have e : k = k' := d_inj (a4.symm.trans b4)
      exact pt_ext (a1.trans b1.symm) (a3.trans ((congrArg W.a e).trans b3.symm))),
    fun x y y' a b => pt_stable fun c => a fun a => b fun b => c (by
      have ⟨⟨_, a1⟩, k, a3, a4⟩ := a
      have ⟨⟨_, b1⟩, k', b3, b4⟩ := b
      have e : k = k' := a_inj (a3.symm.trans b3)
      exact pt_ext (a1.trans b1.symm) (a4.trans ((congrArg W.d e).trans b4.symm)))⟩,
    fun x => ⟨fun h c => h fun ⟨a, k, b⟩ => c ⟨(l, .d k), fun c => c ⟨⟨a, rfl⟩, k, b, rfl⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun ⟨a, k, b, _⟩ => c ⟨a.1, k, b⟩⟩⟩,
    fun y => ⟨fun h c => h fun ⟨a, k, b⟩ => c ⟨(l, .a k), fun c => c ⟨⟨rfl, a⟩, k, rfl, b⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun ⟨a, k, _, b⟩ => c ⟨a.2, k, b⟩⟩⟩⟩
/-- After the shift no relation correlates them. -/
theorem after {l : Nat} {c c' : Cl} (hc : (dom (Ty.pred1 .ind)).rel (sh l) (rowA l) c) (hc' : (dom (Ty.pred1 .ind)).rel (sh l) (rowD l) c') : ¬ holds (ex fun z => Pairing (V := den) z c c') := fun h =>
  holds_ex.mp h fun ⟨r, h⟩ => (prop2 (a := .ind) (b := .ind) r).1 rfl rfl fun ⟨n, inv⟩ => by
    have ⟨⟨⟨one, two⟩, dm⟩, cd⟩ := holds_pairing.mp h
    -- the members of c, and those of c'
    have inC {x : Pt} (h : Mem c x) : ¬¬ ∃ j, x = (l, .a (j + 1)) := fun q => (of_rel_cls (u := sh l) hc x).mpr h fun ⟨a, b⟩ =>
      if e : x.1 = l then by
        have b : isA (hOf x.2) := (congrArg (fun p : Pt => isA p.2) (shOf_in e)).mp b
        have : ∀ w, isA (hOf w) → ∃ j, w = .a (j + 1) := fun
          | .a 0, ⟨_, h⟩ => nomatch h
          | .a (j + 1), _ => ⟨j, rfl⟩
          | .d _, ⟨_, h⟩ => nomatch h
          | .f _, ⟨_, h⟩ => nomatch h
        have ⟨j, k⟩ := this _ b
        exact q ⟨j, pt_ext e k⟩
      else e ((congrArg Prod.fst (shOf_out e)).symm.trans a)
    have inD (w : W) (h : isD (hOf w)) : Mem c' (l, w) := (of_rel_cls (u := sh l) hc' (l, w)).mp fun q => q (by
      have e : (sh l).of (l, w) = (l, hOf w) := shOf_in rfl
      exact ⟨congrArg Prod.fst e, (congrArg (fun p : Pt => isD p.2) e).mpr h⟩)
    -- a late a has nothing for its partner that an exchange of a's leaves where it is
    have moves_off {k k' : Nat} {w : W} (hk : n ≤ k) (hk' : n ≤ k') (ne : k ≠ k') (st : swTo k k' w = w) (h : Rel r (l, .a k) (l, w)) : False :=
      have h' := (inv (fun _ => swap k k') (fun _ _ => swap_small hk hk') (l, .a k) (l, .a k') (l, w) (l, w) (congrArg (Prod.mk l) (congrArg W.a (sw_p k k'))) (congrArg (Prod.mk l) st)).mp h
      ne (a_inj (congrArg Prod.snd (one _ _ _ h h')))
    have late0 {k : Nat} (hk : n ≤ k) (h : Rel r (l, .a (k + 1)) (l, .a 0)) : False :=
      moves_off (w := .a 0) (Nat.le_succ_of_le hk) (Nat.le_succ_of_le (Nat.le_succ_of_le hk)) (Nat.ne_of_lt (Nat.lt_succ_self _)) (congrArg W.a (sw_else (Nat.ne_of_lt (Nat.succ_pos _)) (Nat.ne_of_lt (Nat.succ_pos _)))) h
    have lated {k j : Nat} (hk : n ≤ k) (h : Rel r (l, .a k) (l, .d j)) : j = k := match Nat.decEq j k with
      | .isTrue e => e
      | .isFalse e => (moves_off (w := .d j) hk (Nat.le_trans hk (Nat.le_trans (Nat.le_add_left k j) (Nat.le_succ _))) (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_left k j)))
          (congrArg W.d (sw_else e (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_right j k))))) h).elim
    -- a₀, d₀, …, below n + 1: these are n + 2, and their partners are among a₁, …, aₙ
    let y : Nat → W := fun | 0 => .a 0 | i + 1 => .d i
    exact pigeon (n + 1) (fun i j => Rel r (l, .a (j + 1)) (l, y i))
      (fun i hi q => (cd (l, y i)).mp (inD (y i) (match i with | 0 => ⟨0, rfl⟩ | i + 1 => ⟨i + 1, rfl⟩)) fun ⟨x, h⟩ => inC ((dm x).mpr fun q => q ⟨_, h⟩) fun ⟨j, e⟩ => by
        subst e
        refine q ⟨j, ?_, h⟩
        exact match Nat.lt_or_ge j (n + 1), i, hi, h with
          | .inl l, _, _, _ => l
          | .inr g, 0, _, h => (late0 (Nat.le_of_succ_le g) h).elim
          | .inr g, i + 1, hi, h => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (lated (Nat.le_succ_of_le (Nat.le_of_succ_le g)) h ▸ Nat.lt_of_succ_lt_succ hi) (Nat.le_succ_of_le g))).elim)
      (fun i i' j _ _ h h' => match i, i', congrArg Prod.snd (two _ _ _ h h') with
        | 0, 0, _ => rfl
        | 0, _ + 1, e => nomatch e
        | _ + 1, 0, e => nomatch e
        | _ + 1, _ + 1, e => congrArg Nat.succ (d_inj e))
/-- "sm" is not given. -/
theorem not_given : ¬ holds (SimGiven den) := fun h => holds_ex.mp (holds_imp.mp (sound onPage57_within (sim_form S57.is)) h) fun ⟨M, h⟩ => by
  -- what M says of the letters themselves, and of the classes they give
  have at_ (α β : Cl) : holds (Arg.app (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) M (Arg.app (.cls (.ind .ind)) α) (Arg.app (.cls (.ind .ind)) β)) ↔
      ¬¬ ∃ χ η : Cl, (∀ x : Pt, Mem α x ↔ Mem χ x) ∧ (∀ x : Pt, Mem β x ↔ Mem η x) ∧ ¬¬ struct.ap2 (a := Ty.pred1 .ind) (b := Ty.pred1 .ind) M χ η :=
    (PStruct.holds_el (M := struct) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) α) _).trans
      ⟨fun h c => h fun ⟨χ, e, h⟩ => (PStruct.holds_el (M := struct) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) β) fun η => .app2 M χ η).mp h fun ⟨η, e', h⟩ => c ⟨χ, η, e, e', h⟩,
       fun h c => h fun ⟨χ, η, e, e', h⟩ => c ⟨χ, e, (PStruct.holds_el (M := struct) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) β) fun η => .app2 M χ η).mpr fun c => c ⟨η, e', h⟩⟩⟩
  refine (prop2 (a := Ty.pred1 .ind) (b := Ty.pred1 .ind) M).2 rfl rfl rfl fun ⟨n, k⟩ => ?_
  have ⟨c, hc⟩ := total_sh n (a := Ty.pred1 .ind) rfl (rowA n)
  have ⟨c', hc'⟩ := total_sh n (a := Ty.pred1 .ind) rfl (rowD n)
  refine (at_ (rowA n) (rowD n)).mp ((holds_iff.mp (h (rowA n) (rowD n))).mp (before n)) fun ⟨χ, η, e, e', m⟩ => ?_
  refine after hc hc' ((holds_iff.mp (h c c')).mpr ((at_ c c').mpr fun q => q ⟨c, c', fun _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩))
  exact (k n (Nat.le_refl n) χ c η c' (rel_cls (u := sh n) fun y => (e _).symm.trans (of_rel_cls (u := sh n) hc y)) (rel_cls (u := sh n) fun y => (e' _).symm.trans (of_rel_cls (u := sh n) hc' y))).mp m
end Blocks
end PM.WithoutRed
