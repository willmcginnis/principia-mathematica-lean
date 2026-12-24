import PM.WithoutRed.Classes
import PM.WithoutRed.RenamingMatrices
/-!
  ✱38·2 where classes and relations may stand for arguments (`withClasses`, PM/WithoutRed/Classes.lean; docs/REDUCIBILITY_MAP_RELATIONS.md): for individuals, and for a class x where
  x ♀ y is one individual (`classes_38_2_class`).

  As in PM/WithoutRed/RenamingMatrices.lean the proposition is about each ♀ that meets the condition of ✱38 in the system itself, and `matrices_38_2` asks that the system prove with
  other letters for the individuals what it proves. A formula of `ClassForm` with σx for each letter x is again such a formula (`ClassForm.ren`). So the system of the first reading
  has the property with these formulas too.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {Γ : List Ty}

theorem Spot.ren (σ : V .ind → V .ind) {a : Ty} {X : Env V Γ → V a} (h : Spot V Γ a X) :
    ∃ X' : Env V Γ → V a, Spot V Γ a X' ∧ (Fixed X → Fixed X') ∧ ∀ e, ren1 σ (X e) = X' (renEnv σ e) := by
  cases h with
  | const c => exact ⟨_, .const (ren1 σ c), fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
  | place i => exact ⟨_, .place i, id, fun e => (i.get_ren σ e).symm⟩
theorem Spots.ren (σ : V .ind → V .ind) {xs : Env V Γ → List (V .ind)} (h : Spots V Γ xs) :
    ∃ xs' : Env V Γ → List (V .ind), Spots V Γ xs' ∧ ∀ e, (xs e).map σ = xs' (renEnv σ e) := by
  induction h with
  | nil => exact ⟨_, .nil, fun _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨X', hX, _, e⟩ := h.ren σ
    obtain ⟨xs', hx, e'⟩ := ih
    exact ⟨_, .cons hX hx, fun v => cons_same (e v) (e' v)⟩
section
variable {σ : V .ind → V .ind} (hσ : Onto σ)
include hσ
/-- What is put for an argument, with other letters: G{A} becomes G′{A′}, if G becomes G′ and the formula that defines A becomes the one that defines A′. -/
theorem Filler.ren {a : Ty} (A : Filler V Γ a)
    (h1 : ∀ φ, A.Cls φ → ∃ φ' : Env V (.ind :: Γ) → QF V, ClassForm false (.ind :: Γ) φ' ∧ ∀ e, QThm S (iff (PM.WithoutRed.ren σ (φ e)) (φ' (renEnv σ e))))
    (h2 : ∀ φ, A.Rel φ → ∃ φ' : Env V (.ind :: .ind :: Γ) → QF V, ClassForm false (.ind :: .ind :: Γ) φ' ∧ ∀ e, QThm S (iff (PM.WithoutRed.ren σ (φ e)) (φ' (renEnv σ e)))) :
    ∃ A' : Filler V Γ a, (∀ φ, A'.Cls φ → ClassForm false (.ind :: Γ) φ) ∧ (∀ φ, A'.Rel φ → ClassForm false (.ind :: .ind :: Γ) φ) ∧
      ∀ (e : Env V Γ) (G G' : V a → QF V), (∀ x, QThm S (iff (PM.WithoutRed.ren σ (G x)) (G' (ren1 σ x)))) →
        QThm S (iff (PM.WithoutRed.ren σ (A.put G e)) (A'.put G' (renEnv σ e))) := by
  cases A with
  | spot X h =>
    obtain ⟨X', hX, _, k⟩ := h.ren σ
    exact ⟨.spot X' hX, fun _ => False.elim, fun _ => False.elim, fun e G G' hG =>
      (k e ▸ hG (X e) : QThm S (iff (PM.WithoutRed.ren σ (G (X e))) (G' (X' (renEnv σ e)))))⟩
  | cls φ =>
    obtain ⟨φ', hφ, k⟩ := h1 φ rfl
    exact ⟨.cls φ', fun _ e => e ▸ hφ, fun _ => False.elim, fun e G G' hG => q10_11_281 fun θ : V (Ty.pred1 .ind) =>
      iff_neg' (iff_or' (iff_neg' (qiffTrans (iff_all' _ _ fun z : V .ind => iff_right_congr (k (z, e))) (all_onto hσ (a := .ind) fun z => iff (.app1 θ z) (φ' (z, renEnv σ e))))) (iff_neg' (hG θ)))⟩
  | rel φ =>
    obtain ⟨φ', hφ, k⟩ := h2 φ rfl
    exact ⟨.rel φ', fun _ => False.elim, fun _ e => e ▸ hφ, fun e G G' hG => q10_11_281 fun θ : V (Ty.pred2 .ind .ind) =>
      iff_neg' (iff_or' (iff_neg' (qiffTrans (iff_all' _ _ fun z : V .ind => qiffTrans (iff_all' _ _ fun w : V .ind => iff_right_congr (k (z, w, e)))
        (all_onto hσ (a := .ind) fun w => iff (.app2 θ (σ z) w) (φ' (σ z, w, renEnv σ e))))
          (all_onto hσ (a := .ind) fun z => .all fun w => iff (.app2 θ z w) (φ' (z, w, renEnv σ e))))) (iff_neg' (hG θ)))⟩
/-- A formula of `ClassForm`, with σx for each letter x -/
theorem ClassForm.ren {φ : Env V Γ → QF V} (h : ClassForm false Γ φ) :
    ∃ φ' : Env V Γ → QF V, ClassForm false Γ φ' ∧ ∀ e, QThm S (iff (PM.WithoutRed.ren σ (φ e)) (φ' (renEnv σ e))) := by
  have of {p q : QF V} (h : p = q) : QThm S (iff p q) := h ▸ iff_refl' _
  induction h with
  | const _ h => cases h
  | any _ _ h => cases h
  | atom P h => obtain ⟨xs', h', e⟩ := h.ren σ; exact ⟨_, .atom P h', fun v => of (congrArg (QF.atom P) (e v))⟩
  | app1 hf hx hk =>
    obtain ⟨f', hf', _, ef⟩ := hf.ren σ; obtain ⟨x', hx', k, ex⟩ := hx.ren σ
    exact ⟨_, .app1 hf' hx' (hk.imp k id), fun v => of (congr (congrArg QF.app1 (ef v)) (ex v))⟩
  | app2 hf hx hy hk =>
    obtain ⟨f', hf', _, ef⟩ := hf.ren σ; obtain ⟨x', hx', k, ex⟩ := hx.ren σ; obtain ⟨y', hy', l, ey⟩ := hy.ren σ
    exact ⟨_, .app2 hf' hx' hy' (hk.imp (fun h => ⟨k h.1, l h.2⟩) id), fun v => of (congr (congr (congrArg QF.app2 (ef v)) (ex v)) (ey v))⟩
  | neg _ ih => obtain ⟨_, h, e⟩ := ih; exact ⟨_, .neg h, fun v => iff_neg' (e v)⟩
  | or _ _ ih1 ih2 => obtain ⟨_, h, e⟩ := ih1; obtain ⟨_, h', e'⟩ := ih2; exact ⟨_, .or h h', fun v => iff_or' (e v) (e' v)⟩
  | @one Γ a F A hF _ _ ih1 ih2 =>
    obtain ⟨F', hF', _, eF⟩ := hF.ren σ
    obtain ⟨A', k1, k2, k⟩ := A.ren (S := S) hσ ih1 ih2
    exact ⟨_, .one A' hF' k1 k2, fun v => k v (fun x => .app1 (F v) x) (fun x => .app1 (F' (renEnv σ v)) x) fun x => of (congrArg (fun f => QF.app1 f (ren1 σ x)) (eF v))⟩
  | @two Γ a b F A B hF _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨F', hF', _, eF⟩ := hF.ren σ
    obtain ⟨A', k1, k2, k⟩ := A.ren (S := S) hσ ih1 ih2
    obtain ⟨B', l1, l2, l⟩ := B.ren (S := S) hσ ih3 ih4
    exact ⟨_, .two A' B' hF' k1 k2 l1 l2, fun v => k v (fun x => B.put (fun y => .app2 (F v) x y) v) (fun x => B'.put (fun y => .app2 (F' (renEnv σ v)) x y) (renEnv σ v)) fun x =>
      l v (fun y => .app2 (F v) x y) (fun y => .app2 (F' (renEnv σ v)) (ren1 σ x) y) fun y => of (congrArg (fun f => QF.app2 f (ren1 σ x) (ren1 σ y)) (eF v))⟩
theorem Carries.withClasses (h : Carries S σ) : Carries (withClasses S) σ :=
  ⟨h.red, fun ψ k => k.elim (fun k => by obtain ⟨k0, ψ', h', e⟩ := h.one ψ k; exact ⟨k0, ψ', .inl h', fun x => withClasses_of (e x)⟩)
      fun ⟨k0, φ, m, e⟩ => by subst e; obtain ⟨φ', h', e⟩ := m.ren hσ; exact ⟨k0, _, .inr ⟨rfl, φ', h', rfl⟩, fun x => e (x, ())⟩,
    fun ψ k => k.elim (fun k => by obtain ⟨k0, ψ', h', e⟩ := h.two ψ k; exact ⟨k0, ψ', .inl h', fun x y => withClasses_of (e x y)⟩)
      fun ⟨k0, φ, m, e⟩ => by subst e; obtain ⟨φ', h', e⟩ := m.ren hσ; exact ⟨k0, _, .inr ⟨rfl, φ', h', rfl⟩, fun x y => e (x, y, ())⟩⟩
end
theorem CarriesAll.withClasses (h : CarriesAll S) : CarriesAll (withClasses S) := fun i p q r pq pr qr σ hσ => (h i p q r pq pr qr σ hσ).withClasses hσ
/-- What `matrices_38_2` asks for -/
theorem letteredLow_classes (V : Ty → Type) (hV : Letters (V .ind)) : LetteredLow (withClasses (sysMatrices (V := V))) :=
  ⟨matrices_sys.low.withClasses, carriesAll_matrices.withClasses.relettered hV⟩
section
open Arg (Sym)
open Exchange (I K)
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` for a class x and an individual y, where x ♀ y is one individual c for all x and y, wherever matrices and the formulas of `ClassForm` are granted: so with the system
    of the first reading and with that of the second, if these formulas are granted besides (`forClasses_matrices`, `forClasses_onIndividuals`). F!(x, φ!ẑ) as a function of x, F and φ being
    assigned, is among the formulas, and the proof uses no others of them. In the system of the second reading itself the proposition fails for this ♀ (`fails_38_2_class_double`,
    PM/WithoutRed/EveryReading.lean). -/
theorem classes_38_2_class (hS : ForClasses S) (c : Sym V I) (α : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I) : QThm S
    (symEq (opImg (fun _ _ => c : Sym V K → Sym V I → Sym V I) (Arg.app (.cls K) α) y) (symImg (opRight (fun _ _ => c : Sym V K → Sym V I → Sym V I) y) (Arg.app (.cls K) α))) :=
  const_38_2_class hS.low (fun P φ => ⟨hS.one (φ := fun e : Env V [.ind] => .app2 P e.1 φ) (.app2 (.const P) (.place .z) (.const φ) (.inr rfl)),
    hS.one (φ := fun e : Env V [.ind] => .neg (.app2 P e.1 φ)) (.neg (.app2 (.const P) (.place .z) (.const φ) (.inr rfl)))⟩) c α y
end
end WithoutRed
end PM
