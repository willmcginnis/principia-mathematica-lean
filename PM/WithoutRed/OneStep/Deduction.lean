import PM.WithoutRed.Basic
/-!
  Proofs under several suppositions, in any of the systems of PM/Quant.lean.

  `Under S Γ q`: q follows in the system S from the formulas of the list Γ, the last supposed standing first. It is an abbreviation of
  `⊢ : p₁ . ⊃ : p₂ . ⊃ : … ⊃ . q` and nothing more, so every step below is a theorem of ✱1 to ✱10 put under suppositions. It is used in
  PM/WithoutRed/OneStep/, where proofs have more suppositions than can be read in one formula.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}

/-- q follows from the formulas Γ in the system S: with Γ = p, r the formula `r . ⊃ : p . ⊃ . q` is asserted. -/
def Under (S : Sys V) : List (QF V) → QF V → Prop
  | [], q => QThm S q
  | p :: Γ, q => Under S Γ (imp p q)

namespace Under
variable {Γ : List (QF V)} {p q r : QF V}
theorem lift : {Γ : List (QF V)} → {q : QF V} → QThm S q → Under S Γ q
  | [], _, h => h
  | _ :: Γ, _, h => lift (Γ := Γ) (QThm.mp h (QL.t2_02 _ _))
/-- ✱2·77 under the suppositions -/
theorem mp : {Γ : List (QF V)} → {p q : QF V} → Under S Γ (imp p q) → Under S Γ p → Under S Γ q
  | [], _, _, h, k => QThm.mp k h
  | _ :: Γ, _, _, h, k => mp (Γ := Γ) (mp (Γ := Γ) (lift (QL.t2_77 _ _ _)) h) k
theorem wk (h : Under S Γ q) : Under S (p :: Γ) q := mp (Γ := Γ) (lift (QL.t2_02 _ _)) h
theorem self : Under S (p :: Γ) p := lift (Γ := Γ) (QL.t2_08 _)
/-- What follows from fewer suppositions follows from more. -/
class More (Γ Δ : List (QF V)) : Prop where
  up : ∀ {S : Sys V} {q : QF V}, Under S Γ q → Under S Δ q
instance : More Γ Γ := ⟨id⟩
instance {Δ : List (QF V)} [k : More Γ Δ] : More Γ (p :: Δ) := ⟨fun h => wk (k.up h)⟩
theorem up {Δ : List (QF V)} [k : More Γ Δ] (h : Under S Γ q) : Under S Δ q := k.up h
/-- Suppose p; if q follows, p implies q. -/
theorem lam (h : Under S (p :: Γ) p → Under S (p :: Γ) q) : Under S Γ (imp p q) := h self
/-- ✱10·11 and ✱10·21 -/
theorem all : {Γ : List (QF V)} → {τ : Ty} → {φ : V τ → QF V} → (∀ z, Under S Γ (φ z)) → Under S Γ (.all φ)
  | [], _, _, h => QThm.gen h
  | p :: Γ, _, φ, h => mp (Γ := Γ) (lift (QThm.distrib (.neg p) φ)) (all (Γ := Γ) (φ := fun z => imp p (φ z)) h)
/-- ✱10·1 -/
theorem at_ {τ : Ty} {φ : V τ → QF V} (h : Under S Γ (.all φ)) (z : V τ) : Under S Γ (φ z) := mp (lift (QThm.inst φ z)) h
/-- ✱10·24 -/
theorem ex {τ : Ty} {φ : V τ → QF V} (z : V τ) (h : Under S Γ (φ z)) : Under S Γ (QF.ex φ) := mp (lift (q10_24 φ z)) h
/-- ✱10·23: take a z such that φz. -/
theorem take {τ : Ty} {φ : V τ → QF V} (h : Under S Γ (QF.ex φ)) (k : ∀ z, Under S (φ z :: Γ) (φ z) → Under S (φ z :: Γ) q) : Under S Γ q :=
  mp (mp (lift (qiffMp (q10_23 φ q))) (all fun z => lam (k z))) h
theorem and (h : Under S Γ p) (k : Under S Γ q) : Under S Γ (QF.and p q) := mp (mp (lift (QL.t3_2 _ _)) h) k
theorem left (h : Under S Γ (QF.and p q)) : Under S Γ p := mp (lift (QL.t3_26 _ _)) h
theorem right (h : Under S Γ (QF.and p q)) : Under S Γ q := mp (lift (QL.t3_27 _ _)) h
theorem inl (h : Under S Γ p) : Under S Γ (.or p q) := mp (lift (QL.t2_2 _ _)) h
theorem inr (h : Under S Γ q) : Under S Γ (.or p q) := mp (lift (QThm.add _ _)) h
/-- ✱3·44 -/
theorem ofOr (h : Under S Γ (.or p q)) (k : Under S (p :: Γ) p → Under S (p :: Γ) r) (l : Under S (q :: Γ) q → Under S (q :: Γ) r) : Under S Γ r :=
  mp (mp (lift (QL.t3_44 _ _ _)) (and (lam k) (lam l))) h
/-- ✱2·21 -/
theorem absurd (h : Under S Γ p) (k : Under S Γ (.neg p)) : Under S Γ q := mp (mp (lift (QL.t2_21 _ _)) k) h
/-- Suppose p; if ∼p follows, ∼p (✱2·01). -/
theorem no (h : Under S (p :: Γ) p → Under S (p :: Γ) (.neg p)) : Under S Γ (.neg p) := mp (lift (QL.t2_01 _)) (lam h)
/-- Suppose ∼p; if p follows, p (✱2·18). -/
theorem raa (h : Under S (.neg p :: Γ) (.neg p) → Under S (.neg p :: Γ) p) : Under S Γ p := mp (lift (QL.t2_18 _)) (lam h)
theorem iff (h : Under S (p :: Γ) p → Under S (p :: Γ) q) (k : Under S (q :: Γ) q → Under S (q :: Γ) p) : Under S Γ (QF.iff p q) :=
  and (lam h) (lam k)
theorem to (h : Under S Γ (QF.iff p q)) (k : Under S Γ p) : Under S Γ q := mp (left h) k
theorem back (h : Under S Γ (QF.iff p q)) (k : Under S Γ q) : Under S Γ p := mp (right h) k
theorem symm (h : Under S Γ (QF.iff p q)) : Under S Γ (QF.iff q p) := and (right h) (left h)
theorem trans (h : Under S Γ (QF.iff p q)) (k : Under S Γ (QF.iff q r)) : Under S Γ (QF.iff p r) :=
  iff (fun e => (k.up).to ((h.up).to e)) fun e => (h.up).back ((k.up).back e)
theorem negC (h : Under S Γ (QF.iff p q)) : Under S Γ (QF.iff (.neg p) (.neg q)) := mp (lift (qiffMp (QL.t4_11 _ _))) h
theorem orC {s : QF V} (h : Under S Γ (QF.iff p q)) (k : Under S Γ (QF.iff r s)) : Under S Γ (QF.iff (.or p r) (.or q s)) :=
  mp (lift (QL.t4_39 _ _ _ _)) (and h k)
theorem allC {τ : Ty} {φ ψ : V τ → QF V} (h : ∀ z, Under S Γ (QF.iff (φ z) (ψ z))) : Under S Γ (QF.iff (.all φ) (.all ψ)) :=
  iff (fun e => all fun z => ((h z).up).to (e.at_ z)) fun e => all fun z => ((h z).up).back (e.at_ z)
/-- none, one supposition, and two -/
theorem thm (h : Under S [] q) : QThm S q := h
theorem one (h : Under S [p] p → Under S [p] q) : QThm S (imp p q) := h self
theorem two (h : Under S [q, p] p → Under S [q, p] q → Under S [q, p] r) : QThm S (imp p (imp q r)) := h (wk self) self
end Under
end WithoutRed
end PM
