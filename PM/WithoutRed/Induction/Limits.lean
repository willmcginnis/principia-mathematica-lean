import PM.WithoutRed.Induction.Refuted
import PM.Models.OwnVariables
import PM.Star24
/-!
  Two things that a finite structure shows, one in which ✱12·1 and ✱12·11 are true, and so are the formulas of `Ext` (✱13·101 for
  functions of every order, and extensionality).

  `ext_consistent`: no system here, with the axioms or without them, becomes inconsistent if the formulas of `Ext` are added.

  `not_89_16_3`: line (3) of the proof of ✱89·16 (1925, p. 654), `∃! α − β . α ⊂ β ∪ ι‘y . ⊃ . α = β ∪ ι‘y`, is not a theorem of any
  system here, and neither the axiom of reducibility nor extensionality helps. It fails if α is ι‘y and β another unit class. Gödel (1944)
  calls it "evidently false", as Linsky (2011, p. 152) quotes him. That the proof fails, and that ✱89·29 for m > 0 is not a theorem of
  the two systems of docs/MATHEMATICAL_INDUCTION.md (`own_not_89`, `s55_not_89`), are two different facts, and neither is used for the other.
-/
namespace PM
namespace WithoutRed
open QF

/-! ## Two individuals, with every function of every type -/
namespace Shp
/-- "g is true throughout", computed. -/
def all : (A : Shp) → (A.T → Bool) → Bool
  | one, g => g ()
  | bool, g => g true && g false
  | sum A B, g => A.all (fun x => g (.inl x)) && B.all fun x => g (.inr x)
  | prod A B, g => A.all fun x => B.all fun y => g (x, y)
theorem all_spec : (A : Shp) → (g : A.T → Bool) → (A.all g = true ↔ ∀ x, g x = true)
  | one, _ => ⟨fun h _ => h, fun h => h ()⟩
  | bool, _ => ⟨fun h => fun | true => and_left h | false => and_right h,
    fun h => (congr (congrArg _ (h true)) (h false) : _ = (true && true))⟩
  | sum A B, g => ⟨fun h => fun
      | .inl x => (all_spec A _).mp (and_left h) x
      | .inr x => (all_spec B _).mp (and_right h) x,
    fun h => (congr (congrArg _ ((all_spec A fun x => g (.inl x)).mpr fun x => h (.inl x)))
      ((all_spec B fun x => g (.inr x)).mpr fun x => h (.inr x)) : _ = (true && true))⟩
  | prod A B, _ => ⟨fun h (x, y) => (all_spec B _).mp ((all_spec A _).mp h x) y,
    fun h => (all_spec A _).mpr fun x => (all_spec B _).mpr fun y => h (x, y)⟩
end Shp
/-- The values of the chain 0, 1. -/
def twoS : QStruct := { chainS 0 with A := fun τ => Shp.all (shC 0 τ), hA := fun τ => Shp.all_spec (shC 0 τ) }
section
open OneChain
theorem tru_iff {p q : QF twoS.den} (h : p.evalS twoS = q.evalS twoS) : Tru twoS (iff p q) :=
  tru_and _ (tru_imp _ fun k => h.symm.trans k) (tru_imp _ fun k => h.trans k)
theorem iff_tru {p q : QF twoS.den} (h : Tru twoS (iff p q)) : p.evalS twoS = q.evalS twoS :=
  have ⟨h, k⟩ := and_tru _ h
  match e : p.evalS twoS, f : q.evalS twoS with
  | true, true => rfl
  | false, false => rfl
  | true, false => nomatch f.symm.trans (tru_mp _ h e)
  | false, true => nomatch e.symm.trans (tru_mp _ k f)
/-- Identity by ✱13·01 is identity: "equal to x" is one of the functions. -/
theorem ident_tru {a : Ty} {x y : twoS.den a} (h : Tru twoS (ident x y)) : x = y :=
  let f : twoS.den (Ty.pred1 a) := Shp.lam (shC 0 a) .bool (Shp.beq (shC 0 a) x)
  have e (z : twoS.den a) : twoS.ap1 f z = Shp.beq (shC 0 a) x z := Shp.ap_lam (shC 0 a) .bool _ z
  Shp.eq_of_beq (shC 0 a) ((e y).symm.trans (tru_mp _ (all_tru _ h f) ((e x).trans (Shp.beq_refl _ x))))
theorem ext_tru {p : QF twoS.den} (h : Ext p) : Tru twoS p := by
  cases h with
  | ident ψ _ x y => exact tru_imp _ fun e => tru_imp _ fun k => ident_tru e ▸ k
  | @one a j φ χ => exact tru_imp _ fun e => Shp.ext (shC 0 a) .bool φ χ (fun x => iff_tru (all_tru _ e x)) ▸ ident_refl _ φ
  | @two a b j φ χ =>
    exact tru_imp _ fun e => Shp.ext (shC 0 a) ((shC 0 b).pow .bool) φ χ (fun x => Shp.ext (shC 0 b) .bool _ _ fun y =>
      iff_tru (all_tru _ (all_tru _ e x) y)) ▸ ident_refl _ φ
/-- Every system is sound for this structure, with ✱12·1 and ✱12·11 or without them, and with the formulas of `Ext` added. -/
theorem two_sound {S : Sys twoS.den} {p : QF twoS.den} (h : QThmWith S Ext p) : Tru twoS p :=
  have c1 {a : Ty} {k : Nat} (ψ : twoS.den a → QF twoS.den) : Tru twoS (ex (τ := .fn1 a k) fun f => fiff ψ fun x => .app1 f x) :=
    tru_ex _ (Shp.lam (shC 0 a) .bool fun x => (ψ x).evalS twoS) (tru_all _ fun x => tru_iff
      (Shp.ap_lam (shC 0 a) .bool (fun x => (ψ x).evalS twoS) x).symm)
  have c2 {a b : Ty} {k : Nat} (ψ : twoS.den a → twoS.den b → QF twoS.den) :
      Tru twoS (ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y)) :=
    tru_ex _ (Shp.lam (shC 0 a) ((shC 0 b).pow .bool) fun x => Shp.lam (shC 0 b) .bool fun y => (ψ x y).evalS twoS)
      (tru_all _ fun x => tru_all _ fun y => tru_iff (((congrArg (fun f => Shp.ap (shC 0 b) .bool f y)
        (Shp.ap_lam (shC 0 a) ((shC 0 b).pow .bool) _ x)).trans (Shp.ap_lam (shC 0 b) .bool (fun y => (ψ x y).evalS twoS) y)).symm))
  qthmWith_sound _ (fun _ h => qsound_struct _ (fun ψ _ _ => c1 ψ) (fun ψ _ _ => c2 ψ) (fun ψ _ => c1 ψ) (fun ψ _ => c2 ψ) h)
    (fun _ h => ext_tru h) h
/-- No elementary letter follows, so every system here is consistent with the formulas of `Ext` added. -/
theorem ext_consistent (S : Sys twoS.den) : ¬ QThmWith S Ext (.atom "p" []) := fun h => nomatch two_sound h
end

/-! ## Line (3) of ✱89·16 -/
section
variable {V : Ty → Type}
/-- `ι‘y`, the class whose only member is y: ẑ(z = y) (✱51·11). -/
abbrev unitCls (y : V .ind) : V .ind → QF V := fun z => ident z y
/-- Line (3) of ✱89·16, `∃! α − β . α ⊂ β ∪ ι‘y . ⊃ . α = β ∪ ι‘y`, for classes of any orders, given by functions of these
    orders. -/
abbrev line3 {i j : Nat} (α : V (.fn1 .ind i)) (β : V (.fn1 .ind j)) (y : V .ind) : QF V :=
  imp (QF.and (clsNonempty (clsDiff (fun z => .app1 α z) fun z => .app1 β z))
    (clsSubset (fun z => .app1 α z) (clsUnion (fun z => .app1 β z) (unitCls y))))
    (clsEq (fun z => .app1 α z) (clsUnion (fun z => .app1 β z) (unitCls y)))
end
/-- Line (3) of ✱89·16 is not a theorem of any system with these types, with ✱12·1 and ✱12·11 or without them, for α and β of any orders; and not
    with ✱13·101 for functions of every order and extensionality added. The structure has two individuals, y and another. -/
theorem not_89_16_3 (i j : Nat) (Sf : (V : Ty → Type) → Sys V) :
    ¬ ∀ (V : Ty → Type) (α : V (.fn1 .ind i)) (β : V (.fn1 .ind j)) (y : V .ind), QThmWith (Sf V) Ext (line3 α β y) := fun h =>
  let α : twoS.den (.fn1 .ind i) := (true, false)
  let β : twoS.den (.fn1 .ind j) := (false, true)
  let y : twoS.den .ind := .inl ()
  nomatch (show (line3 (V := twoS.den) α β y).evalS twoS = false from rfl).symm.trans (two_sound (h twoS.den α β y))
end WithoutRed
end PM
