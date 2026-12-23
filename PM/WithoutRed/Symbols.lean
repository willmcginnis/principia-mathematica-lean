import PM.WithoutRed.Struct
import PM.Star38
/-!
  What the symbols for classes and relations come to in a structure whose functions have propositions of Lean for values (`PStruct`,
  PM/WithoutRed/Struct.lean), for every kind of argument at once, with the kinds of PM/Star38.lean (docs/REDUCIBILITY_MAP_RELATIONS.md).

  `Given k X φ`: the predicative function φ gives the symbol X. By PM's definitions (✱20·01·08, ✱21·01·08) a statement about X is one
  about a function that gives X (`holds_el`). So X ∈ α if some function gives α, and α is true of what gives X (`holds_mem`); and
  likewise for XRY (`holds_rel`). Where identity is identity (`Leibniz`), X = Y if one φ gives both (`holds_eq`).
-/
namespace PM
namespace WithoutRed
open QF
namespace PStruct
open Arg (Sym)
variable {M : PStruct} {k l m : Arg}
/-- x = y, that is `(φ) : φ!x . ⊃ . φ!y` (✱13·01), is true when x is y, and then only: for every type of x and y there are enough
    predicative functions to tell any two apart. -/
class Leibniz (M : PStruct) : Prop where
  ident : ∀ {τ : Ty} {x y : M.den τ}, M.holds (ident x y) ↔ ¬¬ x = y
/-- The predicative function φ gives the symbol X: for an individual, φ is X; for a class or a relation, it has the values of the
    defining function of X. -/
def Given : (k : Arg) → Sym M.den k → M.den k.ty → Prop
  | .ind _, X, φ => X = φ
  | .cls k, X, φ => ∀ θ, M.holds (X (Arg.app k θ)) ↔ M.holds (Arg.app (.cls k) φ (Arg.app k θ))
  | .rel k l, X, φ => ∀ θ η, M.holds (X (Arg.app k θ) (Arg.app l η)) ↔ M.holds (Arg.app (.rel k l) φ (Arg.app k θ) (Arg.app l η))
theorem given_app : (k : Arg) → (φ : M.den k.ty) → Given k (Arg.app k φ) φ
  | .ind _, _ => rfl
  | .cls _, _ => fun _ => Iff.rfl
  | .rel _ _, _ => fun _ _ => Iff.rfl
theorem Given.trans : {k : Arg} → {X : Sym M.den k} → {φ θ : M.den k.ty} → Given k X φ → Given k (Arg.app k φ) θ → Given k X θ
  | .ind _, _, _, _, h, h' => Eq.trans (α := M.den _) h h'
  | .cls _, _, _, _, h, h' => fun θ => (h θ).trans (h' θ)
  | .rel _ _, _, _, _, h, h' => fun θ η => (h θ η).trans (h' θ η)
theorem Given.both : {k : Arg} → {X : Sym M.den k} → {φ θ : M.den k.ty} → Given k X φ → Given k X θ → Given k (Arg.app k φ) θ
  | .ind _, _, _, _, h, h' => Eq.trans (α := M.den _) (Eq.symm (α := M.den _) h) h'
  | .cls _, _, _, _, h, h' => fun θ => (h θ).symm.trans (h' θ)
  | .rel _ _, _, _, _, h, h' => fun θ η => (h θ η).symm.trans (h' θ η)
private theorem ex_and {τ : Ty} {A : M.den τ → QF M.den} {B : M.den τ → Prop} {f : M.den τ → QF M.den} (h : ∀ φ, M.holds (A φ) ↔ B φ) :
    M.holds (ex fun φ => QF.and (A φ) (f φ)) ↔ ¬¬ ∃ φ, B φ ∧ M.holds (f φ) :=
  M.holds_ex.trans (not_congr (not_congr (exists_congr fun φ => M.holds_and.trans (and_congr (h φ) Iff.rfl))))
/-- f{X}, by PM's definition of the symbol X (✱20·01·08, ✱21·01·08): f is true of a function that gives X. -/
theorem holds_el : (k : Arg) → (X : Sym M.den k) → (f : M.den k.ty → QF M.den) → (M.holds (Arg.el k X f) ↔ ¬¬ ∃ φ, Given k X φ ∧ M.holds (f φ))
  | .ind _, X, _ => ⟨fun h c => c ⟨X, rfl, h⟩, fun h => M.stable _ fun c => h fun ⟨_, e, h⟩ => c (e ▸ h)⟩
  | .cls (.ind _), _, _ => ex_and fun _ => ⟨fun h θ => (M.holds_iff.mp (h θ)).symm, fun h θ => M.holds_iff.mpr (h θ).symm⟩
  | .cls (.cls _), _, _ => ex_and fun _ => ⟨fun h θ => M.holds_iff.mp (h θ), fun h θ => M.holds_iff.mpr (h θ)⟩
  | .cls (.rel _ _), _, _ => ex_and fun _ => ⟨fun h θ => M.holds_iff.mp (h θ), fun h θ => M.holds_iff.mpr (h θ)⟩
  | .rel (.ind _) (.ind _), _, _ => ex_and fun _ => ⟨fun h θ η => (M.holds_iff.mp (h θ η)).symm, fun h θ η => M.holds_iff.mpr (h θ η).symm⟩
  | .rel (.ind _) (.cls _), _, _ => ex_and fun _ => ⟨fun h θ η => M.holds_iff.mp (h θ η), fun h θ η => M.holds_iff.mpr (h θ η)⟩
  | .rel (.ind _) (.rel _ _), _, _ => ex_and fun _ => ⟨fun h θ η => M.holds_iff.mp (h θ η), fun h θ η => M.holds_iff.mpr (h θ η)⟩
  | .rel (.cls _) _, _, _ => ex_and fun _ => ⟨fun h θ η => M.holds_iff.mp (h θ η), fun h θ η => M.holds_iff.mpr (h θ η)⟩
  | .rel (.rel _ _) _, _, _ => ex_and fun _ => ⟨fun h θ η => M.holds_iff.mp (h θ η), fun h θ η => M.holds_iff.mpr (h θ η)⟩
/-- X = Y: one function gives both. -/
theorem holds_eq [M.Leibniz] {X Y : Sym M.den k} : M.holds (symEq X Y) ↔ ¬¬ ∃ φ, Given k X φ ∧ Given k Y φ :=
  (holds_el k X _).trans
    ⟨fun h c => h fun ⟨φ, hX, h⟩ => (holds_el k Y _).mp h fun ⟨_, hY, h⟩ => (Leibniz.ident (M := M)).mp h fun e => c ⟨φ, hX, e ▸ hY⟩,
     fun h c => h fun ⟨φ, hX, hY⟩ => c ⟨φ, hX, (holds_el k Y _).mpr fun c => c ⟨φ, hY, (Leibniz.ident (M := M)).mpr fun c => c rfl⟩⟩⟩
/-- X ∈ α: some function gives α, and α is true of what gives X. -/
theorem holds_mem {X : Sym M.den k} {α : Sym M.den (.cls k)} :
    M.holds (symMem X α) ↔ ¬¬ ∃ φ χ, Given (.cls k) α φ ∧ Given k X χ ∧ M.holds (α (Arg.app k χ)) :=
  (holds_el (.cls k) α _).trans
    ⟨fun h c => h fun ⟨φ, hα, h⟩ => (holds_el k X _).mp h fun ⟨χ, hX, h⟩ => c ⟨φ, χ, hα, hX, (hα χ).mpr ((holds_el k _ _).mpr fun c => c ⟨χ, given_app k χ, h⟩)⟩,
     fun h c => h fun ⟨φ, χ, hα, hX, h⟩ => (holds_el k _ _).mp ((hα χ).mp h) fun ⟨χ', e, h⟩ =>
      c ⟨φ, hα, (holds_el k X _).mpr fun c => c ⟨χ', hX.trans e, h⟩⟩⟩
/-- XRY: some function gives R, and R holds between what gives X and what gives Y. -/
theorem holds_rel {X : Sym M.den k} {R : Sym M.den (.rel k l)} {Y : Sym M.den l} :
    M.holds (symHolds X R Y) ↔ ¬¬ ∃ ρ χ η, Given (.rel k l) R ρ ∧ Given k X χ ∧ Given l Y η ∧ M.holds (R (Arg.app k χ) (Arg.app l η)) :=
  (holds_el (.rel k l) R _).trans
    ⟨fun h c => h fun ⟨ρ, hR, h⟩ => (holds_el k X _).mp h fun ⟨χ, hX, h⟩ => (holds_el l Y _).mp h fun ⟨η, hY, h⟩ =>
        c ⟨ρ, χ, η, hR, hX, hY, (hR χ η).mpr ((holds_el k _ _).mpr fun c => c ⟨χ, given_app k χ, (holds_el l _ _).mpr fun c => c ⟨η, given_app l η, h⟩⟩)⟩,
     fun h c => h fun ⟨ρ, χ, η, hR, hX, hY, h⟩ => (holds_el k _ _).mp ((hR χ η).mp h) fun ⟨χ', e, h⟩ => (holds_el l _ _).mp h fun ⟨η', e', h⟩ =>
      c ⟨ρ, hR, (holds_el k X _).mpr fun c => c ⟨χ', hX.trans e, (holds_el l Y _).mpr fun c => c ⟨η', hY.trans e', h⟩⟩⟩⟩
/-- φ gives α if it is true of what α is true of, whichever function that gives the thing is taken. -/
theorem given_cls {α : Sym M.den (.cls k)} {φ : M.den (Ty.pred1 k.ty)}
    (h : ∀ θ χ, Given k (Arg.app k θ) χ → (M.holds (α (Arg.app k θ)) ↔ ¬¬ M.ap1 φ χ)) : Given (.cls k) α φ := fun θ =>
  ⟨fun k => (holds_el _ _ _).mpr fun c => c ⟨θ, given_app _ _, (h θ θ (given_app _ _)).mp k⟩,
   fun k => M.stable _ fun c => (holds_el _ _ _).mp k fun ⟨χ, e, k⟩ => c ((h θ χ e).mpr k)⟩
theorem given_rel {R : Sym M.den (.rel k l)} {ρ : M.den (Ty.pred2 k.ty l.ty)}
    (h : ∀ θ χ η ζ, Given k (Arg.app k θ) χ → Given l (Arg.app l η) ζ → (M.holds (R (Arg.app k θ) (Arg.app l η)) ↔ ¬¬ M.ap2 ρ χ ζ)) :
    Given (.rel k l) R ρ := fun θ η =>
  ⟨fun k => (holds_el _ _ _).mpr fun c => c ⟨θ, given_app _ _, (holds_el _ _ _).mpr fun c => c ⟨η, given_app _ _, (h θ θ η η (given_app _ _) (given_app _ _)).mp k⟩⟩,
   fun k => M.stable _ fun c => (holds_el _ _ _).mp k fun ⟨χ, e, k⟩ => (holds_el _ _ _).mp k fun ⟨ζ, e', k⟩ => c ((h θ χ η ζ e e').mpr k)⟩
/-- For an α that is given, X ∈ α is α of what gives X; -/
theorem mem_of_given {X : Sym M.den k} {α : Sym M.den (.cls k)} {φ : M.den (Ty.pred1 k.ty)} {χ : M.den k.ty} (hα : Given (.cls k) α φ) (hX : Given k X χ) :
    M.holds (symMem X α) ↔ M.holds (α (Arg.app k χ)) :=
  ⟨fun h => M.stable _ fun c => holds_mem.mp h fun ⟨_, χ', _, hX', h⟩ => (holds_el _ _ _).mp ((hα χ').mp h) fun ⟨ζ, e, h⟩ =>
      c ((hα χ).mpr ((holds_el _ _ _).mpr fun c => c ⟨ζ, (hX.both hX').trans e, h⟩)),
   fun h => holds_mem.mpr fun c => c ⟨φ, χ, hα, hX, h⟩⟩
/-- and likewise XRY for an R that is. -/
theorem rel_of_given {X : Sym M.den k} {R : Sym M.den (.rel k l)} {Y : Sym M.den l} {ρ : M.den (Ty.pred2 k.ty l.ty)} {χ : M.den k.ty} {η : M.den l.ty}
    (hR : Given (.rel k l) R ρ) (hX : Given k X χ) (hY : Given l Y η) : M.holds (symHolds X R Y) ↔ M.holds (R (Arg.app k χ) (Arg.app l η)) :=
  ⟨fun h => M.stable _ fun c => holds_rel.mp h fun ⟨_, χ', η', _, hX', hY', h⟩ => (holds_el _ _ _).mp ((hR χ' η').mp h) fun ⟨ζ, e, h⟩ =>
      (holds_el _ _ _).mp h fun ⟨ξ, e', h⟩ => c ((hR χ η).mpr ((holds_el _ _ _).mpr fun c => c ⟨ζ, (hX.both hX').trans e,
        (holds_el _ _ _).mpr fun c => c ⟨ξ, (hY.both hY').trans e', h⟩⟩)),
   fun h => holds_rel.mpr fun c => c ⟨ρ, χ, η, hR, hX, hY, h⟩⟩
end PStruct
end WithoutRed
end PM
