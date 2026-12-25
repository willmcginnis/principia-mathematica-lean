import PM.WithoutRed.Settle
import PM.WithoutRed.EveryReading
/-!
  Where identity between individuals is not predicative (docs/REDUCIBILITY_MAP_RELATIONS.md). In the structure of PM/WithoutRed/Exchange.lean, in which all theorems of the system of the third
  reading are true, no predicative function agrees with `x = y` (`Exchange.no_identity`), since none is true of c alone; and there are classes of one individual
  (`Exchange.has_units`), of each aₙ and of each bₙ. So a proposition from which it follows that identity is predicative, by what the third reading grants, is no theorem there, nor on the second
  reading by the first count (`fails_by`, `fails_by_units`).
-/
namespace PM
namespace WithoutRed
open QF
namespace Exchange
open Limit (Pt)
theorem no_identity (r : Reading) : ¬ holds (Identity (den true r)) := fun h =>
  holds_ex.mp h fun ⟨i, h⟩ => prop2 i fun ⟨n, k⟩ =>
    -- c corresponds to aₙ, and i!(c, c) is true, i!(aₙ, c) false
    have at_ (x : Pt) : ¬¬ (struct true r).ap2 i x (.c : Pt) ↔ x = .c := (holds_iff.mp (h x (.c : Pt))).trans ⟨fun e => pt_stable (holds_ident.mp e), fun e => holds_ident.mpr fun c => c e⟩
    nomatch (at_ (.a n)).mp ((k (.id n) (Nat.le_refl n) .c (.a n) .c .c (Corr.id_c n) trivial).mp ((at_ .c).mpr rfl))
theorem has_units (r : Reading) : holds (Units (den true r)) :=
  have one (d : Pt) (hd : d ≠ .c) : holds (ex fun φ : den true r (Ty.pred1 .ind) => .all fun x => iff (.app1 φ x) (ident x (d : den true r .ind))) :=
    holds_ex.mpr fun c => c ⟨⟨fun x => (x : Pt) = d, fun _ => inv_eq hd⟩, fun _ => holds_iff.mpr holds_ident.symm⟩
  holds_ex.mpr fun c => c ⟨(.a 0 : Pt), holds_ex.mpr fun c => c ⟨(.a 1 : Pt), holds_and.mpr
    ⟨fun h => holds_ident.mp h (fun h => nomatch h), holds_and.mpr ⟨one (.a 0) (fun h => nomatch h), one (.a 1) (fun h => nomatch h)⟩⟩⟩⟩
end Exchange
/-- If Q implies that identity is predicative, by what the third reading grants, then a system within its bounds does not prove Q. -/
theorem fails_by {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (Q V) (Identity V)))
    (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly .second (Sf V)) (h : ∀ V, QThm (Sf V) (Q V)) : False :=
  Exchange.no_identity .second (Exchange.holds_imp.mp (Exchange.sound (individualsOnly_within .presupposed) (n (presupposes_within .presupposed))) (Exchange.sound (hS _) (h _)))
/-- The same if there are classes of one individual. -/
theorem fails_by_units {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (QF.and (Q V) (Units V)) (Identity V)))
    (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly .second (Sf V)) (h : ∀ V, QThm (Sf V) (Q V)) : False :=
  Exchange.no_identity .second (Exchange.holds_imp.mp (Exchange.sound (individualsOnly_within .presupposed) (n (presupposes_within .presupposed)))
    (Exchange.holds_and.mpr ⟨Exchange.sound (hS _) (h _), Exchange.has_units .second⟩))
end WithoutRed
end PM
