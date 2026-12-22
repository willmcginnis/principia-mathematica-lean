import PM.WithoutRed.Induction.Ancestral
import PM.Star24
/-!
  Line (3) of the proof of ✱89·16 (1925, p. 654), `∃! α − β . α ⊂ β ∪ ι‘y . ⊃ . α = β ∪ ι‘y`, is not a theorem, and the
  axiom of reducibility does not help: it fails in a finite structure in which ✱12·1 and ✱12·11 hold, with α = ι‘y and β
  another unit class (`not_89_16_3`). Gödel (1944) calls it "evidently false", as Linsky (2011, p. 152) quotes him. That
  the proof fails, and that ✱89·29 is not a theorem without the axiom (`not_89_29`), are two different facts, and
  neither is used for the other.
-/
namespace PM
namespace WithoutRed
open QF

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
/-- Line (3) of ✱89·16 is not a theorem of any system here, with ✱12·1 and ✱12·11 or without them, for α and β of any orders. -/
theorem not_89_16_3 (i j : Nat) (Sf : (V : Ty → Type) → Sys V) :
    ¬ ∀ (V : Ty → Type) (α : V (.fn1 .ind i)) (β : V (.fn1 .ind j)) (y : V .ind), QThm (Sf V) (line3 α β y) := fun h =>
  not_qthm_of_countermodel twoModel (p := line3 (V := twoModel.den) (i := i) (j := j) (true, false) (false, true) false) rfl
    (h twoModel.den (true, false) (false, true) false)

end WithoutRed
end PM
