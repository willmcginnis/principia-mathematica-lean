import PM.WithoutRed.ProductInStructures
/-!
  How the plain statements of PM/WithoutRed/Principles.lean stand to one another, by what the third reading grants:

  - `product_identity`, `product_sums`: one relative product gives that identity between individuals is predicative, and that every class of classes has a sum.
  - `sums_exclusive`: if every class of classes has a sum, then so has every class of mutually exclusive classes. `identity_exclusive_sums`: the converse, if identity between individuals is predicative.
    With `ExclusiveSums` alone nothing is claimed.
  - Neither of `Identity` and `SumsGiven` gives the other: PM/WithoutRed/OrderSystem.lean (`sums_not_by_orders`) and PM/WithoutRed/InSorts.lean (`sums_not_identity`).
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
theorem product_identity (hS : Presupposes .presupposed S) : QThm S (imp LU (Identity V)) := derive% hS (Read.imp.mpr fun h => Sem.identity_iff.mpr (Sem.idt_of_product ‹_› h))
theorem product_sums (hS : Presupposes .presupposed S) : QThm S (imp LU (SumsGiven V)) := derive% hS (Read.imp.mpr fun h => Sem.sums_iff.mpr (Sem.sums_of_product ‹_› h))
theorem sums_exclusive : QThm S (imp (SumsGiven V) (ExclusiveSums V)) := QThm.mp (q10_11 fun _ => QL.t2_02 _ _) (q10_27 _ _)
theorem product_exclusive (hS : Presupposes .presupposed S) : QThm S (imp LU (ExclusiveSums V)) := qsyl (product_sums hS) sums_exclusive
/-- The members of the members of a class of classes, each taken as a class by itself, are mutually exclusive, and have the same sum. -/
theorem identity_exclusive_sums (hS : Presupposes .presupposed S) : QThm S (imp (Identity V) (imp (ExclusiveSums V) (SumsGiven V))) :=
  derive% hS (Read.imp.mpr fun i => Read.imp.mpr fun h => Sem.sums_iff.mpr (Sem.sums_of_units ‹_› (Sem.identity_iff.mp i) (Sem.exclusive_iff.mp h)))
/-- `Identity` gives `UnitIdentity`, and with one class of one individual the converse. -/
theorem identity_unit : QThm S (imp (Identity V) (UnitIdentity V)) := QL.t2_02 _ _
end WithoutRed
end PM
