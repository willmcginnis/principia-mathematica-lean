import PM.WithoutRed.IfItHeld
import PM.Star71
/-!
  ✱71, for predicative letters and individuals: the propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF Exchange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱71·16 `⊢ : R ∈ 1 → Cls . ≡ . E!!R''ᗡ'R`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_16 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_16 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_16 : pmFails% q71_16 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_16 S23.is sqB b0) is_sqB)
/-- ✱71·161 `⊢ : R ∈ Cls → 1 . ≡ . E!!R̆''D'R`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_161 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_161 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_161 : pmFails% q71_161 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_161 S23.is sqB b0) is_sqB)
/-- ✱71·162 `⊢ : R ∈ 1 → 1 . ≡ . E!!R''ᗡ'R . E!!R̆''D'R`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_162 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_162 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_162 : pmFails% q71_162 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_162 S23.is sqB b0) is_sqB)
/-- ✱71·163 `⊢ :. R ∈ 1 → Cls . ≡ : y ∈ ᗡ'R . ≡_y . E!R'y`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_163 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_163 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_163 : pmFails% q71_163 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_163 S23.is sqB b0) is_sqB)
/-- ✱71·164 `⊢ :. R ∈ Cls → 1 . ≡ : x ∈ D'R . ≡_x . E!R̆'x`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_164 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_164 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_164 : pmFails% q71_164 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_164 S23.is sqB b0) is_sqB)
/-- ✱71·165 `⊢ :. R ∈ 1 → 1 . ≡ : y ∈ ᗡ'R . ≡_y . E!R'y : x ∈ D'R . ≡_x . E!R̆'x`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_165 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_165 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_165 : pmFails% q71_165 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_165 S23.is sqB b0) is_sqB)
/-- ✱71·17 `⊢ :. R ∈ 1 → Cls . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_17 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_17 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_17 : pmFails% q71_17 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_17 S23.is sqB b0) is_sqB)
/-- ✱71·171 `⊢ :. R ∈ Cls → 1 . ≡ : xRy . xRz . ⊃_{x,y,z} . y = z`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_171 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_171 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_171 : pmFails% q71_171 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_171 S23.is sqB b0) is_sqB)
/-- ✱71·172 `⊢ :. R ∈ 1 → 1 . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y : xRy . xRz . ⊃_{x,y,z} . y = z`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_172 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_172 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_172 : pmFails% q71_172 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_172 S23.is sqB b0) is_sqB)
/-- ✱71·18 `⊢ :. R ∈ 1 → Cls . ≡ : ∃!R⃖'x ∩ R⃖'y . ⊃_{x,y} . x = y`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_18 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_18 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_18 : pmFails% q71_18 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_18 S23.is sqB b0) is_sqB)
/-- ✱71·181 `⊢ :. R ∈ Cls → 1 . ≡ : ∃!R⃗'y ∩ R⃗'z . ⊃_{y,z} . y = z`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_181 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_181 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_181 : pmFails% q71_181 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_181 S23.is sqB b0) is_sqB)
/-- ✱71·182 `⊢ :: R ∈ 1 → 1 . ≡ :. ∃!R⃖'x ∩ R⃖'y . ∨ . ∃!R⃗'x ∩ R⃗'y : ⊃_{x,y} . x = y`: R holds of b and b only. Then identity of individuals is given -/
theorem gives_71_182 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_182 S R) (imp (SqOf R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_182 : pmFails% q71_182 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 sqB) (gives_71_182 S23.is sqB b0) is_sqB)
/-- ✱71·166 `⊢ : (y) . E!R'y . ⊃ . R ∈ 1 → Cls`: R holds of b and everything. Then identity of individuals is given -/
theorem gives_71_166 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_166 S R) (imp (RowAt R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_166 : pmFails% q71_166 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 rowB) (gives_71_166 S23.is rowB b0) is_rowB)
/-- ✱71·167 `⊢ : (x) . E!R̆'x . ⊃ . R ∈ Cls → 1`: R holds of everything and b. Then identity of individuals is given -/
theorem gives_71_167 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_167 S R) (imp (ColAt R b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_71_167 : pmFails% q71_167 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 colB) (gives_71_167 S23.is colB b0) is_colB)
/-- ✱71·52 `⊢ : R ∈ 1 → Cls . ⊃ . R''α = ῐ''R⃗''α`: R is null; α is universal. Then identity of individuals is given -/
theorem gives_71_52 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_52 S R α) (imp (Nowhere2 R) (imp (Wholly α) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_71_52 : pmFails% q71_52 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 no2B allB) (gives_71_52 S23.is no2B allB b0) is_no2B) is_allB)
/-- ✱71·521 `⊢ : R ∈ Cls → 1 . ⊃ . R̆''α = ῐ''R⃖''α`: R is null; α is universal. Then identity of individuals is given -/
theorem gives_71_521 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_521 S R α) (imp (Nowhere2 R) (imp (Wholly α) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_71_521 : pmFails% q71_521 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 no2B allB) (gives_71_521 S23.is no2B allB b0) is_no2B) is_allB)
/-- ✱71·571 `⊢ :. y ∈ β . ⊃_y . E!R'y : ≡ . R ↾ β ∈ 1 → Cls . β ⊂ ᗡ'R`: R holds of b and b only; β is ι‘b. Then identity of individuals is given -/
theorem gives_71_571 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_571 S R β) (imp (SqOf R b) (imp (UnitOf β b) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_71_571 : pmFails% q71_571 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 sqB unitB) (gives_71_571 S23.is sqB unitB b0) is_sqB) is_unitB)
/-- ✱71·572 `⊢ :. y ∈ β ∩ ᗡ'R . ⊃_y . E!R'y : ≡ . R ↾ β ∈ 1 → Cls`: R holds of b and b only; β is ι‘b. Then identity of individuals is given -/
theorem gives_71_572 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_572 S R β) (imp (SqOf R b) (imp (UnitOf β b) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_71_572 : pmFails% q71_572 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 sqB unitB) (gives_71_572 S23.is sqB unitB b0) is_sqB) is_unitB)
/-- ✱71·58 `⊢ :: y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z :. ⊃ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R`: R holds of b and b only; β is ι‘b. Then identity of individuals is given -/
theorem gives_71_58 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_58 S R β) (imp (SqOf R b) (imp (UnitOf β b) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_71_58 : pmFails% q71_58 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 sqB unitB) (gives_71_58 S23.is sqB unitB b0) is_sqB) is_unitB)
/-- ✱71·59 `⊢ :: y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z :. ≡ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R`: R holds of b and b only; β is ι‘b. Then identity of individuals is given -/
theorem gives_71_59 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q71_59 S R β) (imp (SqOf R b) (imp (UnitOf β b) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_71_59 : pmFails% q71_59 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 sqB unitB) (gives_71_59 S23.is sqB unitB b0) is_sqB) is_unitB)
end PM.WithoutRed
