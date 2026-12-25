import PM.WithoutRed.RowMissing
import PM.WithoutRed.Closure
import PM.Star72
/-!
  ✱72·3 to ✱72·341, for predicative letters and individuals: the propositions fail in each system in which a predicative function of individuals has only individuals for apparent variables (`IndividualsOnly .second`), so on the second and the third reading, by the structure of two rows (PM/WithoutRed/RowMissing.lean; docs/REDUCIBILITY_MAP_RELATIONS.md). Identity of individuals is given there.
-/
namespace PM.WithoutRed
open QF Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱72·3 `⊢ : ∃!λ ∩ (1 → Cls) . ⊃ . ṗ'λ ∈ 1 → Cls`: where the premises hold, a product is given that is not -/
theorem gives_72_3 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) :
    QThm S (imp (pmForm% q72_3 S lam) (imp (IdentGiven V) (imp (.all fun x => .all fun y => imp (.app2 R x y) (AnyKind.Idn x y)) (imp (InR lam R) (ProductGiven2 lam))))) := held% hS 9 [] 800
theorem fails_72_3 : pmFailsIndividuals% q72_3 := fun _ hS h => no_product2 (imp_mp (imp_mp (imp_mp (refute (hS _) (letters% h W3 identButs) (gives_72_3 S3.is identButs (identBut 0))) id_given) is_identBut) (in_identButs 0))
/-- ✱72·301 `⊢ : ∃!λ ∩ (Cls → 1) . ⊃ . ṗ'λ ∈ Cls → 1`: where the premises hold, a product is given that is not -/
theorem gives_72_301 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) :
    QThm S (imp (pmForm% q72_301 S lam) (imp (IdentGiven V) (imp (.all fun x => .all fun y => imp (.app2 R x y) (AnyKind.Idn x y)) (imp (InR lam R) (ProductGiven2 lam))))) := held% hS 9 [] 800
theorem fails_72_301 : pmFailsIndividuals% q72_301 := fun _ hS h => no_product2 (imp_mp (imp_mp (imp_mp (refute (hS _) (letters% h W3 identButs) (gives_72_301 S3.is identButs (identBut 0))) id_given) is_identBut) (in_identButs 0))
/-- ✱72·302 `⊢ : ∃!λ ∩ (1 → 1) . ⊃ . ṗ'λ ∈ 1 → 1`: where the premises hold, a product is given that is not -/
theorem gives_72_302 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) :
    QThm S (imp (pmForm% q72_302 S lam) (imp (IdentGiven V) (imp (.all fun x => .all fun y => imp (.app2 R x y) (AnyKind.Idn x y)) (imp (InR lam R) (ProductGiven2 lam))))) := held% hS 9 [] 800
theorem fails_72_302 : pmFailsIndividuals% q72_302 := fun _ hS h => no_product2 (imp_mp (imp_mp (imp_mp (refute (hS _) (letters% h W3 identButs) (gives_72_302 S3.is identButs (identBut 0))) id_given) is_identBut) (in_identButs 0))
/-- ✱72·303 `⊢ : ∃!λ ∩ (1 → Cls) . ∃!λ ∩ (Cls → 1) . ⊃ . ṗ'λ ∈ 1 → 1`: where the premises hold, a product is given that is not -/
theorem gives_72_303 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) :
    QThm S (imp (pmForm% q72_303 S lam) (imp (IdentGiven V) (imp (.all fun x => .all fun y => imp (.app2 R x y) (AnyKind.Idn x y)) (imp (InR lam R) (ProductGiven2 lam))))) := held% hS 9 [] 800
theorem fails_72_303 : pmFailsIndividuals% q72_303 := fun _ hS h => no_product2 (imp_mp (imp_mp (imp_mp (refute (hS _) (letters% h W3 identButs) (gives_72_303 S3.is identButs (identBut 0))) id_given) is_identBut) (in_identButs 0))
/-- ✱72·34 `⊢ : R ∈ 1 → Cls . ∃!κ . ⊃ . p'R̆'''κ = R̆''p'κ`: where the premises hold, a product is given that is not -/
theorem gives_72_34 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (α : V (Arg.cls (.ind .ind)).ty) :
    QThm S (imp (pmForm% q72_34 S R κ) (imp (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 R x y)) (imp (IdentGiven V) (imp (InC κ α) (ProductGiven κ))))) := held% hS 9 [] 800
theorem fails_72_34 : pmFailsIndividuals% q72_34 := fun _ hS h => no_product (imp_mp (imp_mp (imp_mp (refute (hS _) (letters% h W3 same buts) (gives_72_34 S3.is same buts (allBut 0))) is_same) id_given) (in_buts 0))
/-- ✱72·341 `⊢ : R ∈ Cls → 1 . ∃!κ . ⊃ . p'R'''κ = R''p'κ`: where the premises hold, a product is given that is not -/
theorem gives_72_341 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (α : V (Arg.cls (.ind .ind)).ty) :
    QThm S (imp (pmForm% q72_341 S R κ) (imp (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 R x y)) (imp (IdentGiven V) (imp (InC κ α) (ProductGiven κ))))) := held% hS 9 [] 800
theorem fails_72_341 : pmFailsIndividuals% q72_341 := fun _ hS h => no_product (imp_mp (imp_mp (imp_mp (refute (hS _) (letters% h W3 same buts) (gives_72_341 S3.is same buts (allBut 0))) is_same) id_given) (in_buts 0))
theorem hyp_72_32 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (ifPart% (pmForm% q72_32 S lam)))) := byForms% hS 9 [] 3000
theorem con_72_32 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (thenPart% (pmForm% q72_32 S lam)) (SumGiven2 lam)) := byForms% hS 9 [] 800
/-- ✱72·32 `⊢ :. λ ⊂ 1 → Cls : P, Q ∈ λ . ∃!ᗡ'P ∩ ᗡ'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ 1 → Cls`: if every member of λ holds of some z and z only, the sum of λ is given -/
theorem gives_72_32 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (pmForm% q72_32 S lam) (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (SumGiven2 lam)))) := QThm.mp (hyp_72_32 hS lam) (QThm.mp (con_72_32 hS lam) (byLogic% 1000))
theorem fails_72_32 : pmFailsIndividuals% q72_32 := fun _ hS h => no_sum2 (imp_mp (imp_mp (refute (hS _) (letters% h W3 identAts) (gives_72_32 S3.is identAts)) id_given) is_identAts)
theorem hyp_72_321 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (ifPart% (pmForm% q72_321 S lam)))) := byForms% hS 9 [] 3000
theorem con_72_321 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (thenPart% (pmForm% q72_321 S lam)) (SumGiven2 lam)) := byForms% hS 9 [] 800
/-- ✱72·321 `⊢ :. λ ⊂ Cls → 1 : P, Q ∈ λ . ∃!D'P ∩ D'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ Cls → 1`: if every member of λ holds of some z and z only, the sum of λ is given -/
theorem gives_72_321 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (pmForm% q72_321 S lam) (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (SumGiven2 lam)))) := QThm.mp (hyp_72_321 hS lam) (QThm.mp (con_72_321 hS lam) (byLogic% 1000))
theorem fails_72_321 : pmFailsIndividuals% q72_321 := fun _ hS h => no_sum2 (imp_mp (imp_mp (refute (hS _) (letters% h W3 identAts) (gives_72_321 S3.is identAts)) id_given) is_identAts)
theorem hyp_72_322 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (ifPart% (pmForm% q72_322 S lam)))) := byForms% hS 9 [] 3000
theorem con_72_322 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (thenPart% (pmForm% q72_322 S lam)) (SumGiven2 lam)) := byForms% hS 9 [] 800
/-- ✱72·322 `⊢ :. λ ⊂ 1 → 1 : P, Q ∈ λ . ∃!ᗡ'P ∩ ᗡ'Q . ⊃_{P,Q} . P = Q : P, Q ∈ λ . ∃!D'P ∩ D'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ 1 → 1`: if every member of λ holds of some z and z only, the sum of λ is given -/
theorem gives_72_322 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (pmForm% q72_322 S lam) (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (SumGiven2 lam)))) := QThm.mp (hyp_72_322 hS lam) (QThm.mp (con_72_322 hS lam) (byLogic% 1000))
theorem fails_72_322 : pmFailsIndividuals% q72_322 := fun _ hS h => no_sum2 (imp_mp (imp_mp (refute (hS _) (letters% h W3 identAts) (gives_72_322 S3.is identAts)) id_given) is_identAts)
theorem hyp_72_323 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (ifPart% (pmForm% q72_323 S lam)))) := byForms% hS 9 [] 3000
theorem con_72_323 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (thenPart% (pmForm% q72_323 S lam)) (SumGiven2 lam)) := byForms% hS 9 [] 800
/-- ✱72·323 `⊢ :. λ ⊂ 1 → 1 : P, Q ∈ λ . ∃!C'P ∩ C'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ 1 → 1`: if every member of λ holds of some z and z only, the sum of λ is given -/
theorem gives_72_323 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) :
    QThm S (imp (pmForm% q72_323 S lam) (imp (IdentGiven V) (imp (.all fun R => imp (InR lam R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) (SumGiven2 lam)))) := QThm.mp (hyp_72_323 hS lam) (QThm.mp (con_72_323 hS lam) (byLogic% 1000))
theorem fails_72_323 : pmFailsIndividuals% q72_323 := fun _ hS h => no_sum2 (imp_mp (imp_mp (refute (hS _) (letters% h W3 identAts) (gives_72_323 S3.is identAts)) id_given) is_identAts)
end PM.WithoutRed
