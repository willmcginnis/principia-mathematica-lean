import PM.WithoutRed.IfItHeld
import PM.WithoutRed.FailsStar41
import PM.Star62
/-!
  ✱60, ✱61 and ✱62, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, some sum or product would be given that is not.
-/
namespace PM.WithoutRed
open QF Exchange Arg
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Exchange
open Limit (Pt)
open PStruct (Given Lacks)
/-- a class or relation that no letter agrees with is not given -/
theorem not_given {k : Arg} {X : Sym W23 k} (h : Lacks (M := struct false .second) k X) : ¬ holds (symGiven X) := fun c => holds_ex.mp c fun ⟨_, g⟩ => h.no_eq g
theorem sub_buts : holds (s := false) (r := .second) (symAll fun α => imp (α ∈ₖ cc buts) (cl oneB ⊂ₖ α)) := fun α => holds_imp.mpr
  (all_of (lists_fam butA) (reg_sub _) fun _ (x : Pt) => holds_imp.mpr fun k => (mem_pt _ x).mpr fun c => (mem_pt oneB x).mp k fun (k : x = .b 0) => c (show ¬ x = _ from k ▸ fun h => nomatch h))
theorem sub_butsR : holds (s := false) (r := .second) (symAll fun R => imp (R ∈ₖ cr butsR) (rl (cyl oneB) ⪽ₖ R)) := fun R => holds_imp.mpr
  (all_ofR (lists2_fam _) (reg_subR _) fun n => cyl_sub (α := oneB) (β := butA n) fun (x : Pt) (k : x = .b 0) (h : x = .a n) => nomatch (k.symm.trans h : Pt.b 0 = Pt.a n))
end Exchange
open Limit (Pt)
/-- ✱60·52 `⊢ : s'κ ⊂ β . ≡ . κ ⊂ Cl'β`: where the premises hold, the sum of κ is given -/
theorem gives_60_52 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) (β : V (Arg.cls I).ty) (α : V (Arg.cls I).ty) (x : V .ind) :
    QThm S (imp (pmForm% q60_52 S κ β) (imp (Nowhere1 β) (imp (cl α ∈ₖ cc κ) (imp (x ∈ₖ cl α) (symGiven (sʻcc κ)))))) := held% hS 9 [] 800
theorem fails_60_52 : pmFails% q60_52 := fun _ hS h => not_given (lacks_sum (lists_fam oneA)) (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h W23 ones no1B) (gives_60_52 S23.is ones no1B (oneA 0) (.a 0 : Pt)) is_no1B) (fam_mem _ 0)) (in_let rfl))
/-- ✱60·53 `⊢ : β ⊂ p'κ . ≡ . β ∈ p'Cl''κ`: where the premises hold, the product of κ is given -/
theorem gives_60_53 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) (β : V (Arg.cls I).ty) (x : V .ind) :
    QThm S (imp (pmForm% q60_53 S κ β) (imp (symAll fun α => imp (α ∈ₖ cc κ) (cl β ⊂ₖ α)) (imp (x ∈ₖ cl β) (symGiven (pʻcc κ))))) := held% hS 9 [] 800
theorem fails_60_53 : pmFails% q60_53 := fun _ hS h => not_given (lacks_product (lists_fam butA)) (holds_imp.mp (refute (hS _) (letters% h W23 buts oneB) (gives_60_53 S23.is buts oneB (.b 0 : Pt)) sub_buts) (in_let rfl))
/-- ✱60·54 `⊢ . Cl'p'κ = p'Cl''κ`: where the premises hold, the product of κ is given -/
theorem gives_60_54 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) :
    QThm S (imp (pmForm% q60_54 S κ) (symGiven (pʻcc κ))) := held% hS 9 [given% hS (.cls (.cls (.ind .ind))) fun γ => .all fun y => imp (Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) y)) (.all fun z => imp (.app1 γ z) (.app1 y z))] 800
theorem fails_60_54 : pmFails% q60_54 := fun _ hS h => not_given (lacks_product (lists_fam butA)) (refute' (hS _) (letters% h W23 buts) (gives_60_54 S23.is buts))
/-- ✱60·57 `⊢ . κ ⊂ Cl's'κ`: where the premises hold, the sum of κ is given -/
theorem gives_60_57 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) :
    QThm S (imp (pmForm% q60_57 S κ) (symGiven (sʻcc κ))) := held% hS 9 [] 800
theorem fails_60_57 : pmFails% q60_57 := fun _ hS h => not_given (lacks_sum (lists_fam oneA)) (refute' (hS _) (letters% h W23 ones) (gives_60_57 S23.is ones))
/-- ✱61·52 `⊢ : ṡ'λ ⪽ Q . ≡ . λ ⊂ Rl'Q`: where the premises hold, the sum of κ, a class of relations, is given -/
theorem gives_61_52 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.rel I I)).ty) (Q : V (Arg.rel I I).ty) (R : V (Arg.rel I I).ty) (x : V .ind) (y : V .ind) :
    QThm S (imp (pmForm% q61_52 S κ Q) (imp (Nowhere2 Q) (imp (rl R ∈ₖ cr κ) (imp (symHolds x (rl R) y) (symGiven (ṡʻcr κ)))))) := held% hS 9 [] 800
theorem fails_61_52 : pmFails% q61_52 := fun _ hS h => not_given (lacks_rsum (lists2_fam _)) (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h W23 onesR no2B) (gives_61_52 S23.is onesR no2B (cyl (oneA 0)) (.a 0 : Pt) (.c : Pt)) is_no2B) (fam_mem _ 0)) (in_letR rfl))
/-- ✱61·53 `⊢ : Q ⪽ ṗ'λ . ≡ . Q ∈ p'Rl''λ`: where the premises hold, the product of κ, a class of relations, is given -/
theorem gives_61_53 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.rel I I)).ty) (Q : V (Arg.rel I I).ty) (x : V .ind) (y : V .ind) :
    QThm S (imp (pmForm% q61_53 S κ Q) (imp (symAll fun R => imp (R ∈ₖ cr κ) (rl Q ⪽ₖ R)) (imp (symHolds x (rl Q) y) (symGiven (ṗʻcr κ))))) := held% hS 9 [] 800
theorem fails_61_53 : pmFails% q61_53 := fun _ hS h => not_given (lacks_rproduct (lists2_fam _)) (holds_imp.mp (refute (hS _) (letters% h W23 butsR (cyl oneB)) (gives_61_53 S23.is butsR (cyl oneB) (.b 0 : Pt) (.c : Pt)) sub_butsR) (in_letR rfl))
/-- ✱61·54 `⊢ . Rl'ṗ'λ = p'Rl''λ`: where the premises hold, the product of κ, a class of relations, is given -/
theorem gives_61_54 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.rel I I)).ty) :
    QThm S (imp (pmForm% q61_54 S κ) (symGiven (ṗʻcr κ))) := held% hS 9 [given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun γ => .all fun y => imp (Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) κ (Arg.app (.rel (.ind .ind) (.ind .ind)) y)) (.all fun u => .all fun v => imp (.app2 γ u v) (.app2 y u v))] 800
theorem fails_61_54 : pmFails% q61_54 := fun _ hS h => not_given (lacks_rproduct (lists2_fam _)) (refute' (hS _) (letters% h W23 butsR) (gives_61_54 S23.is butsR))
/-- ✱62·3 `⊢ . ∈''κ = s'κ`: where the premises hold, the sum of κ is given -/
theorem gives_62_3 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) :
    QThm S (imp (pmForm% q62_3 S κ) (symGiven (sʻcc κ))) := held% hS 9 [] 800
theorem fails_62_3 : pmFails% q62_3 := fun _ hS h => not_given (lacks_sum (lists_fam oneA)) (refute' (hS _) (letters% h W23 ones) (gives_62_3 S23.is ones))
/-- ✱62·31 `⊢ . ∈²⃗'κ = s'κ`: where the premises hold, the sum of κ is given -/
theorem gives_62_31 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) :
    QThm S (imp (pmForm% q62_31 S κ) (symGiven (sʻcc κ))) := held% hS 9 [] 800
theorem fails_62_31 : pmFails% q62_31 := fun _ hS h => not_given (lacks_sum (lists_fam oneA)) (refute' (hS _) (letters% h W23 ones) (gives_62_31 S23.is ones))
/-- ✱62·43 `⊢ . D'∈ ↾ κ = s'κ`: where the premises hold, the sum of κ is given -/
theorem gives_62_43 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Arg.cls (.cls I)).ty) :
    QThm S (imp (pmForm% q62_43 S κ) (symGiven (sʻcc κ))) := held% hS 9 [] 800
theorem fails_62_43 : pmFails% q62_43 := fun _ hS h => not_given (lacks_sum (lists_fam oneA)) (refute' (hS _) (letters% h W23 ones) (gives_62_43 S23.is ones))
end PM.WithoutRed
