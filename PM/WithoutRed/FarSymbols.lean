import PM.WithoutRed.NotGivenClasses
import PM.WithoutRed.SumsNotGiven
import PM.WithoutRed.Valued
/-!
  What the symbols for classes and relations come to in the structures of PM/WithoutRed/Far.lean, for the propositions of ✱40 to ✱43
  (docs/REDUCIBILITY_MAP_RELATIONS.md).

  In those structures every function of individuals is predicative. So every class and every relation of individuals is given, membership is what
  its definition says (`mem_ind`), and two classes of individuals are identical that have the same members (`eq_ind`). Of the relations between
  classes and individuals, and of the classes of classes, some are not given. The image of a class by a relation that is not given has no members
  (`no_img`); then its product is V (`product_empty`) and its sum Λ (`sum_empty`).
-/
namespace PM
namespace WithoutRed
open QF PStruct
open Arg (Sym)
namespace Far
variable {F : Out} {k l : Arg}
section
variable (hF : Fit F)
include hF
theorem ident_ind {x y : den F .ind} (h : holds (ident x y)) : x = y :=
  have ⟨φ, e⟩ := lam1 (F := F) (a := .ind) (k := 0) (fun z => z.1 = x.1) fun _ => local_ind hF _
  Subtype.ext ((@Decidable.of_not_not _ (Nat.decEq _ _) fun c => (struct F).holds_imp.mp (h φ) (fun n => n ((e x).mp rfl)) fun k => c ((e y).mpr k)) : y.1 = x.1).symm
end
/-- the kinds of which one function gives what an identical one gives: individuals, and classes and relations of anything -/
class Plain (k : Arg) : Prop where
  ident_given : ∀ {F : Out}, Fit F → ∀ {φ θ : den F k.ty}, holds (ident φ θ) → Given (M := struct F) k (Arg.app k φ) θ
instance : Plain (.ind .ind) := ⟨fun hF _ _ h => ident_ind hF h⟩
instance : Plain (.cls k) := ⟨fun hF _ _ h => given1.mpr fun ζ => (val1 _ ζ).trans (ident1 hF h ζ).nn⟩
instance : Plain (.rel k l) := ⟨fun hF _ _ h => given2.mpr fun ζ ξ => (val2 _ ζ ξ).trans (ident2 hF h ζ ξ).nn⟩
section
variable (hF : Fit F)
include hF
/-- X = Y says that one function gives both. -/
theorem eq_far [Plain k] {X Y : Sym (den F) k} : holds (X =ₖ Y) ↔ ¬¬ ∃ φ, Given (M := struct F) k X φ ∧ Given (M := struct F) k Y φ :=
  (holds_el k X _).trans ⟨fun h c => h fun ⟨φ, hX, h⟩ => (holds_el k Y _).mp h fun ⟨_, hY, h⟩ => c ⟨φ, hX, hY.trans (Plain.ident_given hF h).symm⟩,
    fun h c => h fun ⟨φ, hX, hY⟩ => c ⟨φ, hX, (holds_el k Y _).mpr fun c => c ⟨φ, hY, ident_self hF φ⟩⟩⟩
theorem no_eq [Plain k] {X Y : Sym (den F) k} (h : Lacks (M := struct F) k X) : ¬ holds (X =ₖ Y) := fun c => (eq_far hF).mp c fun ⟨φ, g, _⟩ => h φ g
theorem no_eq_right [Plain k] {X Y : Sym (den F) k} (h : Lacks (M := struct F) k Y) : ¬ holds (X =ₖ Y) := fun c => (eq_far hF).mp c fun ⟨φ, _, g⟩ => h φ g
/-- What is described is a value of a letter. -/
theorem no_desc_far [Plain k] {Φ G : Sym (den F) k → QF (den F)} (h : ∀ θ, ¬ holds (Φ (Arg.app k θ))) : ¬ holds (symDesc Φ G) := fun c =>
  (struct F).holds_ex.mp c fun ⟨θ, k⟩ => h θ (((struct F).holds_iff.mp (((struct F).holds_and.mp k).1 θ)).mpr ((eq_far hF).mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩))
theorem desc_far [Plain k] {Φ G : Sym (den F) k → QF (den F)} (θ : den F k.ty) (h : ∀ χ, holds (Φ (Arg.app k χ)) ↔ ¬¬ Given (M := struct F) k (Arg.app k χ) θ) (g : holds (G (Arg.app k θ))) :
    holds (symDesc Φ G) := (struct F).holds_ex.mpr fun c => c ⟨θ, (struct F).holds_and.mpr ⟨fun χ => (struct F).holds_iff.mpr ((h χ).trans
      ⟨fun h => (eq_far hF).mpr fun c => h fun h => c ⟨θ, h, given_app _ _⟩, fun h c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c (a.trans b.symm)⟩), g⟩⟩
/-- If R is not given, there is no R‘Y. -/
theorem no_fn_far [Plain k] {R : Sym (den F) (.rel k l)} (h : Lacks (M := struct F) (.rel k l) R) {Y : Sym (den F) l} {G : Sym (den F) k → QF (den F)} : ¬ holds (symDesc (R ʻₖ Y) G) :=
  no_desc_far hF fun _ => h.no_rel
theorem lacks_of {X : Sym (den F) k} (h : holds (.neg (Arg.el k X fun _ => T))) : Lacks (M := struct F) k X := fun φ g => h ((el_T hF X).mpr fun c => c ⟨φ, g⟩)
/-! Classes of individuals: all are given. -/
theorem given_ind (X : Sym (den F) K) : ∃ φ, Given (M := struct F) K X φ :=
  ⟨cl hF fun n => ∃ h, holds (X ⟨n, h⟩), given1.mpr fun θ => ⟨fun h c => c ⟨θ.2, h⟩, fun h => (struct F).stable _ fun c => h fun ⟨_, h⟩ => c h⟩⟩
theorem mem_ind (X : Sym (den F) K) (x : den F .ind) : holds (symMem (k := I) x X) ↔ holds (X x) := have ⟨_, g⟩ := given_ind hF X; mem_of_given g (given_app I x)
theorem no_null (x : den F .ind) : ¬ holds ((Λₖ : Sym (den F) K) x) := fun h => h ((mem_ind hF 𝐕ₖ x).mpr (ident_self hF (τ := .ind) x))
theorem eq_ind {X Y : Sym (den F) K} : holds (X =ₖ Y) ↔ ∀ x : den F .ind, holds (X x) ↔ holds (Y x) :=
  ⟨fun h x => ⟨fun k => (struct F).stable _ fun c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c ((b x).mpr ((a x).mp k)),
    fun k => (struct F).stable _ fun c => (eq_far hF).mp h fun ⟨_, a, b⟩ => c ((a x).mpr ((b x).mp k))⟩,
   fun h => have ⟨φ, g⟩ := given_ind hF X; (eq_far hF).mpr fun c => c ⟨φ, g, fun x => (h x).symm.trans (g x)⟩⟩
theorem sub_ind {X Y : Sym (den F) K} : holds (X ⊂ₖ Y) ↔ ∀ x : den F .ind, holds (X x) → holds (Y x) :=
  forall_congr' fun x => (struct F).holds_imp.trans (imp_congr (mem_ind hF X x) (mem_ind hF Y x))
theorem some_ind {X : Sym (den F) K} : holds (∃!ₖ X) ↔ ¬¬ ∃ x : den F .ind, holds (X x) :=
  (struct F).holds_ex.trans (not_congr (not_congr (exists_congr fun x => mem_ind hF X x)))
theorem and_ind {X Y : Sym (den F) K} (x : den F .ind) : holds ((X ∩ₖ Y) x) ↔ holds (X x) ∧ holds (Y x) := (struct F).holds_and.trans (and_congr (mem_ind hF X x) (mem_ind hF Y x))
theorem not_ind {X : Sym (den F) K} (x : den F .ind) : holds ((−ₖ X) x) ↔ ¬ holds (X x) := not_congr (mem_ind hF X x)
/-- the image of a class by a relation of individuals, both being letters -/
theorem img_ind (R : den F (Ty.pred2 .ind .ind)) (Y : Sym (den F) K) (x : den F .ind) :
    holds (((Arg.app L R) ʻʻₖ Y) x) ↔ ¬¬ ∃ y : den F .ind, holds (Y y) ∧ ¬¬ R.1 x.1 y.1 :=
  (struct F).holds_ex.trans (not_congr (not_congr (exists_congr fun y => (struct F).holds_and.trans (and_congr (mem_ind hF Y y) (rel2 (k := I) (l := I) R x y)))))
theorem img_conv (R : den F (Ty.pred2 .ind .ind)) (Y : Sym (den F) K) (x : den F .ind) :
    holds (((Arg.app L R)̆ₖ ʻʻₖ Y) x) ↔ ¬¬ ∃ y : den F .ind, holds (Y y) ∧ ¬¬ R.1 y.1 x.1 :=
  have g : Given (M := struct F) (.rel I I) (Arg.app L R)̆ₖ (re hF fun x y => R.1 y x) := given2.mpr fun x y => rel2 (k := I) (l := I) R y x
  (struct F).holds_ex.trans (not_congr (not_congr (exists_congr fun y => (struct F).holds_and.trans (and_congr (mem_ind hF Y y)
    ((rel_of_given g (given_app I x) (given_app I y)).trans (rel2 (k := I) (l := I) R y x))))))
/-- α gives what has the members χ. -/
theorem is_given (α : den F K.ty) (χ : Nat → Prop) : Is χ α.1 ↔ ¬¬ Given (M := struct F) K (Arg.app K α) (cl hF χ) :=
  ⟨fun i c => c (given1.mpr fun x => (val1 (k := I) α x).trans (i x.1).symm.nn),
   fun h => Is.stable fun c => h fun g => c fun x => Eqv.of_nn ((given1.mp g (num x)).symm.trans (val1 (k := I) α (num x)))⟩
/-- D‘R, ᗡ‘R and C‘R are there, if D, ᗡ and C are given: χ is the class that Ψ assigns to Y. -/
theorem desc_there {Ψ : Sym (den F) (.rel K l)} (g : ¬¬ ∃ ρ, Given (M := struct F) (.rel K l) Ψ ρ) {Y : den F l.ty} {χ : Nat → Prop}
    (h : ∀ α, holds (Ψ (Arg.app K α) (Arg.app l Y)) ↔ Is χ α.1) {G : Sym (den F) K → QF (den F)} (hG : holds (G (Arg.app K (cl hF χ)))) : holds (symDesc (Ψ ʻₖ Arg.app l Y) G) :=
  (struct F).stable _ fun c => g fun ⟨_, g⟩ => c (desc_far hF (cl hF χ) (fun α => (rel_of_given g (given_app K α) (given_app l Y)).trans ((h α).trans (is_given hF α χ))) hG)
end
/-! Images by what is not given, and the products and sums of them -/
theorem no_image {Q : Sym (den F) (.rel k l)} (h : Lacks (M := struct F) (.rel k l) Q) (Y : Sym (den F) (.cls l)) (X : Sym (den F) k) : ¬ holds (X ∈ₖ Q ʻʻₖ Y) := fun c =>
  holds_mem.mp c fun ⟨_, _, _, _, c⟩ => (struct F).holds_ex.mp c fun ⟨_, c⟩ => h.no_rel ((struct F).holds_and.mp c).2
theorem product_empty {κ : Sym (den F) (.cls (.cls k))} (h : ∀ X, ¬ holds (X ∈ₖ κ)) (X : Sym (den F) k) : holds ((pʻκ) X) := fun _ => (struct F).holds_imp.mpr fun c => (h _ c).elim
theorem sum_empty {κ : Sym (den F) (.cls (.cls k))} (h : ∀ X, ¬ holds (X ∈ₖ κ)) (X : Sym (den F) k) : ¬ holds ((sʻκ) X) := fun c =>
  (struct F).holds_ex.mp c fun ⟨_, c⟩ => h _ ((struct F).holds_and.mp c).1
end Far
end WithoutRed
end PM
