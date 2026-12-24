import PM.WithoutRed.Tableau
import PM.WithoutRed.Selected
import PM.Star37
/-!
  What a description in a premiss supplies, where matrices are granted (docs/REDUCIBILITY_MAP_RELATIONS.md).

  D, ᗡ, C, F, R⃗, R⃖ and R_∈ are relations (✱33·01 to ✱33·04, ✱32·01·02, ✱37·02), and by ✱21·08 `αDR` says two things: that the relation D is
  given, which is a proposition about D alone, and that `α = x̂{(∃y) . xRy}`. So where D‘R stands in a premiss, D is given, and then what is said of
  D‘P, for any other P, comes to what is said of the class x̂{(∃y) . xPy}. That is why a law with D in its premiss and in its conclusion may hold
  where `E!D‘R` is no theorem.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-! ## Identity with a class or a relation that is given: the other need not be -/
theorem clsEq_rep_right {q : Bool} (hS : Low q S) (ψ χ : V a → QF V) (hr : Rep1 S χ) : QThm S (iff (clsEq ψ χ) (fiff ψ χ)) :=
  qiffI (s20_14 hS ψ χ) (QThm.mp hr (byLogic% 10000))
theorem relEq_rep_right {q : Bool} (hS : Low q S) (ψ χ : V a → V b → QF V) (hr : Rep2 S χ) : QThm S (iff (relEq ψ χ) (fiff2 ψ χ)) :=
  qiffI (s21_14 hS ψ χ) (QThm.mp hr (byLogic% 10000))

/-! ## A relation between classes, relations and individuals holds if it is given and its definition holds -/
/-- a relation of a class to a relation, such as D -/
theorem holdsCR_iff (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V) (α : V (Ty.pred1 c)) (R : V a → V b → QF V) : QThm S (iff (relCRHolds (pf α) Ψ R)
    (QF.and (relCR Ψ fun _ => T) (rel R fun θ => Ψ (pf α) (pf2 θ)))) := byLogic% 100000
/-- a relation of an individual to a relation, such as F -/
theorem holdsIR_iff (Ψ : V c → (V a → V b → QF V) → QF V) (x : V c) (R : V a → V b → QF V) : QThm S (iff (relIRHolds x Ψ R)
    (QF.and (relIR Ψ fun _ => T) (rel R fun θ => Ψ x (pf2 θ)))) := byLogic% 100000
/-- a relation of a class to an individual, such as R⃗ -/
theorem holdsCI_iff (Ψ : (V a → QF V) → V b → QF V) (α : V (Ty.pred1 a)) (y : V b) : QThm S (iff (relCIHolds (pf α) Ψ y)
    (QF.and (relCI Ψ fun _ => T) (Ψ (pf α) y))) := byLogic% 100000
/-- a relation of a class to a class, such as R_∈ -/
theorem holdsCC_iff (Ψ : (V a → QF V) → (V b → QF V) → QF V) (α : V (Ty.pred1 a)) (β : V b → QF V) : QThm S (iff (relCCHolds (pf α) Ψ β)
    (QF.and (relCC Ψ fun _ => T) (cls β fun θ => Ψ (pf α) (pf θ)))) := byLogic% 100000
/-! The relation D itself is given, and so on for the others. These are propositions, and in what follows they are not taken apart. -/
def GivenD (V : Ty → Type) (a b : Ty) : QF V := relCR (𝐃 : (V a → QF V) → (V a → V b → QF V) → QF V) fun _ => T
def GivenConvD (V : Ty → Type) (a b : Ty) : QF V := relCR (ᗡ : (V b → QF V) → (V a → V b → QF V) → QF V) fun _ => T
def GivenC (V : Ty → Type) (a : Ty) : QF V := relCR (𝐂 : (V a → QF V) → (V a → V a → QF V) → QF V) fun _ => T
def GivenF (V : Ty → Type) (a : Ty) : QF V := relIR (𝐅 : V a → (V a → V a → QF V) → QF V) fun _ => T
def GivenTo (R : V a → V b → QF V) : QF V := relCI R⃗ fun _ => T
def GivenFrom (R : V a → V b → QF V) : QF V := relCI R⃖ fun _ => T
def GivenEps (R : V a → V b → QF V) : QF V := relCC R₍∈₎ fun _ => T
theorem holds_D (α : V (Ty.pred1 a)) (R : V a → V b → QF V) :
    QThm S (iff (relCRHolds (pf α) 𝐃 R) (QF.and (GivenD V a b) (rel R fun θ => 𝐃 (pf α) (pf2 θ)))) := holdsCR_iff _ α R
theorem holds_convD (α : V (Ty.pred1 b)) (R : V a → V b → QF V) :
    QThm S (iff (relCRHolds (pf α) ᗡ R) (QF.and (GivenConvD V a b) (rel R fun θ => ᗡ (pf α) (pf2 θ)))) := holdsCR_iff _ α R
theorem holds_C (α : V (Ty.pred1 a)) (R : V a → V a → QF V) :
    QThm S (iff (relCRHolds (pf α) 𝐂 R) (QF.and (GivenC V a) (rel R fun θ => 𝐂 (pf α) (pf2 θ)))) := holdsCR_iff _ α R
theorem holds_F (x : V a) (R : V a → V a → QF V) :
    QThm S (iff (relIRHolds x 𝐅 R) (QF.and (GivenF V a) (rel R fun θ => 𝐅 x (pf2 θ)))) := holdsIR_iff _ x R
theorem holds_to (R : V a → V b → QF V) (α : V (Ty.pred1 a)) (y : V b) :
    QThm S (iff (relCIHolds (pf α) R⃗ y) (QF.and (GivenTo R) (R⃗ (pf α) y))) := holdsCI_iff _ α y
theorem holds_from (R : V a → V b → QF V) (α : V (Ty.pred1 b)) (x : V a) :
    QThm S (iff (relCIHolds (pf α) R⃖ x) (QF.and (GivenFrom R) (R⃖ (pf α) x))) := holdsCI_iff _ α x
theorem holds_epsilon (R : V a → V b → QF V) (α : V (Ty.pred1 a)) (β : V b → QF V) :
    QThm S (iff (relCCHolds (pf α) R₍∈₎ β) (QF.and (GivenEps R) (cls β fun θ => R₍∈₎ (pf α) (pf θ)))) := holdsCC_iff _ α β

/-! ## The descriptions -/
/-- `[(ια)(Φα)] . G(ια)(Φα)`, where Φα comes to `g . α = K`: g holds, and G holds of K. -/
theorem desc_cls_supplied (hS : Low false S) (Φ : V (Ty.pred1 a) → QF V) (K : V a → QF V) (g : QF V) (G : V (Ty.pred1 a) → QF V)
    (h : ∀ χ, QThm S (iff (Φ χ) (QF.and g (fiff (pf χ) K)))) :
    QThm S (iff (ex fun θ => QF.and (.all fun χ => iff (Φ χ) (clsEq (pf χ) (pf θ))) (G θ)) (QF.and g (cls K G))) :=
  have e (χ θ : V (Ty.pred1 a)) := clsEq_rep hS (pf χ) (pf θ) (rep1_var χ)
  have l (E : V (Ty.pred1 a) → V (Ty.pred1 a) → QF V) : QThm S (imp (.all fun χ => .all fun θ => iff (E χ θ) (fiff (pf χ) (pf θ)))
      (imp (.all fun χ => iff (Φ χ) (QF.and g (fiff (pf χ) K))) (iff (ex fun θ => QF.and (.all fun χ => iff (Φ χ) (E χ θ)) (G θ)) (QF.and g (cls K G))))) := byLogic% 100000
  QThm.mp (q10_11 h) (QThm.mp (q11_11 e) (l _))
theorem desc_cls_supplied_exists (hS : Low false S) (Φ : V (Ty.pred1 a) → QF V) (K : V a → QF V) (g : QF V)
    (h : ∀ χ, QThm S (iff (Φ χ) (QF.and g (fiff (pf χ) K)))) :
    QThm S (iff (ex fun θ => .all fun χ => iff (Φ χ) (clsEq (pf χ) (pf θ))) (QF.and g (ex fun θ => fiff K (pf θ)))) :=
  have e (χ θ : V (Ty.pred1 a)) := clsEq_rep hS (pf χ) (pf θ) (rep1_var χ)
  have l (E : V (Ty.pred1 a) → V (Ty.pred1 a) → QF V) : QThm S (imp (.all fun χ => .all fun θ => iff (E χ θ) (fiff (pf χ) (pf θ)))
      (imp (.all fun χ => iff (Φ χ) (QF.and g (fiff (pf χ) K))) (iff (ex fun θ => .all fun χ => iff (Φ χ) (E χ θ)) (QF.and g (ex fun θ => fiff K (pf θ)))))) := byLogic% 100000
  QThm.mp (q10_11 h) (QThm.mp (q11_11 e) (l _))
end WithoutRed
end PM
