import PM.WithoutRed.EveryReading
/-!
  Propositions of ✱37 and ✱38 for predicative letters and individuals, proved under `Presupposes` (PM/WithoutRed/Presupposed.lean;
  docs/REDUCIBILITY_MAP_RELATIONS.md). The programs do not find proofs of them within their limits. No axiom of reducibility is used.

  The proofs do not follow PM's. Each symbol for a class or a relation is brought to a formula without symbols, by the definitions, and what
  is left is proved by the logic of ✱1 to ✱11 (`byLogic%`). ✱20·01 and ✱21·08 eliminate a symbol by way of a predicative function that has
  its values. That there is one is found by `given%`, which writes the defining function out and looks at its apparent variables.
    R‘‘‘κ     α ∈ R‘‘‘κ is `(∃β) . β ∈ κ . α = R‘‘β`; α = R‘‘β has apparent individuals only, and β is of the type of α (`mem_imgEps`).
    R⃗‘‘γ      α ∈ R⃗‘‘γ is `(∃z) . z ∈ γ . α = x̂(xRz)` (`mem_sec`).
    D‘R_∈     and the other descriptions by ✱30·01 of a class of classes or of a relation: `holdsOf`, which has ✱21·08 for D, sg and Cnv
              themselves, relations between arguments of higher type; then `holdsDom` or `holdsRel`, and `descOf` or `descOf2`.
  With a relation of classes R in place of one between individuals, R‘‘κ is a class of individuals whose defining function has an apparent
  class. That is why ✱37·352 is a theorem here, and ✱37·351 and ✱37·354 are not (PM/WithoutRed/EveryReading.lean).

  ✱37·71·711·712·713 fail there as well. The last section but one proves them for the κ and R for which κ!{x̂(xRy)} is given as a function of y,
  or, with R⃖ for R⃗, κ!{ŷ(xRy)} as a function of x. ✱38·1 fails there for an operation on individuals; the last section proves it for ∩ between
  predicative classes of individuals.

  `ident_laws` has all that is used of the identity of individuals. Where x = y is `(φ) : φ!x . ⊃ . φ!y` and x is an individual, x = a is not
  granted as a function of x; identity is still reflexive, symmetrical and transitive, by matrices.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}

/-! ## Symbols whose values a predicative function has

  In the proofs that follow, `h` with letters for formulas and for functions is a step of logic, and ⊢ is put in its premisses after it. -/
section
variable {a b : Ty}
/-- Ψ has one value for classes with the same members. -/
def Ext1 (S : Sys V) (Ψ : (V a → QF V) → QF V) : Prop :=
  ∀ θ χ : V (Ty.pred1 a), QThm S (imp (fiff (pf θ) (pf χ)) (iff (Ψ (pf θ)) (Ψ (pf χ))))
theorem ext_of {H A B A' B' : QF V} (h : QThm S (iff A A')) (k : QThm S (iff B B')) (e : QThm S (imp H (iff A' B'))) :
    QThm S (imp H (iff A B)) := qimpIffTransL h (qimpIffTransR e (qiffSymm k))
theorem ext_clsApp (κ : V (Ty.pred1 (Ty.pred1 a))) : Ext1 S (clsApp κ) := fun _ _ => byLogic% 1000
theorem ext_relCIApp (W : V (Ty.pred2 (Ty.pred1 a) b)) (y : V b) : Ext1 S fun α => relCIApp W α y := fun _ _ => byLogic% 1000
/-- `x ∈ ẑ(ψz) . ≡ . ψx` -/
theorem mem_rep {ψ : V a → QF V} (hr : Rep1 S ψ) (x : V a) : QThm S (iff (x ∈ ψ) (ψ x)) :=
  have h (p : V a → QF V) : QThm S (imp (ex fun φ : V (Ty.pred1 a) => .all fun x => iff (p x) (.app1 φ x))
      (iff (ex fun φ : V (Ty.pred1 a) => QF.and (.all fun x => iff (.app1 φ x) (p x)) (.app1 φ x)) (p x))) := byLogic% 1000
  QThm.mp hr (h ψ)
/-- `α ∈ κ̂ . ≡ . Ψα`, for the class of classes α̂(Ψα) -/
theorem memCC {Ψ : (V a → QF V) → QF V} (hx : Ext1 S Ψ) (hr : Rep1 S fun θ => Ψ (pf θ)) (α : V (Ty.pred1 a)) :
    QThm S (iff (pf α ∈ Ψ) (Ψ (pf α))) :=
  have h (ψ : V (Ty.pred1 a) → QF V) : QThm S (imp (.all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (ψ θ) (ψ χ)))
      (imp (ex fun K : V (Ty.pred1 (Ty.pred1 a)) => .all fun θ => iff (ψ θ) (.app1 K θ))
        (iff (ex fun K : V (Ty.pred1 (Ty.pred1 a)) => QF.and (.all fun θ => iff (ψ θ) (clsApp K (pf θ))) (clsApp K (pf α))) (ψ α)))) :=
    byLogic% 10000
  QThm.mp hr (QThm.mp (q11_11 hx) (h _))
/-- αWβ, and αWy, for a relation W of a class to a class or to an individual -/
theorem holdsCC {W : (V a → QF V) → (V b → QF V) → QF V} (h1 : ∀ η : V (Ty.pred1 b), Ext1 S fun α => W α (pf η))
    (h2 : ∀ θ : V (Ty.pred1 a), Ext1 S fun β => W (pf θ) β) (hr : Rep2 S fun θ η => W (pf θ) (pf η)) (α : V (Ty.pred1 a)) (β : V (Ty.pred1 b)) :
    QThm S (iff (relCCHolds (pf α) W (pf β)) (W (pf α) (pf β))) :=
  have h (w : V (Ty.pred1 a) → V (Ty.pred1 b) → QF V) :
      QThm S (imp (.all fun η => .all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (w θ η) (w χ η)))
        (imp (.all fun θ => .all fun η => .all fun ζ => imp (fiff (pf η) (pf ζ)) (iff (w θ η) (w θ ζ)))
          (imp (ex fun P : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) => .all fun θ => .all fun η => iff (w θ η) (.app2 P θ η))
            (iff (ex fun P : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) =>
                QF.and (.all fun θ => .all fun η => iff (w θ η) (relCCApp P (pf θ) (pf η))) (relCCApp P (pf α) (pf β)))
              (w α β))))) := byLogic% 100000
  QThm.mp hr (QThm.mp (q10_11 fun θ => q11_11 (h2 θ)) (QThm.mp (q10_11 fun η => q11_11 (h1 η)) (h _)))
theorem holdsCI {W : (V a → QF V) → V b → QF V} (h1 : ∀ y, Ext1 S fun α => W α y) (hr : Rep2 S fun (θ : V (Ty.pred1 a)) y => W (pf θ) y)
    (α : V (Ty.pred1 a)) (y : V b) : QThm S (iff (relCIHolds (pf α) W y) (W (pf α) y)) :=
  have h (w : V (Ty.pred1 a) → V b → QF V) : QThm S (imp (.all fun y => .all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (w θ y) (w χ y)))
      (imp (ex fun P : V (Ty.pred2 (Ty.pred1 a) b) => .all fun θ => .all fun y => iff (w θ y) (.app2 P θ y))
        (iff (ex fun P : V (Ty.pred2 (Ty.pred1 a) b) => QF.and (.all fun θ => .all fun y => iff (w θ y) (relCIApp P (pf θ) y)) (relCIApp P (pf α) y))
          (w α y)))) := byLogic% 100000
  QThm.mp hr (QThm.mp (q10_11 fun y => q11_11 (h1 y)) (h _))
/-- The same for letters, in every system. -/
theorem memApp (κ : V (Ty.pred1 (Ty.pred1 a))) (α : V (Ty.pred1 a)) : QThm S (iff (pf α ∈ clsApp κ) (clsApp κ (pf α))) := byLogic% 1000
theorem holdsCCApp (P : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b))) (α : V (Ty.pred1 a)) (β : V (Ty.pred1 b)) :
    QThm S (iff (relCCHolds (pf α) (relCCApp P) (pf β)) (relCCApp P (pf α) (pf β))) := byLogic% 1000
theorem holdsCIApp (P : V (Ty.pred2 (Ty.pred1 a) b)) (α : V (Ty.pred1 a)) (y : V b) :
    QThm S (iff (relCIHolds (pf α) (relCIApp P) y) (relCIApp P (pf α) y)) := byLogic% 1000
theorem holds_letter (R : V (Ty.pred2 a b)) (x : V a) (y : V b) : QThm S (iff (relHolds x (pf2 R) y) (.app2 R x y)) := (spared% q21_3 pred bare) R x y
theorem holds_conv (hS : Low false S) (R : V (Ty.pred2 a b)) (x : V b) (y : V a) : QThm S (iff (relHolds x (pf2 R)̆ y) (.app2 R y x)) :=
  qiffTrans ((spared% q31_11 pred matrix) hS R x y) (holds_letter R y x)

/-! What a predicative function gives is one of the classes and relations over which an apparent variable for them ranges. -/
theorem ex_clsApp {M : V (Ty.pred1 a) → QF V} (x : ∀ θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (M θ) (M χ)))) (hr : Rep1 S M) :
    QThm S (ex fun K : V (Ty.pred1 (Ty.pred1 a)) => .all fun α => iff (M α) (clsApp K (pf α))) :=
  have h : QThm S (imp (.all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (M θ) (M χ)))
      (imp (ex fun K : V (Ty.pred1 (Ty.pred1 a)) => .all fun θ => iff (M θ) (.app1 K θ))
        (ex fun K : V (Ty.pred1 (Ty.pred1 a)) => .all fun α => iff (M α) (clsApp K (pf α))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 fun θ => q10_11 fun χ => x θ χ) h)
theorem ex_relCIApp {M : V (Ty.pred1 a) → V b → QF V} (x : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (M θ y) (M χ y)))) (hr : Rep2 S M) :
    QThm S (ex fun W : V (Ty.pred2 (Ty.pred1 a) b) => .all fun α => .all fun y => iff (M α y) (relCIApp W (pf α) y)) :=
  have h : QThm S (imp (.all fun y => .all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (M θ y) (M χ y)))
      (imp (ex fun W : V (Ty.pred2 (Ty.pred1 a) b) => .all fun θ => .all fun y => iff (M θ y) (.app2 W θ y))
        (ex fun W : V (Ty.pred2 (Ty.pred1 a) b) => .all fun α => .all fun y => iff (M α y) (relCIApp W (pf α) y)))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 fun y => q10_11 fun θ => q10_11 fun χ => x y θ χ) h)
theorem ex_relCCApp {M : V (Ty.pred1 a) → V (Ty.pred1 b) → QF V} (x : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (M θ y) (M χ y))))
    (x' : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (M y θ) (M y χ)))) (hr : Rep2 S M) :
    QThm S (ex fun W : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) => .all fun α => .all fun β => iff (M α β) (relCCApp W (pf α) (pf β))) :=
  have h : QThm S (imp (.all fun y => .all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (M θ y) (M χ y)))
      (imp (.all fun y => .all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (M y θ) (M y χ)))
        (imp (ex fun W : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) => .all fun θ => .all fun y => iff (M θ y) (.app2 W θ y))
          (ex fun W : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) => .all fun α => .all fun β => iff (M α β) (relCCApp W (pf α) (pf β)))))) :=
    byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 fun y => q10_11 fun θ => q10_11 fun χ => x' y θ χ)
    (QThm.mp (q10_11 fun y => q10_11 fun θ => q10_11 fun χ => x y θ χ) h))

/-! Identity of classes of classes, and of relations, of which the first is given: they have the same values. -/
theorem eqCC (hS : Low false S) {Ψ Χ : (V a → QF V) → QF V} (hx : Ext1 S Ψ) (hr : Rep1 S fun θ => Ψ (pf θ)) :
    QThm S (iff (clsClsEq Ψ Χ) (.all fun θ => iff (Ψ (pf θ)) (Χ (pf θ)))) :=
  mixEq1 (fun K θ => clsApp K (pf θ)) (fun θ => Ψ (pf θ)) (fun θ => Χ (pf θ))
    (fun K K' θ =>
      have h (E : QF V) : QThm S (imp (imp E (.all fun χ => iff (.app1 K χ) (.app1 K' χ))) (imp E (iff (clsApp K (pf θ)) (clsApp K' (pf θ))))) :=
        byLogic% 1000
      QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app1 f χ) (rep1_built hS _ (.arg1 χ)) K K')
        (mono_rep_neg (fun f => .app1 f χ) (rep1_built hS _ (.neg (.arg1 χ))) K K')) (h _))
    (ex_clsApp hx hr)
theorem eqCI (hS : Low false S) {Ψ Χ : (V a → QF V) → V b → QF V} (x : ∀ y, Ext1 S fun α => Ψ α y) (hr : Rep2 S fun θ y => Ψ (pf θ) y) :
    QThm S (iff (relCIEq Ψ Χ) (.all fun θ => .all fun y => iff (Ψ (pf θ) y) (Χ (pf θ) y))) :=
  mixEq2 (fun K θ y => relCIApp K (pf θ) y) (fun θ y => Ψ (pf θ) y) (fun θ y => Χ (pf θ) y)
    (fun K K' θ y =>
      have h (E : QF V) : QThm S (imp (imp E (.all fun χ => iff (.app2 K χ y) (.app2 K' χ y)))
          (imp E (iff (relCIApp K (pf θ) y) (relCIApp K' (pf θ) y)))) := byLogic% 1000
      QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app2 f χ y) (rep1_built hS _ (.arg2 χ y)) K K')
        (mono_rep_neg (fun f => .app2 f χ y) (rep1_built hS _ (.neg (.arg2 χ y))) K K')) (h _))
    (ex_relCIApp x hr)
theorem eqRelCC (hS : Low false S) {Ψ Χ : (V a → QF V) → (V b → QF V) → QF V} (x : ∀ η : V (Ty.pred1 b), Ext1 S fun α => Ψ α (pf η))
    (x' : ∀ θ : V (Ty.pred1 a), Ext1 S fun β => Ψ (pf θ) β) (hr : Rep2 S fun θ η => Ψ (pf θ) (pf η)) :
    QThm S (iff (relCCEq Ψ Χ) (.all fun θ => .all fun η => iff (Ψ (pf θ) (pf η)) (Χ (pf θ) (pf η)))) :=
  mixEq2 (fun K θ η => relCCApp K (pf θ) (pf η)) (fun θ η => Ψ (pf θ) (pf η)) (fun θ η => Χ (pf θ) (pf η))
    (fun K K' _ _ =>
      have h : QThm S (imp (ident K K') (.all fun χ => .all fun ζ => iff (.app2 K χ ζ) (.app2 K' χ ζ))) := q10_11_21 fun χ => q10_11_21 fun ζ =>
        iff_of_imp (mono_rep (fun f => .app2 f χ ζ) (rep1_built hS _ (.arg2 χ ζ)) K K')
          (mono_rep_neg (fun f => .app2 f χ ζ) (rep1_built hS _ (.neg (.arg2 χ ζ))) K K')
      qsyl h (byLogic% 100000))
    (ex_relCCApp x x' hr)
theorem flip_iff {τ : Ty} (A B : V τ → QF V) : QThm S (imp (.all fun α => iff (A α) (B α)) (.all fun α => iff (B α) (A α))) := byLogic% 1000
theorem flip_iff2 (A B : V a → V b → QF V) :
    QThm S (imp (.all fun x => .all fun y => iff (A x y) (B x y)) (.all fun x => .all fun y => iff (B x y) (A x y))) := byLogic% 1000
end

/-! ## R_∈ and R‘‘‘κ, for a relation between individuals

  R is the relation as it stands in the proposition, P or P̆ or P | Q or another, and N(x, y) a formula for xRy without symbols. -/
/-- α = N‘‘β: `x ∈ α . ≡ₓ . (∃y) . y ∈ β . N(x, y)` -/
abbrev Img (N : V .ind → V .ind → QF V) (α β : V (Ty.pred1 .ind)) : QF V := .all fun x => iff (.app1 α x) (ex fun y => QF.and (.app1 β y) (N x y))
/-- the values of a letter for a relation -/
abbrev letter (R : V (Ty.pred2 .ind .ind)) : V .ind → V .ind → QF V := fun x y => .app2 R x y
theorem ext_imgL (N : V .ind → V .ind → QF V) (β θ χ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) (pf χ)) (iff (Img N θ β) (Img N χ β))) := byLogic% 10000
theorem ext_imgR (N : V .ind → V .ind → QF V) (α θ χ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) (pf χ)) (iff (Img N α θ) (Img N α χ))) := byLogic% 10000
theorem ext_imgs (M : V (Ty.pred1 .ind) → QF V) (N : V .ind → V .ind → QF V) (θ χ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) (pf χ))
    (iff (ex fun β => QF.and (M β) (Img N θ β)) (ex fun β => QF.and (M β) (Img N χ β)))) := byLogic% 10000
section
variable {R N : V .ind → V .ind → QF V} (hN : ∀ x y, QThm S (iff (relHolds x R y) (N x y))) (hS : Low false S)
include hN hS
/-- `α = R‘‘β` -/
theorem eps_iff (α β : V (Ty.pred1 .ind)) : QThm S (iff (R₍∈₎ (pf α) (pf β)) (Img N α β)) :=
  qiffTrans (clsEq_rep hS (pf α) (R ʻʻ pf β) (rep1_var α)) (iff_all' _ _ fun x => iff_right_congr (q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (hN x y)))
variable (hr : Rep2 S fun (α β : V (Ty.pred1 .ind)) => Img N α β)
include hr
theorem holds_eps (α β : V (Ty.pred1 .ind)) : QThm S (iff (relCCHolds (pf α) R₍∈₎ (pf β)) (Img N α β)) :=
  have e := eps_iff hN hS
  qiffTrans (holdsCC (fun η θ χ => ext_of (e θ η) (e χ η) (ext_imgL N η θ χ)) (fun θ η ζ => ext_of (e θ η) (e θ ζ) (ext_imgR N θ η ζ))
    (rep2_congr _ _ e hr) α β) (e α β)
variable {κ : (V .ind → QF V) → QF V} {M : V (Ty.pred1 .ind) → QF V} (hM : ∀ β, QThm S (iff (pf β ∈ κ) (M β)))
include hM
/-- R‘‘‘κ is α̂{(∃β) . β ∈ κ . α = R‘‘β} (✱37·04), M being the members of κ. -/
theorem imgEps_iff (α : V (Ty.pred1 .ind)) : QThm S (iff ((R ʻʻʻ κ) (pf α)) (ex fun β => QF.and (M β) (Img N α β))) :=
  q10_11_281 fun β => qandIffCongr (hM β) (holds_eps hN hS hr α β)
variable (hr1 : Rep1 S fun α : V (Ty.pred1 .ind) => ex fun β => QF.and (M β) (Img N α β))
include hr1
theorem mem_imgEps (α : V (Ty.pred1 .ind)) : QThm S (iff (pf α ∈ R ʻʻʻ κ) (ex fun β => QF.and (M β) (Img N α β))) :=
  have e (α) := imgEps_iff hN hS hr hM α
  qiffTrans (memCC (fun θ χ => ext_of (e θ) (e χ) (ext_imgs _ _ θ χ)) (rep1_congr _ _ e hr1) α) (e α)
/-- `R‘‘‘κ = λ` -/
theorem imgEps_eq {Χ : (V .ind → QF V) → QF V} {L : V (Ty.pred1 .ind) → QF V} (hL : ∀ α, QThm S (iff (Χ (pf α)) (L α))) :
    QThm S (iff (clsClsEq (R ʻʻʻ κ) Χ) (.all fun α => iff (ex fun β => QF.and (M β) (Img N α β)) (L α))) :=
  have e (α) := imgEps_iff hN hS hr hM α
  qiffTrans (eqCC hS (fun θ χ => ext_of (e θ) (e χ) (ext_imgs _ _ θ χ)) (rep1_congr _ _ e hr1)) (iff_all' _ _ fun α => qiffIffCongr (e α) (hL α))
end

/-! ## Descriptions of individuals -/
/-- E is reflexive, and what is E to the same is E to one another. -/
abbrev Laws (E : V .ind → V .ind → QF V) : QF V :=
  QF.and (.all fun u : V .ind => E u u) (.all fun y : V .ind => .all fun c : V .ind => .all fun u : V .ind => imp (E y c) (iff (E u c) (E u y)))
/-- What matrices give of the identity of individuals. If x = y, then ∼φ!x implies ∼φ!y, and so φ!y implies φ!x. -/
theorem ident_laws (hS : Low false S) : QThm S (Laws fun u v => ident u v) :=
  have h1 (y c : V .ind) : QThm S (imp (ident y c) (ident c y)) := q10_11_21 fun φ => mono_rep_neg (fun x => .app1 φ x) (rep1_built hS _ (.neg (.app1 φ))) y c
  have h2 (y c u : V .ind) : QThm S (imp (imp (ident y c) (ident c y)) (imp (ident y c) (iff (ident u c) (ident u y)))) := byLogic% 1000
  qandI (q10_11 fun u => q13_15 u) (q10_11 fun y => q10_11 fun c => q10_11 fun u => QThm.mp (h1 y c) (h2 y c u))
/-- R‘S‘z: the x with `(∃w) : uSz . ≡ᵤ . u = w : xRw` (✱30·01·02) -/
theorem desc_desc (R T : V (Ty.pred2 .ind .ind)) (z x : V .ind) :
    QThm S (iff ((pf2 R ʻ pf2 T ʻ z) x) (ex fun w => QF.and (.all fun u => iff (.app2 T u z) (ident u w)) (.app2 R x w))) :=
  q10_11_281 fun w => qandIffCongr (iff_all' _ _ fun u => qiffIffCongr (holds_letter T u z) (iff_refl' _)) (holds_letter R x w)
/-- R‘‘S‘‘γ -/
theorem img_img {R T : V (Ty.pred2 .ind .ind)} {γ : V (Ty.pred1 .ind)} (hr : Rep1 S fun y => ex fun z => QF.and (.app1 γ z) (.app2 T y z)) (x : V .ind) :
    QThm S (iff ((pf2 R ʻʻ (pf2 T ʻʻ pf γ)) x) (ex fun y => QF.and (ex fun z => QF.and (.app1 γ z) (.app2 T y z)) (.app2 R x y))) :=
  have e (y : V .ind) : QThm S (iff ((pf2 T ʻʻ pf γ) y) (ex fun z => QF.and (.app1 γ z) (.app2 T y z))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holds_letter T y z)
  q10_11_281 fun y => qandIffCongr (qiffTrans (mem_rep (rep1_congr _ _ e hr) y) (e y)) (holds_letter R x y)
/-! Steps of logic: t and ρ are functions of an individual, and `(∃w) : tu . ≡ᵤ . u = w : ρw` is [(ιu)(tu)] . ρ(ιu)(tu). -/
theorem desc_split (E : V .ind → V .ind → QF V) (t ρ : V .ind → QF V) : QThm S (imp (Laws E)
    (iff (ex fun w => QF.and (.all fun u => iff (t u) (E u w)) (ρ w)) (QF.and (ex fun w => .all fun u => iff (t u) (E u w)) (ex fun y => QF.and (t y) (ρ y))))) :=
  byLogic% 10000
theorem desc_img (N : V .ind → V .ind → QF V) (q : V (Ty.pred1 .ind) → QF V) (g d θ : V (Ty.pred1 .ind)) :
    QThm S (imp (QF.and (.all fun ζ => iff (q ζ) (fiff (pf ζ) (pf d))) (Img N g d)) (iff (ex fun β => QF.and (q β) (Img N θ β)) (fiff (pf θ) (pf g)))) :=
  byLogic% 10000
theorem desc_at (D s : V (Ty.pred1 .ind) → QF V) (e : QF V) (g θ : V (Ty.pred1 .ind)) :
    QThm S (imp (.all fun χ => iff (D χ) (QF.and e (s χ))) (imp (.all fun χ => iff (D χ) (fiff (pf χ) (pf g))) (iff (s θ) (fiff (pf θ) (pf g))))) :=
  byLogic% 10000
theorem desc_both (A f : V (Ty.pred1 .ind) → QF V) (X : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (s b : QF V) :
    QThm S (imp (.all fun g => imp (A g) (iff s (f g))) (imp (.all fun g => .all fun d => imp (X g d) (iff b (f g)))
      (imp (ex fun g => QF.and (A g) (ex fun d => X g d)) (iff s b)))) := byLogic% 10000
theorem img_both (γ r : V .ind → QF V) (T : V .ind → V .ind → QF V) (q : V (Ty.pred1 .ind) → V .ind → QF V) (I : V (Ty.pred1 .ind) → QF V) :
    QThm S (imp (.all fun z => iff (ex fun y => QF.and (T y z) (r y)) (ex fun β => QF.and (q β z) (I β)))
      (iff (ex fun y => QF.and (ex fun z => QF.and (γ z) (T y z)) (r y)) (ex fun β => QF.and (ex fun z => QF.and (γ z) (q β z)) (I β)))) := byLogic% 10000

/-! ## R⃗ and R⃖ -/
/-- `x ∈ θ . ≡ₓ . N(x, z)`: θ is R⃗‘z, or R⃖‘z with N(x, z) for zRx -/
abbrev Sec (N : V .ind → V .ind → QF V) (θ : V (Ty.pred1 .ind)) (z : V .ind) : QF V := .all fun x => iff (.app1 θ x) (N x z)
theorem ext_sec (N : V .ind → V .ind → QF V) (z : V .ind) (θ χ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) (pf χ)) (iff (Sec N θ z) (Sec N χ z))) :=
  byLogic% 10000
theorem ext_secs (N : V .ind → V .ind → QF V) (γ θ χ : V (Ty.pred1 .ind)) :
    QThm S (imp (fiff (pf θ) (pf χ)) (iff (ex fun z => QF.and (.app1 γ z) (Sec N θ z)) (ex fun z => QF.and (.app1 γ z) (Sec N χ z)))) := byLogic% 10000
section
variable {G N : V .ind → V .ind → QF V} (hG : ∀ x z, QThm S (iff (G x z) (N x z))) (hS : Low false S)
include hG hS
theorem sec_iff (θ : V (Ty.pred1 .ind)) (z : V .ind) : QThm S (iff (clsEq (pf θ) fun x => G x z) (Sec N θ z)) :=
  qiffTrans (clsEq_rep hS (pf θ) _ (rep1_var θ)) (iff_all' _ _ fun x => iff_right_congr (hG x z))
variable (hr : Rep2 S fun θ z => Sec N θ z)
include hr
theorem holds_sec (θ : V (Ty.pred1 .ind)) (z : V .ind) : QThm S (iff (relCIHolds (pf θ) (fun α z => clsEq α fun x => G x z) z) (Sec N θ z)) :=
  have e := sec_iff hG hS
  qiffTrans (holdsCI (fun z θ χ => ext_of (e θ z) (e χ z) (ext_sec N z θ χ)) (rep2_congr _ _ e hr) θ z) (e θ z)
/-- the classes that are R⃗‘z for a member z of γ -/
theorem img_sec (γ θ : V (Ty.pred1 .ind)) :
    QThm S (iff ((relImgCI (fun α z => clsEq α fun x => G x z) (pf γ)) (pf θ)) (ex fun z => QF.and (.app1 γ z) (Sec N θ z))) :=
  q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holds_sec hG hS hr θ z)
theorem mem_sec (γ : V (Ty.pred1 .ind)) (hr1 : Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun z => QF.and (.app1 γ z) (Sec N θ z)) (θ : V (Ty.pred1 .ind)) :
    QThm S (iff (pf θ ∈ relImgCI (fun α z => clsEq α fun x => G x z) (pf γ)) (ex fun z => QF.and (.app1 γ z) (Sec N θ z))) :=
  have e := img_sec hG hS hr γ
  qiffTrans (memCC (fun θ χ => ext_of (e θ) (e χ) (ext_secs N γ θ χ)) (rep1_congr _ _ e hr1) θ) (e θ)
end
section
variable (p q r : V .ind → V .ind → QF V)
/-- `x̂{(∃y) . p(x, y) . q(y, z)}` is the image by p of ŷ q(y, z), if that class is given. -/
theorem sec_img (hr : ∀ z, Rep1 S fun y => q y z) (α : V (Ty.pred1 .ind)) (z : V .ind) :
    QThm S (iff (Sec (fun x z => ex fun y => QF.and (p x y) (q y z)) α z) (ex fun β => QF.and (Img p α β) (Sec q β z))) := QThm.mp (hr z) (byLogic% 100000)
/-- If r is the relative product of p and q, the classes r⃗‘z for the members z of γ are the images by p of the classes q⃗‘z. -/
theorem sec_prod (hr : ∀ z, Rep1 S fun y => q y z) (γ : V (Ty.pred1 .ind)) : QThm S (imp
    (.all fun x => .all fun z => iff (r x z) (ex fun y => QF.and (p x y) (q y z)))
    (.all fun θ => iff (ex fun z => QF.and (.app1 γ z) (Sec r θ z)) (ex fun β => QF.and (ex fun z => QF.and (.app1 γ z) (Sec q β z)) (Img p θ β)))) :=
  have h1 (θ β : V (Ty.pred1 .ind)) (z : V .ind) : QThm S (imp (.all fun x => .all fun z => iff (r x z) (ex fun y => QF.and (p x y) (q y z)))
      (imp (Sec q β z) (iff (Sec r θ z) (Img p θ β)))) := byLogic% 10000
  have h2 (H : QF V) (A : V (Ty.pred1 .ind) → V .ind → QF V) (I : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) :
      QThm S (imp (.all fun θ => .all fun β => .all fun z => imp H (imp (Sec q β z) (iff (A θ z) (I θ β))))
        (imp (.all fun z => ex fun β : V (Ty.pred1 .ind) => .all fun y => iff (q y z) (.app1 β y)) (imp H
          (.all fun θ => iff (ex fun z => QF.and (.app1 γ z) (A θ z)) (ex fun β => QF.and (ex fun z => QF.and (.app1 γ z) (Sec q β z)) (I θ β)))))) :=
    byLogic% 10000
  QThm.mp (q10_11 hr) (QThm.mp (q10_11 fun θ => q10_11 fun β => q10_11 fun z => h1 θ β z) (h2 _ _ _))
end

/-! ## Relations between arguments of higher type

  D, sg and Cnv are relations (✱33·01, ✱32·03, ✱31·01), and `κ = D‘W` is an elimination of D by ✱21·08, in which κ and W are eliminated in
  their turn. In the lemmas D is the defining function, χ and W range over the arguments, and sK, sW, g₁ and g₂ say what the eliminations of
  the two arguments say: that the variable has the values of another, or of the symbol that stands in the proposition. -/
section
variable {τ σ : Ty} (D : V τ → V σ → QF V) (sK : V τ → V τ → QF V) (sW : V σ → V σ → QF V) (g₁ : V τ → QF V) (g₂ : V σ → QF V) (t : QF V)
/-- φ!(χ, W), the arguments being eliminated -/
abbrev At (φ : V (Ty.pred2 τ σ)) (a : V τ → QF V) (b : V σ → QF V) : QF V := ex fun χ => QF.and (a χ) (ex fun W => QF.and (b W) (.app2 φ χ W))
theorem at_true (φ : V (Ty.pred2 τ σ)) : QThm S (imp (.all fun χ => sK χ χ) (imp (.all fun W => sW W W)
    (imp (.all fun χ => .all fun W => imp (g₁ χ) (imp (g₂ W) (iff (D χ W) t)))
      (imp (QF.and (.all fun κ => .all fun W => iff (D κ W) (At φ (sK κ) (sW W))) (At φ g₁ g₂)) t)))) := byLogic% 10000
theorem at_rel (φ : V (Ty.pred2 τ σ)) : QThm S (imp (.all fun χ => sK χ χ) (imp (.all fun W => sW W W)
    (imp (.all fun χ => .all fun χ' => .all fun W => imp (sK χ χ') (iff (D χ W) (D χ' W)))
      (imp (.all fun χ => .all fun W => .all fun W' => imp (sW W W') (iff (D χ W) (D χ W')))
        (imp (.all fun χ => .all fun W => iff (D χ W) (.app2 φ χ W)) (.all fun κ => .all fun W => iff (D κ W) (At φ (sK κ) (sW W)))))))) :=
  byLogic% 10000
theorem at_given (φ : V (Ty.pred2 τ σ)) : QThm S (imp (.all fun χ => .all fun W => imp (g₁ χ) (imp (g₂ W) (iff (D χ W) t)))
    (imp (ex g₁) (imp (ex g₂) (imp (.all fun χ => .all fun W => iff (D χ W) (.app2 φ χ W)) (imp t (At φ g₁ g₂)))))) := byLogic% 10000
theorem at_iff {ρ : Ty} (E A B : V ρ → QF V) (t : QF V) : QThm S (imp (.all fun φ => imp (E φ) (A φ)) (imp (.all fun φ => imp (E φ) (imp t (B φ)))
    (imp (.all fun φ => imp (QF.and (A φ) (B φ)) t) (imp (ex E) (iff (ex fun φ => QF.and (A φ) (B φ)) t))))) := byLogic% 10000
/-- ✱21·08 with ✱21·081: X has to Y the relation given by D, if and only if t, where D(χ, W) comes to t for a χ and a W that have the values of X
    and of Y, and there are such. D has to be given as a function of its two arguments, and to regard their values only. -/
theorem holdsOf (k1 : ∀ χ, QThm S (sK χ χ)) (k2 : ∀ W, QThm S (sW W W)) (x1 : ∀ χ χ' W, QThm S (imp (sK χ χ') (iff (D χ W) (D χ' W))))
    (x2 : ∀ χ W W', QThm S (imp (sW W W') (iff (D χ W) (D χ W')))) (e1 : QThm S (ex g₁)) (e2 : QThm S (ex g₂)) (hr : Rep2 S D)
    (ht : ∀ χ W, QThm S (imp (g₁ χ) (imp (g₂ W) (iff (D χ W) t)))) :
    QThm S (iff (ex fun φ => QF.and (.all fun κ => .all fun W => iff (D κ W) (At φ (sK κ) (sW W))) (At φ g₁ g₂)) t) :=
  have a1 : QThm S (.all fun χ => sK χ χ) := q10_11 k1
  have a2 : QThm S (.all fun W => sW W W) := q10_11 k2
  have a3 : QThm S (.all fun χ => .all fun W => imp (g₁ χ) (imp (g₂ W) (iff (D χ W) t))) := q10_11 fun χ => q10_11 fun W => ht χ W
  have a4 : QThm S (.all fun χ => .all fun χ' => .all fun W => imp (sK χ χ') (iff (D χ W) (D χ' W))) :=
    q10_11 fun χ => q10_11 fun χ' => q10_11 fun W => x1 χ χ' W
  have a5 : QThm S (.all fun χ => .all fun W => .all fun W' => imp (sW W W') (iff (D χ W) (D χ W'))) :=
    q10_11 fun χ => q10_11 fun W => q10_11 fun W' => x2 χ W W'
  QThm.mp hr (QThm.mp (q10_11 fun φ => QThm.mp a3 (QThm.mp a2 (QThm.mp a1 (at_true D sK sW g₁ g₂ t φ))))
    (QThm.mp (q10_11 fun φ => QThm.mp e2 (QThm.mp e1 (QThm.mp a3 (at_given D g₁ g₂ t φ))))
      (QThm.mp (q10_11 fun φ => QThm.mp a5 (QThm.mp a4 (QThm.mp a2 (QThm.mp a1 (at_rel D sK sW φ))))) (at_iff _ _ _ _))))
end
section
variable {τ σ ρ ρ' : Ty} (el : V τ → V ρ → V ρ' → QF V) (M : V ρ → V ρ' → QF V)
/-- `holdsOf` for a D that says that χ, a relation with the values el(χ, x, y), has the values U(W, x, y): so A D Y says that A has the values
    M(x, y), if those are the values for Y. -/
theorem holdsRel (D : V τ → V σ → QF V) (U : V σ → V ρ → V ρ' → QF V) (sK : V τ → V τ → QF V) (sW : V σ → V σ → QF V) (g₂ : V σ → QF V)
    (hD : ∀ χ W, QThm S (iff (D χ W) (.all fun x => .all fun y => iff (el χ x y) (U W x y)))) (k1 : ∀ χ, QThm S (sK χ χ)) (k2 : ∀ W, QThm S (sW W W))
    (x1 : ∀ χ χ', QThm S (imp (sK χ χ') (.all fun x => .all fun y => iff (el χ x y) (el χ' x y))))
    (x2 : ∀ W W', QThm S (imp (sW W W') (.all fun x => .all fun y => iff (U W x y) (U W' x y))))
    (h2 : ∀ W, QThm S (imp (g₂ W) (.all fun x => .all fun y => iff (U W x y) (M x y)))) (e2 : QThm S (ex g₂)) (hr : Rep2 S D) (A : V τ) :
    QThm S (iff (ex fun φ => QF.and (.all fun κ => .all fun W => iff (D κ W) (At φ (sK κ) (sW W))) (At φ (sK A) g₂))
      (.all fun x => .all fun y => iff (el A x y) (M x y))) :=
  have l1 (s d d' : QF V) (c c' u : V ρ → V ρ' → QF V) : QThm S (imp (iff d (.all fun x => .all fun y => iff (c x y) (u x y)))
      (imp (iff d' (.all fun x => .all fun y => iff (c' x y) (u x y)))
        (imp (imp s (.all fun x => .all fun y => iff (c x y) (c' x y))) (imp s (iff d d'))))) := byLogic% 10000
  have l2 (s d d' : QF V) (c u u' : V ρ → V ρ' → QF V) : QThm S (imp (iff d (.all fun x => .all fun y => iff (c x y) (u x y)))
      (imp (iff d' (.all fun x => .all fun y => iff (c x y) (u' x y)))
        (imp (imp s (.all fun x => .all fun y => iff (u x y) (u' x y))) (imp s (iff d d'))))) := byLogic% 10000
  have l3 (s g d : QF V) (c c' u u' : V ρ → V ρ' → QF V) : QThm S (imp (iff d (.all fun x => .all fun y => iff (c' x y) (u x y)))
      (imp (imp s (.all fun x => .all fun y => iff (c x y) (c' x y))) (imp (imp g (.all fun x => .all fun y => iff (u x y) (u' x y)))
        (imp s (imp g (iff d (.all fun x => .all fun y => iff (c x y) (u' x y)))))))) := byLogic% 10000
  holdsOf D sK sW (sK A) g₂ _ k1 k2 (fun χ χ' W => QThm.mp (x1 χ χ') (QThm.mp (hD χ' W) (QThm.mp (hD χ W) (l1 _ _ _ _ _ _))))
    (fun χ W W' => QThm.mp (x2 W W') (QThm.mp (hD χ W') (QThm.mp (hD χ W) (l2 _ _ _ _ _ _)))) (QThm.mp (k1 A) (q10_24 (sK A) A)) e2 hr
    fun χ W => QThm.mp (h2 W) (QThm.mp (x1 A χ) (QThm.mp (hD χ W) (l3 _ _ _ _ _ _ _)))
/-- `[(ιA)(ΦA)] . G(ιA)(ΦA)`, where ΦA says that A has the values M(x, y), and there is such an A among those that A ranges over. -/
theorem descOf2 (Φ G : V τ → QF V) (E : V τ → V τ → QF V) (hΦ : ∀ κ, QThm S (iff (Φ κ) (.all fun x => .all fun y => iff (el κ x y) (M x y))))
    (hE : ∀ κ θ, QThm S (iff (E κ θ) (.all fun x => .all fun y => iff (el κ x y) (el θ x y))))
    (hr : QThm S (ex fun θ => .all fun x => .all fun y => iff (M x y) (el θ x y)))
    (hG : ∀ θ, QThm S (imp (.all fun x => .all fun y => iff (M x y) (el θ x y)) (G θ))) :
    QThm S (ex fun θ => QF.and (.all fun κ => iff (Φ κ) (E κ θ)) (G θ)) :=
  have k (p e : QF V) (c m t : V ρ → V ρ' → QF V) : QThm S (imp (iff p (.all fun x => .all fun y => iff (c x y) (m x y)))
      (imp (iff e (.all fun x => .all fun y => iff (c x y) (t x y))) (imp (.all fun x => .all fun y => iff (m x y) (t x y)) (iff p e)))) :=
    byLogic% 10000
  QThm.mp hr (q10_11_28 fun θ => qcomp (q10_11_21 fun κ => QThm.mp (hE κ θ) (QThm.mp (hΦ κ) (k _ _ _ _ _))) (hG θ))
end

/-! ### Classes of classes: D and ᗡ -/
section
variable {a : Ty}
/-- κ and χ have the same members. -/
abbrev SameMem (κ χ : V (Ty.pred1 (Ty.pred1 a))) : QF V := .all fun α => iff (clsApp κ (pf α)) (clsApp χ (pf α))
variable {σ : Ty} (D : V (Ty.pred1 (Ty.pred1 a)) → V σ → QF V) (U : V σ → V (Ty.pred1 a) → QF V) (M : V (Ty.pred1 a) → QF V) (sW : V σ → V σ → QF V)
  (g₂ : V σ → QF V)
/-- `holdsRel` for a class of classes: κ D Y says that the members of κ are those α for which M(α). -/
theorem holdsDom (hD : ∀ χ W, QThm S (iff (D χ W) (.all fun α => iff (clsApp χ (pf α)) (U W α)))) (k2 : ∀ W, QThm S (sW W W))
    (x2 : ∀ W W' α, QThm S (imp (sW W W') (iff (U W α) (U W' α)))) (h2 : ∀ W α, QThm S (imp (g₂ W) (iff (U W α) (M α)))) (e2 : QThm S (ex g₂))
    (hr : Rep2 S D) (κ : V (Ty.pred1 (Ty.pred1 a))) :
    QThm S (iff (ex fun φ => QF.and (.all fun κ => .all fun W => iff (D κ W) (At φ (SameMem κ) (sW W))) (At φ (SameMem κ) g₂))
      (.all fun α => iff (clsApp κ (pf α)) (M α))) :=
  have r (κ : V (Ty.pred1 (Ty.pred1 a))) : QThm S (SameMem κ κ) := q10_11 fun _ => iff_refl' _
  have l1 (d d' : QF V) (c c' u : V (Ty.pred1 a) → QF V) : QThm S (imp (iff d (.all fun α => iff (c α) (u α)))
      (imp (iff d' (.all fun α => iff (c' α) (u α))) (imp (.all fun α => iff (c α) (c' α)) (iff d d')))) := byLogic% 10000
  have l2 (s d d' : QF V) (c u u' : V (Ty.pred1 a) → QF V) : QThm S (imp (.all fun α => imp s (iff (u α) (u' α)))
      (imp (iff d (.all fun α => iff (c α) (u α))) (imp (iff d' (.all fun α => iff (c α) (u' α))) (imp s (iff d d'))))) := byLogic% 10000
  have l3 (g d : QF V) (c c' u u' : V (Ty.pred1 a) → QF V) : QThm S (imp (iff d (.all fun α => iff (c' α) (u α)))
      (imp (.all fun α => imp g (iff (u α) (u' α))) (imp (.all fun α => iff (c α) (c' α)) (imp g (iff d (.all fun α => iff (c α) (u' α))))))) :=
    byLogic% 10000
  holdsOf D (fun κ χ => SameMem κ χ) sW (SameMem κ) g₂ _ r k2 (fun χ χ' W => QThm.mp (hD χ' W) (QThm.mp (hD χ W) (l1 _ _ _ _ _)))
    (fun χ W W' => QThm.mp (hD χ W') (QThm.mp (hD χ W) (QThm.mp (q10_11 fun α => x2 W W' α) (l2 _ _ _ _ _ _))))
    (QThm.mp (r κ) (q10_24 (fun χ => SameMem κ χ) κ)) e2 hr
    fun χ W => QThm.mp (q10_11 fun α => h2 W α) (QThm.mp (hD χ W) (l3 _ _ _ _ _ _))
end
section
variable (hS : Presupposes .presupposed S)
include hS
theorem rep_clsApp (κ : V (Ty.pred1 (Ty.pred1 .ind))) : Rep1 S fun θ => clsApp κ (pf θ) := given% hS
theorem eq_letters (κ χ : V (Ty.pred1 (Ty.pred1 .ind))) : QThm S (iff (clsClsEq (clsApp κ) (clsApp χ)) (SameMem κ χ)) :=
  eqCC hS.low (ext_clsApp κ) (rep_clsApp hS κ)
/-- `[(ικ)(Φκ)] . G(ικ)(Φκ)`, where the members of (ικ)(Φκ) are the α for which M(α) -/
theorem descOf (Φ G : ((V .ind → QF V) → QF V) → QF V) (M : V (Ty.pred1 .ind) → QF V)
    (hΦ : ∀ κ : V (Ty.pred1 (Ty.pred1 .ind)), QThm S (iff (Φ (clsApp κ)) (.all fun α => iff (clsApp κ (pf α)) (M α))))
    (x : ∀ θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (M θ) (M χ)))) (hr : Rep1 S M)
    (hG : ∀ θ : V (Ty.pred1 (Ty.pred1 .ind)), QThm S (imp (.all fun α => iff (M α) (clsApp θ (pf α))) (G (clsApp θ)))) : QThm S (descClsCls Φ G) :=
  have k (p e : QF V) (c m t : V (Ty.pred1 .ind) → QF V) : QThm S (imp (iff p (.all fun α => iff (c α) (m α)))
      (imp (iff e (.all fun α => iff (c α) (t α))) (imp (.all fun α => iff (m α) (t α)) (iff p e)))) := byLogic% 10000
  QThm.mp (ex_clsApp x hr) (q10_11_28 fun θ => qcomp (q10_11_21 fun κ => QThm.mp (eq_letters hS κ θ) (QThm.mp (hΦ κ) (k _ _ _ _ _))) (hG θ))
omit hS in
/-- `κ = D‘W₀`, for a relation W₀ of classes to individuals or to classes whose values are N(α, y); el(W, α, y) are the values of an apparent W. -/
theorem holdsDomOf {σ ρ : Ty} (el : V σ → V (Ty.pred1 .ind) → V ρ → QF V) (D : V (Ty.pred1 (Ty.pred1 .ind)) → V σ → QF V) (sW : V σ → V σ → QF V)
    (g₂ : V σ → QF V) (w₀ N : V (Ty.pred1 .ind) → V ρ → QF V) (hD : ∀ χ W, QThm S (iff (D χ W) (.all fun α => iff (clsApp χ (pf α)) (ex fun y => el W α y))))
    (k2 : ∀ W, QThm S (sW W W)) (hs : ∀ W W', QThm S (imp (sW W W') (.all fun α => .all fun y => iff (el W α y) (el W' α y))))
    (hg : ∀ W, QThm S (imp (g₂ W) (.all fun α => .all fun y => iff (w₀ α y) (el W α y)))) (e : ∀ α y, QThm S (iff (w₀ α y) (N α y)))
    (e2 : QThm S (ex g₂)) (hr : Rep2 S D) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (iff (ex fun φ => QF.and (.all fun κ => .all fun W => iff (D κ W) (At φ (SameMem κ) (sW W))) (At φ (SameMem κ) g₂))
      (.all fun α => iff (clsApp κ (pf α)) (ex fun y => N α y))) :=
  have l (w w' : V (Ty.pred1 .ind) → V ρ → QF V) (α) : QThm S (imp (.all fun α => .all fun y => iff (w α y) (w' α y))
      (iff (ex fun y => w α y) (ex fun y => w' α y))) := byLogic% 10000
  have l' (w n w' : V (Ty.pred1 .ind) → V ρ → QF V) (α) : QThm S (imp (.all fun α => .all fun y => iff (w α y) (n α y))
      (imp (.all fun α => .all fun y => iff (w α y) (w' α y)) (iff (ex fun y => w' α y) (ex fun y => n α y)))) := byLogic% 10000
  holdsDom D (fun W α => ex fun y => el W α y) (fun α => ex fun y => N α y) sW g₂ hD k2 (fun W W' α => qsyl (hs W W') (l _ _ α))
    (fun W α => qsyl (hg W) (QThm.mp (q10_11 fun α => q10_11 fun y => e α y) (l' w₀ N _ α))) e2 hr κ
theorem domCI_holds {W₀ : (V .ind → QF V) → V .ind → QF V} {N : V (Ty.pred1 .ind) → V .ind → QF V} (e : ∀ α y, QThm S (iff (W₀ (pf α) y) (N α y)))
    (x : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (N θ y) (N χ y)))) (hr : Rep2 S N) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (iff (clsClsDescFunCI DomCI W₀ (clsApp κ)) (.all fun α => iff (clsApp κ (pf α)) (ex fun y => N α y))) :=
  have hD (χ : V (Ty.pred1 (Ty.pred1 .ind))) (W : V (Ty.pred2 (Ty.pred1 .ind) .ind)) :
      QThm S (iff (DomCI (clsApp χ) (relCIApp W)) (.all fun α => iff (clsApp χ (pf α)) (ex fun y => relCIApp W (pf α) y))) :=
    qiffTrans (eqCC hS.low (ext_clsApp χ) (rep_clsApp hS χ)) (iff_all' _ _ fun α => iff_right_congr (q10_11_281 fun y => holdsCIApp W α y))
  holdsDomOf (fun W α y => relCIApp W (pf α) y) _ _ _ (fun α y => W₀ (pf α) y) N hD (fun _ => q11_11 fun _ _ => iff_refl' _) (fun _ _ => QL.t2_08 _)
    (fun _ => QL.t2_08 _) e (ex_relCIApp (fun y θ χ => ext_of (e θ y) (e χ y) (x y θ χ)) (rep2_congr _ _ e hr)) (rep2_congr _ _ hD (given% hS)) κ
variable {W₀ : (V .ind → QF V) → (V .ind → QF V) → QF V} {N : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V} (e : ∀ α β, QThm S (iff (W₀ (pf α) (pf β)) (N α β)))
  (x1 : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (N θ y) (N χ y)))) (x2 : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (N y θ) (N y χ))))
  (hr : Rep2 S N)
include e x1 x2 hr
theorem domCC_holds (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (iff (clsClsDescFunCC DomCC W₀ (clsApp κ)) (.all fun α => iff (clsApp κ (pf α)) (ex fun β => N α β))) :=
  have hD (χ : V (Ty.pred1 (Ty.pred1 .ind))) (W : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) :
      QThm S (iff (DomCC (clsApp χ) (relCCApp W)) (.all fun α => iff (clsApp χ (pf α)) (ex fun β => relCCApp W (pf α) (pf β)))) :=
    qiffTrans (eqCC hS.low (ext_clsApp χ) (rep_clsApp hS χ)) (iff_all' _ _ fun α => iff_right_congr (q10_11_281 fun β => holdsCCApp W α β))
  holdsDomOf (fun W α β => relCCApp W (pf α) (pf β)) _ _ _ (fun α β => W₀ (pf α) (pf β)) N hD (fun _ => q11_11 fun _ _ => iff_refl' _)
    (fun _ _ => QL.t2_08 _) (fun _ => QL.t2_08 _) e
    (ex_relCCApp (fun y θ χ => ext_of (e θ y) (e χ y) (x1 y θ χ)) (fun y θ χ => ext_of (e y θ) (e y χ) (x2 y θ χ)) (rep2_congr _ _ e hr))
    (rep2_congr _ _ hD (given% hS)) κ
/-- `κ = ᗡ‘W₀` -/
theorem cdomCC_holds (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (iff (clsClsDescFunCC ConvDomCC W₀ (clsApp κ)) (.all fun β => iff (clsApp κ (pf β)) (ex fun α => N α β))) :=
  have hD (χ : V (Ty.pred1 (Ty.pred1 .ind))) (W : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) :
      QThm S (iff (ConvDomCC (clsApp χ) (relCCApp W)) (.all fun β => iff (clsApp χ (pf β)) (ex fun α => relCCApp W (pf α) (pf β)))) :=
    qiffTrans (eqCC hS.low (ext_clsApp χ) (rep_clsApp hS χ)) (iff_all' _ _ fun β => iff_right_congr (q10_11_281 fun α => holdsCCApp W α β))
  have l (w w' : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun α => .all fun β => iff (w α β) (w' α β))
      (.all fun β => .all fun α => iff (w α β) (w' α β))) := byLogic% 1000
  holdsDomOf (fun W β α => relCCApp W (pf α) (pf β)) _ _ _ (fun β α => W₀ (pf α) (pf β)) (fun β α => N α β) hD (fun _ => q11_11 fun _ _ => iff_refl' _)
    (fun _ _ => l _ _) (fun _ => l _ _) (fun β α => e α β)
    (ex_relCCApp (fun y θ χ => ext_of (e θ y) (e χ y) (x1 y θ χ)) (fun y θ χ => ext_of (e y θ) (e y χ) (x2 y θ χ)) (rep2_congr _ _ e hr))
    (rep2_congr _ _ hD (given% hS)) κ
end

/-! ### Relations: sg and gs -/
/-- The description of sg‘R and of gs‘R, for a relation R that is given: `side W x z` is xWz for the one and zWx for the other, w W its values,
    and N those for R. G holds of (ιA)(A = R⃗) if it holds of each relation A of a class α to z that is `x ∈ α . ≡ₓ . N(x, z)`. -/
theorem arrow_desc (hS : Presupposes .presupposed S) (side : (V .ind → V .ind → QF V) → V .ind → V .ind → QF V) (w : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V)
    (N : V .ind → V .ind → QF V) (hw : ∀ W x z, QThm S (iff (side (pf2 W) x z) (w W x z))) {R : V .ind → V .ind → QF V} (hR : Rep2 S R)
    (x2 : ∀ W W', QThm S (imp (fiff2 (pf2 W') (pf2 W)) (.all fun x => .all fun z => iff (w W x z) (w W' x z))))
    (h2 : ∀ W, QThm S (imp (fiff2 (pf2 W) R) (.all fun x => .all fun z => iff (w W x z) (N x z))))
    (hr : Rep2 S fun (χ : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (W : V (Ty.pred2 .ind .ind)) =>
      .all fun α : V (Ty.pred1 .ind) => .all fun z => iff (relCIApp χ (pf α) z) (Sec (w W) α z))
    (hs : Rep2 S fun (α : V (Ty.pred1 .ind)) z => Sec N α z) (G : ((V .ind → QF V) → V .ind → QF V) → QF V)
    (hG : ∀ θ : V (Ty.pred2 (Ty.pred1 .ind) .ind),
      QThm S (imp (.all fun α : V (Ty.pred1 .ind) => .all fun z => iff (Sec N α z) (relCIApp θ (pf α) z)) (G (relCIApp θ)))) :
    QThm S (descCI (fun A => relARHolds A (fun A R => relCIEq A fun α z => clsEq α fun x => side R x z) R) G) :=
  have ra (χ : V (Ty.pred2 (Ty.pred1 .ind) .ind)) : Rep2 S fun θ y => relCIApp χ (pf θ) y := given% hS
  have sec (N N' : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun z => iff (N x z) (N' x z))
      (.all fun α => .all fun z => iff (Sec N α z) (Sec N' α z))) := byLogic% 10000
  have hD (χ : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (W : V (Ty.pred2 .ind .ind)) :
      QThm S (iff (relCIEq (relCIApp χ) fun α z => clsEq α fun x => side (pf2 W) x z) (.all fun α => .all fun z => iff (relCIApp χ (pf α) z) (Sec (w W) α z))) :=
    qiffTrans (eqCI hS.low (ext_relCIApp χ) (ra χ)) (iff_all' _ _ fun α => iff_all' _ _ fun z => iff_right_congr (sec_iff (hw W) hS.low α z))
  descOf2 (fun χ α z => relCIApp χ (pf α) z) (fun α z => Sec N α z) _ (fun θ => G (relCIApp θ)) (fun κ θ => relCIEq (relCIApp κ) (relCIApp θ))
    (holdsRel (fun χ α z => relCIApp χ (pf α) z) (fun α z => Sec N α z) (fun χ W => relCIEq (relCIApp χ) fun α z => clsEq α fun x => side (pf2 W) x z)
      (fun W α z => Sec (w W) α z) (fun χ χ' => .all fun α => .all fun y => iff (relCIApp χ (pf α) y) (relCIApp χ' (pf α) y))
      (fun W W' => fiff2 (pf2 W') (pf2 W)) (fun W => fiff2 (pf2 W) R) hD (fun _ => q11_11 fun _ _ => iff_refl' _) (fun _ => q11_11 fun _ _ => iff_refl' _)
      (fun _ _ => QL.t2_08 _) (fun W W' => qsyl (x2 W W') (sec _ _)) (fun W => qsyl (h2 W) (sec _ _))
      (QThm.mp hR (q10_11_28 fun _ => qiffMp (qfiff2Symm _ _))) (rep2_congr _ _ hD hr))
    (fun κ _ => eqCI hS.low (ext_relCIApp κ) (ra κ)) (ex_relCIApp (fun y θ χ => ext_sec N y θ χ) hs) hG

/-! ## The propositions

  The letters stand for predicative functions of individuals, or of classes of them. Where the hypothesis is `Presupposes .individuals`, apparent
  variables for individuals are enough. -/
/-- `α = R‘‘β` is given as a function of α and β: its apparent variables are individuals. -/
theorem rep_img {w : Apparent} (hS : Presupposes w S) (R : V (Ty.pred2 .ind .ind)) : Rep2 S fun (α β : V (Ty.pred1 .ind)) => Img (letter R) α β :=
  given% hS.individuals
section
variable (hS : Presupposes .individuals S)
include hS
omit hS in
theorem prod_values (P Q : V (Ty.pred2 .ind .ind)) (x z : V .ind) :
    QThm S (iff ((pf2 P ❘ pf2 Q) x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z))) :=
  q10_11_281 fun y => qandIffCongr (holds_letter P x y) (holds_letter Q y z)
/-- ✱37·341 `(Cnv‘(P | Q))_∈ = Q̆_∈ | P̆_∈` -/
theorem pred_37_341 (P Q : V (Ty.pred2 .ind .ind)) :
    QThm S (descRel (Cnv ʻ (pf2 P ❘ pf2 Q)) fun T => relCCEq T₍∈₎ ((pf2 Q)̆₍∈₎ ❘ (pf2 P)̆₍∈₎)) :=
  let p (z y : V .ind) : QF V := .app2 Q y z
  let q (y x : V .ind) : QF V := .app2 P x y
  let N (z x : V .ind) : QF V := ex fun y => QF.and (p z y) (q y x)
  have hN := prod_values P Q
  have l (r w : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun z => iff (r x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z)))
      (imp (fiff2 w r) (.all fun z => .all fun x => iff (w x z) (N z x)))) := byLogic% 10000
  have l' (w w' : V .ind → V .ind → QF V) : QThm S (imp (fiff2 w' w) (.all fun z => .all fun x => iff (w x z) (w' x z))) := byLogic% 10000
  have hD (χ W : V (Ty.pred2 .ind .ind)) : QThm S (iff (Cnv (pf2 χ) (pf2 W)) (.all fun x => .all fun y => iff (.app2 χ x y) (.app2 W y x))) :=
    iff_all' _ _ fun x => iff_all' _ _ fun y => qiffIffCongr (holds_letter χ x y) (holds_letter W y x)
  descOf2 (fun χ x y => .app2 χ x y) N _ (fun θ => relCCEq (pf2 θ)₍∈₎ ((pf2 Q)̆₍∈₎ ❘ (pf2 P)̆₍∈₎)) (fun κ θ => relEq (pf2 κ) (pf2 θ))
    (holdsRel (fun χ x y => .app2 χ x y) N (fun χ W => Cnv (pf2 χ) (pf2 W)) (fun W x y => .app2 W y x) (fun χ χ' => fiff2 (pf2 χ') (pf2 χ))
      (fun W W' => fiff2 (pf2 W') (pf2 W)) (fun W => fiff2 (pf2 W) (pf2 P ❘ pf2 Q)) hD (fun _ => q11_11 fun _ _ => iff_refl' _)
      (fun _ => q11_11 fun _ _ => iff_refl' _) (fun _ _ => qiffMp (qfiff2Symm _ _)) (fun _ _ => l' _ _) (fun _ => QThm.mp (q11_11 hN) (l _ _))
      (QThm.mp (rep2_congr _ _ hN (given% hS)) (q10_11_28 fun _ => qiffMp (qfiff2Symm _ _))) (rep2_congr _ _ hD (given% hS)))
    (fun κ θ => relEq_rep hS.low (pf2 κ) (pf2 θ) (rep2_var κ)) (given% hS : Rep2 S fun z x => ex fun y => QF.and (p z y) (q y x)) fun θ =>
      have e := eps_iff (holds_letter θ) hS.low
      have h := eqRelCC (Ψ := (pf2 θ)₍∈₎) (Χ := (pf2 Q)̆₍∈₎ ❘ (pf2 P)̆₍∈₎) hS.low (fun y η χ => ext_of (e η y) (e χ y) (ext_imgL _ y η χ))
        (fun y η χ => ext_of (e y η) (e y χ) (ext_imgR _ y η χ)) (rep2_congr _ _ e (rep_img hS θ))
      have hP := holds_eps (holds_conv hS.low P) hS.low (given% hS)
      have hQ := holds_eps (holds_conv hS.low Q) hS.low (given% hS)
      have k (t : V .ind → V .ind → QF V) (α γ : V (Ty.pred1 .ind)) : QThm S (imp (ex fun β : V (Ty.pred1 .ind) =>
          .all fun y => iff (ex fun z => QF.and (.app1 γ z) (q y z)) (.app1 β y))
          (imp (.all fun z => .all fun x => iff (N z x) (t z x)) (iff (Img t α γ) (ex fun β => QF.and (Img p α β) (Img q β γ))))) := byLogic% 100000
      qsyl (q10_11_21 fun α : V (Ty.pred1 .ind) => q10_11_21 fun γ : V (Ty.pred1 .ind) =>
          QThm.mp (given% hS : Rep1 S fun y : V .ind => ex fun z : V .ind => QF.and (.app1 γ z) (q y z)) (k (letter θ) α γ))
        (qiffMpr (qiffTrans h (iff_all' _ _ fun α => iff_all' _ _ fun γ => qiffIffCongr (e α γ) (q10_11_281 fun β => qandIffCongr (hQ α β) (hP β γ)))))
omit hS in
/-- ✱37·67 `z ∈ γ . ⊃_z . E!R‘S‘z : ⊃ . R‘‘S‘‘γ = x̂{(∃z) . z ∈ γ . x = R‘S‘z}`, where functions of individuals may have apparent individuals -/
theorem individuals_37_67 (hS : ForIndividuals S) (R T : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (fimp (fun z => z ∈ pf γ) fun z => exists1 (pf2 R ʻ pf2 T ʻ z))
      (clsEq (pf2 R ʻʻ pf2 T ʻʻ pf γ) fun x => ex fun z => QF.and (z ∈ pf γ) (desc (pf2 R ʻ pf2 T ʻ z) fun u => ident x u))) :=
  let F (z x : V .ind) : QF V := ex fun w => QF.and (.all fun u => iff (.app2 T u z) (ident u w)) (.app2 R x w)
  have hA (x) := img_img (R := R) (T := T) (γ := γ) (given% hS) x
  have hB (x : V .ind) : QThm S (iff (ex fun z => QF.and (z ∈ pf γ) (desc (pf2 R ʻ pf2 T ʻ z) fun u => ident x u))
      (ex fun z => QF.and (.app1 γ z) (ex fun u => QF.and (.all fun x' => iff (F z x') (ident x' u)) (ident x u)))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z)
      (q10_11_281 fun _ => qandIffCongr (iff_all' _ _ fun x' => qiffIffCongr (desc_desc R T z x') (iff_refl' _)) (iff_refl' _))
  have hH : QThm S (iff (fimp (fun z => z ∈ pf γ) fun z => exists1 (pf2 R ʻ pf2 T ʻ z))
      (.all fun z => imp (.app1 γ z) (ex fun b => .all fun x => iff (F z x) (ident x b)))) :=
    iff_all' _ _ fun z => qimpIffCongr (spared_20_3 γ z) (q10_11_281 fun _ => iff_all' _ _ fun x => qiffIffCongr (desc_desc R T z x) (iff_refl' _))
  have k (E : V .ind → V .ind → QF V) (x : V .ind) : QThm S (imp (Laws E)
      (imp (.all fun z => imp (.app1 γ z) (ex fun b => .all fun x => iff (ex fun w => QF.and (.all fun u => iff (.app2 T u z) (E u w)) (.app2 R x w)) (E x b)))
        (iff (ex fun y => QF.and (ex fun z => QF.and (.app1 γ z) (.app2 T y z)) (.app2 R x y))
          (ex fun z => QF.and (.app1 γ z) (ex fun u => QF.and (.all fun x' =>
            iff (ex fun w => QF.and (.all fun u => iff (.app2 T u z) (E u w)) (.app2 R x' w)) (E x' u)) (E x u)))))) := byLogic% 100000
  qsyl (qiffMp hH) (qsyl (q10_11_21 fun x => qsyl (QThm.mp (ident_laws hS.low) (k _ x)) (qiffMpr (qiffIffCongr (hA x) (hB x))))
    (qiffMpr (clsEq_rep hS.low _ _ (rep1_congr _ _ hA (given% hS)))))
theorem pred_37_67 (R T : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (fimp (fun z => z ∈ pf γ) fun z => exists1 (pf2 R ʻ pf2 T ʻ z))
      (clsEq (pf2 R ʻʻ pf2 T ʻʻ pf γ) fun x => ex fun z => QF.and (z ∈ pf γ) (desc (pf2 R ʻ pf2 T ʻ z) fun u => ident x u))) := individuals_37_67 hS.forIndividuals R T γ
omit hS in
/-- ✱37·68 `z ∈ γ . ⊃_z . P‘Q‘z = R‘z : ⊃ . P‘‘Q‘‘γ = R‘‘γ`, where functions of individuals may have apparent individuals -/
theorem individuals_37_68 (hS : ForIndividuals S) (P Q R : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (fimp (fun z => z ∈ pf γ) fun z => desc2 (pf2 P ʻ pf2 Q ʻ z) (pf2 R ʻ z) fun u v => ident u v)
      (clsEq (pf2 P ʻʻ pf2 Q ʻʻ pf γ) (pf2 R ʻʻ pf γ))) :=
  have hA (x) := img_img (R := P) (T := Q) (γ := γ) (given% hS) x
  have hB (x : V .ind) : QThm S (iff ((pf2 R ʻʻ pf γ) x) (ex fun z => QF.and (.app1 γ z) (.app2 R x z))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holds_letter R x z)
  have hH : QThm S (iff (fimp (fun z => z ∈ pf γ) fun z => desc2 (pf2 P ʻ pf2 Q ʻ z) (pf2 R ʻ z) fun u v => ident u v)
      (.all fun z => imp (.app1 γ z) (ex fun u => QF.and
        (.all fun x => iff (ex fun w => QF.and (.all fun u => iff (.app2 Q u z) (ident u w)) (.app2 P x w)) (ident x u))
        (ex fun v => QF.and (.all fun x => iff (.app2 R x z) (ident x v)) (ident u v))))) :=
    iff_all' _ _ fun z => qimpIffCongr (spared_20_3 γ z) (q10_11_281 fun _ => qandIffCongr
      (iff_all' _ _ fun x => qiffIffCongr (desc_desc P Q z x) (iff_refl' _))
      (q10_11_281 fun _ => qandIffCongr (iff_all' _ _ fun x => qiffIffCongr (holds_letter R x z) (iff_refl' _)) (iff_refl' _)))
  have k (E : V .ind → V .ind → QF V) (x : V .ind) : QThm S (imp (Laws E)
      (imp (.all fun z => imp (.app1 γ z) (ex fun u => QF.and
          (.all fun x => iff (ex fun w => QF.and (.all fun u => iff (.app2 Q u z) (E u w)) (.app2 P x w)) (E x u))
          (ex fun v => QF.and (.all fun x => iff (.app2 R x z) (E x v)) (E u v))))
        (iff (ex fun y => QF.and (ex fun z => QF.and (.app1 γ z) (.app2 Q y z)) (.app2 P x y)) (ex fun z => QF.and (.app1 γ z) (.app2 R x z))))) :=
    byLogic% 100000
  qsyl (qiffMp hH) (qsyl (q10_11_21 fun x => qsyl (QThm.mp (ident_laws hS.low) (k _ x)) (qiffMpr (qiffIffCongr (hA x) (hB x))))
    (qiffMpr (clsEq_rep hS.low _ _ (rep1_congr _ _ hA (given% hS)))))
theorem pred_37_68 (P Q R : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (fimp (fun z => z ∈ pf γ) fun z => desc2 (pf2 P ʻ pf2 Q ʻ z) (pf2 R ʻ z) fun u v => ident u v)
      (clsEq (pf2 P ʻʻ pf2 Q ʻʻ pf γ) (pf2 R ʻʻ pf γ))) := individuals_37_68 hS.forIndividuals P Q R γ
/-- ✱37·72 `R = P | Q . ⊃ . R⃗‘‘γ = P‘‘‘Q⃗‘‘γ` -/
theorem pred_37_72 (R P Q : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (relEq (pf2 R) (pf2 P ❘ pf2 Q)) (clsClsEq ((pf2 R)⃗ ʻʻ pf γ) (pf2 P ʻʻʻ ((pf2 Q)⃗ ʻʻ pf γ)))) :=
  have h1 := qiffTrans (relEq_rep hS.low (pf2 R) (pf2 P ❘ pf2 Q) (rep2_var R))
    (iff_all' _ _ fun x => iff_all' _ _ fun z => iff_right_congr (prod_values P Q x z))
  have e (θ) := img_sec (holds_letter R) hS.low (given% hS) γ θ
  have h2 := qiffTrans (eqCC (Χ := pf2 P ʻʻʻ ((pf2 Q)⃗ ʻʻ pf γ)) hS.low (fun θ χ => ext_of (e θ) (e χ) (ext_secs _ γ θ χ)) (rep1_congr _ _ e (given% hS)))
    (iff_all' _ _ fun θ => qiffIffCongr (e θ)
      (imgEps_iff (holds_letter P) hS.low (given% hS) (mem_sec (holds_letter Q) hS.low (given% hS) γ (given% hS)) θ))
  qsyl (qiffMp h1) (qsyl (sec_prod (letter P) (letter Q) (letter R) (fun _ => given% hS) γ) (qiffMpr h2))
/-- ✱37·721 `R = P | Q . ⊃ . R⃖‘‘γ = Q̆‘‘‘P⃖‘‘γ` -/
theorem pred_37_721 (R P Q : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (relEq (pf2 R) (pf2 P ❘ pf2 Q)) (clsClsEq ((pf2 R)⃖ ʻʻ pf γ) ((pf2 Q)̆ ʻʻʻ ((pf2 P)⃖ ʻʻ pf γ)))) :=
  have h1 := qiffTrans (relEq_rep hS.low (pf2 R) (pf2 P ❘ pf2 Q) (rep2_var R))
    (iff_all' _ _ fun x => iff_all' _ _ fun z => iff_right_congr (prod_values P Q x z))
  have h3 (r p q : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun z => iff (r x z) (ex fun y => QF.and (p x y) (q y z)))
      (.all fun z => .all fun x => iff (r x z) (ex fun y => QF.and (q y z) (p x y)))) := byLogic% 1000
  have e (θ) := img_sec (N := fun y x => .app2 R x y) (fun y x => holds_letter R x y) hS.low (given% hS) γ θ
  have h2 := qiffTrans (eqCC (Χ := (pf2 Q)̆ ʻʻʻ ((pf2 P)⃖ ʻʻ pf γ)) hS.low (fun θ χ => ext_of (e θ) (e χ) (ext_secs _ γ θ χ)) (rep1_congr _ _ e (given% hS)))
    (iff_all' _ _ fun θ => qiffIffCongr (e θ) (imgEps_iff (holds_conv hS.low Q) hS.low (given% hS)
      (mem_sec (N := fun y x => .app2 P x y) (fun y x => holds_letter P x y) hS.low (given% hS) γ (given% hS)) θ))
  qsyl (qiffMp h1) (qsyl (h3 _ _ _)
    (qsyl (sec_prod (fun z y => .app2 Q y z) (fun y x => .app2 P x y) (fun z x => .app2 R x z) (fun _ => given% hS) γ) (qiffMpr h2)))
end
section
variable (hS : Presupposes .presupposed S)
include hS
/-- ✱37·103 `α ∈ R‘‘‘κ . ≡ . (∃β) . β ∈ κ . α = R‘‘β . ≡ . α ∈ R_∈‘‘κ` -/
theorem pred_37_103 (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (QF.and (iff (pf α ∈ pf2 R ʻʻʻ clsApp κ) (clsEx fun β => QF.and (β ∈ clsApp κ) (clsEq (pf α) (pf2 R ʻʻ β))))
      (iff (clsEx fun β => QF.and (β ∈ clsApp κ) (clsEq (pf α) (pf2 R ʻʻ β))) (pf α ∈ (pf2 R)₍∈₎ ʻʻ clsApp κ))) :=
  have h1 := mem_imgEps (holds_letter R) hS.low (rep_img hS R) (memApp κ) (given% hS) α
  have h2 : QThm S (iff (clsEx fun β => QF.and (β ∈ clsApp κ) (clsEq (pf α) (pf2 R ʻʻ β))) (ex fun β => QF.and (clsApp κ (pf β)) (Img (letter R) α β))) :=
    q10_11_281 fun β => qandIffCongr (memApp κ β) (eps_iff (holds_letter R) hS.low α β)
  qandI (qiffTrans h1 (qiffSymm h2)) (qiffTrans h2 (qiffSymm h1))
/-- ✱37·23 `D‘R_∈ = α̂{(∃β) . α = R‘‘β}` -/
theorem pred_37_23 (R : V (Ty.pred2 .ind .ind)) :
    QThm S (descClsCls (clsClsDescFunCC DomCC (pf2 R)₍∈₎) fun κ => clsClsEq κ fun α => clsEx fun β => clsEq α (pf2 R ʻʻ β)) :=
  have e := eps_iff (holds_letter R) hS.low
  descOf hS _ (fun κ => clsClsEq κ fun α => clsEx fun β => clsEq α (pf2 R ʻʻ β)) (fun α => ex fun β => Img (letter R) α β)
    (domCC_holds hS (W₀ := (pf2 R)₍∈₎) e (ext_imgL _) (ext_imgR _) (rep_img hS R)) (fun θ χ => qsyl (q10_11_21 fun y => ext_imgL _ y θ χ) (q10_281 _ _))
    (given% hS) fun θ => qsyl (flip_iff _ _) (qiffMpr (qiffTrans (eqCC hS.low (ext_clsApp θ) (rep_clsApp hS θ))
      (iff_all' _ _ fun α => iff_right_congr (q10_11_281 fun β => e α β))))
/-- ✱37·231 `ᗡ‘R_∈ = Cls` -/
theorem pred_37_231 (R : V (Ty.pred2 .ind .ind)) : QThm S (descClsCls (clsClsDescFunCC ConvDomCC (pf2 R)₍∈₎) fun κ => clsClsEq κ Cls) :=
  have e := eps_iff (holds_letter R) hS.low
  descOf hS _ (fun κ => clsClsEq κ Cls) (fun β => ex fun α => Img (letter R) α β)
    (cdomCC_holds hS (W₀ := (pf2 R)₍∈₎) e (ext_imgL _) (ext_imgR _) (rep_img hS R)) (fun θ χ => qsyl (q10_11_21 fun y => ext_imgR _ y θ χ) (q10_281 _ _))
    (given% hS) fun θ =>
      have all (β : V (Ty.pred1 .ind)) : QThm S (ex fun α => Img (letter R) α β) :=
        QThm.mp (given% hS : Rep1 S fun x : V .ind => ex fun y : V .ind => QF.and (.app1 β y) (letter R x y)) (q10_11_28 fun _ => flip_iff _ _)
      have cl (β : V (Ty.pred1 .ind)) : QThm S (Cls (pf β)) := QThm.mp (spared_20_2 β) (q10_24 (fun φ => clsEq (pf β) (pf φ)) β)
      have l (c m k : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all m) (imp (.all k) (imp (.all fun α => iff (m α) (c α)) (.all fun α => iff (c α) (k α))))) :=
        byLogic% 10000
      qsyl (QThm.mp (q10_11 cl) (QThm.mp (q10_11 all) (l _ _ _))) (qiffMpr (eqCC hS.low (ext_clsApp θ) (rep_clsApp hS θ)))
/-- ✱37·24 `α ∈ D‘R_∈ . ⊃ . α ⊂ D‘R` -/
theorem pred_37_24 (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) :
    QThm S (imp (descClsCls (clsClsDescFunCC DomCC (pf2 R)₍∈₎) fun κ => pf α ∈ κ) (descCls (𝐃 ʻ pf2 R) fun γ => pf α ⊂ γ)) :=
  let M (α : V (Ty.pred1 .ind)) : QF V := ex fun β => Img (letter R) α β
  have hΦ := domCC_holds hS (W₀ := (pf2 R)₍∈₎) (eps_iff (holds_letter R) hS.low) (ext_imgL _) (ext_imgR _) (rep_img hS R)
  -- α ∈ D‘R_∈ comes to (∃β) . α = R‘‘β
  have l (Φ m : V (Ty.pred1 (Ty.pred1 .ind)) → QF V) (E : V (Ty.pred1 (Ty.pred1 .ind)) → V (Ty.pred1 (Ty.pred1 .ind)) → QF V) (M : V (Ty.pred1 .ind) → QF V)
      (θ : V (Ty.pred1 (Ty.pred1 .ind))) : QThm S (imp (iff (Φ θ) (.all fun α => iff (clsApp θ (pf α)) (M α))) (imp (iff (E θ θ) (SameMem θ θ))
        (imp (iff (m θ) (clsApp θ (pf α))) (imp (QF.and (.all fun κ => iff (Φ κ) (E κ θ)) (m θ)) (M α))))) := byLogic% 10000
  have h1 : QThm S (imp (descClsCls (clsClsDescFunCC DomCC (pf2 R)₍∈₎) fun κ => pf α ∈ κ) (M α)) :=
    QThm.mp (q10_11 fun θ => QThm.mp (memApp θ α) (QThm.mp (eq_letters hS θ θ) (QThm.mp (hΦ θ)
      (l (fun κ => clsClsDescFunCC DomCC (pf2 R)₍∈₎ (clsApp κ)) (fun κ => pf α ∈ clsApp κ) (fun κ θ => clsClsEq (clsApp κ) (clsApp θ)) M θ))))
      (qiffMp (q10_23 _ _))
  -- D‘R is x̂(∃y) . xRy
  have h2 : QThm S (descCls (𝐃 ʻ pf2 R) fun γ => clsEq γ fun x => ex fun y => relHolds x (pf2 R) y) := (sparedMore% q33_11 pred) hS.individuals R
  have h3 (γ : V (Ty.pred1 .ind)) : QThm S (iff (clsEq (pf γ) fun x => ex fun y => relHolds x (pf2 R) y)
      (.all fun x => iff (.app1 γ x) (ex fun y => .app2 R x y))) :=
    qiffTrans (clsEq_rep hS.low (pf γ) _ (rep1_var γ)) (iff_all' _ _ fun x => iff_right_congr (q10_11_281 fun y => holds_letter R x y))
  have h4 (γ : V (Ty.pred1 .ind)) : QThm S (iff (pf α ⊂ pf γ) (.all fun x => imp (.app1 α x) (.app1 γ x))) :=
    iff_all' _ _ fun x => qimpIffCongr (spared_20_3 α x) (spared_20_3 γ x)
  have k (γ : V (Ty.pred1 .ind)) (A c d : QF V) : QThm S (imp (iff c (.all fun x => iff (.app1 γ x) (ex fun y => .app2 R x y)))
      (imp (iff d (.all fun x => imp (.app1 α x) (.app1 γ x))) (imp (M α) (imp (QF.and A c) (QF.and A d))))) := byLogic% 10000
  have h5 (H : QF V) (A c d : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun γ => imp H (imp (QF.and (A γ) (c γ)) (QF.and (A γ) (d γ))))
      (imp (ex fun γ => QF.and (A γ) (c γ)) (imp H (ex fun γ => QF.and (A γ) (d γ))))) := byLogic% 10000
  qsyl h1 (QThm.mp h2 (QThm.mp (q10_11 fun γ => QThm.mp (h4 γ) (QThm.mp (h3 γ) (k γ (.all fun χ => iff ((𝐃 ʻ pf2 R) (pf χ)) (clsEq (pf χ) (pf γ))) _ _)))
    (h5 _ _ _ _)))
/-- ✱37·31 `sg‘(P | Q) = P_∈ | Q⃗` -/
theorem pred_37_31 (P Q : V (Ty.pred2 .ind .ind)) : QThm S (descCI (sg ʻ (pf2 P ❘ pf2 Q)) fun T => relCIEq T ((pf2 P)₍∈₎ ❘ (pf2 Q)⃗)) :=
  let N (x z : V .ind) : QF V := ex fun y => QF.and (.app2 P x y) (.app2 Q y z)
  have hN := prod_values P Q
  have l (r n w : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun z => iff (r x z) (n x z))
      (imp (fiff2 w r) (.all fun x => .all fun z => iff (w x z) (n x z)))) := byLogic% 1000
  arrow_desc hS (fun R x z => relHolds x R z) (fun W x z => .app2 W x z) N (fun W x z => holds_letter W x z) (rep2_congr _ _ hN (given% hS))
    (fun _ _ => qiffMp (qfiff2Symm _ _)) (fun _ => QThm.mp (q11_11 hN) (l _ _ _)) (given% hS) (given% hS) (fun T => relCIEq T ((pf2 P)₍∈₎ ❘ (pf2 Q)⃗)) fun θ =>
      have h (α : V (Ty.pred1 .ind)) (z : V .ind) : QThm S (iff (((pf2 P)₍∈₎ ❘ (pf2 Q)⃗) (pf α) z) (Sec N α z)) :=
        qiffTrans (q10_11_281 fun β => qandIffCongr (holds_eps (holds_letter P) hS.low (rep_img hS P) α β) (holds_sec (holds_letter Q) hS.low (given% hS) β z))
          (qiffSymm (sec_img (letter P) (letter Q) (fun _ => given% hS) α z))
      qsyl (flip_iff2 _ _) (qiffMpr (qiffTrans (eqCI hS.low (ext_relCIApp θ) (given% hS)) (iff_all' _ _ fun α => iff_all' _ _ fun z => iff_right_congr (h α z))))
/-- ✱37·311 `gs‘(P | Q) = Q̆_∈ | P⃖` -/
theorem pred_37_311 (P Q : V (Ty.pred2 .ind .ind)) : QThm S (descCI (gs ʻ (pf2 P ❘ pf2 Q)) fun T => relCIEq T ((pf2 Q)̆₍∈₎ ❘ (pf2 P)⃖)) :=
  let p (z y : V .ind) : QF V := .app2 Q y z
  let q (y x : V .ind) : QF V := .app2 P x y
  let N (z x : V .ind) : QF V := ex fun y => QF.and (p z y) (q y x)
  have hN := prod_values P Q
  have l (r w : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun z => iff (r x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z)))
      (imp (fiff2 w r) (.all fun z => .all fun x => iff (w x z) (N z x)))) := byLogic% 10000
  have l' (w w' : V .ind → V .ind → QF V) : QThm S (imp (fiff2 w' w) (.all fun z => .all fun x => iff (w x z) (w' x z))) := byLogic% 10000
  arrow_desc hS (fun R z x => relHolds x R z) (fun W z x => .app2 W x z) N (fun W z x => holds_letter W x z) (rep2_congr _ _ hN (given% hS))
    (fun _ _ => l' _ _) (fun _ => QThm.mp (q11_11 hN) (l _ _)) (given% hS) (given% hS) (fun T => relCIEq T ((pf2 Q)̆₍∈₎ ❘ (pf2 P)⃖)) fun θ =>
      have h (α : V (Ty.pred1 .ind)) (z : V .ind) : QThm S (iff (((pf2 Q)̆₍∈₎ ❘ (pf2 P)⃖) (pf α) z) (Sec N α z)) :=
        qiffTrans (q10_11_281 fun β => qandIffCongr (holds_eps (holds_conv hS.low Q) hS.low (given% hS) α β)
          (holds_sec (N := q) (fun y x => holds_letter P x y) hS.low (given% hS) β z)) (qiffSymm (sec_img p q (fun _ => given% hS) α z))
      qsyl (flip_iff2 _ _) (qiffMpr (qiffTrans (eqCI hS.low (ext_relCIApp θ) (given% hS)) (iff_all' _ _ fun α => iff_all' _ _ fun z => iff_right_congr (h α z))))
omit hS in
/-- Under a hypothesis that q, the relation of a class to β, holds of the class R‘‘β and of no other, q(χ) is χ = R‘‘β. -/
theorem desc_img_eq (R : V (Ty.pred2 .ind .ind)) (q : V (Ty.pred1 .ind) → QF V) (β : V (Ty.pred1 .ind)) : QThm S (imp
    (ex fun γ => QF.and (.all fun χ => iff (q χ) (fiff (pf χ) (pf γ))) (fiff (fun x => ex fun y => QF.and (.app1 β y) (.app2 R x y)) (pf γ)))
    (.all fun χ => iff (Img (letter R) χ β) (q χ))) := byLogic% 10000
/-- `R‘‘β = γ` -/
theorem img_eq (R : V (Ty.pred2 .ind .ind)) (β γ : V (Ty.pred1 .ind)) :
    QThm S (iff (clsEq (pf2 R ʻʻ pf β) (pf γ)) (fiff (fun x => ex fun y => QF.and (.app1 β y) (.app2 R x y)) (pf γ))) :=
  qiffTrans (clsEq_rep hS.low (pf2 R ʻʻ pf β) (pf γ) (given% hS))
    (iff_all' _ _ fun x => qiffIffCongr (q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (holds_letter R x y)) (iff_refl' _))
/-- ✱37·352 `(α) . R‘‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘‘κ = P‘‘Q‘‘‘κ` -/
theorem pred_37_352 (R : V (Ty.pred2 .ind .ind)) (P : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) (Q : V (Ty.pred2 .ind .ind)) :
    QThm S (imp (clsAll fun α => descCls (relCCApp P ʻ (pf2 Q ʻʻ α)) fun γ => clsEq (pf2 R ʻʻ α) γ)
      (clsClsAll fun κ => clsClsEq (pf2 R ʻʻʻ κ) (relCCApp P ʻʻ (pf2 Q ʻʻʻ κ)))) :=
  let W (ξ ζ : V (Ty.pred1 .ind)) : QF V := relCCApp P (pf ξ) (pf ζ)
  -- ξ has the relation P to the class Q‘‘β
  have h1 (β ξ : V (Ty.pred1 .ind)) : QThm S (iff (relCCHolds (pf ξ) (relCCApp P) (pf2 Q ʻʻ pf β)) (ex fun ζ => QF.and (Img (letter Q) ζ β) (W ξ ζ))) :=
    have g (B l : V .ind → QF V) : QThm S (imp (.all fun x => iff (B x) (l x))
        (iff (relCCHolds (pf ξ) (relCCApp P) B) (ex fun ζ => QF.and (.all fun x => iff (.app1 ζ x) (l x)) (W ξ ζ)))) := byLogic% 100000
    QThm.mp (q10_11 fun x => q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (holds_letter Q x y)) (g _ _)
  have h2 (β : V (Ty.pred1 .ind)) := q10_11_281 fun γ => qandIffCongr
    (iff_all' _ _ fun χ => qiffIffCongr (h1 β χ) (clsEq_rep hS.low (pf χ) (pf γ) (rep1_var χ))) (img_eq hS R β γ)
  have e (κ : V (Ty.pred1 (Ty.pred1 .ind))) := imgEps_eq (Χ := relCCApp P ʻʻ (pf2 Q ʻʻʻ clsApp κ)) (holds_letter R) hS.low (rep_img hS R) (memApp κ)
    (given% hS) (fun α => q10_11_281 fun ζ => qandIffCongr (mem_imgEps (holds_letter Q) hS.low (rep_img hS Q) (memApp κ) (given% hS) ζ) (holdsCCApp P α ζ))
  have l (I J w : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (M : V (Ty.pred1 .ind) → QF V) :
      QThm S (imp (.all fun β => .all fun χ => iff (I χ β) (ex fun ζ => QF.and (J ζ β) (w χ ζ)))
        (.all fun α => iff (ex fun β => QF.and (M β) (I α β)) (ex fun ζ => QF.and (ex fun β => QF.and (M β) (J ζ β)) (w α ζ)))) := byLogic% 10000
  qsyl (q10_11_27 fun β => qsyl (qiffMp (h2 β)) (desc_img_eq R _ β)) (q10_11_21 fun κ => qsyl (l _ (Img (letter Q)) W _) (qiffMpr (e κ)))
/-- ✱37·5 `(β) . P‘‘β = Q‘β . ⊃ . (κ) . P‘‘‘κ = Q‘‘κ` -/
theorem pred_37_5 (P : V (Ty.pred2 .ind .ind)) (Q : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) :
    QThm S (imp (clsAll fun β => descCls (relCCApp Q ʻ β) fun γ => clsEq (pf2 P ʻʻ β) γ)
      (clsClsAll fun κ => clsClsEq (pf2 P ʻʻʻ κ) (relCCApp Q ʻʻ κ))) :=
  have e (κ : V (Ty.pred1 (Ty.pred1 .ind))) := imgEps_eq (Χ := relCCApp Q ʻʻ clsApp κ) (holds_letter P) hS.low (rep_img hS P) (memApp κ) (given% hS)
    (fun α => q10_11_281 fun β => qandIffCongr (memApp κ β) (holdsCCApp Q α β))
  have h (β : V (Ty.pred1 .ind)) := q10_11_281 fun γ => qandIffCongr
    (iff_all' _ _ fun χ => qiffIffCongr (holdsCCApp Q χ β) (clsEq_rep hS.low (pf χ) (pf γ) (rep1_var χ))) (img_eq hS P β γ)
  have l (I q : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (M : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun β => .all fun χ => iff (I χ β) (q χ β))
      (.all fun α => iff (ex fun β => QF.and (M β) (I α β)) (ex fun β => QF.and (M β) (q α β)))) := byLogic% 10000
  qsyl (q10_11_27 fun β => qsyl (qiffMp (h β)) (desc_img_eq P (fun χ => relCCApp Q (pf χ) (pf β)) β))
    (q10_11_21 fun κ => qsyl (l _ (fun χ β => relCCApp Q (pf χ) (pf β)) _) (qiffMpr (e κ)))
/-- ✱37·355 `(z) . R‘S‘z = P‘‘Q‘z . ⊃ . (γ) . R‘‘S‘‘γ = P‘‘‘Q‘‘γ` -/
theorem pred_37_355 (R : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (T P : V (Ty.pred2 .ind .ind)) (Q : V (Ty.pred2 (Ty.pred1 .ind) .ind)) :
    QThm S (imp (.all fun z => descCls (relCIApp R ʻ (pf2 T ʻ z)) fun γ => descCls (relCIApp Q ʻ z) fun δ => clsEq γ (pf2 P ʻʻ δ))
      (clsAll fun γ => clsClsEq (relCIApp R ʻʻ (pf2 T ʻʻ γ)) (pf2 P ʻʻʻ (relCIApp Q ʻʻ γ)))) :=
  let r (χ : V (Ty.pred1 .ind)) (w : V .ind) : QF V := relCIApp R (pf χ) w
  let q (ζ : V (Ty.pred1 .ind)) (z : V .ind) : QF V := relCIApp Q (pf ζ) z
  let D (z : V .ind) (χ : V (Ty.pred1 .ind)) : QF V := ex fun w => QF.and (.all fun u => iff (.app2 T u z) (ident u w)) (r χ w)
  let H (z : V .ind) : QF V := ex fun g => QF.and (.all fun χ => iff (D z χ) (fiff (pf χ) (pf g)))
    (ex fun d => QF.and (.all fun ζ => iff (q ζ z) (fiff (pf ζ) (pf d))) (Img (letter P) g d))
  have hH : QThm S (iff (.all fun z => descCls (relCIApp R ʻ (pf2 T ʻ z)) fun γ => descCls (relCIApp Q ʻ z) fun δ => clsEq γ (pf2 P ʻʻ δ)) (.all H)) :=
    iff_all' _ _ fun z => q10_11_281 fun g => qandIffCongr (iff_all' _ _ fun χ => qiffIffCongr (q10_11_281 fun w => qandIffCongr
        (iff_all' _ _ fun u => qiffIffCongr (holds_letter T u z) (iff_refl' _)) (holdsCIApp R χ w)) (clsEq_rep hS.low (pf χ) (pf g) (rep1_var χ)))
      (q10_11_281 fun d => qandIffCongr (iff_all' _ _ fun ζ => qiffIffCongr (holdsCIApp Q ζ z) (clsEq_rep hS.low (pf ζ) (pf d) (rep1_var ζ)))
        (eps_iff (holds_letter P) hS.low g d))
  have eT (γ : V (Ty.pred1 .ind)) (y : V .ind) : QThm S (iff ((pf2 T ʻʻ pf γ) y) (ex fun z => QF.and (.app1 γ z) (.app2 T y z))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holds_letter T y z)
  have hA (γ θ : V (Ty.pred1 .ind)) :
      QThm S (iff ((relCIApp R ʻʻ (pf2 T ʻʻ pf γ)) (pf θ)) (ex fun y => QF.and (ex fun z => QF.and (.app1 γ z) (.app2 T y z)) (r θ y))) :=
    q10_11_281 fun y => qandIffCongr (qiffTrans (mem_rep (rep1_congr _ _ (eT γ) (given% hS)) y) (eT γ y)) (holdsCIApp R θ y)
  have hQ (γ θ : V (Ty.pred1 .ind)) : QThm S (iff ((relCIApp Q ʻʻ pf γ) (pf θ)) (ex fun z => QF.and (.app1 γ z) (q θ z))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holdsCIApp Q θ z)
  have x (W : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (m : V .ind → QF V) (θ χ : V (Ty.pred1 .ind)) :
      QThm S (imp (fiff (pf θ) (pf χ)) (iff (ex fun y => QF.and (m y) (relCIApp W (pf θ) y)) (ex fun y => QF.and (m y) (relCIApp W (pf χ) y)))) :=
    qsyl (q10_11_21 fun y => qsyl (ext_relCIApp W y θ χ) (qandCongrRImp _ _ (m y))) (q10_281 _ _)
  have mQ (γ θ : V (Ty.pred1 .ind)) : QThm S (iff (pf θ ∈ relCIApp Q ʻʻ pf γ) (ex fun z => QF.and (.app1 γ z) (q θ z))) :=
    qiffTrans (memCC (fun θ χ => ext_of (hQ γ θ) (hQ γ χ) (x Q _ θ χ)) (rep1_congr _ _ (hQ γ) (given% hS)) θ) (hQ γ θ)
  have hC (γ : V (Ty.pred1 .ind)) := qiffTrans
    (eqCC (Χ := pf2 P ʻʻʻ (relCIApp Q ʻʻ pf γ)) hS.low (fun θ χ => ext_of (hA γ θ) (hA γ χ) (x R _ θ χ)) (rep1_congr _ _ (hA γ) (given% hS)))
    (iff_all' _ _ fun θ => qiffIffCongr (hA γ θ) (imgEps_iff (holds_letter P) hS.low (rep_img hS P) (mQ γ) θ))
  have k (z : V .ind) (θ : V (Ty.pred1 .ind)) :
      QThm S (imp (H z) (iff (ex fun y => QF.and (.app2 T y z) (r θ y)) (ex fun β => QF.and (q β z) (Img (letter P) θ β)))) :=
    QThm.mp (q10_11 fun g => q10_11 fun d => desc_img (letter P) (fun ζ => q ζ z) g d θ) (QThm.mp (q10_11 fun g =>
      QThm.mp (q10_11 fun χ => QThm.mp (ident_laws hS.low) (desc_split (fun u v => ident u v) (fun u => .app2 T u z) (r χ)))
        (desc_at (D z) (fun χ => ex fun y => QF.and (.app2 T y z) (r χ y)) _ g θ)) (desc_both _ _ _ _ _))
  qsyl (qiffMp hH) (q10_11_21 fun γ => qsyl (q10_11_21 fun θ =>
    qsyl (q10_11_27 fun z => k z θ) (img_both (fun z => .app1 γ z) (r θ) (fun y z => .app2 T y z) q (Img (letter P) θ))) (qiffMpr (hC γ)))
/-- ✱37·47 `∃!κ . ≡ . ∃!R‘‘‘κ . ≡ . ∃!R̆‘‘‘κ` -/
theorem pred_37_47 (R : V (Ty.pred2 .ind .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (QF.and (iff (clsClsNonempty (clsApp κ)) (clsClsNonempty (pf2 R ʻʻʻ clsApp κ)))
      (iff (clsClsNonempty (pf2 R ʻʻʻ clsApp κ)) (clsClsNonempty ((pf2 R)̆ ʻʻʻ clsApp κ)))) :=
  have l (N : V .ind → V .ind → QF V) (m p : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun β => iff (m β) (p β))
      (imp (.all fun β : V (Ty.pred1 .ind) => ex fun α : V (Ty.pred1 .ind) => .all fun x => iff (ex fun y => QF.and (.app1 β y) (N x y)) (.app1 α x))
        (iff (ex m) (ex fun α => ex fun β => QF.and (p β) (Img N α β))))) := byLogic% 10000
  have k (N : V .ind → V .ind → QF V) := QThm.mp (q10_11 fun β => memApp κ β) (l N _ _)
  have n1 : QThm S (iff (clsClsNonempty (pf2 R ʻʻʻ clsApp κ)) (ex fun α => ex fun β => QF.and (clsApp κ (pf β)) (Img (letter R) α β))) :=
    q10_11_281 fun α => mem_imgEps (holds_letter R) hS.low (rep_img hS R) (memApp κ) (given% hS) α
  have n2 : QThm S (iff (clsClsNonempty ((pf2 R)̆ ʻʻʻ clsApp κ)) (ex fun α => ex fun β => QF.and (clsApp κ (pf β)) (Img (fun x y => .app2 R y x) α β))) :=
    q10_11_281 fun α => mem_imgEps (holds_conv hS.low R) hS.low (given% hS) (memApp κ) (given% hS) α
  have e1 := QThm.mp (q10_11 fun β : V (Ty.pred1 .ind) => (given% hS : Rep1 S fun x => ex fun y => QF.and (.app1 β y) (letter R x y))) (k (letter R))
  have e2 := QThm.mp (q10_11 fun β : V (Ty.pred1 .ind) => (given% hS : Rep1 S fun x => ex fun y => QF.and (.app1 β y) (.app2 R y x))) (k fun x y => .app2 R y x)
  have f1 := qiffTrans e1 (qiffSymm n1)
  qandI f1 (qiffTrans (qiffSymm f1) (qiffTrans e2 (qiffSymm n2)))
/-- `D‘R⃗ = R⃗‘‘V`, for R⃗ and for R⃖ -/
theorem dom_sec {G N : V .ind → V .ind → QF V} (hG : ∀ x z, QThm S (iff (G x z) (N x z))) (hr : Rep2 S fun θ z => Sec N θ z)
    (hr1 : Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun z => Sec N θ z) : QThm S (descClsCls (clsClsDescFunCI DomCI fun α z => clsEq α fun x => G x z)
      fun κ => clsClsEq κ (relImgCI (fun α z => clsEq α fun x => G x z) 𝐕)) :=
  have l (p q r : QF V) : QThm S (imp p (imp (iff q r) (iff (QF.and p q) r))) := byLogic% 1000
  descOf hS _ (fun κ => clsClsEq κ (relImgCI (fun α z => clsEq α fun x => G x z) 𝐕)) (fun α => ex fun z => Sec N α z)
    (domCI_holds hS (W₀ := fun α z => clsEq α fun x => G x z) (sec_iff hG hS.low) (ext_sec N) hr)
    (fun θ χ => qsyl (q10_11_21 fun y => ext_sec N y θ χ) (q10_281 _ _)) hr1
    fun θ => qsyl (flip_iff _ _) (qiffMpr (qiffTrans (eqCC hS.low (ext_clsApp θ) (rep_clsApp hS θ)) (iff_all' _ _ fun α => iff_right_congr (q10_11_281 fun y =>
      QThm.mp (holds_sec hG hS.low hr α y) (QThm.mp (QThm.mp ((spared% q24_104 pred matrix) hS.low) (q10_1 _ y)) (l _ _ _))))))
/-- ✱37·78 `D‘R⃗ = R⃗‘‘V` -/
theorem pred_37_78 (R : V (Ty.pred2 .ind .ind)) : QThm S (descClsCls (clsClsDescFunCI DomCI (pf2 R)⃗) fun κ => clsClsEq κ (relImgCI (pf2 R)⃗ 𝐕)) :=
  dom_sec hS (holds_letter R) (given% hS) (given% hS)
/-- ✱37·781 `D‘R⃖ = R⃖‘‘V` -/
theorem pred_37_781 (R : V (Ty.pred2 .ind .ind)) : QThm S (descClsCls (clsClsDescFunCI DomCI (pf2 R)⃖) fun κ => clsClsEq κ (relImgCI (pf2 R)⃖ 𝐕)) :=
  dom_sec hS (G := fun y x => relHolds x (pf2 R) y) (N := fun y x => .app2 R x y) (fun y x => holds_letter R x y) (given% hS) (given% hS)
end

/-! ## ✱38·2, ✱38·3 and ✱38·31, for individuals

  x ♀ y is any function of individuals to individuals, not only one that PM's symbols express, and so `u = x ♀ y` need not be given as a
  function of u and x. If it is not, nothing has the relation ♀y to anything (✱21·08), and α ♀,, y is the null class. -/
section
open Arg (Sym)
open Exchange (I K)
variable (J : V .ind → V .ind → QF V)
/-- A function that is given if uJx is, and is given if u has the relation J to nothing. -/
theorem by_given {ρ : Ty} (A : V ρ → QF V)
    (h1 : ∀ P : V (Ty.pred2 .ind .ind), QThm S (imp (.all fun u => .all fun x => iff (relHolds u J x) (.app2 P u x)) (ex A)))
    (h2 : QThm S (imp (.all fun u => .all fun x => .neg (relHolds u J x)) (ex A))) : QThm S (ex A) :=
  have k1 (P : V (Ty.pred2 .ind .ind)) (u x : V .ind) : QThm S (imp (fiff2 (pf2 P) J) (iff (relHolds u J x) (.app2 P u x))) := byLogic% 1000
  have k2 (G : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) (E K : V (Ty.pred2 .ind .ind) → QF V) (q : QF V) :
      QThm S (imp (.all fun P => imp (E P) (K P)) (imp (.all fun P => imp (K P) q)
        (imp (imp (.all fun u => .all fun x => .neg (ex fun P => QF.and (E P) (G P u x))) q) q))) := byLogic% 1000
  QThm.mp h2 (QThm.mp (q10_11 h1) (QThm.mp (q10_11 fun P => q10_11_21 fun u => q10_11_21 fun x => k1 P u x) (k2 (fun P u x => .app2 P u x) _ _ _)))
/-- If A and B agree under a hypothesis, and B is given, then A is given under the hypothesis. -/
theorem rep1_under {a : Ty} {H : QF V} {A B : V a → QF V} (h : ∀ α, QThm S (imp H (iff (A α) (B α)))) (hr : Rep1 S B) :
    QThm S (imp H (ex fun F : V (Ty.pred1 a) => .all fun α => iff (A α) (.app1 F α))) :=
  have k : QThm S (imp (.all fun α => imp H (iff (A α) (B α))) (imp (ex fun F : V (Ty.pred1 a) => .all fun α => iff (B α) (.app1 F α))
      (imp H (ex fun F : V (Ty.pred1 a) => .all fun α => iff (A α) (.app1 F α))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 h) k)
theorem rep2_under {a b : Ty} {H : QF V} {A B : V a → V b → QF V} (h : ∀ α β, QThm S (imp H (iff (A α β) (B α β)))) (hr : Rep2 S B) :
    QThm S (imp H (ex fun F : V (Ty.pred2 a b) => .all fun α => .all fun β => iff (A α β) (.app2 F α β))) :=
  have k : QThm S (imp (.all fun α => .all fun β => imp H (iff (A α β) (B α β)))
      (imp (ex fun F : V (Ty.pred2 a b) => .all fun α => .all fun β => iff (B α β) (.app2 F α β))
        (imp H (ex fun F : V (Ty.pred2 a b) => .all fun α => .all fun β => iff (A α β) (.app2 F α β))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 fun α => q10_11 fun β => h α β) k)
theorem ex_under {ρ : Ty} {H : QF V} (m A B : V ρ → QF V) (h : ∀ β, QThm S (imp H (iff (A β) (B β)))) :
    QThm S (imp H (iff (ex fun β => QF.and (m β) (A β)) (ex fun β => QF.and (m β) (B β)))) :=
  have k : QThm S (imp (.all fun β => imp H (iff (A β) (B β))) (imp H (iff (ex fun β => QF.and (m β) (A β)) (ex fun β => QF.and (m β) (B β))))) :=
    byLogic% 10000
  QThm.mp (q10_11 h) k
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` for individuals, in every system that grants matrices, and P‘‘α for predicative P and α. -/
theorem star38_2 (hS : Low false S) (hr : ∀ (P : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)), Rep1 S fun u => ex fun x => QF.and (.app1 α x) (.app2 P u x))
    (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I) :
    QThm S (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) :=
  let J (u x : V .ind) : QF V := ident u (op x y)
  have h1 (P : V (Ty.pred2 .ind .ind)) (u : V .ind) : QThm S (imp (.all fun u => .all fun x => iff (relHolds u J x) (.app2 P u x))
      (iff (ex fun x => QF.and (x ∈ pf α) (relHolds u J x)) (ex fun x => QF.and (.app1 α x) (.app2 P u x)))) :=
    have l (N : V .ind → V .ind → QF V) (m : V .ind → QF V) : QThm S (imp (.all fun x => iff (m x) (.app1 α x))
      (imp (.all fun u => .all fun x => iff (N u x) (.app2 P u x))
        (iff (ex fun x => QF.and (m x) (N u x)) (ex fun x => QF.and (.app1 α x) (.app2 P u x))))) := byLogic% 10000
    QThm.mp (q10_11 fun x => spared_20_3 α x) (l (fun u x => relHolds u J x) fun x => x ∈ pf α)
  have h2 (u : V .ind) : QThm S (imp (.all fun u => .all fun x => .neg (relHolds u J x)) (iff (ex fun x => QF.and (x ∈ pf α) (relHolds u J x)) (.neg T))) :=
    have l (N : V .ind → V .ind → QF V) (m : V .ind → QF V) :
      QThm S (imp (.all fun u => .all fun x => .neg (N u x)) (iff (ex fun x => QF.and (m x) (N u x)) (.neg T))) := byLogic% 10000
    l _ _
  have r : Rep1 S (J ʻʻ pf α) := by_given J _ (fun P => rep1_under (h1 P) (hr P α)) (rep1_under h2 (rep1_built hS _ (.neg T_built)))
  QThm.mp (q10_11 fun u => iff_refl' ((J ʻʻ pf α) u)) (qiffMpr (clsEq_rep hS _ _ r))
/-- So it is a theorem where apparent variables for individuals are granted, -/
theorem pred_38_2 (hS : Presupposes .individuals S) (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I) :
    QThm S (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) := star38_2 hS.low (fun _ _ => given% hS) op α y
/-- and where they are granted for functions of individuals only, as on the second reading. -/
theorem onIndividuals_38_2 (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I) :
    QThm (sysOnIndividuals (V := V)) (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) :=
  star38_2 low_onIndividuals (fun P α => .compr1 rfl _ ⟨rfl, .neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.var α) (.place .z)))
    (.neg (.app2 (.var P) (.place (.s .z)) (.place .z))))))), Frm.ok_iff rfl, rfl⟩) op α y
variable (hS : Presupposes .presupposed S)
theorem img_same (N N' : V .ind → V .ind → QF V) (α β : V (Ty.pred1 .ind)) :
    QThm S (imp (.all fun u => .all fun x => iff (N u x) (N' u x)) (iff (Img N α β) (Img N' α β))) := byLogic% 10000
theorem img_none (N : V .ind → V .ind → QF V) (α β : V (Ty.pred1 .ind)) :
    QThm S (imp (.all fun u => .all fun x => .neg (N u x)) (iff (Img N α β) (.all fun x => .neg (.app1 α x)))) := byLogic% 10000
include hS
theorem rep_img_any : Rep2 S fun (α β : V (Ty.pred1 .ind)) => Img (fun u x => relHolds u J x) α β :=
  by_given J _ (fun P => rep2_under (img_same _ (letter P)) (rep_img hS P))
    (rep2_under (img_none _) (given% hS : Rep2 S fun (α _β : V (Ty.pred1 .ind)) => .all fun x => .neg (.app1 α x)))
theorem rep_imgs_any (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    Rep1 S fun α : V (Ty.pred1 .ind) => ex fun β => QF.and (clsApp κ (pf β)) (Img (fun u x => relHolds u J x) α β) :=
  by_given J _ (fun P => rep1_under (fun α => ex_under _ _ _ (img_same _ (letter P) α))
      (given% hS : Rep1 S fun α : V (Ty.pred1 .ind) => ex fun β : V (Ty.pred1 .ind) => QF.and (clsApp κ (pf β)) (Img (letter P) α β)))
    (rep1_under (fun α => ex_under _ _ _ (img_none _ α))
      (given% hS : Rep1 S fun α : V (Ty.pred1 .ind) => ex fun β : V (Ty.pred1 .ind) => QF.and (clsApp κ (pf β)) (.all fun x => .neg (.app1 α x))))
/-- ✱38·31 `♀,,y‘‘κ = γ̂{(∃α) . α ∈ κ . γ = α ♀,, y} = γ̂{(∃α) . α ∈ κ . γ = ♀y‘‘α} = ♀y‘‘‘κ` for individuals. Nothing is asked of ♀. -/
theorem pred_38_31 (op : Sym V I → Sym V I → Sym V I) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I) : QThm S (QF.and (QF.and
      (symEq (symImg (opRight (opImg op) y) (Arg.app (.cls K) κ)) fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (opImg op α y)))
      (symEq (k := .cls K) (fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (opImg op α y)))
        fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (symImg (opRight op y) α))))
      (symEq (k := .cls K) (fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (symImg (opRight op y) α)))
        (symImgEps (opRight op y) (Arg.app (.cls K) κ)))) :=
  let J (u x : V .ind) : QF V := ident u (op x y)
  let N (u x : V .ind) : QF V := relHolds u J x
  let M (θ : V (Ty.pred1 .ind)) : QF V := ex fun β => QF.and (clsApp κ (pf β)) (Img N θ β)
  let Y (γ : V .ind → QF V) : QF V := clsEx fun α => QF.and (α ∈ clsApp κ) (clsEq γ (J ʻʻ α))
  have hN (u x : V .ind) : QThm S (iff (relHolds u J x) (N u x)) := iff_refl' _
  have e1 (θ) : QThm S (iff ((J ʻʻʻ clsApp κ) (pf θ)) (M θ)) := imgEps_iff hN hS.low (rep_img_any J hS) (memApp κ) θ
  have e2 (θ : V (Ty.pred1 .ind)) : QThm S (iff (Y (pf θ)) (M θ)) := q10_11_281 fun β => qandIffCongr (memApp κ β) (eps_iff hN hS.low θ β)
  have r (Ψ Χ : (V .ind → QF V) → QF V) (h : ∀ θ, QThm S (iff (Ψ (pf θ)) (M θ))) (k : ∀ θ, QThm S (iff (Χ (pf θ)) (M θ))) : QThm S (clsClsEq Ψ Χ) :=
    QThm.mp (q10_11 fun θ => qiffTrans (h θ) (qiffSymm (k θ)))
      (qiffMpr (eqCC hS.low (fun θ χ => ext_of (h θ) (h χ) (ext_imgs _ N θ χ)) (rep1_congr _ _ h (rep_imgs_any J hS κ))))
  qandI (qandI (r _ _ e1 e2) (r _ _ e2 e2)) (r _ _ e2 e1)
/-- ✱38·3 `α♀,,‘‘β = γ̂{(∃y) . y ∈ β . γ = α ♀,, y} = γ̂{(∃y) . y ∈ β . γ = ♀y‘‘α}` for individuals and for each ♀ for which γ = α ♀,, y is
    given as a function of γ and y. In that function x ♀ y has the variable y. For each ♀ that meets the condition of ✱38 see `rep_opImg` (PM/WithoutRed/Renaming.lean). -/
theorem given_38_3 (op : Sym V I → Sym V I → Sym V I) (α β : V (Ty.pred1 .ind))
    (hW : Rep2 S fun (γ : V (Ty.pred1 .ind)) (y : V .ind) => symEq (k := K) (pf γ) (opImg op (Arg.app K α) y)) : QThm S (QF.and
      (symEq (symImg (opLeft (opImg op) (Arg.app K α)) (Arg.app K β)) fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
      (symEq (k := .cls K) (fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
        fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (symImg (opRight op y) (Arg.app K α))))) :=
  let W (γ : V .ind → QF V) (y : V .ind) : QF V := clsEq γ (symImg (k := I) (l := I) (opRight op y) (pf α))
  let M (θ : V (Ty.pred1 .ind)) : QF V := ex fun y => QF.and (.app1 β y) (W (pf θ) y)
  let Y (γ : V .ind → QF V) : QF V := ex fun y => QF.and (y ∈ pf β) (W γ y)
  have xW (y : V .ind) : Ext1 S fun γ => W γ y := fun θ χ =>
    have l (g : V (Ty.pred1 .ind) → QF V) : QThm S (imp (fiff (pf θ) (pf χ)) (iff (ex fun φ => QF.and (fiff (fun x => .app1 φ x) (pf θ)) (g φ))
      (ex fun φ => QF.and (fiff (fun x => .app1 φ x) (pf χ)) (g φ)))) := byLogic% 10000
    l _
  have e1 (θ : V (Ty.pred1 .ind)) : QThm S (iff ((relImgCI W (pf β)) (pf θ)) (M θ)) := q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (holdsCI xW hW θ y)
  have e2 (θ : V (Ty.pred1 .ind)) : QThm S (iff (Y (pf θ)) (M θ)) :=
    q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (iff_refl' _)
  have hr : Rep1 S M := QThm.mp hW (QThm.mp (q10_11 fun F : V (Ty.pred2 (Ty.pred1 .ind) .ind) =>
    rep1_under (fun θ => ex_under (fun y => .app1 β y) _ (fun y => .app2 F θ y) fun y =>
      qsyl (q10_1 (fun θ => .all fun y => iff (W (pf θ) y) (.app2 F θ y)) θ) (q10_1 _ y))
    (given% hS : Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun y : V .ind => QF.and (.app1 β y) (.app2 F θ y))) (qiffMp (q10_23 _ _)))
  have xM (θ χ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) (pf χ)) (iff (M θ) (M χ))) := ex_under _ _ _ fun y => xW y θ χ
  have r (Ψ Χ : (V .ind → QF V) → QF V) (h : ∀ θ, QThm S (iff (Ψ (pf θ)) (M θ))) (k : ∀ θ, QThm S (iff (Χ (pf θ)) (M θ))) : QThm S (clsClsEq Ψ Χ) :=
    QThm.mp (q10_11 fun θ => qiffTrans (h θ) (qiffSymm (k θ))) (qiffMpr (eqCC hS.low (fun θ χ => ext_of (h θ) (h χ) (xM θ χ)) (rep1_congr _ _ h hr)))
  qandI (r _ Y e1 e2) (r Y Y e2 e2)
/-- So it is a theorem for x ♀ y = c, by which eight others of ✱38 fail (PM/WithoutRed/EveryReading.lean). -/
theorem given_38_3_const (c : V .ind) (α β : V (Ty.pred1 .ind)) : let op : Sym V I → Sym V I → Sym V I := fun _ _ => c
    QThm S (QF.and
      (symEq (symImg (opLeft (opImg op) (Arg.app K α)) (Arg.app K β)) fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
      (symEq (k := .cls K) (fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
        fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (symImg (opRight op y) (Arg.app K α))))) :=
  let J (u _x : V .ind) : QF V := ident u c
  have hr : Rep2 S fun (γ : V (Ty.pred1 .ind)) (_ : V .ind) => Img (fun u x => relHolds u J x) γ α :=
    by_given J _ (fun P => rep2_under (fun γ _ => img_same _ (letter P) γ α) (given% hS)) (rep2_under (fun γ _ => img_none _ γ α) (given% hS))
  given_38_3 hS _ α β (rep2_congr _ _ (fun γ _ => eps_iff (N := fun u x => relHolds u J x) (fun _ _ => iff_refl' _) hS.low γ α) hr)
end

/-! ## F!(φ!ẑ, x) as a function of x

  What is granted here leaves it out (`Frm.Ok`), and so does the bound of the refutations in PM/WithoutRed/EveryReading.lean. If it were
  granted for every F, the class R‘‘κ would be given, which need not be given there. An F of this kind has an apparent class, and "the
  assignment of a value to φ!ẑ gives us a second-order function of x" (p. 55). -/
/-- If F!(x, y), with x assigned, is given as a function of y for every F, then so is every function of x and y that is given. -/
theorem rep1_section {a b : Ty} {ψ : V a → V b → QF V} (hr : Rep2 S ψ) (x : V a) (hs : ∀ F : V (Ty.pred2 a b), Rep1 S fun y => .app2 F x y) :
    Rep1 S (ψ x) :=
  have h : QThm S (imp (ex (τ := Ty.pred2 a b) fun F => .all fun x => .all fun y => iff (ψ x y) (.app2 F x y))
      (imp (.all fun F : V (Ty.pred2 a b) => ex (τ := Ty.pred1 b) fun f => fiff (fun y => .app2 F x y) (pf f))
        (ex (τ := Ty.pred1 b) fun f => fiff (ψ x) (pf f)))) := byLogic% 1000
  QThm.mp (q10_11 hs) (QThm.mp hr h)
/-- For a predicative relation R of individuals to classes, R‘‘κ would be given: let F!(φ!ẑ, x) be `(∃α) . α ∈ κ . xRα`, whatever φ is. -/
theorem img_of_section (hS : Presupposes .presupposed S) (φ : V (Ty.pred1 .ind)) (hs : ∀ F : V (Ty.pred2 (Ty.pred1 .ind) .ind), Rep1 S fun x => .app2 F φ x)
    (R : V (Ty.pred2 .ind (Ty.pred1 .ind))) (κ : V (Ty.pred1 (Ty.pred1 .ind))) : Rep1 S (relICApp R ʻʻ clsApp κ) :=
  have h (x : V .ind) (α : V (Ty.pred1 .ind)) : QThm S (iff (QF.and (pf α ∈ clsApp κ) (relICHolds x (relICApp R) (pf α)))
      (QF.and (clsApp κ (pf α)) (relICApp R x (pf α)))) := byLogic% 1000
  rep1_congr _ _ (fun x => QThm.mp (q10_11 (h x)) (q10_281 _ _))
    (rep1_section (ψ := fun (_ : V (Ty.pred1 .ind)) x => ex fun α => QF.and (clsApp κ (pf α)) (relICApp R x (pf α))) (given% hS) φ hs)

/-! ## F!{x̂(xRy)} as a function of y

  The argument of F! is here the class x̂(xRy). By ✱20·01 the whole is `(∃θ) : θ!x . ≡ₓ . xRy : F!(θ!ẑ)`, in which θ is an apparent function,
  whether F has one or not. This is another thing than the assignment of p. 55. It is of the kind `(∃φ) . f!(φ!ẑ, y)`, by which PM gives the
  second-order functions of an individual y (p. 56), and none of the systems of the three readings grants it for every F and R
  (`not_12_1_context`, PM/WithoutRed/EveryReading.lean). -/
/-- If it were granted, as a function of y, for every F, then `(∃α) . α ∈ κ . α = x̂(xRy)` would be given, for want of which ✱37·71·711·712·713
    fail in PM/WithoutRed/EveryReading.lean. -/
theorem member_of_section {a b : Ty} (hS : Low false S) (R : V (Ty.pred2 a b)) (κ : V (Ty.pred1 (Ty.pred1 a)))
    (hs : ∀ F : V (Ty.pred1 (Ty.pred1 a)), Rep1 S fun y => cls (fun x => .app2 R x y) fun θ => .app1 F θ) :
    Rep1 S fun y => clsEx fun α => QF.and (α ∈ clsApp κ) (clsEq α fun x => .app2 R x y) :=
  have h (p : V a → QF V) : QThm S (iff (ex fun α : V (Ty.pred1 a) => QF.and (pf α ∈ clsApp κ) (fiff (pf α) p)) (cls p fun θ => .app1 κ θ)) :=
    byLogic% 10000
  rep1_congr _ _ (fun _ => qiffTrans (q10_11_281 fun α => qandIffCongr (QL.t4_2 _) (clsEq_rep hS (pf α) _ (rep1_var α))) (h _)) (hs κ)
/-- If F!{x̂(xRy)} is given as a function of y for every R, then so is F!{ŷ(xRy)} as a function of x: the converse of R is given. -/
theorem context_conv {a b : Ty} (hS : Low false S) (F : V (Ty.pred1 (Ty.pred1 b)))
    (hs : ∀ R : V (Ty.pred2 b a), Rep1 S fun y => cls (fun x => .app2 R x y) fun θ => .app1 F θ) (R : V (Ty.pred2 a b)) :
    Rep1 S fun x => cls (fun y => .app2 R x y) fun θ => .app1 F θ :=
  have h : QThm S (imp (.all fun P : V (Ty.pred2 b a) => ex fun f : V (Ty.pred1 a) => .all fun x => iff (cls (fun y => .app2 P y x) fun θ => .app1 F θ) (.app1 f x))
      (imp (ex fun P : V (Ty.pred2 b a) => .all fun y => .all fun x => iff (.app2 R x y) (.app2 P y x))
        (ex fun f : V (Ty.pred1 a) => .all fun x => iff (cls (fun y => .app2 R x y) fun θ => .app1 F θ) (.app1 f x)))) := byLogic% 10000
  QThm.mp (rep2_built hS (fun y x => .app2 R x y) (.swap R)) (QThm.mp (q10_11 hs) h)

/-! Where it is granted, and also apparent variables for the functions that an argument presupposes, as on the third reading, the four are
  theorems (`given_37_71` and the rest below). It is enough that κ!{x̂(xRy)}, or κ!{ŷ(xRy)}, is given for the κ and the R of the proposition.

  In the lemmas N(x, y) is xRy, for R⃗, or yRx, for R⃖, and G(x, y) is the same as it stands in the proposition. -/
section
variable {a b : Ty}
/-- `yWα`, for a relation W of a term to a class. This and the next two are for such relations what `holdsCIApp`, `ex_relCIApp` and `eqCI` are for
    the relations of a class to a term. -/
theorem holdsICApp (W : V (Ty.pred2 a (Ty.pred1 b))) (y : V a) (α : V (Ty.pred1 b)) :
    QThm S (iff (relICHolds y (relICApp W) (pf α)) (relICApp W y (pf α))) := byLogic% 1000
theorem ex_relICApp {M : V a → V (Ty.pred1 b) → QF V} (x : ∀ y θ χ, QThm S (imp (fiff (pf θ) (pf χ)) (iff (M y θ) (M y χ)))) (hr : Rep2 S M) :
    QThm S (ex fun W : V (Ty.pred2 a (Ty.pred1 b)) => .all fun y => .all fun α => iff (M y α) (relICApp W y (pf α))) :=
  have h : QThm S (imp (.all fun y => .all fun θ => .all fun χ => imp (fiff (pf θ) (pf χ)) (iff (M y θ) (M y χ)))
      (imp (ex fun W : V (Ty.pred2 a (Ty.pred1 b)) => .all fun y => .all fun θ => iff (M y θ) (.app2 W y θ))
        (ex fun W : V (Ty.pred2 a (Ty.pred1 b)) => .all fun y => .all fun α => iff (M y α) (relICApp W y (pf α))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 fun y => q10_11 fun θ => q10_11 fun χ => x y θ χ) h)
theorem eqICApp (hS : Low false S) (W W' : V (Ty.pred2 a (Ty.pred1 b))) :
    QThm S (iff (relIC (relICApp W) fun φ => relIC (relICApp W') fun η => ident φ η)
      (.all fun y => .all fun α => iff (relICApp W y (pf α)) (relICApp W' y (pf α)))) :=
  mixEq2 (fun K y α => relICApp K y (pf α)) (fun y α => relICApp W y (pf α)) (fun y α => relICApp W' y (pf α))
    (fun K K' y α =>
      have h (E : QF V) : QThm S (imp (imp E (.all fun χ => iff (.app2 K y χ) (.app2 K' y χ)))
          (imp E (iff (relICApp K y (pf α)) (relICApp K' y (pf α))))) := byLogic% 1000
      QThm.mp (q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app2 f y χ) (rep1_built hS _ (.arg2 y χ)) K K')
        (mono_rep_neg (fun f => .app2 f y χ) (rep1_built hS _ (.neg (.arg2 y χ))) K K')) (h _))
    (given2 (fun K y α => relICApp K y (pf α)) W)
/-- `y ∈ ẑ(Pz) . ≡ . Cy`, if P agrees with C under a hypothesis, and C is given -/
theorem mem_under {H : QF V} {P C : V a → QF V} (h : ∀ x, QThm S (imp H (iff (P x) (C x)))) (hr : Rep1 S C) (x : V a) :
    QThm S (imp H (iff (x ∈ P) (C x))) :=
  have l : QThm S (imp (.all fun x => imp H (iff (P x) (C x))) (imp (ex fun f : V (Ty.pred1 a) => .all fun x => iff (C x) (.app1 f x))
      (imp H (iff (ex fun φ : V (Ty.pred1 a) => QF.and (.all fun x => iff (.app1 φ x) (P x)) (.app1 φ x)) (C x))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 h) l)
/-- If C is given, so is β!y . Cy. -/
theorem rep_and (hS : Low false S) (β : V (Ty.pred1 a)) {C : V a → QF V} (hr : Rep1 S C) : Rep1 S fun y => QF.and (.app1 β y) (C y) :=
  have l : QThm S (imp (.all fun f : V (Ty.pred1 a) => ex fun γ : V (Ty.pred1 a) => .all fun y => iff (QF.and (.app1 β y) (.app1 f y)) (.app1 γ y))
      (imp (ex fun f : V (Ty.pred1 a) => .all fun y => iff (C y) (.app1 f y))
        (ex fun γ : V (Ty.pred1 a) => .all fun y => iff (QF.and (.app1 β y) (C y)) (.app1 γ y)))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 fun f => (rep1_built hS _ (.neg (.or (.neg (.app1 β)) (.neg (.app1 f)))) :
    Rep1 S fun y => QF.and (.app1 β y) (.app1 f y))) l)
end
section
/-- κ!{x̂N(x, y)} -/
abbrev AtSec (N : V .ind → V .ind → QF V) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (y : V .ind) : QF V := cls (fun x => N x y) fun θ => .app1 κ θ
/-- If θ is x̂N(x, y), then θ ∈ κ comes to κ!{x̂N(x, y)}. -/
theorem mem_atSec {N : V .ind → V .ind → QF V} (κ : V (Ty.pred1 (Ty.pred1 .ind))) (θ : V (Ty.pred1 .ind)) (y : V .ind) :
    QThm S (imp (Sec N θ y) (iff (clsApp κ (pf θ)) (AtSec N κ y))) := byLogic% 10000
variable {G N : V .ind → V .ind → QF V} (hG : ∀ x z, QThm S (iff (G x z) (N x z))) (hS : Presupposes .presupposed S)
  (hr : Rep2 S fun θ z => Sec N θ z)
include hG hS hr
/-- `[Cnv‘R⃗] . F(Cnv‘R⃗)`, under a hypothesis under which F holds of each relation T of an individual to a class for which yTα . ≡ . α = x̂N(x, y) -/
theorem arrow_cnv (hr' : Rep2 S fun z θ => Sec N θ z) (H : QF V) (F : (V .ind → (V .ind → QF V) → QF V) → QF V)
    (hF : ∀ T : V (Ty.pred2 .ind (Ty.pred1 .ind)),
      QThm S (imp (.all fun y => .all fun α => iff (Sec N α y) (relICApp T y (pf α))) (imp H (F (relICApp T))))) :
    QThm S (imp H (descIC (relDescFunCI fun α z => clsEq α fun x => G x z) F)) :=
  have hD (χ : V (Ty.pred2 .ind (Ty.pred1 .ind))) (W : V (Ty.pred2 (Ty.pred1 .ind) .ind)) :
      QThm S (iff (CnvCI (relICApp χ) (relCIApp W)) (.all fun y => .all fun α => iff (relICApp χ y (pf α)) (relCIApp W (pf α) y))) :=
    iff_all' _ _ fun y => iff_all' _ _ fun α => qiffIffCongr (holdsICApp χ y α) (holdsCIApp W α y)
  have l (A B : V (Ty.pred1 .ind) → V .ind → QF V) : QThm S (imp (.all fun α => .all fun y => iff (A α y) (B α y))
      (.all fun y => .all fun α => iff (A α y) (B α y))) := byLogic% 1000
  have l' (q s w : V (Ty.pred1 .ind) → V .ind → QF V) : QThm S (imp (.all fun α => .all fun y => iff (q α y) (s α y))
      (imp (.all fun α => .all fun y => iff (q α y) (w α y)) (.all fun y => .all fun α => iff (w α y) (s α y)))) := byLogic% 10000
  have e := sec_iff hG hS.low
  have hΦ := holdsRel (fun (χ : V (Ty.pred2 .ind (Ty.pred1 .ind))) y α => relICApp χ y (pf α)) (fun y α => Sec N α y)
    (fun χ (W : V (Ty.pred2 (Ty.pred1 .ind) .ind)) => CnvCI (relICApp χ) (relCIApp W)) (fun W y α => relCIApp W (pf α) y)
    (fun χ χ' => .all fun y => .all fun α => iff (relICApp χ y (pf α)) (relICApp χ' y (pf α)))
    (fun W W' => .all fun α => .all fun y => iff (relCIApp W (pf α) y) (relCIApp W' (pf α) y))
    (fun W => .all fun α => .all fun y => iff (clsEq (pf α) fun x => G x y) (relCIApp W (pf α) y))
    hD (fun _ => q11_11 fun _ _ => iff_refl' _) (fun _ => q11_11 fun _ _ => iff_refl' _) (fun _ _ => QL.t2_08 _) (fun _ _ => l _ _)
    (fun _ => QThm.mp (q11_11 e) (l' _ _ _)) (ex_relCIApp (fun y θ χ => ext_of (e θ y) (e χ y) (ext_sec N y θ χ)) (rep2_congr _ _ e hr))
    (rep2_congr _ _ hD (given% hS))
  have k {τ : Ty} (A F : V τ → QF V) : QThm S (imp (ex fun T => QF.and (A T) (imp H (F T))) (imp H (ex fun T => QF.and (A T) (F T)))) := byLogic% 1000
  QThm.mp (descOf2 (fun (χ : V (Ty.pred2 .ind (Ty.pred1 .ind))) y α => relICApp χ y (pf α)) (fun y α => Sec N α y) _ (fun T => imp H (F (relICApp T)))
    (fun κ θ => relIC (relICApp κ) fun φ => relIC (relICApp θ) fun η => ident φ η) hΦ (eqICApp hS.low)
    (ex_relICApp (fun y θ χ => ext_sec N y θ χ) hr') hF) (k _ _)
variable (hr1 : ∀ γ : V (Ty.pred1 .ind), Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun z => QF.and (.app1 γ z) (Sec N θ z))
  (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (hs : Rep1 S (AtSec N κ))
include hr1 hs
/-- `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ`: if κ ⊂ R⃗‘‘β, γ is the class of the y in β for which κ!{x̂N(x, y)}. -/
theorem arrow_sub : QThm S (iff (clsApp κ ⊂ relImgCI (fun α z => clsEq α fun x => G x z) (pf β))
    (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) (relImgCI (fun α z => clsEq α fun x => G x z) γ)))) :=
  have l (s : V (Ty.pred1 .ind) → V .ind → QF V) (K : V (Ty.pred1 .ind) → QF V) (C : V .ind → QF V) :
      QThm S (imp (.all fun θ => .all fun y => imp (s θ y) (iff (K θ) (C y)))
        (imp (ex fun γ : V (Ty.pred1 .ind) => .all fun y => iff (QF.and (.app1 β y) (C y)) (.app1 γ y))
          (iff (.all fun θ => imp (K θ) (ex fun z => QF.and (.app1 β z) (s θ z)))
            (ex fun γ : V (Ty.pred1 .ind) => QF.and (.all fun y => imp (.app1 γ y) (.app1 β y))
              (.all fun θ => iff (K θ) (ex fun z => QF.and (.app1 γ z) (s θ z))))))) := byLogic% 100000
  qiffTrans (iff_all' _ _ fun θ => qimpIffCongr (memApp κ θ) (mem_sec hG hS.low hr β (hr1 β) θ))
    (qiffTrans (QThm.mp (rep_and hS.low β hs) (QThm.mp (q10_11 fun θ => q10_11 fun y => mem_atSec κ θ y)
        (l (Sec N) (fun θ => clsApp κ (pf θ)) (AtSec N κ))))
      (qiffSymm (q10_11_281 fun γ => qandIffCongr (iff_all' _ _ fun y => qimpIffCongr (spared_20_3 γ y) (spared_20_3 β y))
        (qiffTrans (eqCC hS.low (ext_clsApp κ) (rep_clsApp hS κ)) (iff_all' _ _ fun θ => iff_right_congr (img_sec hG hS.low hr γ θ))))))
/-- `κ ⊂ R⃗‘‘β . ⊃ . κ = R⃗‘‘{(Cnv‘R⃗)‘‘κ ∩ β}`: y ∈ (Cnv‘R⃗)‘‘κ comes to κ!{x̂N(x, y)}. -/
theorem arrow_sub_cnv (hr' : Rep2 S fun z θ => Sec N θ z) (hn : ∀ y, Rep1 S fun x => N x y) :
    QThm S (imp (clsApp κ ⊂ relImgCI (fun α z => clsEq α fun x => G x z) (pf β))
      (descIC (relDescFunCI fun α z => clsEq α fun x => G x z) fun T =>
        clsClsEq (clsApp κ) (relImgCI (fun α z => clsEq α fun x => G x z) (T ʻʻ clsApp κ ∩ pf β)))) :=
  arrow_cnv hG hS hr hr' _ _ fun T =>
    have l1 (p C : QF V) (K s t : V (Ty.pred1 .ind) → QF V) : QThm S (imp (iff p (ex fun α => QF.and (K α) (t α)))
        (imp (.all fun α => imp (s α) (iff (K α) C)) (imp (ex s) (imp (.all fun α => iff (s α) (t α)) (iff p C))))) := byLogic% 10000
    have g1 (y : V .ind) : QThm S (imp (.all fun y => .all fun α => iff (Sec N α y) (relICApp T y (pf α)))
        (iff ((relICApp T ʻʻ clsApp κ) y) (AtSec N κ y))) :=
      qsyl (q10_1 (fun y => .all fun α => iff (Sec N α y) (relICApp T y (pf α))) y) (QThm.mp (QThm.mp (hn y) (q10_11_28 fun _ => flip_iff _ _))
        (QThm.mp (q10_11 fun α => mem_atSec κ α y) (QThm.mp (q10_11_281 fun α => qandIffCongr (memApp κ α) (holdsICApp T y α))
          (l1 _ _ (fun α => clsApp κ (pf α)) (fun α => Sec N α y) fun α => relICApp T y (pf α)))))
    have l2 (H p b C : QF V) (y : V .ind) :
        QThm S (imp (imp H (iff p C)) (imp (iff b (.app1 β y)) (imp H (iff (QF.and p b) (QF.and (.app1 β y) C))))) := byLogic% 1000
    have g2 (y : V .ind) := mem_under (fun y => QThm.mp (spared_20_3 β y) (QThm.mp (mem_under g1 hs y) (l2 _ _ _ _ y))) (rep_and hS.low β hs) y
    have l3 (H e L : QF V) (K : V (Ty.pred1 .ind) → QF V) (s h : V (Ty.pred1 .ind) → V .ind → QF V) (C B : V .ind → QF V) :
        QThm S (imp (.all fun θ => .all fun y => imp (s θ y) (iff (K θ) (C y))) (imp (.all fun y => imp H (iff (B y) (QF.and (.app1 β y) (C y))))
          (imp (.all fun θ => .all fun y => iff (h θ y) (s θ y)) (imp (iff L (.all fun θ => imp (K θ) (ex fun z => QF.and (.app1 β z) (s θ z))))
            (imp (iff e (.all fun θ => iff (K θ) (ex fun y => QF.and (B y) (h θ y)))) (imp H (imp L e))))))) := byLogic% 100000
    QThm.mp (eqCC (Χ := relImgCI (fun α z => clsEq α fun x => G x z) (relICApp T ʻʻ clsApp κ ∩ pf β)) hS.low (ext_clsApp κ) (rep_clsApp hS κ))
      (QThm.mp (iff_all' _ _ fun θ => qimpIffCongr (memApp κ θ) (mem_sec hG hS.low hr β (hr1 β) θ))
        (QThm.mp (q10_11 fun θ => q10_11 fun y => holds_sec hG hS.low hr θ y) (QThm.mp (q10_11 g2)
          (QThm.mp (q10_11 fun θ => q10_11 fun y => mem_atSec κ θ y) (l3 _ _ _ (fun θ => clsApp κ (pf θ)) (Sec N) _ (AtSec N κ) _)))))
end
section
variable (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind)))
include hS
/-- ✱37·71 `κ ⊂ R⃗‘‘β . ⊃ . κ = R⃗‘‘{(Cnv‘R⃗)‘‘κ ∩ β}`, for the κ and the R for which κ!{x̂(xRy)} is given as a function of y -/
theorem given_37_71 (hs : Rep1 S fun y => cls (fun x => .app2 R x y) fun θ => .app1 κ θ) :
    QThm S (imp (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃗) fun T => clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) :=
  arrow_sub_cnv (holds_letter R) hS (given% hS) (fun _ => given% hS) β κ hs (given% hS) fun _ => given% hS
/-- ✱37·711, the same for R⃖, where κ!{ŷ(xRy)} is given as a function of x -/
theorem given_37_711 (hs : Rep1 S fun x => cls (fun y => .app2 R x y) fun θ => .app1 κ θ) :
    QThm S (imp (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃖) fun T => clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) :=
  arrow_sub_cnv (G := fun y x => relHolds x (pf2 R) y) (N := fun y x => .app2 R x y) (fun y x => holds_letter R x y) hS (given% hS)
    (fun _ => given% hS) β κ hs (given% hS) fun _ => given% hS
/-- ✱37·712 `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ`, for the same κ and R as ✱37·71 -/
theorem given_37_712 (hs : Rep1 S fun y => cls (fun x => .app2 R x y) fun θ => .app1 κ θ) :
    QThm S (iff (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ γ)))) :=
  arrow_sub (holds_letter R) hS (given% hS) (fun _ => given% hS) β κ hs
/-- ✱37·713, the same for R⃖, for the same κ and R as ✱37·711 -/
theorem given_37_713 (hs : Rep1 S fun x => cls (fun y => .app2 R x y) fun θ => .app1 κ θ) :
    QThm S (iff (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ γ)))) :=
  arrow_sub (G := fun y x => relHolds x (pf2 R) y) (N := fun y x => .app2 R x y) (fun y x => holds_letter R x y) hS (given% hS)
    (fun _ => given% hS) β κ hs
end

/-! ## ✱38·1 for ∩ between classes of individuals -/
section
open Arg (Sym)
open Exchange (I K)
/-- ✱38·1 `γ(α∩)β . ≡ . γ = α ∩ β`, ∩ standing for ♀, for predicative classes of individuals. For an operation on individuals ✱38·1 fails on the
    third reading (`fails_38_1`, PM/WithoutRed/EveryReading.lean). -/
theorem inter_38_1 (hS : Presupposes .individuals S) (α β γ : V (Ty.pred1 .ind)) :
    QThm S (iff (symHolds (k := K) (l := K) (Arg.app K γ) (opLeft (k := K) (l := K) (m := K) (fun a b => a ∩ b) (Arg.app K α)) (Arg.app K β))
      (symEq (k := K) (Arg.app K γ) (pf α ∩ pf β : V .ind → QF V))) :=
  let W (c b : V .ind → QF V) : QF V := clsEq c (pf α ∩ b)
  have m (b : V (Ty.pred1 .ind)) (x : V .ind) : QThm S (iff ((pf α ∩ pf b : V .ind → QF V) x) (QF.and (.app1 α x) (.app1 b x))) :=
    qandIffCongr (spared_20_3 α x) (spared_20_3 b x)
  have e (c b : V (Ty.pred1 .ind)) : QThm S (iff (W (pf c) (pf b)) (fiff (pf c) fun x => QF.and (.app1 α x) (.app1 b x))) :=
    qiffTrans (clsEq_rep hS.low (pf c) _ (rep1_var c)) (iff_all' _ _ fun x => iff_right_congr (m b x))
  holdsCC (W := W) (fun b θ χ => ext_of (e θ b) (e χ b) (byLogic% 10000)) (fun c θ χ => ext_of (e c θ) (e c χ) (byLogic% 10000))
    (rep2_congr _ _ e (given% hS)) γ β
end
end WithoutRed
end PM
