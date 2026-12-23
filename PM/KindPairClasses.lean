import PM.Star55
/-!
  What ✱56 uses of the earlier chapters for things of any kind, beside what PM/Star55.lean and the files it imports
  have.

  What was missing. The Dem.s and hints of ✱56, or our proofs, need besides ✱14·124 for zRw, R a relation between
  things of any two kinds; ✱37·106 for a relation that belongs to a function; two members of ✱33·24; the sides of ✱51·4
  for the class that ι'x is; and steps under (∃x, y) for a proposition about a relation x ↓ y. They are here, once for
  the kinds that `Arg` lists (PM/Star38.lean).

  Names are as in PM/KindUnits.lean: `qsym14_124` is the analogue of ✱14·124. Each docstring says which numbered
  proposition its statement is an analogue of, and for which letters, where it is one.
-/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-! ## ✱14, ✱33, ✱37 and ✱51 -/

/-- z = x . u = x . ⊃ . z = u (✱13·172) -/
theorem qsym13_172 [Reducibility S] (x z u : Sym V k) : QThm S (imp (QF.and (z =ₖ x) (u =ₖ x)) (z =ₖ u)) :=
  qsyl (qandMono (QL.t2_08 _) ((Arg.isKind k).symm u x)) ((Arg.isKind k).trans z x u)
/-- ✱14·124 for zRw: `(∃x, y) : zRw . ≡_{z,w} . z = x . w = y : ≡ : (∃x, y) . xRy : xRy . zRw . ⊃_{x,y,z,w} . x = z . y
    = w`. PM's Dem., with ✱14·123 as `qsym14_123Under`. Nothing is asked of R. -/
theorem qsym14_124 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff
      (symEx fun x => symEx fun y => symAll fun z => symAll fun w => iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y)))
      (QF.and (∃̇!ₖ R) (symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
        imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w))))) :=
  let p := Arg.app (V := V) k
  let q := Arg.app (V := V) l
  let F : V k.ty → V l.ty → QF V := fun φ θ => symAll fun z => symAll fun w =>
    iff (symHolds z R w) (QF.and (z =ₖ p φ) (w =ₖ q θ))
  let U : QF V := symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
    imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w))
  have c : ∀ φ θ, QThm S (iff (F φ θ) (QF.and (∃̇!ₖ R) (symAll fun z => symAll fun w =>
      imp (symHolds z R w) (QF.and (z =ₖ p φ) (w =ₖ q θ))))) := fun φ θ =>
    QThm.mp ((Arg.isKind k).red_p φ) (qsym14_123Under R (QL.t2_08 _) (qput ((Arg.isKind l).red_p θ)))
  have h1 : QThm S (imp (ex2 F) (∃̇!ₖ R)) := QThm.mp (q11_11 fun φ θ => qsyl (qiffMp (c φ θ)) (QL.t3_26 _ _))
    (qiffMp (q11_35 _ _))                                                         -- ✱14·123 (1)
  have a : ∀ φ θ ζ ω, QThm S (imp (F φ θ) (imp (symHolds (p ζ) R (q ω)) (QF.and (p ζ =ₖ p φ) (q ω =ₖ q θ)))) :=
    fun φ θ ζ ω => qsyl (q11_1 (fun ζ ω => iff (symHolds (p ζ) R (q ω)) (QF.and (p ζ =ₖ p φ) (q ω =ₖ q θ))) ζ ω)
      (QL.t3_26 _ _)                                                              -- ✱11·1
  have h2 : ∀ φ θ ζ ω ξ η, QThm S (imp (F φ θ) (imp (QF.and (symHolds (p ζ) R (q ω)) (symHolds (p ξ) R (q η)))
      (QF.and (p ζ =ₖ p ξ) (q ω =ₖ q η)))) := fun φ θ ζ ω ξ η =>
    qimpImpTransR (qsyl (qcomp (a φ θ ζ ω) (a φ θ ξ η)) (QL.t3_47 _ _ _ _)) (qcomp
      (qsyl (qandMono (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsym13_172 (p φ) (p ζ) (p ξ)))
      (qsyl (qandMono (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsym13_172 (q θ) (q ω) (q η))))  -- [✱3·47] [✱13·172] (2)
  have h3 : QThm S (imp (ex2 F) U) := QThm.mp (q11_11 fun φ θ => q10_11_21 fun ζ => q10_11_21 fun ω =>
    q10_11_21 fun ξ => q10_11_21 fun η => h2 φ θ ζ ω ξ η) (qiffMp (q11_35 _ _))    -- (2).✱11·11·3·35 (4)
  have b : ∀ φ θ, QThm S (imp (QF.and U (symHolds (p φ) R (q θ))) (F φ θ)) := fun φ θ =>
    qsyl (qcomp (qsyl (QL.t3_27 _ _) (qexHolds R (p φ) (q θ))) (q10_11_21 fun ζ => q10_11_21 fun ω =>
      have u : QThm S (imp U (imp (QF.and (symHolds (p ζ) R (q ω)) (symHolds (p φ) R (q θ)))
          (QF.and (p ζ =ₖ p φ) (q ω =ₖ q θ)))) := qsyl (q10_1 (fun ζ => symAll fun y => symAll fun z => symAll fun w =>
            imp (QF.and (symHolds (p ζ) R y) (symHolds z R w)) (QF.and (p ζ =ₖ z) (y =ₖ w))) ζ)
        (qsyl (q10_1 (fun ω => symAll fun z => symAll fun w =>
            imp (QF.and (symHolds (p ζ) R (q ω)) (symHolds z R w)) (QF.and (p ζ =ₖ z) (q ω =ₖ w))) ω)
          (q11_1 (fun ξ η => imp (QF.and (symHolds (p ζ) R (q ω)) (symHolds (p ξ) R (q η)))
            (QF.and (p ζ =ₖ p ξ) (q ω =ₖ q η))) φ θ))                              -- ✱11·1
      QThm.mp (qimpMpH (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) u)) (QL.t3_3 _ _ _))) (qiffMpr (c φ θ))  -- [✱5·33] [✱14·123] (5)
  have h6 : QThm S (imp (QF.and (∃̇!ₖ R) U) (ex2 F)) := qsyl (QL.t3_22 _ _) (qexR fun φ => qexR fun θ =>
    qsyl (b φ θ) (q11_36 F φ θ))                                                  -- (5).✱11·11·34·45 (6)
  qiffI (qcomp h1 h3) h6                                                          -- (1).(4).(6)

/-- If A belongs to a function, E!A'X for every X that a predicative function gives, and for no other; -/
theorem KRel.existsIff [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S A F) (X : Sym V l) :
    QThm S (iff (symE (A ʻₖ X)) (symGiven X)) :=
  qiffI (qfnGiven A X) (qgivenImp (G := fun X => symE (A ʻₖ X)) (Kind.ext_ex fun _ => Kind.ext_all fun _ =>
    Kind.ext_iff (qextHoldsR A _) (Kind.ext_const _)) (fun φ => (h.is ((Arg.isKind l).red_p φ)).exists1) X)
/-- so that ✱37·106 for A, `X ∈ Ă''β . ≡ . A'X ∈ β`, holds without E!A'X as a hypothesis: each member asserts it. -/
theorem KRel.convMem [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S A F)
    (β : Sym V (.cls m)) (X : Sym V l) :
    QThm S (iff (X ∈ₖ Ăₖ ʻʻₖ β) (symDesc (A ʻₖ X) fun Y => Y ∈ₖ β)) :=
  qiffTrans (qsym37_105 A β X) (qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)         -- ✱37·105
    (qiffSymm (qiffOfBoth (Kind.descE _) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ A X)
      (qsyl (QL.t3_27 _ _) (qiffMpr (h.existsIff X))))) (qiffMp (q10_23 _ _)))
      ((Arg.isKind m).d30_33 fun Y => Y ∈ₖ β))))                                  -- ✱30·33

/-- `∃!D'R . ≡ . ∃̇!R` for the class: the first member of ✱33·24 and its last. -/
theorem qexDom [Reducibility S] (R : Sym V (.rel k l)) : QThm S (iff (∃!ₖ symDomCls R) (∃̇!ₖ R)) :=
  q10_11_281 fun _ => qsym33_13 R _
/-- `∃!ᗡ'R . ≡ . ∃̇!R` for the class: the second member of ✱33·24 and its last. -/
theorem qexCdom [Reducibility S] (R : Sym V (.rel k l)) : QThm S (iff (∃!ₖ symCdomCls R) (∃̇!ₖ R)) :=
  qiffTrans (q10_11_281 fun _ => qsym33_131 R _) (q11_23 _)
/-- `∃!α . α ⊂ ι'x . ⊃ . α = ι'x` for the class that ι'x is, at an x that a predicative function gives: the implication
    of ✱51·4 from left to right. -/
theorem qfillUnit [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (∃!ₖ α) (α ⊂ₖ symUnit x)) (α =ₖ symUnit x)) :=
  have i := qrelIota.is hx
  qsyl (qandMono (QL.t2_08 _) (qiffMpr (i.at (qextSubR α)))) (qsyl (qiffMp (q51_4 α x))
    (qiffMp (i.at (Kind.ext_eqR (Arg.isKind (.cls k)) α))))

/-! ## Under (∃x, y) -/

/-- If G(z, y) implies that A is equivalent to z = x, then `(∃z, y) . G(z, y) : A : ≡ . (∃y) . G(x, y)`, for a G
    extensional in z and an x that a predicative function gives (✱11·45, ✱13·195). -/
theorem qpickFirst [Reducibility S] {G : Sym V k → Sym V l → QF V} (hG : ∀ y, Kind.Ext S (Arg.el k) fun z => G z y)
    {A : QF V} {x : Sym V k} (hx : QThm S (symGiven x))
    (h : ∀ φ θ, QThm S (imp (G (Arg.app k φ) (Arg.app l θ)) (iff A (Arg.app k φ =ₖ x)))) :
    QThm S (iff (QF.and (symEx fun z => symEx fun y => G z y) A) (symEx fun y => G x y)) :=
  calc QF.and (symEx fun z => symEx fun y => G z y) A
      ≡ symEx (fun z => symEx fun y => QF.and (G z y) A) :=
        qiffSymm (qiffTrans (q10_11_281 fun _ => qex_and_perm _ _) (qex_and_perm _ _))  -- ✱11·45
    _ ≡ symEx (fun z => symEx fun y => QF.and (G z y) (z =ₖ x)) :=
        q10_11_281 fun φ => q10_11_281 fun θ => QThm.mp (h φ θ) (qiffMp (QL.t5_32 _ _ _))
    _ ≡ symEx (fun z => QF.and (z =ₖ x) (symEx fun y => G z y)) :=
        q10_11_281 fun _ => qiffTrans (qex_and_perm _ _) (QL.t4_3 _ _)
    _ ≡ symEx (fun y => G x y) := QThm.mp hx (qsym13_195Under (ψ := fun z => symEx fun y => G z y)
        (Kind.ext_ex fun θ => hG (Arg.app l θ)) (QL.t2_08 _))                     -- ✱13·195
/-- The same for the second variable: `(∃z, y) . G(z, y) : A : ≡ . (∃z) . G(z, x)`. -/
theorem qpickSecond [Reducibility S] {G : Sym V k → Sym V l → QF V} (hG : ∀ z, Kind.Ext S (Arg.el l) (G z))
    {A : QF V} {x : Sym V l} (hx : QThm S (symGiven x))
    (h : ∀ φ θ, QThm S (imp (G (Arg.app k φ) (Arg.app l θ)) (iff A (Arg.app l θ =ₖ x)))) :
    QThm S (iff (QF.and (symEx fun z => symEx fun y => G z y) A) (symEx fun z => G z x)) :=
  qiffTrans (qandCongrL _ (q11_23 _)) (qpickFirst (G := fun y z => G z y) hG hx fun θ φ => h φ θ)

section Couple
variable {x : Sym V k} {y : Sym V l}
/-- R = x ↓ y implies that CR . ≡ . C{ŷ(y = x) ↑ ẑ(z = y)}, for an extensional C and for x and y that predicative
    functions give (✱13·12). -/
theorem qputCouple [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) {C : Sym V (.rel k l) → QF V}
    (hC : Kind.Ext S (Arg.el (.rel k l)) C) (R : Sym V (.rel k l)) :
    QThm S (imp (symCouple x y fun P => R =ₖ P) (iff (C R) (C (symPair x y)))) :=
  qsyl (qiffMp (qcouple hx hy (Kind.ext_eqR (Arg.isKind (.rel k l)) R))) (hC R _)
/-- What holds of ŷ(y = x) ↑ ẑ(z = y) for every x and y holds of R if (∃x, y) . R = x ↓ y, for an extensional
    proposition (✱11·11·35); -/
theorem qexCouple [Reducibility S] {C : Sym V (.rel k l) → QF V} (hC : Kind.Ext S (Arg.el (.rel k l)) C)
    (h : ∀ φ θ, QThm S (C (symPair (Arg.app k φ) (Arg.app l θ)))) (R : Sym V (.rel k l)) :
    QThm S (imp (symEx fun x => symEx fun y => symCouple x y fun P => R =ₖ P) (C R)) :=
  QThm.mp (q11_11 fun φ θ => qmprIff (qput (h φ θ))
    (qputCouple ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ) hC R)) (qiffMp (q11_35 _ _))
/-- and what holds of it if Q(x, y) holds of R if (∃x, y) . Q(x, y) . R = x ↓ y. -/
theorem qexCoupleIf [Reducibility S] {C : Sym V (.rel k l) → QF V} (hC : Kind.Ext S (Arg.el (.rel k l)) C)
    {Q : Sym V k → Sym V l → QF V} (h : ∀ φ θ, QThm S (imp (Q (Arg.app k φ) (Arg.app l θ))
      (C (symPair (Arg.app k φ) (Arg.app l θ))))) (R : Sym V (.rel k l)) :
    QThm S (imp (symEx fun x => symEx fun y => QF.and (Q x y) (symCouple x y fun P => R =ₖ P)) (C R)) :=
  QThm.mp (q11_11 fun φ θ => qmprIff (qsyl (QL.t3_26 _ _) (h φ θ))
    (qsyl (QL.t3_27 _ _) (qputCouple ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ) hC R))) (qiffMp (q11_35 _ _))
/-- `(∃R) : (∃x, y) . R = x ↓ y : GR : ≡ . (∃x, y) . G{ŷ(y = x) ↑ ẑ(z = y)}`, for an extensional G (✱11·55, ✱13·195). -/
theorem qexThroughCouple [Reducibility S] {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G) :
    QThm S (iff (symEx fun R => QF.and (symEx fun x => symEx fun y => symCouple x y fun P => R =ₖ P) (G R))
      (symEx fun x => symEx fun y => G (symPair x y))) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  qiffTrans (q10_11_281 fun _ => qiffTrans (qiffSymm (qex_and_perm _ _))
      (q10_11_281 fun _ => qiffSymm (qex_and_perm _ _)))
    (qiffTrans (q11_23 _) (q10_11_281 fun φ => qiffTrans (q11_23 _) (q10_11_281 fun θ =>
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) l).red_p θ
      qiffTrans (q10_11_281 fun _ => qandCongrL _ (qcouple gx gy (Kind.ext_eqR hR _)))
        (QThm.mp (qgivenPair _ _) (qsym13_195Under hG (QL.t2_08 _))))))
end Couple
end PM
