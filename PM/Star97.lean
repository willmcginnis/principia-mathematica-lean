import PM.Star96
import PM.KindFamilies
/-!
  ✱97: analysis of the field of a relation into families (1910 print, pp. 654–666; summary pp. 654–655, numbered items
  pp. 656–666). The print has 52 numbered items: the definition ✱97·01 (p. 656) and 51 propositions, ✱97·1 to ✱97·58.

    ✱97·01   R⃡'x = R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x   Df   (`QF.symFamily`, `R⃡ₖ`)

  What the number is for: R⃡_✱'x, the ancestry and posterity of x together. For a one-one R these families exclude one
  another, and are open or circular; the open ones that begin are selections from the generations of R, and the
  generations, if they do not run out, from them (✱97·37·38·47).

  State of the file: a draft. All 51 are stated; a proof that is still to be written is `sorry`. PM's S is `T` in Lean,
  where S names the system, and where S and T both occur PM's T is `U`.

  Types. R relates things of one kind k, and R⃡ relates classes of such things to such things. R⃡_✱ is R⃡ for R_✱ (p.
  657).

  Given. R⃡ is a relation, though PM defines only R⃡'x, since it writes R⃡''C'R. Some φ! gives it whatever R is; it is
  Λ̇ if none gives R. For R_✱ and R_po, which are given, `qrelFam` has no premise. 0 is a description, ι'Λ (✱54·01).

  Conditions that PM does not print. 14 of the 51 have a premise, on 15 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On R: ✱97·11, ·12, ·23, ·231, ·24, ·241, ·242, ·3, ·301, ·31 and ·32.
  - On x: ✱97·13 and ·17.
  - On R and x: ✱97·18.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In ∈_Δ'R⃖_✱''B⃗'R, (R̆_✱)_Δ'B⃗'R, ∈_Δ'(gen'R − ι'Λ), C'(R ⥏ R⃡'x) and Cnv'{(R⃖_✱ ↾ B⃗'R)
  | T} the inner description has the scope of ✱30·02 (`QF.symFnVia`). D'{(B⃗'R) ↿ Cnv'R⃖_✱} holds two, and there the
  scope is written out.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The transcription has Cls² excl for the Cls ex² excl of the print in ✱97·16, and a
  ∼ too many in ✱97·41. ✱97·402 is false in the print (`check_star97_402_as_printed`) and is mended here, as in the
  second edition. Line (1) of the Dem. of ✱97·231 is false as it stands, in both editions.

  Names: `q97_1` is ✱97·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k : Arg}
/-- ✱97·01 `R⃡'x = R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x` Df (p. 656): the family of x. PM uses R⃡ alone too, as in R⃡''C'R; so R⃡
    is the relation of α to x that α = R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x, as R⃗ is α̂x̂(α = ŷ(yRx)) by ✱32·01, and R⃡'x is a
    descriptive function. The four descriptions on the right have that identity for their scope. -/
@[reducible] def symFamily (R : Sym V (.rel k k)) : Sym V (.rel (.cls k) k) := fun α x =>
  symDesc (symFn (symReferents R) x) fun β => symDesc (symFn symIota x) fun γ => symDesc (symFn symField R) fun δ =>
    symDesc (symFn (symRelata R) x) fun ε => symEq α (symUnion (symUnion β (symInter γ δ)) ε)
end QF
/-- `R⃡ₖ`, PM's R⃡ (✱97·01) -/
scoped postfix:max "⃡ₖ" => QF.symFamily
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-! ## ✱97·1 to ✱97·18: the family of a term, R⃡'x -/
namespace QF
/-- R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x as a class, for the proofs: R⃡'x is it, if some φ! gives R and x. -/
@[reducible] def symFamCls (R : Sym V (.rel k k)) (x : Sym V k) : Sym V (.cls k) :=
  symUnion (symUnion (symRefCls R x) (symInter (symUnit x) (symFldCls R))) (symRelCls R x)
end QF
/-- That class is given for each x, and identical x have identical classes. -/
theorem qkfunFam [Reducibility S] (R : Sym V (.rel k k)) : KFun S (symFamCls R) :=
  ⟨fun _ => qgivenUnion _ _, fun x x' => qeqTransUnder
    (qsyl (qeqTransUnder (qsyl ((qkfunReferents R).2 x x') (qmapUnionL _ _ _)) (qsyl (KMap.comp (qmapMeetL (symFldCls
      R))
      qkfunUnit.2 x x') (qmapUnionR _ _ _))) (qmapUnionL _ _ _)) (qsyl ((qkfunRelata R).2 x x') (qmapUnionR _ _ _))⟩
/-- α = R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x is α = the class under H, if H implies that some φ! gives R and x. -/
theorem qfamRaw [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x : Sym V k} (hR : QThm S (imp H (symGiven R)))
    (hx : QThm S (imp H (symGiven x))) (α : Sym V (.cls k)) : QThm S (imp H (iff (R⃡ₖ α x) (α =ₖ symFamCls R x))) :=
  have e := Kind.ext_eqR (S := S) (Arg.isKind (S := S) (V := V) (.cls k)) α
  qimpIffTrans ((qrelReferents R).at2Under qrelIota hx hx (G := fun β γ => symDesc (𝐂ₖ ʻₖ R) fun δ =>
      symDesc (R⃖ₖ ʻₖ x) fun ε => α =ₖ (β ∪ₖ (γ ∩ₖ δ)) ∪ₖ ε)
      (fun γ => Kind.ext_desc (F := fun δ β => symDesc (R⃖ₖ ʻₖ x) fun ε => α =ₖ (β ∪ₖ (γ ∩ₖ δ)) ∪ₖ ε) _ fun _ =>
        Kind.ext_desc (F := fun ε β => α =ₖ (β ∪ₖ (γ ∩ₖ _)) ∪ₖ ε) _ fun _ => (KMap.comp (qmapUnionL _) (qmapUnionL
          _)).ext e)
      fun β => Kind.ext_desc (F := fun δ γ => symDesc (R⃖ₖ ʻₖ x) fun ε => α =ₖ (β ∪ₖ (γ ∩ₖ δ)) ∪ₖ ε) _ fun _ =>
        Kind.ext_desc (F := fun ε γ => α =ₖ (β ∪ₖ (γ ∩ₖ _)) ∪ₖ ε) _ fun _ =>
          (KMap.comp (qmapUnionL _) (KMap.comp (qmapUnionR β) (qmapMeetL _))).ext e)
    (qrelField.at2Under (qrelRelata R) hR hx (G := fun δ ε => α =ₖ (symRefCls R x ∪ₖ (symUnit x ∩ₖ δ)) ∪ₖ ε)
      (fun _ => (KMap.comp (qmapUnionL _) (KMap.comp (qmapUnionR _) (qmapInterR _))).ext e)
      fun _ => (qmapUnionR _).ext e)
/-- A proposition G(R'Y) asserts that some φ! gives Y, for any R and Y (✱14·21). -/
theorem qfnAsserts [Reducibility S] (R : Sym V (.rel m l)) (Y : Sym V l) (G : Sym V m → QF V) :
    QThm S (imp (symDesc (R ʻₖ Y) G) (symGiven Y)) := qsyl (Kind.descE _) (qfnGiven R Y)
/-- α R⃡ x asserts that some φ! gives R and x. -/
theorem qfamGiven [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (R⃡ₖ α x) (QF.and (symGiven R) (symGiven x))) :=
  qcomp (qdescOut (R⃗ₖ ʻₖ x) fun _ => qdescOut (ιₖ ʻₖ x) fun _ => qfieldGiven R _) (qfnAsserts R⃗ₖ x _)
/-- α R⃡ x . ≡ : some φ! gives R and x, and α is the class, for any R, x and α. -/
theorem qfamIff [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (iff (R⃡ₖ α x) (QF.and (QF.and (symGiven R) (symGiven x)) (α =ₖ symFamCls R x))) :=
  qiffI (qcomp (qfamGiven R x α) (qimpOfUnder (qfamGiven R x α) (qfamRaw (QL.t3_26 _ _) (QL.t3_27 _ _) α)))
    (qmprIff (QL.t3_27 _ _) (qweak (qfamRaw (QL.t3_26 _ _) (QL.t3_27 _ _) α)))
/-- α R⃡ x is extensional in α and in x. -/
theorem qextFamily [Reducibility S] (R : Sym V (.rel k k)) : (∀ x, Kind.Ext S (Arg.el (.cls k)) fun α => R⃡ₖ α x) ∧
    ∀ α, Kind.Ext S (Arg.el k) (R⃡ₖ α) :=
  ⟨fun x => Kind.ext_of_iff (fun α => qfamIff R x α) (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _)),
    fun α => Kind.ext_of_iff (fun x => qfamIff R x α) (Kind.ext_and (Kind.ext_and (Kind.ext_const _)
      (Kind.ext_ex fun _ => Kind.ext_eqL (Arg.isKind _) _))
      ((qkfunFam R).ext (Kind.ext_eqR (Arg.isKind _) α)))⟩
/-- R⃡ belongs to R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x as a function of x, if some φ! gives R: always so for R_✱ and R_po. -/
theorem qrelFam [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) : KRel S R⃡ₖ (symFamCls R) :=
  ⟨qkfunFam R, fun φ θ => qiffTrans (qsym21_3 (qextFamily R).1 (qextFamily R).2 ((Arg.isKind _).red_p φ)
    ((Arg.isKind _).red_p θ)) (QThm.mp hR (qfamRaw (QL.t2_08 _) (qput ((Arg.isKind _).red_p θ)) _))⟩
/-- G(R⃡'x) asserts that some φ! gives R and x, -/
theorem qfamDescGiven [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (G : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (R⃡ₖ ʻₖ x) G) (QF.and (symGiven R) (symGiven x))) :=
  qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun ξ => qsyl (qiffMp (qsymHoldsAny (ψ := R⃡ₖ)
    (qextFamily R).1 (qextFamily R).2 (X := Arg.app (.cls k) ξ) (qcomp (qsyl (qsyl (qiffMp (qfamIff R x _)) (QL.t3_27
      _ _))
      (qeqGivenL _ _)) (qsyl (qfamGiven R x _) (QL.t3_27 _ _))))) (qfamGiven R x _)) (qiffMp (q10_23 _ _)))
/-- and under H it is G of the class, if H implies that some φ! gives R and x, for an extensional G. -/
theorem qfamUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x : Sym V k} (hR : QThm S (imp H (symGiven R)))
    (hx : QThm S (imp H (symGiven x))) {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (imp H (iff (symDesc (R⃡ₖ ʻₖ x) G) (G (symFamCls R x)))) :=
  qdescPutUnder hG (qput ((qkfunFam R).1 x)) fun ξ => qimpIffTransL (qsymHoldsAny (ψ := R⃡ₖ) (qextFamily R).1
    (qextFamily R).2 (X := Arg.app (.cls k) ξ) (qcomp (qsyl (qsyl (qiffMp (qfamIff R x _)) (QL.t3_27 _ _))
      (qeqGivenL _ _)) (qsyl (qfamGiven R x _) (QL.t3_27 _ _)))) (qfamRaw hR hx _)
/-- y ∈ R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x . ≡ : yRx . ∨ . y = x . x ∈ C'R . ∨ . xRy, for the class (✱97·1), for any R, x, y. -/
theorem qmemFam [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) : QThm S (iff (y ∈ₖ symFamCls R x)
    (.or (.or (symHolds y R x) (QF.and (y =ₖ x) (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ))) (symHolds x R y))) :=
  qiffTrans (qsym22_34 _ _ y) (qorCongr (qiffTrans (qsym22_34 _ _ y) (qorCongr (qmemReferents R y x)
    (qiffTrans (qsym22_33 _ _ y) (qiffTrans (qandCongrL _ (qmemUnit y x)) (qiffTrans (QThm.mp (qsyl
      ((qextMem (symFldCls R)) y x) (QL.t2_08 _)) (qiffMp (QL.t5_32 _ _ _))) (qandCongrR _ (qiffSymm (qinField R
        x)))))))) 
    (qmemRelata R x y))
/-- ✱97·1 `⊢ :. y ∈ R⃡'x . ≡ : yRx . ∨ . y = x . x ∈ C'R . ∨ . xRy` -/
theorem q97_1 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symDesc (R⃡ₖ ʻₖ x) fun α => y ∈ₖ α) (.or (.or (symHolds y R x) (QF.and (y =ₖ x)
      (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α))) (symHolds x R y))) :=
  qiffOfBoth (qfamDescGiven R x _) (qorOut (QL.t2_08 _) (qorOut (QL.t3_27 _ _)
      (qcomp (qsyl (QL.t3_27 _ _) (qholdsGivenM _ _ _)) (qsyl (QL.t3_27 _ _) (qholdsRight _ _ _)))
      (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qfieldGiven R _)) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qeqGivenR _ _))))
      (qcomp (qsyl (QL.t3_27 _ _) (qholdsGivenM _ _ _)) (qsyl (QL.t3_27 _ _) (qholdsLeft _ _ _))))
    (qimpIffTransR (qfamUnder (QL.t3_26 _ _) (QL.t3_27 _ _) (qextMemCls y)) (qmemFam R x y))
/-- ✱97·101 `⊢ : y ∈ R⃡'x . ≡ . x ∈ R⃡'y` -/
theorem q97_101 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symDesc (R⃡ₖ ʻₖ x) fun α => y ∈ₖ α) (symDesc (R⃡ₖ ʻₖ y) fun α => x ∈ₖ α)) :=
  have t : ∀ x y : Sym V k, QThm S (imp
      (.or (.or (symHolds y R x) (QF.and (y =ₖ x) (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ))) (symHolds x R y))
      (.or (.or (symHolds x R y) (QF.and (x =ₖ y) (symDesc (𝐂ₖ ʻₖ R) fun γ => y ∈ₖ γ))) (symHolds y R x))) := fun _ _ =>
    qorOut (QL.t2_08 _) (qorOut (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qorIn _ _)) (qsyl (qsyl (qcomp
        (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qextPut (qextMemDesc _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qorIn _ _)) (QL.t2_2 _ _)))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (QL.t2_2 _ _))
  qiffTrans (q97_1 R x y) (qiffTrans (qiffI (t x y) (t y x)) (qiffSymm (q97_1 R y x)))
/-- ✱97·11 `⊢ . s'R⃡''C'R = C'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_11 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => sʻR⃡ₖ ʻʻₖ α =ₖ β) := sorry
/-- x ∈ R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x, for the class, asserts that some φ! gives R and x. -/
theorem qfamBoth [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (x ∈ₖ symFamCls R x) (QF.and (symGiven R) (symGiven x))) :=
  qsyl (qsyl (qiffMp (qmemFam R x x)) (qiffMpr (q97_1 R x x))) (qfamDescGiven R x _)
/-- ✱97·111 `⊢ : x ∈ C'R . ≡ . x ∈ R⃡'x . ≡ . ∃!R⃡'x` -/
theorem q97_111 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (R⃡ₖ ʻₖ x) fun α => x ∈ₖ α))
      (iff (symDesc (R⃡ₖ ʻₖ x) fun α => x ∈ₖ α) (symDesc (R⃡ₖ ʻₖ x) fun α => ∃!ₖ α))) :=
  have m := qorOut (S := S) (H := .or (.or (symHolds x R x) (QF.and (x =ₖ x) (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ)))
    (symHolds x R x)) (C := x ∈ₖ symFldCls R) (QL.t2_08 _) (qorOut (QL.t3_27 _ _) (qfieldLeft (QL.t3_27 _ _))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qinField R x)))) (qfieldLeft (QL.t3_27 _ _))
  have a : QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃡ₖ ʻₖ x) fun α => x ∈ₖ α)) :=
    qiffI (qsyl (qsyl (qsyl (qcomp (qeqSelf (qdescOut (𝐂ₖ ʻₖ R) fun _ => qmemGiven x _)) (QL.t2_08 _)) (qorIn _ _))
      (QL.t2_2 _ _)) (qiffMpr (q97_1 R x x))) (qsyl (qsyl (qiffMp (q97_1 R x x)) m) (qiffMpr (qinField R x)))
  have g := fun {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) =>
    qfamUnder (H := QF.and (symGiven R) (symGiven x)) (QL.t3_26 _ _) (QL.t3_27 _ _) hG
  qandI a (qiffI (qsyl (qimpOfUnder (qfamDescGiven R x _) (g (qextMemCls x))) (qmprIff (qexIn (G := fun y =>
        y ∈ₖ symFamCls R x) (qextMem _) (qmemGiven x _) (QL.t2_08 _)) (qsyl (qfamBoth R x) (g qextNonempty))))
    (qsyl (qsyl (qimpOfUnder (qfamDescGiven R x _) (g qextNonempty)) (qexOut (C := x ∈ₖ symFldCls R) (QL.t2_08 _)
      fun _ =>
      qorOut (qsyl (QL.t3_27 _ _) (qiffMp (qmemFam R x _))) (qorOut (QL.t3_27 _ _) (qfieldRight (QL.t3_27 _ _))
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qinField R x)))) (qfieldLeft (QL.t3_27 _ _))))
      (qsyl (qiffMpr (qinField R x)) (qiffMp a))))
/-- ✱97·12 `⊢ . Λ ∼∈ R⃡_✱''C'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_12 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => Λₖ ∼∈ₖ R✱ₖ⃡ₖ ʻʻₖ α) :=
  QThm.mp (QThm.mp (qexOut (C := .neg (Λₖ ∈ₖ R✱ₖ⃡ₖ ʻʻₖ symFldCls R)) (qiffMp ((qrelFam (qgivenAncestral R)).mem Λₖ
      (symFldCls R))) fun x => qclash (A := Arg.app k x ∈ₖ (Λₖ : Sym V (.cls k))) (qeqTake (qturnUnder (qsyl (QL.t3_27
        _ _)
        (QL.t3_27 _ _))) (qsyl (qsyl (qsyl (qancSelf (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t2_2 _ _)) (QL.t2_2 _ _))
          (qiffMpr (qmemFam R✱ₖ _ _)))) (qput (qsym24_105 _))) (QL.t2_01 _))
    (qiffMpr ((qrelField.is hR).at ((qmapImg R✱ₖ⃡ₖ).ext (qextNeg (qextMemCls Λₖ)))))
/-- ✱97·13 `⊢ . R⃡_✱'x = R⃗_✱'x ∪ R⃖_✱'x`. R⃡_✱ is R⃡ of R_✱ and not (R⃡)_✱, which "is unmeaning, since R⃡ is never a
    homogeneous relation" (p. 657). x has the premise that some φ! gives it, which PM does not print. -/
theorem q97_13 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ) :=
  have g := qgivenAncestral (S := S) R
  have f := (qrelFam g).is hx
  have c : QThm S (imp (symDesc (𝐂ₖ ʻₖ R✱ₖ) fun γ => x ∈ₖ γ) (symHolds x R✱ₖ x)) := qsyl (qsyl (qiffMp (qinField R✱ₖ x))
    (qiffMp (qsym33_132 R✱ₖ x))) (qexOut (QL.t2_08 _) fun _ => qorOut (QL.t3_27 _ _)
      (qancSelf (qancLeft (QL.t3_27 _ _))) (qancSelf (qancRight (QL.t3_27 _ _))))
  QThm.mp (qsymEqI ((qkfunFam R✱ₖ).1 x) (qgivenUnion (symRefCls R✱ₖ x) (symRelCls R✱ₖ x)) fun _ =>
      qiffTrans (qmemFam R✱ₖ x _) (qiffTrans (qiffI (qorOut (QL.t2_08 _) (qorOut (QL.t3_27 _ _)
          (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (qsyl (qextPut (G := fun a => symHolds a R✱ₖ x) (qextHoldsL R✱ₖ x)
            (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) c)) (QL.t2_2 _ _)))
          (qsyl (QL.t3_27 _ _) (qorIn _ _)))
        (qorOut (QL.t2_08 _) (qsyl (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (QL.t2_2 _ _)) (qsyl (QL.t3_27 _ _) (qorIn _
          _))))
      (qiffTrans (qorCongr (qiffSymm (qmemReferents R✱ₖ _ x)) (qiffSymm (qmemRelata R✱ₖ x _)))
        (qiffSymm (qsym22_34 _ _ _)))))
    (qiffMpr (f.at3 ((qrelReferents R✱ₖ).is hx) ((qrelRelata R✱ₖ).is hx) (G := fun α β γ => α =ₖ β ∪ₖ γ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ γ => (qmapUnionL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ β => (qmapUnionR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱97·14 `⊢ : R ∈ 1 → 1 . xR_✱y . ⊃ . R⃡_✱'x = R⃡_✱'y` [✱96·32 . ✱97·13] -/
theorem q97_14 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃡ₖ ʻₖ y) fun β => α =ₖ β)) := sorry
/-- ✱97·15 `⊢ : R ∈ 1 → 1 . x ∈ R⃡_✱'y . ⊃ . R⃡_✱'x = R⃡_✱'y` -/
theorem q97_15 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃡ₖ ʻₖ y) fun α => x ∈ₖ α)) (symDesc (R✱ₖ⃡ₖ ʻₖ x)
      fun α => symDesc (R✱ₖ⃡ₖ ʻₖ y) fun β => α =ₖ β)) := sorry
/-- ✱97·16 `⊢ : R ∈ 1 → 1 . ⊃ . R⃡_✱''C'R ∈ Cls ex² excl` -/
theorem q97_16 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐂ₖ ʻₖ R) fun α => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱97·17 `⊢ . R⃡_✱'x = R⃡_po'x = R⃗_✱'x ∪ R⃖_po'x = R⃗_po'x ∪ R⃖_✱'x`. x has the premise that some φ! gives it, which
    PM does not print. -/
theorem q97_17 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (QF.and (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ)) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => symDesc
      (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun γ => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) := sorry
/-- ✱97·18 `⊢ . C'(R ⥏ R⃡'x) = R⃡'x`. R and x have the premise that some φ! gives each, which PM does not print. -/
theorem q97_18 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂ₖ (fun α => R ⥏ₖ α) (R⃡ₖ ʻₖ x)) fun α => symDesc (R⃡ₖ ʻₖ x) fun β => α =ₖ β) := sorry

/-! ## ✱97·2 to ✱97·242: families with a beginning, and one family -/
/-- ✱97·2 `⊢ : xBR . ⊃ . R⃡_✱'x = R⃖_✱'x` -/
theorem q97_2 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symHolds x 𝐁ₖ R) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α =ₖ β)) := sorry
/-- ✱97·21 `⊢ : R ∈ 1 → 1 . ⊃ . R⃡_✱''s'gen'R = R⃖_✱''B⃗'R` -/
theorem q97_21 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃡ₖ ʻʻₖ sʻ𝐠𝐞𝐧ʻR =ₖ R✱ₖ⃖ₖ ʻʻₖ α)) := sorry
/-- ✱97·22 `⊢ : R ∈ 1 → 1 . ⊃ . R⃖_✱''B⃗'R ∪ R⃡_✱''p'ᗡ''Pot'R = R⃡_✱''C'R` [✱97·21 . ✱93·37] -/
theorem q97_22 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symPot R fun lam => symDesc (𝐂ₖ ʻₖ R)
      fun β => (R✱ₖ⃖ₖ ʻʻₖ α) ∪ₖ (R✱ₖ⃡ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam) =ₖ R✱ₖ⃡ₖ ʻʻₖ β)) := sorry
/-- ✱97·23 `⊢ :: R⃡''C'R ∈ 0 ∪ 1 . ≡ :. x, y ∈ C'R . ⊃_{x,y} : x = y . ∨ . xRy . ∨ . yRx`. R has the premise that some
    φ! gives it, which PM does not print. -/
theorem q97_23 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R y)) (symHolds y R x)))) := sorry
/-- ✱97·231 `⊢ :. R⃡''C'R ∈ 0 ∪ 1 . ≡ : x ∈ C'R . ⊃_x . C'R = R⃗'x ∪ ι'x ∪ R⃖'x`. Line (1) of the Dem. has ⊃ for ⊃_x,
    and is false so, in both editions. R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_231 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ) (symAll fun x => imp
      (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => symDesc
      (ιₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α =ₖ β ∪ₖ γ ∪ₖ δ))) := sorry
/-- ✱97·24 `⊢ :. R⃡_✱''C'R ∈ 0 ∪ 1 . ≡ : x ∈ C'R . ⊃_x . C'R = R⃗_✱'x ∪ R⃖_✱'x`. R has the premise that some φ! gives
    it, which PM does not print. -/
theorem q97_24 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ) (symAll fun x => imp
      (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) := sorry
/-- ✱97·241 `⊢ :: R⃡_✱''C'R ∈ 0 ∪ 1 . ≡ :. x, y ∈ C'R . ⊃_{x,y} : xR_✱y . ∨ . yR_✱x`. R has the premise that some φ!
    gives it, which PM does not print. -/
theorem q97_241 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (symHolds x R✱ₖ y) (symHolds y R✱ₖ x)))) := sorry
/-- ✱97·242 `⊢ :: R⃡_✱''C'R ∈ 0 ∪ 1 . ≡ :. x, y ∈ C'R . ⊃_{x,y} : x = y . ∨ . xR_poy . ∨ . yR_pox :. ≡ :. R⃡_po''C'R ∈ 0
    ∪ 1` [✱91·542 . ✱97·23 . ✱91·504] R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_242 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y)) (symHolds y R₍ₚₒ₎ₖ x))))
      (iff (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y)) (symHolds y R₍ₚₒ₎ₖ x))) (symDesc (𝐂ₖ ʻₖ R)
      fun α => symDesc 𝟎ₖ fun κ => R₍ₚₒ₎ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ))) := sorry

/-! ## ✱97·3 to ✱97·38: selections from the families and from the generations -/
/-- ✱97·3 `⊢ . R⃖_✱ ↾ B⃗'R ∈ 1 → 1`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_3 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃖ₖ ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := sorry
/-- ✱97·301 `⊢ . I ↾ B⃗'R ∈ (R̆_✱)_Δ'B⃗'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_301 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia R✱ₖ̆ₖ𝚫ₖ (fun γ => γ) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => 𝐈ₖ ↾ₖ
      α ∈ₖ μ) := sorry
/-- ✱97·31 `⊢ . (B⃗'R) ↿ Cnv'R⃖_✱ ∈ ∈_Δ'R⃖_✱''B⃗'R . D'{(B⃗'R) ↿ Cnv'R⃖_✱} = B⃗'R`. In the second formula both
    descriptions under D' have the scope of ✱30·02, written out. R has the premise that some φ! gives it, which PM does
    not print. -/
theorem q97_31 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => α ↿ₖ N ∈ₖ μ) (symDesc (fun X => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symHolds X 𝐃ₖ (α ↿ₖ N)) fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => γ =ₖ β)) := sorry
/-- ✱97·32 `⊢ . B⃗'R ∈ D''∈_Δ'R⃖_✱''B⃗'R` [✱97·31] R has the premise that some φ! gives it, which PM does not print. -/
theorem q97_32 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R))
      fun μ => α ∈ₖ 𝐃ₖ ʻʻₖ μ) := sorry
/-- ✱97·33 `⊢ : R ∈ 1 → 1 . α ⊂ s'R⃡_✱''β . β ⊂ s'R⃡_✱''α . ⊃ . R⃡_✱''α = R⃡_✱''β` -/
theorem q97_33 [Reducibility S] (R : Sym V (.rel k k)) (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ β)) (β ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ α))
      (R✱ₖ⃡ₖ ʻʻₖ α =ₖ R✱ₖ⃡ₖ ʻʻₖ β)) := sorry
/-- ✱97·34 `⊢ : R ∈ 1 → 1 . β ∈ D''∈_Δ'R⃡_✱''α . ⊃ . R⃡_✱''α = R⃡_✱''β` -/
theorem q97_34 [Reducibility S] (R : Sym V (.rel k k)) (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (R✱ₖ⃡ₖ ʻʻₖ α)) fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ))
      (R✱ₖ⃡ₖ ʻʻₖ α =ₖ R✱ₖ⃡ₖ ʻʻₖ β)) := sorry
/-- ✱97·341 `⊢ : R ∈ 1 → 1 . β ∈ D''∈_Δ'R⃖_✱''B⃗'R . ⊃ . R⃡_✱''β = R⃖_✱''B⃗'R` [✱97·34 B⃗'R/α . ✱97·2] -/
theorem q97_341 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => R✱ₖ⃖ₖ ʻʻₖ γ) (𝐁ₖ⃗ₖ ʻₖ R))
      fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃡ₖ ʻʻₖ β =ₖ R✱ₖ⃖ₖ ʻʻₖ α)) := sorry
/-- ✱97·35 `⊢ : R ∈ Cls → 1 . T ∈ Potid'R . B⃗'R ⊂ D'T . ⊃ . Cnv'{(R⃖_✱ ↾ B⃗'R) | T} ∈ ∈_Δ'R⃖_✱''B⃗'R . ᗡ'{(R⃖_✱ ↾ B⃗'R)
    | T} = T̆''B⃗'R` -/
theorem q97_35 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (QF.and (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun α => R✱ₖ⃖ₖ ↾ₖ α ❘ₖ T)
      (𝐁ₖ⃗ₖ ʻₖ R)) fun N => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => N ∈ₖ μ)
      (symDesc (symFnVia ᗡₖ (fun α => R✱ₖ⃖ₖ ↾ₖ α ❘ₖ T) (𝐁ₖ⃗ₖ ʻₖ R)) fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => γ =ₖ T̆ₖ ʻʻₖ β))) := sorry
/-- ✱97·36 `⊢ : R ∈ Cls → 1 . T ∈ Potid'R . B⃗'R ⊂ D'T . ⊃ . T̆''B⃗'R ∈ D''∈_Δ'R⃖_✱''B⃗'R` [✱97·35] -/
theorem q97_36 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => T̆ₖ ʻʻₖ α ∈ₖ 𝐃ₖ ʻʻₖ μ)) := sorry
/-- ✱97·37 `⊢ : R ∈ 1 → 1 . ᗡ'R ⊂ D'R . ⊃ . gen'R ⊂ D''∈_Δ'R⃖_✱''B⃗'R` -/
theorem q97_37 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => 𝐠𝐞𝐧ʻR ⊂ₖ 𝐃ₖ ʻʻₖ μ)) := sorry
/-- ✱97·38 `⊢ : R ∈ 1 → 1 . ᗡ'R ⊂ D'R . ⊃ . R⃖_✱''B⃗'R ⊂ D''∈_Δ'gen'R` -/
theorem q97_38 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => symDesc (ϵₖ𝚫ₖ ʻₖ 𝐠𝐞𝐧ʻR) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)) := sorry

/-! ## ✱97·4 to ✱97·47: families that end -/
/-- ✱97·4 `⊢ : S ∈ Pot'R . ⊃ . S̆''B⃗'R̆ = Λ` -/
theorem q97_4 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => T̆ₖ ʻʻₖ α =ₖ Λₖ)) := sorry
/-- ✱97·401 `⊢ :. x ∈ D'R : S ∈ Pot'R . xSy . ⊃_{S,y} . y ∈ D'R : ⊃ : S ∈ Pot'R . ⊃_S . x ∈ D'S` -/
theorem q97_401 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symAll fun T => symAll fun y => imp
      (QF.and (symPot R fun lam => T ∈ₖ lam) (symHolds x T y)) (symDesc (𝐃ₖ ʻₖ R) fun α => y ∈ₖ α)))
      (symAll fun T => imp (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ T) fun α => x ∈ₖ α))) := sorry
/-- ✱97·402 `⊢ :. R ∈ Cls → 1 . x ∈ D'R : (∃S) . S ∈ Pot'R . x ∼∈ D'S : ⊃ . (∃S) . S ∈ Pot'R . S̆'x ∈ B⃗'R̆`. The print
    (p. 662) lacks x ∈ D'R, and is false for every x outside D'R, as for R = Λ̇: `check_star97_402_as_printed`. The
    second edition has the condition (p. 631). -/
theorem q97_402 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α)) (symEx fun T => QF.and
      (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ T) fun α => x ∼∈ₖ α))) (symEx fun T => QF.and
      (symPot R fun lam => T ∈ₖ lam) (symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α))) := sorry
/-- ✱97·403 `⊢ : R ∈ Cls → 1 . x ∈ B⃗'R . T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ⊃ . (∃S) . S ∈ Pot'R . x ∼∈ D'S` -/
theorem q97_403 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
      (symPot R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ T̆ₖ ʻʻₖ β)) (symEx fun U => QF.and (symPot R fun lam => U ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ U)
      fun α => x ∼∈ₖ α))) := sorry
/-- ✱97·41 `⊢ : R ∈ Cls → 1 . x ∈ B⃗'R . T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ⊃ . (∃S) . S ∈ Pot'R . S̆'x ∈ B⃗'R̆`
    [✱97·402·403] -/
theorem q97_41 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
      (symPot R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ T̆ₖ ʻʻₖ β)) (symEx fun U => QF.and (symPot R fun lam => U ∈ₖ lam) (symDesc (Ŭₖ ʻₖ x)
      fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α))) := sorry
/-- ✱97·42 `⊢ : R ∈ 1 → 1 . x ∈ B⃗'R . S, T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . S̆'x ∈ B⃗'R̆ . ⊃ . S = T` -/
theorem q97_42 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ Ŭₖ ʻʻₖ β)) (symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ)
      fun α => v ∈ₖ α)) (T =ₖ U)) := sorry
/-- ✱97·43 `⊢ : R ∈ 1 → 1 . T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ⊃ . B⃗'R ⊂ D'T` -/
theorem q97_43 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ)
      fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ T̆ₖ ʻʻₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) := sorry
/-- ✱97·44 `⊢ : R ∈ 1 → 1 . S, T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ∃!S̆''B⃗'R . ⊃ . B⃗'R ⊂ D'S` -/
theorem q97_44 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam))
      (symPot R fun lam => U ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ Ŭₖ ʻʻₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => ∃!ₖ (T̆ₖ ʻʻₖ α))) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) := sorry
/-- ✱97·45 `⊢ : R ∈ 1 → 1 . B⃗'R̆ ∈ gen'R . ⊃ . gen'R − ι'Λ ⊂ D''∈_Δ'R⃖_✱''B⃗'R` -/
theorem q97_45 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => α ∈ₖ 𝐠𝐞𝐧ʻR)) (symDesc (ιₖ ʻₖ Λₖ)
      fun κ => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => (𝐠𝐞𝐧ʻR) −ₖ κ ⊂ₖ 𝐃ₖ ʻʻₖ μ)) := sorry
/-- ✱97·46 `⊢ : R ∈ 1 → 1 . B⃗'R̆ ∈ gen'R . ⊃ . R⃖_✱''B⃗'R ⊂ D''∈_Δ'(gen'R − ι'Λ)` -/
theorem q97_46 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => α ∈ₖ 𝐠𝐞𝐧ʻR)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => symDesc (symFnVia ϵₖ𝚫ₖ (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) (ιₖ ʻₖ Λₖ)) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)) := sorry
/-- ✱97·47 `⊢ : R ∈ 1 → 1 . B⃗'R̆ ∈ gen'R ∪ ι'Λ . ⊃ . gen'R − ι'Λ ⊂ D''∈_Δ'R⃖_✱''B⃗'R . R⃖_✱''B⃗'R ⊂ D''∈_Δ'(gen'R −
    ι'Λ)`. The print (p. 664) has a stray mark before gen'R in the conclusion; the second edition has nothing there (p.
    632). -/
theorem q97_47 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (ιₖ ʻₖ Λₖ)
      fun κ => α ∈ₖ 𝐠𝐞𝐧ʻR ∪ₖ κ)) (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => (𝐠𝐞𝐧ʻR) −ₖ κ ⊂ₖ 𝐃ₖ ʻʻₖ μ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => symDesc (symFnVia ϵₖ𝚫ₖ (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) (ιₖ ʻₖ Λₖ)) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ))) := sorry

/-! ## ✱97·5 to ✱97·58: circular families -/
/-- ✱97·5 `⊢ : R ∈ Cls → 1 . xR_pox . xR_poy . ⊃ . yR_pox` -/
theorem q97_5 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y))
      (symHolds y R₍ₚₒ₎ₖ x)) := sorry
/-- ✱97·501 `⊢ : R ∈ 1 → Cls . xR_pox . yR_pox . ⊃ . xR_poy` [Proof as in ✱97·5] -/
theorem q97_501 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds y R₍ₚₒ₎ₖ x))
      (symHolds x R₍ₚₒ₎ₖ y)) := sorry
/-- ✱97·51 `⊢ : R ∈ 1 → 1 . xR_pox . ⊃ . R⃡_✱'x = R⃗_✱'x = R⃖_✱'x = R⃖_✱'x ∩ R⃗_✱'x` [✱97·5·501·17] -/
theorem q97_51 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x))
      (QF.and (QF.and (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α =ₖ β)) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun γ => α =ₖ β ∩ₖ γ))) := sorry
/-- ✱97·52 `⊢ : R ∈ 1 → 1 . xR_pox . xR_poy . ⊃ . R⃡_✱'x = R⃖_✱'x ∩ R⃗_✱'y` [✱97·5·501·51·14] -/
theorem q97_52 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y))
      (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun γ => α =ₖ β ∩ₖ γ)) := sorry
/-- ✱97·53 `⊢ : R ∈ 1 → 1 . P ∈ Pot'R . xPx . y ∈ R⃡_✱'x . ⊃ . yPy` [✱92·132·133] -/
theorem q97_53 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => P ∈ₖ lam)) (symHolds x P x))
      (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α)) (symHolds y P y)) := sorry
/-- ✱97·54 `⊢ : R ∈ 1 → 1 . xR_pox . ⊃ . (∃P) . P ∈ Pot'R . P ↾ R⃡_✱'x = I ↾ R⃡_✱'x` [✱97·53] -/
theorem q97_54 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symEx fun P => QF.and
      (symPot R fun lam => P ∈ₖ lam) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃡ₖ ʻₖ x) fun β => P ↾ₖ
      α =ₖ 𝐈ₖ ↾ₖ β))) := sorry
/-- ✱97·55 `⊢ :: R ∈ 1 → 1 . ⊃ :. y ∈ R⃡_✱'x . ⊃_y . yR_poy : ∨ : y ∈ R⃡_✱'x . ⊃_y . ∼(yR_poy)` -/
theorem q97_55 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (.or (symAll fun y => imp (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α)
      (symHolds y R₍ₚₒ₎ₖ y)) (symAll fun y => imp (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α)
      (.neg (symHolds y R₍ₚₒ₎ₖ y))))) := sorry
/-- ✱97·56 `⊢ :. R ∈ 1 → 1 . x ∈ B⃗'R . ⊃ : y ∈ R⃡_✱'x . ⊃_y . ∼(yR_poy)` [✱96·23·1 . ✱97·55] -/
theorem q97_56 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α)) (symAll fun y => imp
      (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α) (.neg (symHolds y R₍ₚₒ₎ₖ y)))) := sorry
/-- ✱97·57 `⊢ :. R ∈ 1 → 1 . x ∈ s'gen'R . ⊃ : y ∈ R⃡_✱'x . ⊃_y . ∼(yR_poy)` [✱97·21·56] -/
theorem q97_57 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (x ∈ₖ sʻ𝐠𝐞𝐧ʻR)) (symAll fun y => imp (symDesc (R✱ₖ⃡ₖ ʻₖ x)
      fun α => y ∈ₖ α) (.neg (symHolds y R₍ₚₒ₎ₖ y)))) := sorry
/-- ✱97·58 `⊢ :. R ∈ 1 → Cls . ⊃ : x ∈ s'gen'R . ⊃ . R⃡_✱'x ⊂ s'gen'R : x ∈ p'ᗡ''Pot'R . ⊃ . R⃡_✱'x ⊂ p'ᗡ''Pot'R`. In
    the last two formulas of the Dem. the print has R⃡_✱''s'gen'R ⊂ s'gen'R and the like, where the left side is a class
    of classes; the second edition puts s' before it (p. 634). -/
theorem q97_58 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and (imp (x ∈ₖ sʻ𝐠𝐞𝐧ʻR) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => α ⊂ₖ sʻ𝐠𝐞𝐧ʻR))
      (imp (symPot R fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) (symPot R fun lam => symDesc (R✱ₖ⃡ₖ ʻₖ x)
      fun α => α ⊂ₖ pʻᗡₖ ʻʻₖ lam)))) := sorry

/-! ## The printed form of ✱97·402 -/
/-- ✱97·402 as the print of 1910 has it (p. 662), without x ∈ D'R. -/
@[reducible] def QF.printed97_402 (R : Sym V (.rel k k)) (x : Sym V k) : QF V :=
  imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ T)
    fun α => x ∼∈ₖ α))) (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (symDesc (T̆ₖ ʻₖ x)
    fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α))
/-- ✱97·402 as printed is refuted by R = Λ̇, for any x. -/
theorem refute97_402 [Reducibility S] (x : Sym V k) :
    QThm S (.neg (QF.printed97_402 (Λ̇ₖ : Sym V (.rel k k)) x)) :=
  let N : Sym V (.rel k k) := Λ̇ₖ
  have g : QThm S (symGiven N) := qgivenRNull
  have n : Kind.Ext S (Arg.el (.rel k k)) fun T : Sym V (.rel k k) => .neg (x ∈ₖ symDomCls T) :=
    qkfunDom.ext (qextNeg (qextMemCls x))
  have z : QThm S (.neg (x ∈ₖ symDomCls N)) := QThm.mp (qdomOut (QL.t2_08 _) fun _ => qclash (QL.t3_27 _ _)
    (qput (qrnone _ _))) (QL.t2_01 _)
  qrefuteImp (qandI (QThm.mp q72_1 (qoneR (QL.t2_08 _))) (QThm.mp (qandI (q91_351 g) (QThm.mp z
      (qiffMpr ((qrelDom.is g).at (qextNeg (qextMemCls x)))))) (qexIn (G := fun T => QF.and
        (symPot N fun lam => T ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ T) fun α => x ∼∈ₖ α))
          (Kind.ext_and (qextMemDesc _) (qextDescCond (fun X Y => symHolds X 𝐃ₖ Y) (fun X => qextHoldsR 𝐃ₖ X) _))
            (qput g) (QL.t2_08 _))))
    (qexOut (C := symHolds x N x) (QL.t2_08 _) fun τ => qclash (A := x ∈ₖ symDomCls (Arg.app (.rel k k) τ))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf)
        (qexOut (QL.t2_08 _) fun _ => qdomHas (qconvOut (QL.t3_27 _ _)))))
      (qtsInd (φ := fun T => .neg (x ∈ₖ symDomCls T)) n (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (fun _ =>
        qput (QThm.mp (qdomOut (QL.t2_08 _) fun _ => qprodOut (QL.t3_27 _ _) fun _ => qclash (qsyl (QL.t3_27 _ _)
          (QL.t3_27 _ _)) (qput (qrnone _ _))) (QL.t2_01 _))) (qput z))) (qrnone x x)
/-- ✱97·402 is false as printed: with R = Λ̇ the hypothesis holds of every x, and S̆'x exists for no power S. x is here
    a class, Λ. -/
theorem check_star97_402_as_printed [Reducibility S] :
    QThm S (.neg (QF.printed97_402 (Λ̇ₖ : Sym V (.rel (.cls k) (.cls k))) Λₖ)) := refute97_402 Λₖ
end PM
