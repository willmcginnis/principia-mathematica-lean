import PM.Star96
/-!
  ✱97: analysis of the field of a relation into families (1910 print, pp. 654–666; summary pp. 654–655, numbered items
  pp. 656–666). The print has 52 numbered items: the definition ✱97·01 (p. 656) and 51 propositions, ✱97·1 to ✱97·58.

    ✱97·01   R⃡'x = R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x   Df   (`QF.symFamily`, `R⃡ₖ`)

  What the number is for: R⃡_✱'x, the ancestry and posterity of x together. For a one-one R these families exclude one
  another, and are open or circular. If the ends B⃗'R̆ form a generation, or there are none, each generation that is not
  null is the domain of a selection from the families that start from beginnings, and each of these families that of a
  selection from those generations (✱97·47).

  All 51 are proved here. PM's S is `T` in Lean, where S names the system, and where S and T both occur PM's T is `U`.

  Types. R relates things of one kind k, and R⃡ relates classes of such things to such things. R⃡_✱ is R⃡ for R_✱ (p.
  657).

  Given. R⃡ is a relation, though PM defines only R⃡'x, since it writes R⃡''C'R. Some φ! gives it whatever R is; it is
  Λ̇ if none gives R. For R_✱ and R_po, which are given, `qrelFam` has no premise. 0 is a description, ι'Λ (✱54·01).

  Conditions that PM does not print. 14 of the 51 have a premise, on 15 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On R: ✱97·11, ·12, ·23, ·231, ·24, ·241, ·242, ·3, ·301, ·31 and ·32.
  - On x: ✱97·13 and ·17.
  - On R and x: ✱97·18.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 37
  ask no such thing of their letters. Without the premises on any of its letters none of the 14 is a theorem for every
  Lean function in their place (the counter-models at the end, one for each of the 15 letters). For relations between
  terms and classes of terms each of the premises is a theorem; three such cases are in `check_star97_terms`.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In ∈_Δ'R⃖_✱''B⃗'R, (R̆_✱)_Δ'B⃗'R, ∈_Δ'(gen'R − ι'Λ), C'(R ⥏ R⃡'x) and Cnv'{(R⃖_✱ ↾ B⃗'R)
  | T} the inner description has the scope of ✱30·02 (`QF.symFnVia`). D'{(B⃗'R) ↿ Cnv'R⃖_✱} holds two, and there the
  scope is written out.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The transcription has Cls² excl for the Cls ex² excl of the print in ✱97·16, and a
  ∼ too many in ✱97·41. ✱97·402 is false in the print (`check_star97_402_as_printed`) and is mended here, as in the
  second edition. Line (1) of the Dem. of ✱97·231 is false as it stands, in both editions.
  Every line of the Dem.s was also read, once, for a line that is false or needs a hypothesis that is not printed.
  Beside line (1) of the Dem. of ✱97·231 and the Dem. of ✱97·402 none was found. The formula before ✱97·3 (p. 660)
  lacks ∈_Δ' and has no meaning without; the second edition has it (p. 628). No program tried the lines.

  The ledger `data/star97_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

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
    (qsyl (qeqTransUnder (qsyl ((qkfunReferents R).2 x x') (qmapUnionL _ _ _)) (qsyl (KMap.comp (qmapInterL (symFldCls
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
          (KMap.comp (qmapUnionL _) (KMap.comp (qmapUnionR β) (qmapInterL _))).ext e)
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
/-- ✱97·1 `⊢ :. y ∈ R⃡'x . ≡ : yRx . ∨ . y = x . x ∈ C'R . ∨ . xRy`. PM's Dem. (`qmemFam`). -/
theorem q97_1 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symDesc (R⃡ₖ ʻₖ x) fun α => y ∈ₖ α) (.or (.or (symHolds y R x) (QF.and (y =ₖ x)
      (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α))) (symHolds x R y))) :=
  qiffOfBoth (qfamDescGiven R x _) (qorOut (QL.t2_08 _) (qorOut (QL.t3_27 _ _)
      (qcomp (qsyl (QL.t3_27 _ _) (qholdsGivenM _ _ _)) (qsyl (QL.t3_27 _ _) (qholdsRight _ _ _)))
      (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qfieldGiven R _)) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qeqGivenR _ _))))
      (qcomp (qsyl (QL.t3_27 _ _) (qholdsGivenM _ _ _)) (qsyl (QL.t3_27 _ _) (qholdsLeft _ _ _))))
    (qimpIffTransR (qfamUnder (QL.t3_26 _ _) (QL.t3_27 _ _) (qextMemCls y)) (qmemFam R x y))
/-- ✱97·101 `⊢ : y ∈ R⃡'x . ≡ . x ∈ R⃡'y`. PM's Dem., by ✱97·1. -/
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
/-- ✱97·11 `⊢ . s'R⃡''C'R = C'R`. PM's Dem. Every term of the field is in its own family, and every family is in the
    field (`qmemFam`). R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_11_without_given`). -/
theorem q97_11 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => sʻR⃡ₖ ʻʻₖ α =ₖ β) :=
  have c := qrelField.is hR
  have f := qrelFam hR
  QThm.mp (qsymEqI (qgivenSum _) (qrelField.1.1 R) fun φ =>
    let y := Arg.app k φ
    qiffTrans (f.sumAt _ φ) (qiffI
      (qexOut (QL.t2_08 _) fun _ =>
        qorOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qmemFam R _ y)))
          (qorOut (QL.t3_27 _ _) (qfieldLeft (QL.t3_27 _ _))
            (qextPut (G := fun z => z ∈ₖ symFldCls R) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
              (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qinField R _)))))
          (qfieldRight (QL.t3_27 _ _)))
      (qexIn (G := fun x => QF.and (x ∈ₖ symFldCls R) (y ∈ₖ symFamCls R x))
        (Kind.ext_and (qextMem _) (f.1.ext (qextMemCls y))) (qput ((Arg.isKind _).red_p φ))
        (qcomp (QL.t2_08 _) (qsyl (qsyl (qsyl (qcomp (qeqSelf (qput ((Arg.isKind _).red_p φ)))
          (qiffMpr (qinField R y))) (qorIn _ _)) (QL.t2_2 _ _)) (qiffMpr (qmemFam R y y)))))))
    (qiffMpr (c.at2 c (G := fun α β => sʻR⃡ₖ ʻʻₖ α =ₖ β)
      (fun _ => (KMap.comp qmapSum (qmapImg _)).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => Kind.ext_eqR (Arg.isKind _) _))
/-- x ∈ R⃗'x ∪ (ι'x ∩ C'R) ∪ R⃖'x, for the class, asserts that some φ! gives R and x. -/
theorem qfamBoth [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (x ∈ₖ symFamCls R x) (QF.and (symGiven R) (symGiven x))) :=
  qsyl (qsyl (qiffMp (qmemFam R x x)) (qiffMpr (q97_1 R x x))) (qfamDescGiven R x _)
/-- ✱97·111 `⊢ : x ∈ C'R . ≡ . x ∈ R⃡'x . ≡ . ∃!R⃡'x`. PM's Dem., by ✱97·1, x being in C'R or its family null. -/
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
/-- ✱97·12 `⊢ . Λ ∼∈ R⃡_✱''C'R`. PM's Dem. The lemma of ✱97·101: x is in its own family. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star97_12_without_given`). -/
theorem q97_12 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => Λₖ ∼∈ₖ R✱ₖ⃡ₖ ʻʻₖ α) :=
  QThm.mp (QThm.mp (qexOut (C := .neg (Λₖ ∈ₖ R✱ₖ⃡ₖ ʻʻₖ symFldCls R)) (qiffMp ((qrelFam (qgivenAncestral R)).mem Λₖ
      (symFldCls R))) fun x => qclash (A := Arg.app k x ∈ₖ (Λₖ : Sym V (.cls k))) (qeqTake (qturnUnder (qsyl (QL.t3_27
        _ _)
        (QL.t3_27 _ _))) (qsyl (qsyl (qsyl (qancSelf (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t2_2 _ _)) (QL.t2_2 _ _))
          (qiffMpr (qmemFam R✱ₖ _ _)))) (qput (qsym24_105 _))) (QL.t2_01 _))
    (qiffMpr ((qrelField.is hR).at ((qmapImg R✱ₖ⃡ₖ).ext (qextNeg (qextMemCls Λₖ)))))
/-- ✱97·13 `⊢ . R⃡_✱'x = R⃗_✱'x ∪ R⃖_✱'x`. PM's Dem. At a member, x being its own ancestor if it is in the field
    (`qancSelf`), for ✱97·1. R⃡_✱ is R⃡ of R_✱ and not (R⃡)_✱, which "is unmeaning, since R⃡ is never a homogeneous
    relation" (p. 657). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_13_without_given`). -/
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
/-- A member of the ancestral family of x precedes or follows x in the ancestral, and conversely. -/
theorem qfamAncAt [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (y ∈ₖ symFamCls R✱ₖ x) (.or (symHolds y R✱ₖ x) (symHolds x R✱ₖ y))) :=
  have c : QThm S (imp (symDesc (𝐂ₖ ʻₖ R✱ₖ) fun γ => x ∈ₖ γ) (symHolds x R✱ₖ x)) :=
    qsyl (qsyl (qiffMp (qinField R✱ₖ x)) (qiffMp (qsym33_132 R✱ₖ x))) (qexOut (QL.t2_08 _) fun _ =>
      qorOut (QL.t3_27 _ _) (qancSelf (qancLeft (QL.t3_27 _ _))) (qancSelf (qancRight (QL.t3_27 _ _))))
  qiffTrans (qmemFam R✱ₖ x y) (qiffI
    (qorOut (QL.t2_08 _) (qorOut (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _))
      (qsyl (qextPut (G := fun a => symHolds a R✱ₖ x) (qextHoldsL R✱ₖ x)
        (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) c)) (QL.t2_2 _ _)))
      (qsyl (QL.t3_27 _ _) (qorIn _ _)))
    (qorOut (QL.t2_08 _) (qsyl (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (QL.t2_2 _ _))
      (qsyl (QL.t3_27 _ _) (qorIn _ _))))
/-- The ancestral family class is the union of the two classes of relatives, for any R and x. -/
theorem qfamAncUnion [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (symFamCls R✱ₖ x =ₖ symRefCls R✱ₖ x ∪ₖ symRelCls R✱ₖ x) :=
  qsymEqI ((qkfunFam _).1 _) (qgivenUnion _ _) fun _ =>
    qiffTrans (qfamAncAt R x _) (qiffSymm (qpostComparable R x _))
/-- If H gives x and y, equality of their ancestral families under H is equality of the classes. -/
theorem qfamEqAt [Reducibility S] {H : QF V} (R : Sym V (.rel k k)) {x y : Sym V k}
    (gx : QThm S (imp H (symGiven x))) (gy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃡ₖ ʻₖ y) fun β => α =ₖ β)
      (symFamCls R✱ₖ x =ₖ symFamCls R✱ₖ y))) :=
  have f := qrelFam (qgivenAncestral (S := S) R)
  f.at2Under f gx gy (G := symEq) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _
/-- ✱97·14 `⊢ : R ∈ 1 → 1 . xR_✱y . ⊃ . R⃡_✱'x = R⃡_✱'y` [✱96·32 . ✱97·13] The hint. By ✱96·32, with ✱97·13 for the
    class (`qfamAncUnion`). -/
theorem q97_14 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃡ₖ ʻₖ y) fun β => α =ₖ β)) :=
  have a := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)
  have gx := qsyl a (qholdsLeft _ _ _)
  have gy := qsyl a (qholdsRight _ _ _)
  have e := qmpIff (q96_32 R x y) (qimpIffTrans ((qrelReferents R✱ₖ).atUnder gx
    (G := fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun γ =>
      symDesc (R✱ₖ⃖ₖ ʻₖ y) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)
    (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ =>
      (qmapUnionL _).ext (Kind.ext_eqL (Arg.isKind _) _)))
    (qthreeUnder (qrelRelata R✱ₖ) (qrelReferents R✱ₖ) (qrelRelata R✱ₖ) gx gy gy
      (G := fun β γ δ => symRefCls R✱ₖ x ∪ₖ β =ₖ γ ∪ₖ δ)
      (fun _ _ => (qmapUnionR _).ext (Kind.ext_eqL (Arg.isKind _) _))
      (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  qmprIff (qeqTransUnder (qput (qfamAncUnion R x)) (qeqTransUnder e (qturnUnder (qput (qfamAncUnion R y)))))
    (qfamEqAt R gx gy)
/-- Under H, for one-one R and x in the ancestral family class of y, the family classes are equal. -/
theorem qfamSame [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (m : QThm S (imp H (x ∈ₖ symFamCls R✱ₖ y))) :
    QThm S (imp H (symFamCls R✱ₖ x =ₖ symFamCls R✱ₖ y)) :=
  have t := fun a b : Sym V k =>
    have r := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds a R✱ₖ b)
    qmpIff (q97_14 R a b) (qfamEqAt R (qsyl r (qholdsLeft _ _ _)) (qsyl r (qholdsRight _ _ _)))
  qorOut (qsyl m (qiffMp (qfamAncAt R y x)))
    (qsyl (qcomp (qweak o) (QL.t3_27 _ _)) (t x y))
    (qturnUnder (qsyl (qcomp (qweak o) (QL.t3_27 _ _)) (t y x)))
/-- Membership in R⃡'x is membership in the family class, for any R, x and y. -/
theorem qfamMemAt [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symDesc (R⃡ₖ ʻₖ x) fun α => y ∈ₖ α) (y ∈ₖ symFamCls R x)) :=
  qiffTrans (q97_1 R x y) (qiffSymm (qmemFam R x y))
/-- ✱97·15 `⊢ : R ∈ 1 → 1 . x ∈ R⃡_✱'y . ⊃ . R⃡_✱'x = R⃡_✱'y`. PM's Dem. By ✱97·14 in each of the two cases
    (`qfamSame`). -/
theorem q97_15 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃡ₖ ʻₖ y) fun α => x ∈ₖ α)) (symDesc (R✱ₖ⃡ₖ ʻₖ x)
      fun α => symDesc (R✱ₖ⃡ₖ ʻₖ y) fun β => α =ₖ β)) :=
  have h := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃡ₖ ʻₖ y) fun α => x ∈ₖ α)
  have m := qsyl h (qiffMp (qfamMemAt _ _ _))
  qmprIff (qfamSame (QL.t3_26 _ _) m)
    (qfamEqAt R (qsyl m (qmemGiven _ _)) (qsyl h (qfnAsserts _ _ _)))
/-- Under H, if R is one-one, α is in the ancestral family image of β and x belongs to α, α is the family of x. -/
theorem qfamOfMember [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {α β : Sym V (.cls k)} {x : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (a : QThm S (imp H (α ∈ₖ R✱ₖ⃡ₖ ʻʻₖ β))) (m : QThm S (imp H (x ∈ₖ α))) :
    QThm S (imp H (α =ₖ symFamCls R✱ₖ x)) :=
  qexOut (qsyl a (qiffMp ((qrelFam (qgivenAncestral R)).mem α β))) fun _ =>
    qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qturnUnder (qfamSame (qweak o) (qeqTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak m))))
/-- ✱97·16 `⊢ : R ∈ 1 → 1 . ⊃ . R⃡_✱''C'R ∈ Cls ex² excl`. PM's Dem. By ✱84·132: a family is the family of each of its
    members (`qfamOfMember`). -/
theorem q97_16 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐂ₖ ʻₖ R) fun α => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  let F := R✱ₖ⃡ₖ ʻʻₖ symFldCls R
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝟏ₖ)
  have n : QThm S (Λₖ ∼∈ₖ F) :=
    QThm.mp (qexOut (C := .neg (Λₖ ∈ₖ F)) (qiffMp ((qrelFam (qgivenAncestral R)).mem Λₖ (symFldCls R)))
      fun x => qclash (A := Arg.app k x ∈ₖ (Λₖ : Sym V (.cls k)))
        (qeqTake (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qsyl (qsyl (qancSelf (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t2_2 _ _)) (qiffMpr (qfamAncAt R _ _))))
        (qput (qsym24_105 _))) (QL.t2_01 _)
  have i : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ F) (β ∈ₖ F)) (∃!ₖ α ∩ₖ β)) (α =ₖ β))) :=
    q10_11_21 fun _ => q10_11_21 fun _ => qded (qexOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    fun _ => qeqTransUnder
      (qfamOfMember (qweak (QL.t3_26 _ _)) (qweak (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_26 _ _)))
        (qmeetL (QL.t3_27 _ _)))
      (qturnUnder (qfamOfMember (qweak (QL.t3_26 _ _))
        (qweak (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))) (qmeetR (QL.t3_27 _ _)))))
  qmprIff (qsyl (qcomp i (qput n)) (qiffMpr (q84_132 (qsymGivenImg _ _))))
    (qrelField.atUnder g ((qmapImg _).ext (qextMem _)))
/-- The ancestral family class of any x is its family class for R_po. -/
theorem qfamPo [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (symFamCls R✱ₖ x =ₖ symFamCls R₍ₚₒ₎ₖ x) :=
  have c : QThm S (iff (x ∈ₖ symFldCls R) (symDesc (𝐂ₖ ʻₖ R₍ₚₒ₎ₖ) fun α => x ∈ₖ α)) :=
    qiffTrans (qiffI (qsubTake (qfieldMono (qput (q91_502 R))) (QL.t2_08 _))
      (qexOut (qiffMp (qsym33_132 R₍ₚₒ₎ₖ x)) fun _ => qorOut (QL.t3_27 _ _)
        (qancLeft (qrSubTake (qput (qrpoAnc R)) (QL.t3_27 _ _)))
        (qancRight (qrSubTake (qput (qrpoAnc R)) (QL.t3_27 _ _))))) (qiffSymm (qinField _ _))
  qsymEqI ((qkfunFam _).1 _) ((qkfunFam _).1 _) fun φ =>
    let y := Arg.app k φ
    qiffTrans (qfamAncAt R x y) (qiffTrans (qiffI
      (qorOut (QL.t2_08 _)
        (qsyl (qorOut (qpostCases (QL.t3_27 _ _))
          (qsyl (qcomp (QL.t3_27 _ _) (qweak (qsyl (qancRight (QL.t3_27 _ _)) (qiffMp c)))) (qorIn _ _))
          (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _))) (QL.t2_2 _ _))
        (qorOut (qpostCases (QL.t3_27 _ _))
          (qsyl (qsyl (qcomp (qturnUnder (QL.t3_27 _ _)) (qweak (qsyl (qancLeft (QL.t3_27 _ _)) (qiffMp c))))
            (qorIn _ _)) (QL.t2_2 _ _)) (qsyl (QL.t3_27 _ _) (qorIn _ _))))
      (qorOut (QL.t2_08 _) (qsyl (qorOut (QL.t3_27 _ _)
          (qrSubTake (qput (qrpoAnc R)) (QL.t3_27 _ _))
          (qextPut (G := fun z => symHolds z R✱ₖ x) (qextHoldsL _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
            (qancSelf (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMpr c))))) (QL.t2_2 _ _))
        (qsyl (qrSubTake (qput (qrpoAnc R)) (QL.t3_27 _ _)) (qorIn _ _)))) (qiffSymm (qmemFam _ _ _)))
/-- ✱97·17 `⊢ . R⃡_✱'x = R⃡_po'x = R⃗_✱'x ∪ R⃖_po'x = R⃗_po'x ∪ R⃖_✱'x`. PM's Dem. At a member, by ✱91·54 for the class
    (`qfamPo`, `qpostCases`). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_17_without_given`). -/
theorem q97_17 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (QF.and (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ)) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => symDesc
      (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun γ => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) :=
  have a := (qrelFam (qgivenAncestral R)).is hx
  have b := (qrelFam (qgivenRpo R)).is hx
  have e : QThm S (symFamCls R✱ₖ x =ₖ symRefCls R✱ₖ x ∪ₖ symRelCls R₍ₚₒ₎ₖ x) :=
    qsymEqI ((qkfunFam _).1 _) (qgivenUnion _ _) fun _ =>
      qiffTrans (qfamAncAt R x _) (qiffI (qorOut (QL.t2_08 _)
        (qjoinL (qsyl (QL.t3_27 _ _) (qiffMpr (qmemReferents _ _ _))))
        (qorOut (qpostCases (QL.t3_27 _ _))
          (qjoinL (qsyl (qextGet (G := fun z => symHolds z R✱ₖ x) (qextHoldsL _ _) (QL.t3_27 _ _)
            (qweak (qancSelf (qancLeft (QL.t3_27 _ _))))) (qiffMpr (qmemReferents _ _ _))))
          (qjoinR (qsyl (QL.t3_27 _ _) (qiffMpr (qmemRelata _ _ _))))))
        (qjoinOut (QL.t2_08 _) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))) (QL.t2_2 _ _))
          (qsyl (qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _)))) (qorIn _ _))))
  have d : QThm S (symFamCls R✱ₖ x =ₖ symRefCls R₍ₚₒ₎ₖ x ∪ₖ symRelCls R✱ₖ x) :=
    qsymEqI ((qkfunFam _).1 _) (qgivenUnion _ _) fun _ =>
      qiffTrans (qfamAncAt R x _) (qiffI (qorOut (QL.t2_08 _)
        (qorOut (qpostCases (QL.t3_27 _ _))
          (qjoinR (qsyl (qextPut (G := symHolds x R✱ₖ) (qextHoldsR _ _) (QL.t3_27 _ _)
            (qweak (qancSelf (qancRight (QL.t3_27 _ _))))) (qiffMpr (qmemRelata _ _ _))))
          (qjoinL (qsyl (QL.t3_27 _ _) (qiffMpr (qmemReferents _ _ _)))))
        (qjoinR (qsyl (QL.t3_27 _ _) (qiffMpr (qmemRelata _ _ _)))))
        (qjoinOut (QL.t2_08 _)
          (qsyl (qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _)))) (QL.t2_2 _ _))
          (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _))) (qorIn _ _))))
  have f := qfamPo (S := S) R x
  qandI (qandI (a.eq b .id .id f) (QThm.mp (qsymEqTrans (qsymEqSymm f) e)
    (qiffMpr (b.at3 ((qrelReferents R✱ₖ).is hx) ((qrelRelata R₍ₚₒ₎ₖ).is hx) (G := fun α β γ => α =ₖ β ∪ₖ γ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))))
    (QThm.mp (qsymEqTrans (qsymEqSymm e) d) (qiffMpr (qiffTrans (((qrelReferents R✱ₖ).is hx).at2
      ((qrelRelata R₍ₚₒ₎ₖ).is hx) (G := fun α β => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun γ => symDesc (R✱ₖ⃖ₖ ʻₖ x)
        fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)
      (fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapUnionL _).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapUnionR _).ext (Kind.ext_eqL (Arg.isKind _) _))
      (((qrelReferents R₍ₚₒ₎ₖ).is hx).at2 ((qrelRelata R✱ₖ).is hx)
        (G := fun γ δ => symRefCls R✱ₖ x ∪ₖ symRelCls R₍ₚₒ₎ₖ x =ₖ γ ∪ₖ δ)
        (fun _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))))
/-- ✱97·18 `⊢ . C'(R ⥏ R⃡'x) = R⃡'x`. PM's Dem. At a member of the field of R ⥏ R⃡'x, by ✱33·132 and ✱35·102. R and x
    have the premise that some φ! gives each, which PM does not print (`not_qthm_star97_18_without_given_R`,
    `not_qthm_star97_18_without_given_x`). -/
theorem q97_18 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂ₖ (fun α => R ⥏ₖ α) (R⃡ₖ ʻₖ x)) fun α => symDesc (R⃡ₖ ʻₖ x) fun β => α =ₖ β) :=
  let A := symFamCls R x
  let P := R ⥏ₖ A
  have a := (qrelFam hR).is hx
  have f : KFun S (fun α => R ⥏ₖ α) := ⟨Double.symLimFld.given R, Double.symLimFld.2.2 R⟩
  have m := qiffMp (qiffTrans (QThm.mp (q97_111 (S := S) R x) (QL.t3_26 _ _)) (qfamMemAt R x x))
  have r : ∀ y, QThm S (imp (symHolds x R y) (symHolds x P y)) := fun _ =>
    qsyl (qcomp (qcomp (qsyl (qsyl (qfieldLeft (QL.t2_08 _)) (qiffMpr (qinField R x))) m) (QL.t2_08 _))
      (qsyl (qorIn _ _) (qiffMpr (qmemFam R x _)))) (qiffMpr (qsym35_102 A R A _ _))
  have l : ∀ y, QThm S (imp (symHolds y R x) (symHolds y P x)) := fun _ =>
    qsyl (qcomp (qcomp (qsyl (qsyl (QL.t2_2 _ _) (QL.t2_2 _ _)) (qiffMpr (qmemFam R x _))) (QL.t2_08 _))
      (qsyl (qsyl (qfieldRight (QL.t2_08 _)) (qiffMpr (qinField R x))) m)) (qiffMpr (qsym35_102 A R A _ _))
  have c : QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (x ∈ₖ symFldCls P)) :=
    qexOut (qsyl (qiffMp (qinField R x)) (qiffMp (qsym33_132 R x))) fun _ =>
      qorOut (QL.t3_27 _ _) (qfieldLeft (qsyl (QL.t3_27 _ _) (r _))) (qfieldRight (qsyl (QL.t3_27 _ _) (l _)))
  (qrelField.via f a).eq a .id .id (qsymEqI (qkfunField.1 P) ((qkfunFam R).1 x) fun _ =>
    qiffI (qexOut (qiffMp (qsym33_132 P _)) fun _ => qorOut (QL.t3_27 _ _)
      (qsyl (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_102 A R A _ _))) (QL.t3_26 _ _)) (QL.t3_26 _ _))
      (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_102 A R A _ _))) (QL.t3_27 _ _)))
      (qorOut (qiffMp (qmemFam R x _)) (qorOut (QL.t3_27 _ _) (qfieldLeft (qsyl (QL.t3_27 _ _) (l _)))
        (qextPut (G := fun z => z ∈ₖ symFldCls P) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) c))) (qfieldRight (qsyl (QL.t3_27 _ _) (r _)))))

/-! ## ✱97·2 to ✱97·242: families with a beginning, and one family -/
/-- If H puts x among the beginners of R, its ancestral family class is its posterity class under H. -/
theorem qfamBeg [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x : Sym V k}
    (b : QThm S (imp H (x ∈ₖ symBegCls R))) :
    QThm S (imp H (symFamCls R✱ₖ x =ₖ symRelCls R✱ₖ x)) :=
  have g := qsyl b (qmemGiven _ _)
  have e := qmpIff (qsyl (qsyl (qsyl b (qiffMpr (qbegAt x R))) (q93_104 x R)) (QL.t3_26 _ _))
    ((qrelReferents R✱ₖ).at2Under qrelIota g g (G := symEq)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  qsymEqH ((qkfunFam _).1 _) ((qkfunRelata _).1 _) fun _ =>
    qimpIffTransL (qfamAncAt R x _) (qimpIffTransR (qiffIn
      (qorOut (QL.t3_27 _ _)
        (qextPut (G := symHolds x R✱ₖ) (qextHoldsR _ _)
          (qsyl (qeqTake (qweak (qweak e)) (qsyl (QL.t3_27 _ _) (qiffMpr (qmemReferents _ _ _))))
            (qiffMp (qmemUnit _ _))) (qancSelf (qancRight (QL.t3_27 _ _))))
        (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (qorIn _ _))) (qiffSymm (qmemRelata _ _ _)))
/-- ✱97·2 `⊢ : xBR . ⊃ . R⃡_✱'x = R⃖_✱'x`. PM's Dem. x of B⃗'R has no ancestor but itself, by ✱93·104 (`qfamBeg`). -/
theorem q97_2 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symHolds x 𝐁ₖ R) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α =ₖ β)) :=
  have g := qholdsLeft (S := S) x 𝐁ₖ R
  qmprIff (qfamBeg (qiffMp (qbegAt x R))) ((qrelFam (qgivenAncestral R)).at2Under (qrelRelata R✱ₖ) g g
    (G := symEq) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- On the beginners of R the ancestral family and posterity images coincide. -/
theorem qfamBegImg [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ⃡ₖ ʻʻₖ symBegCls R =ₖ R✱ₖ⃖ₖ ʻʻₖ symBegCls R) :=
  have f := qrelFam (qgivenAncestral (S := S) R)
  have p := qrelRelata (S := S) R✱ₖ
  qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ =>
    qiffI (qexOut (qiffMp (f.mem _ _)) fun _ =>
      have b := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
      qextPut (G := fun α => α ∈ₖ R✱ₖ⃖ₖ ʻʻₖ symBegCls R) (qextMem _)
        (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qfamBeg b)) (qfunImgIn p b))
      (qexOut (qiffMp (p.mem _ _)) fun _ =>
        qextPut (G := fun α => α ∈ₖ R✱ₖ⃡ₖ ʻʻₖ symBegCls R) (qextMem _)
          (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
            (qturnUnder (qfamBeg (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
          (qfunImgIn f (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- Under H, if R is one-one, the family image of the sum of generations is the posterity image of beginners. -/
theorem qfamGenImg [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) :
    QThm S (imp H (R✱ₖ⃡ₖ ʻʻₖ sʻ𝐠𝐞𝐧ʻR =ₖ R✱ₖ⃖ₖ ʻʻₖ symBegCls R)) :=
  have f := qrelFam (qgivenAncestral (S := S) R)
  have e := qgenAnc (qoneL o)
  qeqTransUnder (qsymEqH (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ => qiffIn
    (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (f.mem _ _))) fun _ =>
      qexOut (qsyl (qeqTake (qweak (qweak e)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qiffMp (qsym37_105 _ _ _))) fun _ =>
        qextPut (G := fun α => α ∈ₖ R✱ₖ⃡ₖ ʻʻₖ symBegCls R) (qextMem _)
          (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
            (qfamSame (qweak (qweak (qweak o)))
              (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qorIn _ _)) (qiffMpr (qfamAncAt R _ _)))))
          (qfunImgIn f (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
    (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (f.mem _ _))) fun _ =>
      qextPut (G := fun α => α ∈ₖ R✱ₖ⃡ₖ ʻʻₖ sʻ𝐠𝐞𝐧ʻR) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qfunImgIn f (qeqTake (qturnUnder (qweak (qweak e)))
          (qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qconvIn (qancSelf
            (qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qmeetL (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))))
            (qimgHas _ _ _ _)))))) (qput (qfamBegImg R))
/-- ✱97·21 `⊢ : R ∈ 1 → 1 . ⊃ . R⃡_✱''s'gen'R = R⃖_✱''B⃗'R`. PM's Dem. By ✱97·14·2 for the classes and ✱93·36
    (`qfamGenImg`). -/
theorem q97_21 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃡ₖ ʻʻₖ sʻ𝐠𝐞𝐧ʻR =ₖ R✱ₖ⃖ₖ ʻʻₖ α)) :=
  qmprIff (qfamGenImg (QL.t2_08 _)) (qrelBeg.atUnder (qmemGiven _ _)
    ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱97·22 `⊢ : R ∈ 1 → 1 . ⊃ . R⃖_✱''B⃗'R ∪ R⃡_✱''p'ᗡ''Pot'R = R⃡_✱''C'R` [✱97·21 . ✱93·37] The hint. By ✱97·21 and
    ✱93·37 for the classes. -/
theorem q97_22 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symPot R fun lam => symDesc (𝐂ₖ ʻₖ R)
      fun β => (R✱ₖ⃖ₖ ʻʻₖ α) ∪ₖ (R✱ₖ⃡ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam) =ₖ R✱ₖ⃡ₖ ʻʻₖ β)) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝟏ₖ)
  let A := R✱ₖ⃡ₖ
  let B := R✱ₖ⃖ₖ
  have e := qeqTransUnder (qsyl (qturnUnder (qfamGenImg (QL.t2_08 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))))
    (qmapUnionL (A ʻʻₖ pʻᗡₖ ʻʻₖ symPotCls R) _ _)) (qeqTransUnder (qturnUnder (qput (qsym37_22 A _ _)))
      (qsyl (qturnUnder (qgenSplit g)) (qmapImg A _ _)))
  qmprIff e (qimpIffTrans (qrelBeg.atUnder g
    (G := fun α => symPot R fun lam => symDesc (𝐂ₖ ʻₖ R) fun β => B ʻʻₖ α ∪ₖ A ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ A ʻʻₖ β)
    (Kind.ext_desc (F := fun lam α => symDesc (𝐂ₖ ʻₖ R) fun β =>
      B ʻʻₖ α ∪ₖ A ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ A ʻʻₖ β) (R₍ₜₛ₎ₖ⃗ₖ ʻₖ R) fun _ => Kind.ext_desc _ fun _ =>
      ((qmapUnionL _).comp (qmapImg B)).ext (Kind.ext_eqL (Arg.isKind _) _)))
    (qimpIffTrans (qpotUnder g (G := fun lam => symDesc (𝐂ₖ ʻₖ R) fun β =>
      B ʻʻₖ symBegCls R ∪ₖ A ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ A ʻʻₖ β)
      (Kind.ext_desc _ fun _ => ((qmapUnionR _).comp ((qmapImg A).comp (KMap.comp qproductCongr (qmapImg ᗡₖ)))).ext
        (Kind.ext_eqL (Arg.isKind _) _)))
      (qrelField.atUnder g ((qmapImg A).ext (Kind.ext_eqR (Arg.isKind _) _)))))
/-- Every member of the family class of x belongs to the field of R. -/
theorem qfamField [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (y ∈ₖ symFamCls R x) (y ∈ₖ symFldCls R)) :=
  qorOut (qiffMp (qmemFam R x y)) (qorOut (QL.t3_27 _ _) (qfieldLeft (QL.t3_27 _ _))
    (qextPut (G := fun z => z ∈ₖ symFldCls R) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qinField R _))))) (qfieldRight (QL.t3_27 _ _))
/-- For given R and T of equal field, at most one T-family on the field of R means that each is the field. -/
theorem qfamSingle [Reducibility S] {R T : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T))
    (e : QThm S (symFldCls T =ₖ symFldCls R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => T⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => imp (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symFldCls R =ₖ symFamCls T x))) :=
  let C := symFldCls R
  let F := symFamCls T
  let A := T⃡ₖ ʻʻₖ C
  have f := qrelFam hT
  have i : QThm S (iff (symDesc 𝟎ₖ fun κ => A ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun α => imp (α ∈ₖ A) (symAll fun β => imp (β ∈ₖ A) (α =ₖ β)))) :=
    qiffTrans ((qrelIota.is qgivenNull).at ((qextMemUnion A).1 _))
      (qiffTrans (qsym22_34 _ _ A) (qiffTrans (QL.t4_31 _ _)
        (qiffTrans (qiffSymm (qsym22_34 _ _ A))
          (qiffTrans (qiffSymm ((qrelIota.is qgivenNull).at ((qextMemUnion A).2 _)))
            (qiffTrans (q52_4 (qsymGivenImg _ _)) (q11_62 _ (fun _ β => Arg.app (.cls k) β ∈ₖ A) _))))))
  have p : QThm S (iff (symDesc 𝟎ₖ fun κ => A ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => imp (x ∈ₖ C) (symAll fun y => imp (y ∈ₖ C) (F x =ₖ F y)))) :=
    qiffTrans i (qiffTrans (f.allImg C (G := fun α => symAll fun β => imp (β ∈ₖ A) (α =ₖ β))
      (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _)))
      (q10_11_271 fun φ => qimpIffCongr (QL.t4_2 _) (f.allImg C (G := fun β => F (Arg.app k φ) =ₖ β)
        (Kind.ext_eqR (Arg.isKind _) _))))
  qiffTrans ((qrelField.is hR).at (G := fun α => symDesc 𝟎ₖ fun κ => T⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
    (Kind.ext_desc _ fun _ => (qmapImg _).ext (qextMem _))) (qiffTrans p (qiffI
      (q10_11_21 fun φ => qded (qsymEqH (qkfunField.1 R) (f.1.1 _) fun θ =>
        qiffIn (qeqTake (qturnUnder (qimpMpH (QL.t3_27 _ _) (qweak (qsyl
          (qimpMpH (qsyl (QL.t3_27 _ _) (qiffMp (qinField R _))) (qsyl (QL.t3_26 _ _) (q10_1 _ φ)))
          (q10_1 _ θ))))) (qsyl (qsyl (qsyl (qeqTake (qput (qsymEqSymm e)) (QL.t3_27 _ _))
            (qiffMpr (qinField T _))) (qiffMp (QThm.mp (q97_111 T _) (QL.t3_26 _ _)))) (qiffMp (qfamMemAt T _ _))))
          (qeqTake (qput e) (qsyl (QL.t3_27 _ _) (qfamField T _ _)))))
      (q10_11_21 fun φ => qded (q10_11_21 fun θ => qded (qeqTransUnder
        (qturnUnder (qweak (qimpMpH (qsyl (QL.t3_27 _ _) (qiffMpr (qinField R _)))
          (qsyl (QL.t3_26 _ _) (q10_1 _ φ)))))
        (qimpMpH (qsyl (QL.t3_27 _ _) (qiffMpr (qinField R _))) (qweak (qsyl (QL.t3_26 _ _) (q10_1 _ θ)))))))))
/-- For given R and T of equal field, at most one T-family means that each field member lies in every such family. -/
theorem qfamAll [Reducibility S] {R T : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T))
    (e : QThm S (symFldCls T =ₖ symFldCls R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => T⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α)
        (symDesc (𝐂ₖ ʻₖ R) fun α => y ∈ₖ α)) (x ∈ₖ symFamCls T y))) :=
  qiffTrans (qfamSingle hR hT e) (qiffI
    (q10_11_21 fun _ => q10_11_21 fun θ => qded (qeqTake
      (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (q10_1 _ θ)))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qinField R _)))))
    (q10_11_21 fun φ => qded (qsymEqH (qkfunField.1 R) ((qkfunFam T).1 _) fun θ =>
      qiffIn (qimpMpH (qcomp (qsyl (QL.t3_27 _ _) (qiffMpr (qinField R _))) (qweak (QL.t3_27 _ _)))
        (qweak (qsyl (QL.t3_26 _ _) (q11_1 _ θ φ)))) (qeqTake (qput e) (qsyl (QL.t3_27 _ _) (qfamField T _ _))))))
/-- ✱97·23 `⊢ :: R⃡''C'R ∈ 0 ∪ 1 . ≡ :. x, y ∈ C'R . ⊃_{x,y} : x = y . ∨ . xRy . ∨ . yRx`. PM's Dem. By ✱52·4: all
    families are one if each has every term of the field for a member (`qfamAll`). R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star97_23_without_given`). -/
theorem q97_23 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R y)) (symHolds y R x)))) :=
  qiffTrans (qfamAll hR hR ((Arg.isKind _).reflX (qkfunField.1 R)))
    (q10_11_271 fun _ => q10_11_271 fun _ => qiffI
      (qded (qorOut (qsyl (qimpMpH (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qmemFam R _ _)))
        (qsyl (qorOut (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qorIn _ _))
          (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t2_2 _ _))) (QL.t2_2 _ _))
        (qsyl (QL.t3_27 _ _) (qorIn _ _))))
      (qded (qsyl (qorOut (qimpMpH (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qsyl (qorOut (QL.t3_27 _ _)
          (qsyl (qcomp (QL.t3_27 _ _) (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) (qorIn _ _))
          (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _))) (QL.t2_2 _ _))
        (qsyl (QL.t3_27 _ _) (qorIn _ _))) (qiffMpr (qmemFam R _ _)))))
/-- ✱97·231 `⊢ :. R⃡''C'R ∈ 0 ∪ 1 . ≡ : x ∈ C'R . ⊃_x . C'R = R⃗'x ∪ ι'x ∪ R⃖'x`. By ✱52·4 at once (`qfamSingle`), and
    not from ✱97·23. The Dem. cites ✱97·23 and goes on in line (1) (p. 659) without the general x of the statement. As
    it stands the line is false: for R = x ↓ y ⊍ x ↓ z with three things its right side holds of x, and its left does
    not (`check_star97_231_line_1`, PM/AsPrinted90.lean). The second edition prints the same (p. 627). R has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star97_231_without_given`). -/
theorem q97_231 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ) (symAll fun x => imp
      (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => symDesc
      (ιₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α =ₖ β ∪ₖ γ ∪ₖ δ))) :=
  have r := (Arg.isKind _).reflX ((qkfunField (S := S)).1 R)
  qiffTrans (qfamSingle hR hR r) (q10_11_271 fun φ =>
    let x := Arg.app k φ
    have gx := (Arg.isKind (S := S) k).red_p φ
    have e : QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α)
        (symFamCls R x =ₖ symRefCls R x ∪ₖ symUnit x ∪ₖ symRelCls R x)) :=
      qsyl (qsymEqH (qgivenInter _ _) (qkfunUnit.1 x) fun _ =>
        qiffIn (qmeetL (QL.t3_27 _ _)) (qmeetIn (QL.t3_27 _ _)
          (qextPut (G := fun y => y ∈ₖ symFldCls R) (qextMem _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ x)))
            (qweak (qiffMp (qinField R x)))))) (((qmapUnionL _).comp (qmapUnionR _)) _ _)
    have d := qiffTrans ((qrelField.is hR).at (G := fun α => symDesc (R⃗ₖ ʻₖ x) fun β =>
      symDesc (ιₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α =ₖ β ∪ₖ γ ∪ₖ δ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
      (((qrelReferents R).is gx).at3 (qrelIota.is gx) ((qrelRelata R).is gx)
        (G := fun β γ δ => symFldCls R =ₖ β ∪ₖ γ ∪ₖ δ)
        (fun _ _ => ((qmapUnionL _).comp (qmapUnionL _)).ext (Kind.ext_eqR (Arg.isKind _) _))
        (fun _ _ => ((qmapUnionL _).comp (qmapUnionR _)).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _))
    qiffI (qded (qsyl (qeqTransUnder (qimpMpH (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (QL.t3_27 _ _) e)) (qiffMpr d)))
      (qded (qeqTransUnder (qsyl (qimpMpH (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp d))
        (qturnUnder (qsyl (QL.t3_27 _ _) e)))))
/-- ✱97·24 `⊢ :. R⃡_✱''C'R ∈ 0 ∪ 1 . ≡ : x ∈ C'R . ⊃_x . C'R = R⃗_✱'x ∪ R⃖_✱'x`. PM's Dem. By the lemma of ✱97·231 for
    R_✱, C'R_✱ being C'R by ✱90·14. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_24_without_given`). -/
theorem q97_24 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ) (symAll fun x => imp
      (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) :=
  have g := qgivenAncestral (S := S) R
  have e := (qrelField.is g).out (qrelField.is hR) .id .id (QThm.mp (q90_14 hR) (QL.t3_27 _ _))
  qiffTrans (qfamSingle hR g e) (q10_11_271 fun φ =>
    let x := Arg.app k φ
    have gx := (Arg.isKind (S := S) k).red_p φ
    qimpIffCongr (QL.t4_2 _) (qiffTrans (QThm.mp (qfamAncUnion R x) (Kind.ext_eqR (Arg.isKind _) _ _ _))
      (qiffSymm ((qrelField.is hR).at3 ((qrelReferents R✱ₖ).is gx) ((qrelRelata R✱ₖ).is gx)
        (G := fun α β γ => α =ₖ β ∪ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
        (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))))
/-- ✱97·241 `⊢ :: R⃡_✱''C'R ∈ 0 ∪ 1 . ≡ :. x, y ∈ C'R . ⊃_{x,y} : xR_✱y . ∨ . yR_✱x`. PM's Dem. By the lemma of ✱97·23
    for R_✱ (`qfamAll`), and not from ✱97·24. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_241_without_given`). -/
theorem q97_241 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (symHolds x R✱ₖ y) (symHolds y R✱ₖ x)))) :=
  have g := qgivenAncestral (S := S) R
  have e := (qrelField.is g).out (qrelField.is hR) .id .id (QThm.mp (q90_14 hR) (QL.t3_27 _ _))
  qiffTrans (qfamAll hR g e) (q10_11_271 fun _ => q10_11_271 fun _ =>
    qimpIffCongr (QL.t4_2 _) (qfamAncAt R _ _))
/-- ✱97·242 `⊢ :: R⃡_✱''C'R ∈ 0 ∪ 1 . ≡ :. x, y ∈ C'R . ⊃_{x,y} : x = y . ∨ . xR_poy . ∨ . yR_pox :. ≡ :. R⃡_po''C'R ∈ 0
    ∪ 1` [✱91·542 . ✱97·23 . ✱91·504] The hint. By ✱97·23 for R_po, ✱91·504 and ✱90·14, R⃡_✱'x and R⃡_po'x being one
    (`qfamPo`). R has the premise that some φ! gives it, which PM does not print (`not_qthm_star97_242_without_given`).
    -/
theorem q97_242 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y)) (symHolds y R₍ₚₒ₎ₖ x))))
      (iff (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y)) (symHolds y R₍ₚₒ₎ₖ x))) (symDesc (𝐂ₖ ʻₖ R)
      fun α => symDesc 𝟎ₖ fun κ => R₍ₚₒ₎ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ))) :=
  have p := qgivenRpo (S := S) R
  have g := qgivenAncestral (S := S) R
  have a := (qrelField.is g).out (qrelField.is hR) .id .id (QThm.mp (q90_14 hR) (QL.t3_27 _ _))
  have e := (qrelField.is p).out (qrelField.is hR) .id .id (QThm.mp (q91_504 hR) (QL.t3_27 _ _))
  have u := qiffTrans (qfamAll hR g a) (qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ =>
    qimpIffCongr (QL.t4_2 _) (QThm.mp (qfamPo R _) (qextMemCls _ _ _))) (qiffSymm (qfamAll hR p e)))
  have c := fun x => qiffTrans (qinField (S := S) R₍ₚₒ₎ₖ x) (qiffTrans (QThm.mp e (qextMemCls x _ _))
    (qiffSymm (qinField R x)))
  have v := qiffTrans (qfamAll hR p e) (qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ =>
    qimpIffCongr (qandIffCongr (qiffSymm (c _)) (qiffSymm (c _))) (QL.t4_2 _))
    (qiffTrans (qiffSymm (qfamAll p p ((Arg.isKind _).reflX (qkfunField.1 _))))
      (qiffTrans (q97_23 p) (q10_11_271 fun _ => q10_11_271 fun _ =>
        qimpIffCongr (qandIffCongr (c _) (c _)) (QL.t4_2 _)))))
  qandI (qiffTrans u v) (qiffSymm v)

/-! ## ✱97·3 to ✱97·38: selections from the families and from the generations -/
/-- The posterity relation restricted to the beginners of any R is one-one. -/
theorem qfamBegOne [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ⃖ₖ ↾ₖ symBegCls R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have f := qrelRelata (S := S) R✱ₖ
  QThm.mp (q10_11 fun φ => q10_11 fun θ =>
    let x := Arg.app k φ
    let y := Arg.app k θ
    have a := f.is ((Arg.isKind _).red_p φ)
    have b := f.is ((Arg.isKind _).red_p θ)
    have e := a.at2 b (G := symEq) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _
    have m := QL.t3_26 (S := S) (QF.and (x ∈ₖ symBegCls R) (y ∈ₖ symBegCls R))
      (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ y) fun β => α =ₖ β)
    have n := qsyl m (QL.t3_27 _ _)
    have p := qancSelf (qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qmeetL n))
    have r := qsyl (qeqTake (qturnUnder (qsyl (QL.t3_27 _ _) (qiffMp e)))
      (qsyl p (qiffMpr (qmemRelata _ _ _)))) (qiffMp (qmemRelata _ _ _))
    qorOut (qpostCases r) (QL.t3_27 _ _) (qprodOut (qrEqTake (qput (qrpoLast R)) (QL.t3_27 _ _)) fun _ =>
      qclash (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (qweak (qlessNot n)))))
    (qiffMpr (QThm.mp f.one (q71_55 _ _)))
/-- ✱97·3 `⊢ . R⃖_✱ ↾ B⃗'R ∈ 1 → 1`. PM's Dem. By ✱71·55. If two terms of B⃗'R have the same posterity, each leads to
    the other, and by the last step they are one. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_3_without_given`). -/
theorem q97_3 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃖ₖ ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp (qfamBegOne R) (qiffMpr ((qrelBeg.is hR).at ((qmapLim _).ext (qextMem _))))
/-- ✱97·301 `⊢ . I ↾ B⃗'R ∈ (R̆_✱)_Δ'B⃗'R`. PM's Dem. By ✱90·15 for a term, and ✱80·14 (`qselsMake`). R has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star97_301_without_given`). -/
theorem q97_301 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia R✱ₖ̆ₖ𝚫ₖ (fun γ => γ) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => 𝐈ₖ ↾ₖ
      α ∈ₖ μ) :=
  let B := symBegCls R
  let P := R✱ₖ̆ₖ
  have b := qrelBeg.is hR
  have g := (qkfunConv (S := S)).1 R✱ₖ
  have s := qrelSels g
  have i : QThm S (𝐈ₖ ↾ₖ B ⪽ₖ P) :=
    q10_11 fun _ => q10_11 fun _ =>
      qconvIn (qextGet (G := fun y => symHolds _ R✱ₖ y) (qextHoldsR _ _)
        (qturnUnder (qsyl (qlimL (QL.t2_08 _)) (qiffMp (q50_1 _ _))))
        (qancSelf (qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qmeetL (qlimR (QL.t2_08 _))))))
  have d : QThm S (B ⊂ₖ symCdomCls (𝐈ₖ : Sym V (.rel k k))) :=
    q10_11 fun _ => qcdomHas (qsyl (qeqSelf (qmemGiven _ _)) (qiffMpr (q50_1 _ _)))
  have m := QThm.mp d (qselsMake (qput g) (qoneL (qlimIdentOne B)) (qput i)
    (qlimCdom (qput (qrelBeg.1.1 R)) (QL.t2_08 _)))
  QThm.mp (QThm.mp m (qiffMp ((s.is (qrelBeg.1.1 R)).at (qextMemCls _))))
    (qiffMpr (b.at2 (s.via1 b) (G := fun α μ => 𝐈ₖ ↾ₖ α ∈ₖ μ)
      (fun _ => (qmapLim _).ext (qextMem _)) fun _ => qextMemCls _))
/-- The converse domain of the posterity relation restricted to the beginners of R is the beginners. -/
theorem qfamBegCdom [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (symCdomCls (R✱ₖ⃖ₖ ↾ₖ symBegCls R) =ₖ symBegCls R) :=
  qsymEqI (qkfunCdom.1 _) (qrelBeg.1.1 _) fun _ =>
    qiffI (qcdomOut (QL.t2_08 _) fun _ => qlimR (QL.t3_27 _ _))
      (qcdomHas (qlimIn (qsyl (qmemGiven _ _) ((qrelRelata _).here _)) (QL.t2_08 _)))
/-- The beginners paired with their posterities form a selection with domain the beginners, for any R. -/
theorem qfamBegSel [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (symBegCls R ↿ₖ R✱ₖ⃖ₖ̆ₖ ∈ₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R)) ∧
    QThm S (symDomCls (symBegCls R ↿ₖ R✱ₖ⃖ₖ̆ₖ) =ₖ symBegCls R) :=
  let B := symBegCls R
  let P := R✱ₖ⃖ₖ ↾ₖ B
  let N := B ↿ₖ R✱ₖ⃖ₖ̆ₖ
  have e := qsym35_52 (S := S) R✱ₖ⃖ₖ B
  have c := qsymEqTrans (qsymEqSymm (KMap.put qkfunCdom.2 e))
    (qsymEqTrans (qsymEqSymm (qsym33_21 P)) (qsym37_401 _ _))
  have d := qsymEqTrans (qsymEqSymm (KMap.put qkfunDom.2 e)) (qsymEqTrans (qsym33_2 P) (qfamBegCdom R))
  have s : QThm S (N ⪽ₖ ϵₖ) :=
    q10_11 fun _ => q10_11 fun _ =>
      have v := qconvOut (qrEqTake (qput (qsymEqSymm e)) (QL.t2_08 _))
      qsyl (qeqTake (qturnUnder (qsyl (qlimL v) ((qrelRelata _).half _ _)))
        (qsyl (qancSelf (qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qmeetL (qlimR v))))
          (qiffMpr (qmemRelata _ _ _)))) (qiffMpr (q62_1 _ _))
  have o := QThm.mp (qfamBegOne (S := S) R) (qsyl (qoneR (QL.t2_08 _)) (qiffMp (q71_211 (qgivenLimCdom _ _))))
  have h := QThm.mp (QThm.mp o (qiffMp (QThm.mp e (qextMem _ _ _))))
    (qselsMake (qput qgivenMembership) (QL.t2_08 _) (qput s) (qput c))
  ⟨QThm.mp h (qiffMp (((qrelSels qgivenMembership).is (qsymGivenImg _ _)).at (qextMemCls _))), d⟩
/-- ✱97·31 `⊢ . (B⃗'R) ↿ Cnv'R⃖_✱ ∈ ∈_Δ'R⃖_✱''B⃗'R . D'{(B⃗'R) ↿ Cnv'R⃖_✱} = B⃗'R`. By ✱80·14 for the converse of the
    relation of ✱97·3 (`qfamBegSel`). PM applies ✱85·13 to ✱97·301. In the second formula both descriptions under D'
    have the scope of ✱30·02, written out. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star97_31_without_given`). -/
theorem q97_31 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => α ↿ₖ N ∈ₖ μ) (symDesc (fun X => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symHolds X 𝐃ₖ (α ↿ₖ N)) fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => γ =ₖ β)) :=
  have b := qrelBeg.is hR
  have c := qrelCnv.is (qkfunRelata (S := S) R✱ₖ).given
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).via (qkfunImg R✱ₖ⃖ₖ) b
  have h := qfamBegSel (S := S) R
  have d : KIs S (fun X => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symHolds X 𝐃ₖ (α ↿ₖ N))
      (symDomCls (symBegCls R ↿ₖ R✱ₖ⃖ₖ̆ₖ)) :=
    (Arg.isKind _).descIs (qkfunDom.1 _) fun _ =>
      qiffTrans (b.at2 c (G := fun α N => symHolds _ 𝐃ₖ (α ↿ₖ N))
        (fun _ => (qmapLeftRestriction _).ext (qextHoldsR _ _))
        fun _ => KMap.ext (Double.symLimDom.2.2 _) (qextHoldsR _ _))
        (qrelDom.val _ (qgivenLimDom _ _))
  qandI (QThm.mp h.1 (qiffMpr (b.at3 c s (G := fun α N μ => α ↿ₖ N ∈ₖ μ)
    (fun _ _ => (qmapLeftRestriction _).ext (qextMem _))
    (fun _ _ => KMap.ext (Double.symLimDom.2.2 _) (qextMem _)) fun _ _ => qextMemCls _))) (d.eq b .id .id h.2)
/-- ✱97·32 `⊢ . B⃗'R ∈ D''∈_Δ'R⃖_✱''B⃗'R` [✱97·31] The hint. By the lemma of ✱97·31. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star97_32_without_given`). -/
theorem q97_32 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R))
      fun μ => α ∈ₖ 𝐃ₖ ʻʻₖ μ) :=
  have b := qrelBeg.is hR
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).via (qkfunImg R✱ₖ⃖ₖ) b
  have h := qfamBegSel (S := S) R
  QThm.mp (QThm.mp h.1 (qextGet (G := fun α => α ∈ₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R))
    (qextMem _) (qput h.2) (qfunImgIn qrelDom (QL.t2_08 _))))
    (qiffMpr (b.at2 s (G := fun α μ => α ∈ₖ 𝐃ₖ ʻʻₖ μ) (fun _ => qextMem _) fun _ => (qmapImg _).ext (qextMemCls _)))
/-- Under H, for one-one R, if α lies in the sum of the families of β, its family image lies in that of β. -/
theorem qfamImgSub [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {α β : Sym V (.cls k)}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (s : QThm S (imp H (α ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ β))) :
    QThm S (imp H (R✱ₖ⃡ₖ ʻʻₖ α ⊂ₖ R✱ₖ⃡ₖ ʻʻₖ β)) :=
  have f := qrelFam (qgivenAncestral (S := S) R)
  q10_11_21 fun _ => qded (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (f.mem _ _))) fun φ =>
    qexOut (qsyl (qsubTake (qweak (qweak s)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qiffMp (f.sumAt β φ))) fun _ =>
      qextPut (G := fun γ => γ ∈ₖ R✱ₖ⃡ₖ ʻʻₖ β) (qextMem _)
        (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qfamSame (qweak (qweak (qweak o))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
        (qfunImgIn f (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- ✱97·33 `⊢ : R ∈ 1 → 1 . α ⊂ s'R⃡_✱''β . β ⊂ s'R⃡_✱''α . ⊃ . R⃡_✱''α = R⃡_✱''β`. PM's Dem. By ✱97·15 for the class
    (`qfamSame`), once in each direction (`qfamImgSub`). -/
theorem q97_33 [Reducibility S] (R : Sym V (.rel k k)) (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ β)) (β ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ α))
      (R✱ₖ⃡ₖ ʻʻₖ α =ₖ R✱ₖ⃡ₖ ʻʻₖ β)) :=
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ β)) (β ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ α)
  have o := qsyl a (QL.t3_26 _ _)
  qmpIff (qcomp (qfamImgSub o (qsyl a (QL.t3_27 _ _))) (qfamImgSub o (QL.t3_27 _ _)))
    (qsym22_41 (qput (qsymGivenImg _ _)) (qput (qsymGivenImg _ _)))
/-- ✱97·34 `⊢ : R ∈ 1 → 1 . β ∈ D''∈_Δ'R⃡_✱''α . ⊃ . R⃡_✱''α = R⃡_✱''β`. PM's Dem. By ✱83·6·62 and ✱97·33. -/
theorem q97_34 [Reducibility S] (R : Sym V (.rel k k)) (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (R✱ₖ⃡ₖ ʻʻₖ α)) fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ))
      (R✱ₖ⃡ₖ ʻʻₖ α =ₖ R✱ₖ⃡ₖ ʻʻₖ β)) :=
  let A := R✱ₖ⃡ₖ ʻʻₖ α
  have f := qrelFam (qgivenAncestral (S := S) R)
  have m := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ A) fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ)
  have t : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ A) fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ) (α ⊂ₖ sʻR✱ₖ⃡ₖ ʻʻₖ β)) :=
    qdomsOut (QL.t2_08 _) fun ρ =>
      let T := Arg.app (.rel k (.cls k)) ρ
      q10_11_21 fun φ => qded (
        let x := Arg.app k φ
        have h := qsyl (qcomp (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qfunImgIn f (QL.t3_27 _ _))) (q83_6 T A (symFamCls R✱ₖ x))
        qsyl (qexOut (qsyl h (qrelDom.imp T (qextNonemptyInter _))) fun _ =>
          qexIn (G := fun y => QF.and (y ∈ₖ β) (x ∈ₖ symFamCls R✱ₖ y))
            (Kind.ext_and (qextMem _) (f.1.ext (qextMemCls x))) (qput ((Arg.isKind _).red_p _))
            (qcomp (qeqTakeR (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qmeetR (QL.t3_27 _ _)))
              (qsyl (qsyl (qsyl (qmeetL (QL.t3_27 _ _)) (qiffMpr (qfamMemAt _ _ _)))
                (qiffMp (q97_101 _ _ _))) (qiffMp (qfamMemAt _ _ _))))) (qiffMpr (f.sumAt β φ)))
  qsyl (qcomp (qcomp (QL.t3_26 _ _) (qsyl m t)) (qsyl m (q83_62 A β))) (q97_33 R α β)
/-- If H gives R, B⃗'R is its class of beginners under H. -/
theorem qfamBegIs [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => α =ₖ symBegCls R)) :=
  qmprIff (qeqSelf (qput (qrelBeg.1.1 R))) (qrelBeg.atUnder g (Kind.ext_eqL (Arg.isKind _) _))
/-- If H gives R, an extensional G of the selections from the beginners' posterities is G of their class under H. -/
theorem qfamSelsAt [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (g : QThm S (imp H (symGiven R)))
    {G : Sym V (.cls (.rel k (.cls k))) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.rel k (.cls k)))) G) :
    QThm S (imp H (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) G)
      (G (symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R))))) :=
  qviaPut (qrelSels qgivenMembership) (qkfunImg _) (qfamBegIs g) hG
/-- ✱97·341 `⊢ : R ∈ 1 → 1 . β ∈ D''∈_Δ'R⃖_✱''B⃗'R . ⊃ . R⃡_✱''β = R⃖_✱''B⃗'R` [✱97·34 B⃗'R/α . ✱97·2] The hint. By
    ✱97·34, with ✱97·2 for the class. -/
theorem q97_341 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => R✱ₖ⃖ₖ ʻʻₖ γ) (𝐁ₖ⃗ₖ ʻₖ R))
      fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃡ₖ ʻʻₖ β =ₖ R✱ₖ⃖ₖ ʻʻₖ α)) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => R✱ₖ⃖ₖ ʻʻₖ γ)
    (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ)
  have g := qsyl o (qmemGiven _ _)
  have e := qput (S := S) (H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => R✱ₖ⃖ₖ ʻʻₖ γ)
    (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ)) (qfamBegImg R)
  have m := qmpIff (QL.t3_27 _ _) (qfamSelsAt g (G := fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ) ((qmapImg _).ext (qextMemCls _)))
  have d := qmprIff (qeqTakeR (qsyl (qsyl e ((qkfunSels ϵₖ).2 _ _)) (qmapImg 𝐃ₖ _ _)) m)
    (qselsUnder (qput qgivenMembership) (qput (qsymGivenImg _ _)) (G := fun μ => β ∈ₖ 𝐃ₖ ʻʻₖ μ)
      ((qmapImg _).ext (qextMemCls _)))
  qmprIff (qeqTransUnder (qturnUnder (qsyl (qcomp o d) (q97_34 R _ β))) e)
    (qrelBeg.atUnder g ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- Under H, for many-one R and T in Potid'R defined on all beginners, the converse product selects T-successors
    from their posterities and its converse has converse domain T̆''B⃗'R. -/
theorem qfamStepSel [Reducibility S] {H : QF V} {R T : Sym V (.rel k k)}
    (o : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (p : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)))
    (s : QThm S (imp H (symBegCls R ⊂ₖ symDomCls T))) :
    QThm S (imp H (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R)) fun μ =>
      (R✱ₖ⃖ₖ ↾ₖ symBegCls R ❘ₖ T)̆ₖ ∈ₖ μ) (symCdomCls (R✱ₖ⃖ₖ ↾ₖ symBegCls R ❘ₖ T) =ₖ T̆ₖ ʻʻₖ symBegCls R))) :=
  let B := symBegCls R
  let P := R✱ₖ⃖ₖ ↾ₖ B
  let N := P ❘ₖ T
  have g := qsyl o (qmemGiven _ _)
  have t := qsubTake (qmpIff (qsyl o (q92_101 R)) (qpotidUnder g (qextSubL _)))
    (qmpIff p (qpotidUnder g (qextMemCls _)))
  have m := qsyl (qcomp (qoneR (qput (qfamBegOne R))) t) (q71_251 P T)
  have i : QThm S (imp H (N̆ₖ ⪽ₖ ϵₖ)) :=
    q10_11_21 fun _ => q10_11_21 fun _ => qded (qprodOut (qconvOut (QL.t3_27 _ _)) fun _ =>
      qsyl (qeqTakeR (qsyl (qlimL (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) ((qrelRelata R✱ₖ).half _ _))
        (qsyl (qrSubTake (qweak (qweak (qsyl p (q91_58 R T)))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qiffMpr (qmemRelata R✱ₖ _ _)))) (qiffMpr (q62_1 _ _)))
  have d := qeqTransUnder (qput (qsym37_32 P T)) (qsym37_27 P
    (qextPut (G := fun α => α ⊂ₖ symDomCls T) (qextSubL _) (qput (qfamBegCdom R)) s))
  qcomp (qselsMake (qput qgivenMembership) (qsyl m (qiffMp (q71_211 (qgivenRProd _ _)))) i
    (qeqTransUnder (qput (qsymEqSymm (qsym33_21 N))) (qeqTransUnder d (qput (qsym37_401 _ _)))))
    (qeqTransUnder (qput (qsym37_32c P T)) (qput ((qmapImg T̆ₖ).put (qfamBegCdom R))))
/-- If H gives R and T, inclusion of B⃗'R in D'T is inclusion of the classes under H. -/
theorem qfamDomAt [Reducibility S] {H : QF V} {R T : Sym V (.rel k k)}
    (g : QThm S (imp H (symGiven R))) (t : QThm S (imp H (symGiven T))) :
    QThm S (imp H (iff (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)
      (symBegCls R ⊂ₖ symDomCls T))) :=
  qrelBeg.at2Under qrelDom g t (G := symSub) qextSubL qextSubR
/-- ✱97·35 `⊢ : R ∈ Cls → 1 . T ∈ Potid'R . B⃗'R ⊂ D'T . ⊃ . Cnv'{(R⃖_✱ ↾ B⃗'R) | T} ∈ ∈_Δ'R⃖_✱''B⃗'R . ᗡ'{(R⃖_✱ ↾ B⃗'R)
    | T} = T̆''B⃗'R`. PM's Dem. By ✱80·14 for the relation Cnv'{(B⃗'R) ↿ R⃖_✱} | T (`qfamStepSel`), with ✱92·101 and
    ✱91·58. -/
theorem q97_35 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (QF.and (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun α => R✱ₖ⃖ₖ ↾ₖ α ❘ₖ T)
      (𝐁ₖ⃗ₖ ʻₖ R)) fun N => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => N ∈ₖ μ)
      (symDesc (symFnVia ᗡₖ (fun α => R✱ₖ⃖ₖ ↾ₖ α ❘ₖ T) (𝐁ₖ⃗ₖ ʻₖ R)) fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => γ =ₖ T̆ₖ ʻʻₖ β))) :=
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => T ∈ₖ lam))
    (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)
  have o := qsyl a (QL.t3_26 _ _)
  have p := qsyl a (QL.t3_27 _ _)
  have g := qsyl o (qmemGiven _ _)
  have h := qfamStepSel o p (qmpIff (QL.t3_27 _ _) (qfamDomAt g (qsyl (qpotidOut p) (qholdsLeft _ _ _))))
  have f : KFun S (fun α => R✱ₖ⃖ₖ ↾ₖ α ❘ₖ T) :=
    ⟨fun _ => qgivenRProd _ _, KMap.comp (qrelProdR T).1.2 (qmapLim _)⟩
  qcomp (qmprIff (qmprIff (qmpIff (qsyl h (QL.t3_26 _ _))
      (qselsUnder (qput qgivenMembership) (qput (qsymGivenImg _ _)) (qextMemCls _)))
      (qfamSelsAt g (qextMemCls _))) (qviaPut qrelCnv f (qfamBegIs g) (qextMemDesc _)))
    (qmprIff (qsyl h (QL.t3_27 _ _)) (qimpIffTrans (qviaPut qrelCdom f (qfamBegIs g)
      (G := fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => γ =ₖ T̆ₖ ʻʻₖ β)
      (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
      (qrelBeg.atUnder g ((qmapImg T̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))))
/-- Under H, for many-one R and T in Potid'R defined on all beginners, their T-image is a selection domain. -/
theorem qfamStepDom [Reducibility S] {H : QF V} {R T : Sym V (.rel k k)}
    (o : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (p : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)))
    (s : QThm S (imp H (symBegCls R ⊂ₖ symDomCls T))) :
    QThm S (imp H (T̆ₖ ʻʻₖ symBegCls R ∈ₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R))) :=
  have h := qfamStepSel o p s
  qmpIff (qdomsIn (qsyl h (QL.t3_26 _ _))
    (qturnUnder (qeqTransUnder (qput (qsym33_2 _)) (qsyl h (QL.t3_27 _ _)))))
    (qselsUnder (qput qgivenMembership) (qput (qsymGivenImg _ _))
      (G := fun μ => T̆ₖ ʻʻₖ symBegCls R ∈ₖ 𝐃ₖ ʻʻₖ μ) ((qmapImg _).ext (qextMemCls _)))
/-- ✱97·36 `⊢ : R ∈ Cls → 1 . T ∈ Potid'R . B⃗'R ⊂ D'T . ⊃ . T̆''B⃗'R ∈ D''∈_Δ'R⃖_✱''B⃗'R` [✱97·35] The hint. By the
    lemma of ✱97·35. -/
theorem q97_36 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => T̆ₖ ʻʻₖ α ∈ₖ 𝐃ₖ ʻʻₖ μ)) :=
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => T ∈ₖ lam))
    (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)
  have o := qsyl a (QL.t3_26 _ _)
  have p := qsyl a (QL.t3_27 _ _)
  have g := qsyl o (qmemGiven _ _)
  have h := qfamStepDom o p (qmpIff (QL.t3_27 _ _) (qfamDomAt g (qsyl (qpotidOut p) (qholdsLeft _ _ _))))
  qmprIff (qmprIff h (qfamSelsAt g (G := fun μ => T̆ₖ ʻʻₖ symBegCls R ∈ₖ 𝐃ₖ ʻʻₖ μ)
    ((qmapImg _).ext (qextMemCls _)))) (qrelBeg.atUnder g
      (Kind.ext_desc (F := fun μ α => T̆ₖ ʻʻₖ α ∈ₖ 𝐃ₖ ʻʻₖ μ) _ fun _ => (qmapImg T̆ₖ).ext (qextMem _)))
/-- ✱97·37 `⊢ : R ∈ 1 → 1 . ᗡ'R ⊂ D'R . ⊃ . gen'R ⊂ D''∈_Δ'R⃖_✱''B⃗'R`. PM's Dem. By ✱93·32 and ✱97·36 for the classes,
    D'T being D'R for each power (✱92·142). The Dem. cites ✱92·14, on Pot'R, where ✱92·142 is meant. -/
theorem q97_37 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => 𝐠𝐞𝐧ʻR ⊂ₖ 𝐃ₖ ʻʻₖ μ)) :=
  let B := symBegCls R
  let A := R✱ₖ⃖ₖ ʻʻₖ B
  let D := 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ A
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)
  have g := qsyl o (qmemGiven _ _)
  qmprIff (q10_11_21 fun _ => qded (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qgenAt R _))) fun τ =>
    let T := Arg.app (.rel k k) τ
    have p := qsyl (QL.t3_27 (S := S) _ (QF.and (symPotid R fun lam => T ∈ₖ lam)
      (_ =ₖ symMinCls R (symCdomCls T)))) (QL.t3_26 _ _)
    have t := (Arg.isKind (S := S) (.rel k k)).red_p τ
    have e := qmpIff (qsyl (qcomp (qweak (qweak (QL.t3_27 _ _))) p) (q92_142 R T))
      (qrelDom.at2Under qrelDom (qput t) (qweak (qweak g)) (G := symEq)
        (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
    have s := qextPut (G := fun α => B ⊂ₖ α) (qextSubR _) e (qput (qsym22_43 _ _))
    qextPut (G := fun α => α ∈ₖ D) (qextMem _)
      (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qgenImage (qoneL (qweak (qweak o))) p))
      (qfamStepDom (qoneR (qweak (qweak o))) p s)))
    (qfamSelsAt g (G := fun μ => 𝐠𝐞𝐧ʻR ⊂ₖ 𝐃ₖ ʻʻₖ μ) ((qmapImg _).ext (qextSubR _)))
/-- Under H, for one-one R and exclusive λ with the same sum as the generations, if λ consists of selection
    domains from the beginners' posterities, those posterities are selection domains from λ. -/
theorem qfamRecip [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {lam : Sym V (.cls (.cls k))}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (l : QThm S (imp H (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)))
    (e : QThm S (imp H (sʻ𝐠𝐞𝐧ʻR =ₖ sʻlam)))
    (d : QThm S (imp H (lam ⊂ₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R)))) :
    QThm S (imp H (R✱ₖ⃖ₖ ʻʻₖ symBegCls R ⊂ₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ lam)) :=
  let A := R✱ₖ⃖ₖ ʻʻₖ symBegCls R
  have c := qsyl (qsyl (qsyl (qsyl o (q97_16 R)) (qrelField.imp R ((qmapImg _).ext (qextMem _))))
    (qiffMp (q84_13 _))) (QL.t3_26 _ _)
  have s := qextGet (G := fun κ => κ ⊂ₖ R✱ₖ⃡ₖ ʻʻₖ symFldCls R) (qextSubL _)
    (qfamGenImg o) (qimgMono _ (qput (qgenField R)))
  have a := qsyl (qcomp c s) (q84_25 _ (qsymGivenImg _ _))
  have u := qeqTransUnder (qput (q40_52 R✱ₖ (symBegCls R))) (qeqTransUnder (qturnUnder (qgenAnc (qoneL o))) e)
  have t := qmprIff d (qselsUnder (qput qgivenMembership) (qput (qsymGivenImg _ _))
    (G := fun ν => lam ⊂ₖ 𝐃ₖ ʻʻₖ ν) ((qmapImg _).ext (qextSubR _)))
  qmpIff (qmprIff t (qsyl (qcomp (qcomp a l) u) (q84_43 A lam)))
    (qselsUnder (qput qgivenMembership) (qsyl l (qmemGiven _ _))
      (G := fun ν => A ⊂ₖ 𝐃ₖ ʻʻₖ ν) ((qmapImg _).ext (qextSubR _)))
/-- ✱97·38 `⊢ : R ∈ 1 → 1 . ᗡ'R ⊂ D'R . ⊃ . R⃖_✱''B⃗'R ⊂ D''∈_Δ'gen'R`. PM's Dem. By ✱84·43 (`qfamRecip`), with ✱97·37,
    ✱93·25 and ✱97·16. -/
theorem q97_38 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => symDesc (ϵₖ𝚫ₖ ʻₖ 𝐠𝐞𝐧ʻR) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)
  have g := qsyl o (qmemGiven _ _)
  have d := qmpIff (q97_37 R) (qfamSelsAt g (G := fun μ => 𝐠𝐞𝐧ʻR ⊂ₖ 𝐃ₖ ʻʻₖ μ) ((qmapImg _).ext (qextSubR _)))
  qmprIff (qfamRecip o (qput (q93_25 R)) (qeqSelf (qput (qgivenSum _))) d)
    (qrelBeg.at2Under (qrelSels qgivenMembership) g (qput (qgivenGen R))
      (G := fun β μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)
      (fun _ => (qmapImg _).ext (qextSubL _)) fun _ => (qmapImg _).ext (qextSubR _))

/-! ## ✱97·4 to ✱97·47: families that end -/
/-- A beginner of the converse of R belongs to the converse domain but not the domain of R, and conversely. -/
theorem qfamEnd [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (x ∈ₖ symBegCls R̆ₖ) (QF.and (x ∈ₖ symCdomCls R) (x ∼∈ₖ symDomCls R))) :=
  qiffI (qcomp (qeqTake (qput (qsym33_2 R)) (qmeetL (QL.t2_08 _)))
      (qrefute (qeqTake (qput (qsym33_21 R)) (QL.t3_27 _ _)) (qweak (qlessNot (QL.t2_08 _)))))
    (qlessIn (qeqTakeR (qput (qsym33_2 R)) (QL.t3_26 _ _))
      (qrefute (qeqTakeR (qput (qsym33_21 R)) (QL.t3_27 _ _)) (qweak (QL.t3_27 _ _))))
/-- ✱97·4 `⊢ : S ∈ Pot'R . ⊃ . S̆''B⃗'R̆ = Λ`. A term of B⃗'R̆ is not in D'R (`qfamEnd`), and so has no S to anything,
    D'S being in D'R by ✱91·271. PM has S = R | T by ✱91·31, and then ✱37·341·261·29. -/
theorem q97_4 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => T̆ₖ ʻʻₖ α =ₖ Λₖ)) :=
  have h := QL.t2_08 (S := S) (symPot R fun lam => T ∈ₖ lam)
  have t := qsyl (qpotOut h) (qholdsLeft _ _ _)
  have d := qmpIff (qsyl (q91_271 R T) (QL.t3_26 _ _))
    (qrelDom.at2Under qrelDom t (qpotGiven R _) (G := symSub) qextSubL qextSubR)
  qmprIff (qsyl (qabsurd (qexOut (QL.t3_27 _ _) fun _ =>
    qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_105 T (symBegCls R̆ₖ) _))) fun _ =>
      qclash (qsubTake (qweak (qweak (qweak d))) (qdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
        (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qfamEnd R _))) (QL.t3_27 _ _))))
      (qiffMp (qsym24_51n (qsymGivenImg _ _))))
    (qput ((qrelBeg.is (qkfunConv.1 R)).at ((qmapImg T̆ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱97·401 `⊢ :. x ∈ D'R : S ∈ Pot'R . xSy . ⊃_{S,y} . y ∈ D'R : ⊃ : S ∈ Pot'R . ⊃_S . x ∈ D'S`. PM's Dem. By ✱91·373
    under the hypothesis (`qtsCriterion`). -/
theorem q97_401 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symAll fun T => symAll fun y => imp
      (QF.and (symPot R fun lam => T ∈ₖ lam) (symHolds x T y)) (symDesc (𝐃ₖ ʻₖ R) fun α => y ∈ₖ α)))
      (symAll fun T => imp (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ T) fun α => x ∈ₖ α))) :=
  let F := fun T : Sym V (.rel k k) => symDesc (𝐃ₖ ʻₖ T) fun α => x ∈ₖ α
  let A := fun T : Sym V (.rel k k) => symPot R fun lam => T ∈ₖ lam
  have a := QL.t3_26 (S := S) (F R) (symAll fun T => symAll fun y => imp
    (QF.and (A T) (symHolds x T y)) (symDesc (𝐃ₖ ʻₖ R) fun α => y ∈ₖ α))
  have g := qsyl a (qfnAsserts _ _ _)
  have f : Kind.Ext S (Arg.el (.rel k k)) F := qextDescCond (fun X Y => symHolds X 𝐃ₖ Y) (fun X => qextHoldsR 𝐃ₖ X) _
  qmprIff (qcomp a (q10_11_21 fun τ => qded (
    let T := Arg.app (.rel k k) τ
    qdomPut (qput (qgivenRProd T R)) (qextMemCls _)
      (qdomOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qrelDom.imp T (qextMemCls x))) fun θ =>
        qdomOut (qsyl (qimpMpH (qcomp (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t3_27 _ _))
          (qweak (qweak (qsyl (QL.t3_27 _ _) (q11_1 _ τ θ))))) (qrelDom.imp R (qextMemCls _))) fun _ =>
          qdomHas (qprodIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))))))
    (qtsCriterion (R := R) (A := A) f g (fun T => qput (q91_12 R T)) (qput (QL.t4_2 _)))
/-- Under H, if R is many-one, T is a power, xTy and y is outside D'R, then T̆'x is a beginner of R̆. -/
theorem qfamEndValue [Reducibility S] {H : QF V} {R T : Sym V (.rel k k)} {x y : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (p : QThm S (imp H (symPot R fun lam => T ∈ₖ lam)))
    (r : QThm S (imp H (symHolds x T y))) (n : QThm S (imp H (y ∼∈ₖ symDomCls R))) :
    QThm S (imp H (symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α)) :=
  have g := qsyl o (qmemGiven _ _)
  have m := qsubTake (qmpIff (qsyl o (q92_101 R)) (qpotidUnder g (qextSubL _)))
    (qmpIff (qpotToId p) (qpotidUnder g (qextMemCls _)))
  have c := qmpIff (qsyl (qsyl p (q91_271 R T)) (QL.t3_27 _ _))
    (qrelCdom.at2Under qrelCdom (qsyl r (qholdsGivenM _ _ _)) g (G := symSub) qextSubL qextSubR)
  have b := qsyl (qcomp (qsubTake c (qcdomHas r)) n) (qiffMpr (qfamEnd R y))
  qmprIff (qsyl b (qiffMpr ((qrelBeg.is (qkfunConv.1 R)).at (qextMemCls y))))
    (qdescPutUnder (G := fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α)
      (qextMemDesc _) (qsyl r (qholdsRight _ _ _)) fun _ =>
        qiffIn (qmanyOut (qweak m) (qconvOut (QL.t3_27 _ _)) (qweak r))
          (qconvIn (qextPut (G := symHolds x T) (qextHoldsR _ _) (QL.t3_27 _ _) (qweak r))))
/-- ✱97·402 `⊢ :. R ∈ Cls → 1 . x ∈ D'R : (∃S) . S ∈ Pot'R . x ∼∈ D'S : ⊃ . (∃S) . S ∈ Pot'R . S̆'x ∈ B⃗'R̆`. PM's Dem.
    By ✱97·401 and ✱92·101; x ∈ D'R, which the print lacks, is the case T = I ↾ C'R. The print (p. 662) lacks x ∈ D'R,
    and is false for every x outside D'R, as for R = Λ̇: `check_star97_402_as_printed`. The second edition has the
    condition (p. 631). -/
theorem q97_402 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α)) (symEx fun T => QF.and
      (symPot R fun lam => T ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ T) fun α => x ∼∈ₖ α))) (symEx fun T => QF.and
      (symPot R fun lam => T ∈ₖ lam) (symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α))) :=
  let A := fun T : Sym V (.rel k k) => symPot R fun lam => T ∈ₖ lam
  let F := fun T : Sym V (.rel k k) => QF.and (A T)
    (symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α)
  let D := fun y => symDesc (𝐃ₖ ʻₖ R) fun α => y ∈ₖ α
  let E := symEx F
  have step : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.neg E))
      (symAll fun T => symAll fun y => imp (QF.and (A T) (symHolds x T y)) (D y))) :=
    q10_11_21 fun τ => q10_11_21 fun θ => qded (
      let T := Arg.app (.rel k k) τ
      let y := Arg.app k θ
      have o := QL.t3_26 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.neg E)
      have a := QL.t3_27 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.neg E)) (QF.and (A T) (symHolds x T y))
      have p := qsyl a (QL.t3_26 _ _)
      qdomPut (qweak (qsyl o (qmemGiven _ _))) (qextMemCls y)
        (qsyl (qrefute (qsyl (qcomp (qweak p) (qfamEndValue (qweak (qweak o)) (qweak p)
          (qweak (qsyl a (QL.t3_27 _ _))) (QL.t3_27 _ _))) (q10_24 (fun ρ => F (Arg.app (.rel k k) ρ)) τ))
          (qweak (qweak (QL.t3_27 _ _)))) (QL.t2_14 _)))
  let N := symEx fun T => QF.and (A T) (symDesc (𝐃ₖ ʻₖ T) fun α => x ∼∈ₖ α)
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (D x)) N
  have h := qsyl (qcomp (qweak (qsyl a (QL.t3_27 _ _)))
    (qsyl (qcomp (qweak (qsyl a (QL.t3_26 _ _))) (QL.t3_27 _ _)) step)) (q97_401 R x)
  qsyl (qabsurd (qexOut (qweak (QL.t3_27 _ _)) fun τ =>
    let T := Arg.app (.rel k k) τ
    qclash (qsyl (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qweak (qsyl h (q10_1 _ τ))))
      (qrelDom.imp T (qextMemCls x)))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qrelDom.imp T (qextNeg (qextMemCls x)))))) (QL.t2_14 _)
/-- Under H giving R, B⃗'R̆ = T̆''B⃗'R is equality of the two classes. -/
theorem qfamEndEqAt [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (T : Sym V (.rel k k))
    (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (iff (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ T̆ₖ ʻʻₖ β)
      (symBegCls R̆ₖ =ₖ T̆ₖ ʻʻₖ symBegCls R))) :=
  qrelBeg.at2Under qrelBeg (qput (qkfunConv.1 R)) g (G := fun α β => α =ₖ T̆ₖ ʻʻₖ β)
    (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)
/-- ✱97·403 `⊢ : R ∈ Cls → 1 . x ∈ B⃗'R . T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ⊃ . (∃S) . S ∈ Pot'R . x ∼∈ D'S`. PM's Dem. The
    one relation T | R serves for every term, since no T-successor of a term of B⃗'R has a successor. -/
theorem q97_403 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
      (symPot R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ T̆ₖ ʻʻₖ β)) (symEx fun U => QF.and (symPot R fun lam => U ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ U)
      fun α => x ∼∈ₖ α))) :=
  let A := QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α)
  let P := symPot R fun lam => T ∈ₖ lam
  let E := symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ T̆ₖ ʻʻₖ β
  have a := QL.t3_26 (S := S) (QF.and A P) E
  have p := qsyl a (QL.t3_27 _ _)
  have b := qsyl (qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_27 _ _)) (qrelBeg.imp R (qextMemCls x))
  have e := qmpIff (QL.t3_27 _ _) (qfamEndEqAt T (qsyl p (qpotGiven R _)))
  have n : QThm S (imp (QF.and (QF.and A P) E) (x ∼∈ₖ symDomCls (T ❘ₖ R))) :=
    qabsurd (qdomOut (QL.t3_27 _ _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
      have m := qeqTakeR (qweak (qweak (qweak e))) (qsyl (qcomp (qweak (qweak (qweak b)))
        (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qimgHas _ _ _ _))
      qclash (qdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (qsyl m (qiffMp (qfamEnd R _))) (QL.t3_27 _ _)))
  qexIn (G := fun U => QF.and (symPot R fun lam => U ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ U) fun α => x ∼∈ₖ α))
    (Kind.ext_and (qextMemDesc _) (qextDescCond (fun X Y => symHolds X 𝐃ₖ Y) (fun X => qextHoldsR 𝐃ₖ X) _))
    (qput (qgivenRProd T R)) (qcomp (qsyl p (q91_282 R T))
      (qdomPut (qput (qgivenRProd T R)) (qextNeg (qextMemCls _)) n))
/-- ✱97·41 `⊢ : R ∈ Cls → 1 . x ∈ B⃗'R . T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ⊃ . (∃S) . S ∈ Pot'R . S̆'x ∈ B⃗'R̆`
    [✱97·402·403] The hint. ✱97·402·403. -/
theorem q97_41 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
      (symPot R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ T̆ₖ ʻʻₖ β)) (symEx fun U => QF.and (symPot R fun lam => U ∈ₖ lam) (symDesc (Ŭₖ ʻₖ x)
      fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α))) :=
  have a := QL.t3_26 (S := S) (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α)) (symPot R fun lam => T ∈ₖ lam))
    (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ T̆ₖ ʻʻₖ β)
  have o := qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have b := qsyl (qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_27 _ _)) (qrelBeg.imp R (qextMemCls x))
  qsyl (qcomp (qcomp o (qdomPut (qsyl o (qmemGiven _ _)) (qextMemCls _) (qmeetL b))) (q97_403 R T x))
    (q97_402 R x)
/-- ✱97·42 `⊢ : R ∈ 1 → 1 . x ∈ B⃗'R . S, T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . S̆'x ∈ B⃗'R̆ . ⊃ . S = T`. PM's Dem. By ✱93·24
    and ✱93·3 for the classes. The Dem. cites ✱37·6, which asks that R'y be there for every y. -/
theorem q97_42 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ Ŭₖ ʻʻₖ β)) (symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ)
      fun α => v ∈ₖ α)) (T =ₖ U)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α)
  let B := QF.and (QF.and A (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)
  let E := symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ Ŭₖ ʻʻₖ β
  let D := symDesc (T̆ₖ ʻₖ x) fun v => symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => v ∈ₖ α
  have h := QL.t3_26 (S := S) (QF.and B E) D
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have o := qoneL (qsyl b (QL.t3_26 _ _))
  have m := qsyl (qsyl b (QL.t3_27 _ _)) (qrelBeg.imp R (qextMemCls _))
  have t := qpotToId (qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_27 _ _))
  have u := qpotToId (qsyl a (QL.t3_27 _ _))
  have e := qmpIff (qsyl h (QL.t3_27 _ _)) (qfamEndEqAt U (qsyl o (qmemGiven _ _)))
  have v : QThm S (imp (QF.and (QF.and B E) D)
      (∃!ₖ symMinCls R (symCdomCls T) ∩ₖ symMinCls R (symCdomCls U))) :=
    qexOut (qsyl (QL.t3_27 _ _) (qdescTake _ _)) fun _ =>
      qsyl (qmeetIn (qeqTakeR (qweak (qgenImage o t))
        (qsyl (qcomp (qweak m) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qimgHas _ _ _ _)))
        (qeqTakeR (qweak (qgenImage o u)) (qeqTake (qweak e)
          (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qrelBeg.imp R̆ₖ (qextMemCls _)))))) (qexOfMem _ _)
  qsyl (qrefute (qweak v) (qsyl (qmpIff (qsyl (qcomp (qweak (qcomp t u)) (QL.t3_27 _ _)) (q93_24 R T U))
    (qminMeetAt R (qweak (qsyl (qpotidOut t) (qholdsLeft _ _ _))) (qweak (qsyl (qpotidOut u) (qholdsLeft _ _ _)))))
    (qsym24_51 _))) (QL.t2_14 _)
/-- ✱97·43 `⊢ : R ∈ 1 → 1 . T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ⊃ . B⃗'R ⊂ D'T`. PM's Dem. By ✱97·42 and ✱97·41, at a common
    member. -/
theorem q97_43 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ)
      fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ T̆ₖ ʻʻₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam)
  let E := symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ T̆ₖ ʻʻₖ β
  have a := QL.t3_26 (S := S) A E
  have o := qsyl a (QL.t3_26 _ _)
  have g := qsyl o (qmemGiven _ _)
  have t := qsyl a (QL.t3_27 _ _)
  qmprIff (q10_11_21 fun φ => qded (
    let x := Arg.app k φ
    have b := qmprIff (QL.t3_27 _ _) (qrelBeg.atUnder (qweak g) (qextMemCls x))
    have h := qsyl (qcomp (qcomp (qcomp (qweak (qoneR o)) b) (qweak t)) (qweak (QL.t3_27 _ _))) (q97_41 R T x)
    qexOut h fun τ =>
      let U := Arg.app (.rel k k) τ
      have e := qsyl (qcomp (qcomp (qcomp (qcomp (qcomp (qweak (qweak o)) (qweak b))
        (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qweak (qweak t))) (qweak (qweak (QL.t3_27 _ _))))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (q97_42 R U T x)
      qeqTake (qsyl e (qkfunDom.2 _ _)) (qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qdescTake _ _)) fun _ => qdomHas (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))))
    (qfamDomAt g (qsyl (qpotOut t) (qholdsLeft _ _ _)))
/-- Under H, if R is one-one and U in Potid'R carries the beginners onto the last terms, U is defined on all
    beginners. -/
theorem qfamLastDom [Reducibility S] {H : QF V} {R U : Sym V (.rel k k)}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (u : QThm S (imp H (symPotid R fun lam => U ∈ₖ lam)))
    (a : QThm S (imp H (symBegCls R̆ₖ =ₖ Ŭₖ ʻʻₖ symBegCls R))) :
    QThm S (imp H (symBegCls R ⊂ₖ symDomCls U)) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  have g := qsyl o (qmemGiven _ _)
  have e := qsyl (qmprIff (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _)))
    (qrelDom.atUnder g (qextSubL (symFldCls R)))) (q50_63 R _)
  have d : QThm S (symBegCls R ⊂ₖ symDomCls I) :=
    q10_11 fun _ => qdomHas (qlimIn (qsyl (qeqSelf (qmemGiven _ _)) (qiffMpr (q50_1 _ _)))
      (qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qmeetL (QL.t2_08 _))))
  qorOut (qsyl (qpotidOut u) (qiffMp (q91_212 R U (qgivenLimCdom _ _))))
    (qextPut (G := fun T => symBegCls R ⊂ₖ symDomCls T) (qkfunDom.ext (qextSubR _)) (QL.t3_27 _ _) (qput d))
    (have p := qpotIn (qextGet (G := fun X => symHolds U R₍ₜₛ₎ₖ X) (qextHoldsR _ _) (qweak e) (QL.t3_27 _ _))
     qmpIff (qsyl (qcomp (qcomp (qweak o) p) (qweak (qmprIff a (qfamEndEqAt U g)))) (q97_43 R U))
       (qfamDomAt (qweak g) (qsyl (qpotOut p) (qholdsLeft _ _ _))))
/-- Under H, for one-one R, if U in Potid'R carries the beginners onto the last terms and T in Potid'R has a
    nonempty image of the beginners, T is defined on all beginners. -/
theorem qfamFullDom [Reducibility S] {H : QF V} {R T U : Sym V (.rel k k)}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)))
    (u : QThm S (imp H (symPotid R fun lam => U ∈ₖ lam)))
    (a : QThm S (imp H (symBegCls R̆ₖ =ₖ Ŭₖ ʻʻₖ symBegCls R)))
    (n : QThm S (imp H (∃!ₖ (T̆ₖ ʻʻₖ symBegCls R)))) : QThm S (imp H (symBegCls R ⊂ₖ symDomCls T)) :=
  let B := symBegCls R
  have d := qfamLastDom o u a
  qorOut (qput (QL.t2_11 (T =ₖ U)))
    (qextPut (G := fun P => B ⊂ₖ symDomCls P) (qkfunDom.ext (qextSubR _)) (QL.t3_27 _ _) (qweak d))
    (qexOut (qsyl (qcomp (qweak (qcomp t u)) (QL.t3_27 _ _)) (q91_73 R T U)) fun τ =>
      let V' := Arg.app (.rel k k) τ
      have z := qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q97_4 R V'))
        (qrelBeg.imp R̆ₖ ((qmapImg _).ext (Kind.ext_eqL (Arg.isKind _) _)))
      qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qsubTrans (qextGet (G := fun P => B ⊂ₖ symDomCls P) (qkfunDom.ext (qextSubR _)) (QL.t3_27 _ _)
          (qweak (qweak (qweak d)))) (qput (qprodDomIn T V')))
        (have e := qeqTransUnder (qsyl (QL.t3_27 _ _) (qkfunConv.2 _ _)) (qput (qsym34_2 U V'))
         have f := qeqTransUnder (qsyl e (qmapImgRel B _ _)) (qput (qsym37_33 V'̆ₖ Ŭₖ B))
         have v := qeqTransUnder f (qsyl (qturnUnder (qweak (qweak (qweak a)))) (qmapImg V'̆ₖ _ _))
         qclash (qweak (qweak (qweak n))) (qsyl (qeqTransUnder v (qweak z)) (qsym24_51 _))))
/-- ✱97·44 `⊢ : R ∈ 1 → 1 . S, T ∈ Pot'R . B⃗'R̆ = T̆''B⃗'R . ∃!S̆''B⃗'R . ⊃ . B⃗'R ⊂ D'S`. PM's Dem. By ✱97·43 and
    ✱97·4, the two powers being compared by ✱91·73, for ✱91·45. -/
theorem q97_44 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam))
      (symPot R fun lam => U ∈ₖ lam)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ Ŭₖ ʻʻₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => ∃!ₖ (T̆ₖ ʻʻₖ α))) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) :=
  let A := QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)
  let E := symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α =ₖ Ŭₖ ʻʻₖ β
  have h := QL.t3_26 (S := S) (QF.and A E) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => ∃!ₖ (T̆ₖ ʻʻₖ α))
  have b := qsyl h (QL.t3_26 _ _)
  have o := qsyl (qsyl b (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have t := qsyl (qsyl b (QL.t3_26 _ _)) (QL.t3_27 _ _)
  have g := qsyl o (qmemGiven _ _)
  qmprIff (qfamFullDom o (qpotToId t) (qpotToId (qsyl b (QL.t3_27 _ _)))
    (qmpIff (qsyl h (QL.t3_27 _ _)) (qfamEndEqAt U g))
    (qsyl (QL.t3_27 _ _) (qrelBeg.imp R ((qmapImg T̆ₖ).ext qextNonempty))))
    (qfamDomAt g (qsyl (qpotOut t) (qholdsLeft _ _ _)))
/-- Under H giving R, the inclusion of the non-null generations in the domains of selections from beginners'
    posterities is the inclusion of the corresponding classes. -/
theorem qfamNonemptyAt [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (iff (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => (𝐠𝐞𝐧ʻR) −ₖ κ ⊂ₖ 𝐃ₖ ʻʻₖ μ)
      ((𝐠𝐞𝐧ʻR) −ₖ symUnit Λₖ ⊂ₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R)))) :=
  qimpIffTransL (qnullIs.at (G := fun κ => symDesc (symFnVia ϵₖ𝚫ₖ
    (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => (𝐠𝐞𝐧ʻR) −ₖ κ ⊂ₖ 𝐃ₖ ʻʻₖ μ)
    (Kind.ext_desc _ fun _ => (qmapDiffR _).ext (qextSubL _)))
    (qfamSelsAt g (G := fun μ => (𝐠𝐞𝐧ʻR) −ₖ symUnit Λₖ ⊂ₖ 𝐃ₖ ʻʻₖ μ) ((qmapImg _).ext (qextSubR _)))
/-- ✱97·45 `⊢ : R ∈ 1 → 1 . B⃗'R̆ ∈ gen'R . ⊃ . gen'R − ι'Λ ⊂ D''∈_Δ'R⃖_✱''B⃗'R`. PM's Dem. By ✱93·32 and ✱97·36 for the
    classes, and the lemma of ✱97·44 (`qfamFullDom`). The Dem. does not name the case of I ↾ C'R, which ✱97·32 gives. -/
theorem q97_45 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => α ∈ₖ 𝐠𝐞𝐧ʻR)) (symDesc (ιₖ ʻₖ Λₖ)
      fun κ => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => (𝐠𝐞𝐧ʻR) −ₖ κ ⊂ₖ 𝐃ₖ ʻʻₖ μ)) :=
  let B := symBegCls R
  let D := 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ B)
  let E := symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => α ∈ₖ 𝐠𝐞𝐧ʻR
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) E
  have g := qsyl o (qmemGiven _ _)
  have a := qsyl (QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) E) (qrelBeg.imp R̆ₖ (qextMem _))
  qmprIff (qexOut (qsyl a (qiffMp (qgenAt R _))) fun υ =>
    let U := Arg.app (.rel k k) υ
    have u := qsyl (QL.t3_27 (S := S) _ (QF.and (symPotid R fun lam => U ∈ₖ lam)
      (symBegCls R̆ₖ =ₖ symMinCls R (symCdomCls U)))) (QL.t3_26 _ _)
    have e := qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qgenImage (qweak (qoneL o)) u)
    q10_11_21 fun φ => qded (
      let α := Arg.app (.cls k) φ
      have m := QL.t3_27 (S := S) _ (α ∈ₖ (𝐠𝐞𝐧ʻR) −ₖ symUnit Λₖ)
      have n := qmprIff (qrefute (qsyl (QL.t3_27 _ _) (qiffMpr (qmemUnit α Λₖ))) (qweak (qlessNot m)))
        (qsym24_54Under (qput ((Arg.isKind _).red_p φ)))
      qexOut (qsyl (qmeetL m) (qiffMp (qgenAt R α))) fun τ =>
        let T := Arg.app (.rel k k) τ
        have t := qsyl (QL.t3_27 (S := S) _ (QF.and (symPotid R fun lam => T ∈ₖ lam)
          (α =ₖ symMinCls R (symCdomCls T)))) (QL.t3_26 _ _)
        have r := qweak (qweak (qweak o))
        have v := qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qgenImage (qoneL r) t)
        have w := qextGet (G := fun γ => ∃!ₖ γ) qextNonempty v (qweak n)
        qextPut (G := fun γ => γ ∈ₖ D) (qextMem _) v (qfamStepDom (qoneR r) t
          (qfamFullDom r t (qweak (qweak u)) (qweak (qweak e)) w))))
    (qfamNonemptyAt g)
/-- Under H, for one-one R, if each non-null generation is a selection domain from the beginners' posterities,
    each such posterity is a selection domain from the non-null generations. -/
theorem qfamNonemptyRecip [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (d : QThm S (imp H ((𝐠𝐞𝐧ʻR) −ₖ symUnit Λₖ ⊂ₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R)))) :
    QThm S (imp H (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => symDesc (symFnVia ϵₖ𝚫ₖ (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) (ιₖ ʻₖ Λₖ))
      fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)) :=
  let L := (𝐠𝐞𝐧ʻR) −ₖ symUnit Λₖ
  have l : QThm S (L ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
    QThm.mp (qandI (q93_25 R) (qsym22_43 _ _)) (q84_25 _ (qgivenInter _ _))
  have r := qfamRecip o (qput l) (qput (qsymEqSymm (qsumDiffNull _))) d
  have f : KFun S (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) := ⟨fun _ => qgivenInter _ _, qmapDiffR _⟩
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).via f qnullIs
  qmprIff r (qimpIffTransR (qrelBeg.atUnder (qsyl o (qmemGiven _ _))
    (G := fun β => symDesc (symFnVia ϵₖ𝚫ₖ (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) (ιₖ ʻₖ Λₖ)) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)
    (Kind.ext_desc _ fun _ => (qmapImg _).ext (qextSubL _))) (s.at ((qmapImg _).ext (qextSubR _))))
/-- ✱97·46 `⊢ : R ∈ 1 → 1 . B⃗'R̆ ∈ gen'R . ⊃ . R⃖_✱''B⃗'R ⊂ D''∈_Δ'(gen'R − ι'Λ)`. PM's Dem. By ✱84·43, with ✱97·45,
    ✱93·25 and ✱97·16 (`qfamRecip`). -/
theorem q97_46 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => α ∈ₖ 𝐠𝐞𝐧ʻR)) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => symDesc (symFnVia ϵₖ𝚫ₖ (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) (ιₖ ʻₖ Λₖ)) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ)) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => α ∈ₖ 𝐠𝐞𝐧ʻR)
  qfamNonemptyRecip o (qmpIff (q97_45 R) (qfamNonemptyAt (qsyl o (qmemGiven _ _))))
/-- ✱97·47 `⊢ : R ∈ 1 → 1 . B⃗'R̆ ∈ gen'R ∪ ι'Λ . ⊃ . gen'R − ι'Λ ⊂ D''∈_Δ'R⃖_✱''B⃗'R . R⃖_✱''B⃗'R ⊂ D''∈_Δ'(gen'R −
    ι'Λ)`. PM's Dem. By ✱97·45 or ✱97·37, as the last class is not null or is, and the lemma of ✱97·38·46
    (`qfamNonemptyRecip`). Line (1) of the Dem. cites ✱93·32 without its hypothesis R ∈ 1 → Cls, which the proposition
    has. The print (p. 664) has a stray mark before gen'R in the conclusion; the second edition has nothing there (p.
    632). -/
theorem q97_47 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (ιₖ ʻₖ Λₖ)
      fun κ => α ∈ₖ 𝐠𝐞𝐧ʻR ∪ₖ κ)) (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => (𝐠𝐞𝐧ʻR) −ₖ κ ⊂ₖ 𝐃ₖ ʻʻₖ μ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => symDesc (symFnVia ϵₖ𝚫ₖ (fun κ => (𝐠𝐞𝐧ʻR) −ₖ κ) (ιₖ ʻₖ Λₖ)) fun μ => R✱ₖ⃖ₖ ʻʻₖ β ⊂ₖ 𝐃ₖ ʻʻₖ μ))) :=
  let E := symDesc (𝐁ₖ⃗ₖ ʻₖ R̆ₖ) fun α => symDesc (ιₖ ʻₖ Λₖ) fun κ => α ∈ₖ 𝐠𝐞𝐧ʻR ∪ₖ κ
  let H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) E
  let D := 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (R✱ₖ⃖ₖ ʻʻₖ symBegCls R)
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) E
  have g := qsyl o (qmemGiven _ _)
  have b := qrelBeg.is (S := S) (qkfunConv.1 R)
  have h := qsyl (QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) E)
    (qiffMp (b.at2 qnullIs (G := fun α κ => α ∈ₖ 𝐠𝐞𝐧ʻR ∪ₖ κ)
      (fun _ => qextMem _) fun _ => (qmapUnionR _).ext (qextMemCls _)))
  have d : QThm S (imp H ((𝐠𝐞𝐧ʻR) −ₖ symUnit Λₖ ⊂ₖ D)) :=
    qjoinOut h
      (qmpIff (qsyl (qcomp (qweak o) (qsyl (QL.t3_27 _ _) (qiffMpr (b.at (qextMem _))))) (q97_45 R))
        (qfamNonemptyAt (qweak g)))
      (have z := qsyl (QL.t3_27 (S := S) H (symBegCls R̆ₖ ∈ₖ symUnit Λₖ)) (qiffMp (qmemUnit _ _))
       have c := q10_11_21 fun φ => qded (
         let x := Arg.app k φ
         qsyl (qrefute (qeqTake (qweak (qweak z)) (qsyl (qcomp (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))
           (qiffMpr (qfamEnd R x)))) (qput (qsym24_105 x))) (QL.t2_14 _))
       have s := qmprIff c (qrelCdom.at2Under qrelDom (qweak g) (qweak g) (G := symSub) qextSubL qextSubR)
       have m := qmpIff (qsyl (qcomp (qweak o) s) (q97_37 R))
         (qfamSelsAt (qweak g) (G := fun μ => 𝐠𝐞𝐧ʻR ⊂ₖ 𝐃ₖ ʻʻₖ μ) ((qmapImg _).ext (qextSubR _)))
       qsubTrans (qput (qsym22_43 _ _)) m)
  qcomp (qmprIff d (qfamNonemptyAt g)) (qfamNonemptyRecip o d)

/-! ## ✱97·5 to ✱97·58: circular families -/
/-- ✱97·5 `⊢ : R ∈ Cls → 1 . xR_pox . xR_poy . ⊃ . yR_pox`. PM's Dem. By ✱92·111 and an induction on R_✱: the way back
    from x is had for each term on it. The Dem. cites ✱91·171, where ✱91·373 is what it needs. -/
theorem q97_5 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y))
      (symHolds y R₍ₚₒ₎ₖ x)) :=
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y)
  have b := qsyl a (QL.t3_27 _ _)
  have s := qsyl (qsyl (qsyl a (QL.t3_26 _ _)) (q92_111 R)) (QL.t3_26 _ _)
  qancInd (φ := fun z => symHolds z R₍ₚₒ₎ₖ x) (qextHoldsL _ _)
    (qrSubTake (qput (qrpoAnc R)) (QL.t3_27 _ _)) (fun _ _ =>
      qorOut (qpostCases (qrSubTake (qweak s) (qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
        (qextPut (G := fun z => symHolds z R₍ₚₒ₎ₖ x) (qextHoldsL _ _) (QL.t3_27 _ _) (qweak (qweak b)))
        (QL.t3_27 _ _)) b
/-- ✱97·501 `⊢ : R ∈ 1 → Cls . xR_pox . yR_pox . ⊃ . xR_poy` [Proof as in ✱97·5] ✱97·5 for the converse, by ✱91·53. PM
    asks for the proof of ✱97·5 again. -/
theorem q97_501 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds y R₍ₚₒ₎ₖ x))
      (symHolds x R₍ₚₒ₎ₖ y)) :=
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds y R₍ₚₒ₎ₖ x)
  have o := qsyl a (QL.t3_26 _ _)
  have c := qmprIff o (qsidedConv 𝟏ₖ 𝐂𝐥𝐬ₖ (qsyl o (qmemGiven _ _)))
  have e := q91_53 (S := S) R
  qconvOut (qrEqTake (qput (qsymEqSymm e)) (qsyl (qcomp
    (qcomp c (qrEqTake (qput e) (qconvIn (qsyl a (QL.t3_27 _ _)))))
    (qrEqTake (qput e) (qconvIn (QL.t3_27 _ _)))) (q97_5 R̆ₖ x y)))
/-- Under H, if R is one-one, xR_pox and y belongs to the ancestral family class of x, each precedes the other. -/
theorem qfamLoopAt [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (p : QThm S (imp H (symHolds x R₍ₚₒ₎ₖ x)))
    (m : QThm S (imp H (y ∈ₖ symFamCls R✱ₖ x))) :
    QThm S (imp H (QF.and (symHolds y R✱ₖ x) (symHolds x R✱ₖ y))) :=
  have b := qrSubTake (qput (qrpoAnc R)) p
  qorOut (qsyl m (qiffMp (qfamAncAt R x y)))
    (qcomp (QL.t3_27 _ _) (qorOut (qpostCases (QL.t3_27 _ _))
      (qextPut (G := symHolds x R✱ₖ) (qextHoldsR _ _) (QL.t3_27 _ _) (qweak (qweak b)))
      (qrSubTake (qput (qrpoAnc R)) (qsyl (qcomp (qweak (qweak (qcomp (qoneL o) p))) (QL.t3_27 _ _))
        (q97_501 R x y)))))
    (qcomp (qorOut (qpostCases (QL.t3_27 _ _))
      (qextGet (G := fun z => symHolds z R✱ₖ x) (qextHoldsL _ _) (QL.t3_27 _ _) (qweak (qweak b)))
      (qrSubTake (qput (qrpoAnc R)) (qsyl (qcomp (qweak (qweak (qcomp (qoneR o) p))) (QL.t3_27 _ _))
        (q97_5 R x y)))) (QL.t3_27 _ _))
/-- ✱97·51 `⊢ : R ∈ 1 → 1 . xR_pox . ⊃ . R⃡_✱'x = R⃗_✱'x = R⃖_✱'x = R⃖_✱'x ∩ R⃗_✱'x` [✱97·5·501·17] The hint. By
    ✱97·5·501 at each member of the family (`qfamLoopAt`). -/
theorem q97_51 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x))
      (QF.and (QF.and (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α =ₖ β)) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun γ => α =ₖ β ∩ₖ γ))) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)
  have p := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)
  have g := qsyl p (qholdsLeft _ _ _)
  have a := qrelReferents (S := S) R✱ₖ
  have b := qrelRelata (S := S) R✱ₖ
  have e := qsymEqH (α := symFamCls R✱ₖ x) (β := symRefCls R✱ₖ x)
    ((qkfunFam _).1 _) (a.1.1 _) fun _ => qiffIn
      (qsyl (qsyl (qfamLoopAt (qweak o) (qweak p) (QL.t3_27 _ _)) (QL.t3_26 _ _))
        (qiffMpr (qmemReferents _ _ _)))
      (qsyl (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))) (QL.t2_2 _ _)) (qiffMpr (qfamAncAt R _ _)))
  have d := qsymEqH (α := symFamCls R✱ₖ x) (β := symRelCls R✱ₖ x)
    ((qkfunFam _).1 _) (b.1.1 _) fun _ => qiffIn
      (qsyl (qsyl (qfamLoopAt (qweak o) (qweak p) (QL.t3_27 _ _)) (QL.t3_27 _ _))
        (qiffMpr (qmemRelata _ _ _)))
      (qsyl (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _))) (qorIn _ _)) (qiffMpr (qfamAncAt R _ _)))
  have v := qeqTransUnder (qturnUnder e) d
  qcomp (qcomp (qmprIff e ((qrelFam (qgivenAncestral R)).at2Under a g g (G := symEq)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _))
    (qmprIff v (a.at2Under b g g (G := symEq)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)))
    (qmprIff (qsymEqH (b.1.1 _) (qgivenInter _ _) fun _ => qiffIn
      (qmeetIn (QL.t3_27 _ _) (qeqTakeR (qweak v) (QL.t3_27 _ _))) (qmeetL (QL.t3_27 _ _)))
      (qthreeUnder b b a g g g (G := fun α β γ => α =ₖ β ∩ₖ γ)
        (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ _ => (qmapInterL _).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ _ => (qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱97·52 `⊢ : R ∈ 1 → 1 . xR_pox . xR_poy . ⊃ . R⃡_✱'x = R⃖_✱'x ∩ R⃗_✱'y` [✱97·5·501·51·14] The hint. By the lemma of
    ✱97·51. -/
theorem q97_52 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y))
      (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun γ => α =ₖ β ∩ₖ γ)) :=
  have a := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y)
  have o := qsyl a (QL.t3_26 _ _)
  have p := qsyl a (QL.t3_27 _ _)
  have b := qrSubTake (qput (qrpoAnc R)) (QL.t3_27 (S := S)
    (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symHolds x R₍ₚₒ₎ₖ y))
  have g := qsyl b (qholdsLeft _ _ _)
  qmprIff (qsymEqH ((qkfunFam _).1 _) (qgivenInter _ _) fun _ =>
    qiffIn
      (have t := qfamLoopAt (qweak o) (qweak p) (QL.t3_27 _ _)
       qmeetIn (qsyl (qsyl t (QL.t3_27 _ _)) (qiffMpr (qmemRelata _ _ _)))
         (qsyl (qancTrans (qsyl t (QL.t3_26 _ _)) (qweak b)) (qiffMpr (qmemReferents _ _ _))))
      (qsyl (qsyl (qsyl (qmeetL (QL.t3_27 _ _)) (qiffMp (qmemRelata _ _ _))) (qorIn _ _))
        (qiffMpr (qfamAncAt R x _))))
    (qthreeUnder (qrelFam (qgivenAncestral R)) (qrelRelata R✱ₖ) (qrelReferents R✱ₖ) g g (qsyl b (qholdsRight _ _ _))
      (G := fun α β γ => α =ₖ β ∩ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
      (fun _ _ => (qmapInterL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱97·53 `⊢ : R ∈ 1 → 1 . P ∈ Pot'R . xPx . y ∈ R⃡_✱'x . ⊃ . yPy` [✱92·132·133] The hint. By ✱92·132·133, for a member
    before x and for one after it. -/
theorem q97_53 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => P ∈ₖ lam)) (symHolds x P x))
      (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α)) (symHolds y P y)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => P ∈ₖ lam)
  let M := symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α
  have h := QL.t3_26 (S := S) (QF.and A (symHolds x P x)) M
  have o := qsyl (qsyl h (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have p := qpotToId (qsyl (qsyl h (QL.t3_26 _ _)) (QL.t3_27 _ _))
  have r := qsyl h (QL.t3_27 _ _)
  have g := qsyl o (qmemGiven _ _)
  have v := fun u w : Sym V k =>
    qsyl (qrSubTake (qput (qancPotidSum (S := S) R)) (QL.t2_08 (symHolds u R✱ₖ w))) (qiffMp (q41_11 _ _ _))
  qorOut (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qfamMemAt _ _ _))) (qiffMp (qfamAncAt R x y)))
    (qexOut (qsyl (QL.t3_27 _ _) (v y x)) fun τ =>
      let Q := Arg.app (.rel k k) τ
      have q := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qpotidUnder (qweak (qweak g)) (qextMemCls Q))
      have s := qsyl (qcomp (qcomp (qweak (qweak (qoneL o))) q) (qweak (qweak p))) (q92_132 R Q P)
      qrSubTake s (qprodIn (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak r)))
        (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
    (qexOut (qsyl (QL.t3_27 _ _) (v x y)) fun τ =>
      let Q := Arg.app (.rel k k) τ
      have q := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qpotidUnder (qweak (qweak g)) (qextMemCls Q))
      have s := qsyl (qcomp (qcomp (qweak (qweak (qoneR o))) q) (qweak (qweak p))) (q92_133 R Q P)
      qrSubTake s (qprodIn (qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (qweak r)))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
/-- ✱97·54 `⊢ : R ∈ 1 → 1 . xR_pox . ⊃ . (∃P) . P ∈ Pot'R . P ↾ R⃡_✱'x = I ↾ R⃡_✱'x` [✱97·53] The hint. By ✱97·53 and
    ✱92·102: the power that leads from x to x leads from each member of the family to itself. -/
theorem q97_54 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (symEx fun P => QF.and
      (symPot R fun lam => P ∈ₖ lam) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃡ₖ ʻₖ x) fun β => P ↾ₖ
      α =ₖ 𝐈ₖ ↾ₖ β))) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)
  have g := qsyl o (qmemGiven _ _)
  have f := qrelFam (qgivenAncestral (S := S) R)
  have gx := qsyl (QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R₍ₚₒ₎ₖ x)) (qholdsLeft _ _ _)
  qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrpoAt R x x))) fun τ =>
    let P := Arg.app (.rel k k) τ
    let A := symFamCls R✱ₖ x
    have a := QL.t3_27 (S := S) _ (QF.and (symPot R fun lam => P ∈ₖ lam) (symHolds x P x))
    have t := qpotToId (qsyl a (QL.t3_26 _ _))
    have m := qoneL (qsubTake (qweak (qmpIff (qsyl o (q92_102 R)) (qpotidUnder g (qextSubL _))))
      (qmpIff t (qpotidUnder (qweak g) (qextMemCls P))))
    have l := fun y : Sym V k => qsyl (qcomp (qcomp (qcomp (qweak (qweak o)) (qweak (qsyl a (QL.t3_26 _ _))))
      (qweak (qsyl a (QL.t3_27 _ _)))) (qsyl (QL.t3_27 _ _) (qiffMpr (qfamMemAt R✱ₖ x y)))) (q97_53 R P x y)
    have e := qsymEqRH (qgivenLimCdom P A) (qgivenLimCdom 𝐈ₖ A) fun _ θ =>
      let y := Arg.app k θ
      qiffIn
        (qlimIn (qsyl (qoneOut (qweak m) (qlimL (QL.t3_27 _ _))
          (qimpMpH (qlimR (QL.t3_27 _ _)) (qweak (qded (l y))))) (qiffMpr (q50_1 _ _))) (qlimR (QL.t3_27 _ _)))
        (qlimIn (qextPut (G := fun z => symHolds z P y) (qextHoldsL _ _)
          (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 _ _)))
          (qimpMpH (qlimR (QL.t3_27 _ _)) (qweak (qded (l y))))) (qlimR (QL.t3_27 _ _)))
    qsyl (qcomp (qsyl a (QL.t3_26 _ _)) (qmprIff e
      (f.at2Under f (qweak gx) (qweak gx) (G := fun α β => P ↾ₖ α =ₖ 𝐈ₖ ↾ₖ β)
        (fun _ => (qmapLim _).ext (Kind.ext_eqL (Arg.isKind _) _))
        fun _ => (qmapLim _).ext (Kind.ext_eqR (Arg.isKind _) _))))
      (q10_24 (fun ρ =>
        let U := Arg.app (.rel k k) ρ
        QF.and (symPot R fun lam => U ∈ₖ lam) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α =>
          symDesc (R✱ₖ⃡ₖ ʻₖ x) fun β => U ↾ₖ α =ₖ 𝐈ₖ ↾ₖ β)) τ)
/-- Under H, if R is one-one, xR_pox and y belongs to the ancestral family of x, then yR_poy. -/
theorem qfamLoopPass [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (p : QThm S (imp H (symHolds x R₍ₚₒ₎ₖ x)))
    (m : QThm S (imp H (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α))) :
    QThm S (imp H (symHolds y R₍ₚₒ₎ₖ y)) :=
  qexOut (qsyl p (qiffMp (qrpoAt R x x))) fun τ =>
    let P := Arg.app (.rel k k) τ
    qrpoIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (qcomp (qcomp (qcomp (qweak o) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak m)) (q97_53 R P x y))
/-- ✱97·55 `⊢ :: R ∈ 1 → 1 . ⊃ :. y ∈ R⃡_✱'x . ⊃_y . yR_poy : ∨ : y ∈ R⃡_✱'x . ⊃_y . ∼(yR_poy)`. PM's Dem. By ✱97·53 for
    a member, and back to x (`qfamLoopPass`). -/
theorem q97_55 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (.or (symAll fun y => imp (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α)
      (symHolds y R₍ₚₒ₎ₖ y)) (symAll fun y => imp (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α)
      (.neg (symHolds y R₍ₚₒ₎ₖ y))))) :=
  qorOut (qput (QL.t2_11 (symHolds x R₍ₚₒ₎ₖ x)))
    (qsyl (q10_11_21 fun _ => qded (qfamLoopPass (qweak (QL.t3_26 _ _)) (qweak (QL.t3_27 _ _))
      (QL.t3_27 _ _))) (QL.t2_2 _ _))
    (qsyl (q10_11_21 fun _ => qded (qrefute
      (qfamLoopPass (qweak (qweak (QL.t3_26 _ _))) (QL.t3_27 _ _)
        (qweak (qsyl (QL.t3_27 _ _) (qiffMp (q97_101 R✱ₖ x _)))))
      (qweak (qweak (QL.t3_27 _ _))))) (qorIn _ _))
/-- ✱97·56 `⊢ :. R ∈ 1 → 1 . x ∈ B⃗'R . ⊃ : y ∈ R⃡_✱'x . ⊃_y . ∼(yR_poy)` [✱96·23·1 . ✱97·55] If xR_pox, then yR_poy for
    each y of the family (`qfamLoopPass`), and a term of B⃗'R has no predecessor. PM has ✱96·23 and ✱97·55. -/
theorem q97_56 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α)) (symAll fun y => imp
      (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => y ∈ₖ α) (.neg (symHolds y R₍ₚₒ₎ₖ y)))) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α)
  have b := qsyl (QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => x ∈ₖ α))
    (qrelBeg.imp R (qextMemCls x))
  q10_11_21 fun _ => qded (qrefute
    (qprodOut (qrEqTake (qput (qrpoLast R)) (qfamLoopPass (qweak (qweak o)) (QL.t3_27 _ _)
      (qweak (qsyl (QL.t3_27 _ _) (qiffMp (q97_101 R✱ₖ x _)))))) fun _ =>
        qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (qweak (qweak (qlessNot b))))
/-- ✱97·57 `⊢ :. R ∈ 1 → 1 . x ∈ s'gen'R . ⊃ : y ∈ R⃡_✱'x . ⊃_y . ∼(yR_poy)` [✱97·21·56] The hint. ✱97·56, with ✱93·36
    for the class. -/
theorem q97_57 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (x ∈ₖ sʻ𝐠𝐞𝐧ʻR)) (symAll fun y => imp (symDesc (R✱ₖ⃡ₖ ʻₖ x)
      fun α => y ∈ₖ α) (.neg (symHolds y R₍ₚₒ₎ₖ y)))) :=
  have o := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (x ∈ₖ sʻ𝐠𝐞𝐧ʻR)
  have a := qeqTake (qgenAnc (qoneL o)) (QL.t3_27 _ _)
  qexOut (qsyl a (qiffMp (qsym37_105 _ _ _))) fun φ =>
    let z := Arg.app k φ
    have b := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qrelBeg.atUnder (qweak (qsyl o (qmemGiven _ _))) (qextMemCls z))
    have h := qsyl (qcomp (qweak o) b) (q97_56 R z)
    have e := qfamSame (qweak o) (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qorIn _ _))
      (qiffMpr (qfamAncAt R z x)))
    q10_11_21 fun θ => qded (qimpMpH (qsyl (qeqTake (qweak e)
      (qsyl (QL.t3_27 _ _) (qiffMp (qfamMemAt _ _ _)))) (qiffMpr (qfamMemAt _ _ _))) (qweak (qsyl h (q10_1 _ θ))))
/-- Under H, for one-many R, if x lies in the sum of the generations and y is in its ancestral family class,
    y lies in the same sum. -/
theorem qfamGenClosed [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (m : QThm S (imp H (x ∈ₖ sʻ𝐠𝐞𝐧ʻR)))
    (b : QThm S (imp H (y ∈ₖ symFamCls R✱ₖ x))) : QThm S (imp H (y ∈ₖ sʻ𝐠𝐞𝐧ʻR)) :=
  have e := qgenAnc o
  have c := qsyl (qsyl b (qiffMp (qfamAncAt R x y))) (qiffMp (QL.t4_31 _ _))
  qeqTakeR e (qexOut (qsyl (qeqTake e m) (qiffMp (qsym37_105 _ _ _))) fun φ =>
    let z := Arg.app k φ
    have a := QL.t3_27 (S := S) H (QF.and (z ∈ₖ symBegCls R) (symHolds z R✱ₖ x))
    have t := qsyl a (QL.t3_26 _ _)
    have r := qsyl (qcomp (qcomp (qcomp (qweak o) (qsyl t (qiffMpr (qbegAt z R)))) (qsyl a (QL.t3_27 _ _)))
      (qweak c)) (q96_25 R z x y)
    qsyl (qcomp t (qconvIn r)) (qimgHas _ _ _ _))
/-- ✱97·58 `⊢ :. R ∈ 1 → Cls . ⊃ : x ∈ s'gen'R . ⊃ . R⃡_✱'x ⊂ s'gen'R : x ∈ p'ᗡ''Pot'R . ⊃ . R⃡_✱'x ⊂ p'ᗡ''Pot'R`. By
    ✱96·25 and ✱93·36 for the class: s'gen'R is closed along the family, and so is the rest of the field, which is
    p'ᗡ''Pot'R. PM shows the second part first. In the last two formulas of the Dem. the print has R⃡_✱''s'gen'R ⊂
    s'gen'R and the like, where the left side is a class of classes; the second edition puts s' before it (p. 634). -/
theorem q97_58 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and (imp (x ∈ₖ sʻ𝐠𝐞𝐧ʻR) (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => α ⊂ₖ sʻ𝐠𝐞𝐧ʻR))
      (imp (symPot R fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) (symPot R fun lam => symDesc (R✱ₖ⃡ₖ ʻₖ x)
      fun α => α ⊂ₖ pʻᗡₖ ʻʻₖ lam)))) :=
  let P := fun lam : Sym V (.cls (.rel k k)) => pʻᗡₖ ʻʻₖ lam
  let A := R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ
  let M := symPot R fun lam => x ∈ₖ P lam
  have o := QL.t3_26 (S := S) A M
  have g := qsyl o (qmemGiven _ _)
  have f := qrelFam (qgivenAncestral (S := S) R)
  have p := KMap.comp (qproductCongr (S := S) (k := k)) (qmapImg (ᗡₖ : Sym V (.rel (.cls k) (.rel k k))))
  have m := qmpIff (QL.t3_27 _ _) (qpotUnder g (G := fun lam => x ∈ₖ P lam) (p.ext (qextMemCls x)))
  have e := qgenRest g
  have n := qlessNot (qeqTakeR e m)
  have s : QThm S (imp (QF.and A M) (symFamCls R✱ₖ x ⊂ₖ P (symPotCls R))) :=
    q10_11_21 fun φ => qded (
      let y := Arg.app k φ
      have a := QL.t3_27 (S := S) (QF.and A M) (y ∈ₖ symFamCls R✱ₖ x)
      have r := qsyl (qsyl (qsyl a (qiffMpr (qfamMemAt _ _ _))) (qiffMp (q97_101 R✱ₖ x y)))
        (qiffMp (qfamMemAt _ _ _))
      have v := qorOut (qsyl a (qiffMp (qfamAncAt R x y)))
        (qancLeft (QL.t3_27 _ _)) (qancRight (QL.t3_27 _ _))
      qeqTake (qweak e) (qlessIn v (qrefute
        (qfamGenClosed (qweak (qweak o)) (QL.t3_27 _ _) (qweak r)) (qweak (qweak n)))))
  qcomp (qded (qmprIff (q10_11_21 fun _ => qded
      (qfamGenClosed (qweak (QL.t3_26 _ _)) (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)))
    (f.atUnder (qsyl (QL.t3_27 _ _) (qmemGiven _ _)) (qextSubL _))))
    (qded (qmprIff (qmprIff s (f.atUnder (qsyl m (qmemGiven _ _)) (qextSubL _)))
      (qpotUnder g (G := fun lam => symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => α ⊂ₖ P lam)
        (Kind.ext_desc _ fun _ => p.ext (qextSubR _)))))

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
/-- For relations between terms and terms ✱97·17, ✱97·23 and ✱97·32 hold as printed: each premise on a letter is a
    theorem there. -/
theorem check_star97_terms [Reducibility S] {a : Ty} (R : Sym V (.rel (.ind a) (.ind a)))
    (x : Sym V (.ind a)) :
    QThm S (QF.and (QF.and (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))
      (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun γ => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) ∧
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R y)) (symHolds y R x)))) ∧
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R))
      fun μ => α ∈ₖ 𝐃ₖ ʻʻₖ μ) :=
  ⟨q97_17 R (Arg.given_ind x),
    q97_23 (Arg.given_rel R),
    q97_32 (Arg.given_rel R)⟩
/-- A proposition about R⃡'x asserts that some φ! gives R. -/
theorem qassertsFamR [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (G : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (R⃡ₖ ʻₖ x) G) (symGiven R)) := qsyl (qfamDescGiven R x G) (QL.t3_26 _ _)
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱97·11 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about C'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => sʻR⃡ₖ ʻʻₖ α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱97·12 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about C'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => Λₖ ∼∈ₖ R✱ₖ⃡ₖ ʻʻₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱97·13 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃡_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star97_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ
        γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱97·17 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃡_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star97_17_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (QF.and (symDesc (R✱ₖ⃡ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun β => α =ₖ β)
        (symDesc (R₍ₚₒ₎ₖ⃡ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))
        (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun γ => symDesc
        (R✱ₖ⃖ₖ ʻₖ x) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qassertsFn _ _ _))))
/-- ✱97·18 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about R⃡'x, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_18_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl),
      QThm S (symDesc (symFnVia 𝐂ₖ (fun α => R ⥏ₖ α) (R⃡ₖ ʻₖ x)) fun α => symDesc (R⃡ₖ ʻₖ x) fun β => α =ₖ β) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qassertsDesc fun _ => qassertsFamR _ _ _))
/-- ✱97·18 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃡'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star97_18_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (symFnVia 𝐂ₖ (fun α => R ⥏ₖ α) (R⃡ₖ ʻₖ x)) fun α => symDesc (R⃡ₖ ʻₖ x) fun β => α =ₖ β) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱97·23 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no φ!
    gives R, then x ∈ C'R is false for every x, so that the right side holds, and the left, which is about C'R, asserts
    that some φ! gives R. -/
theorem not_qthm_star97_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
        (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
        fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R y)) (symHolds y R x)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qfieldGiven _ _)
      (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qfieldGiven _ _))))
/-- ✱97·231 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no
    φ! gives R, then x ∈ C'R is false for every x, so that the right side holds, and the left, which is about C'R,
    asserts that some φ! gives R. -/
theorem not_qthm_star97_231_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ) (symAll fun x => imp
        (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x)
        fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α =ₖ β ∪ₖ γ ∪ₖ δ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qfieldGiven _ _)
      (q10_11_21 fun _ => qnotGiven (qfieldGiven _ _)))
/-- ✱97·24 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no φ!
    gives R, then x ∈ C'R is false for every x, so that the right side holds, and the left, which is about C'R, asserts
    that some φ! gives R. -/
theorem not_qthm_star97_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ) (symAll fun x => imp
        (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc
        (R✱ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qfieldGiven _ _)
      (q10_11_21 fun _ => qnotGiven (qfieldGiven _ _)))
/-- ✱97·241 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no
    φ! gives R, then x ∈ C'R is false for every x, so that the right side holds, and the left, which is about C'R,
    asserts that some φ! gives R. -/
theorem not_qthm_star97_241_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
        (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
        fun α => y ∈ₖ α)) (.or (symHolds x R✱ₖ y) (symHolds y R✱ₖ x)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qfieldGiven _ _)
      (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qfieldGiven _ _))))
/-- ✱97·242 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no
    φ! gives R, then x ∈ C'R is false for every x, so that the second member holds, and the first, which is about C'R,
    asserts that some φ! gives R. -/
theorem not_qthm_star97_242_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R✱ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
        (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
        fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y)) (symHolds y R₍ₚₒ₎ₖ x))))
        (iff (symAll fun x => symAll fun y => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R)
        fun α => y ∈ₖ α)) (.or (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y)) (symHolds y R₍ₚₒ₎ₖ x))) (symDesc (𝐂ₖ ʻₖ R)
        fun α => symDesc 𝟎ₖ fun κ => R₍ₚₒ₎ₖ⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (QThm.mp (qthm_withRed (h taggedRel)) (QL.t3_26 _ _)))
      (qfieldGiven _ _) (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qfieldGiven _ _))))
/-- ✱97·3 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about B⃗'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_3_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => R✱ₖ⃖ₖ ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
/-- ✱97·301 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about B⃗'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_301_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia R✱ₖ̆ₖ𝚫ₖ (fun γ => γ) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => 𝐈ₖ ↾ₖ
        α ∈ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
/-- ✱97·31 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about B⃗'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symDesc (symFnVia ϵₖ𝚫ₖ
        (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R)) fun μ => α ↿ₖ N ∈ₖ μ) (symDesc (fun X => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
        fun α => symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ⃖ₖ) fun N => symHolds X 𝐃ₖ (α ↿ₖ N)) fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
        fun β => γ =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _) (qassertsFn _ _ _)))
/-- ✱97·32 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about B⃗'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star97_32_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => R✱ₖ⃖ₖ ʻʻₖ β) (𝐁ₖ⃗ₖ ʻₖ R))
        fun μ => α ∈ₖ 𝐃ₖ ʻʻₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
end CounterModels
end PM
