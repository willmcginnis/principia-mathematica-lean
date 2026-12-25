import PM.KindHereditary
/-!
  Steps that the proofs of ✱91·1 to ✱91·46 use, for things of any kinds. No sign that ✱88 to ✱92 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- If xAy means x = y or xAz for every x, A⃗'y is the union of the unit of y and A⃗'z as classes. -/
theorem qrefSplit [Reducibility S] {A : Sym V (.rel k k)} {y z : Sym V k}
    (h : ∀ x, QThm S (iff (symHolds x A y) (.or (x =ₖ y) (symHolds x A z)))) :
    QThm S (symRefCls A y =ₖ symUnit y ∪ₖ symRefCls A z) :=
  qsymEqI ((qkfunReferents _).1 _) (qgivenUnion _ _) fun φ =>
    qiffTrans (qmemReferents _ _ _) (qiffTrans (h (Arg.app k φ)) (qiffSymm
      (qiffTrans (qsym22_34 _ _ _) (qorIffCongr (qmemUnit _ _) (qmemReferents _ _ _)))))
/-- If the three descriptions give α, β and γ and F preserves identity, their union equation says α = β ∪ Fγ. -/
theorem qdescUnionAt [Reducibility S] {Φ Ψ : Sym V (.cls k) → QF V} {Χ : Sym V (.cls l) → QF V}
    {α β : Sym V (.cls k)} {γ : Sym V (.cls l)} {F : Sym V (.cls l) → Sym V (.cls k)}
    (a : KIs S Φ α) (b : KIs S Ψ β) (c : KIs S Χ γ) (f : KMap S F) :
    QThm S (iff (symDesc Φ fun X => symDesc Ψ fun Y => symDesc Χ fun Z => X =ₖ Y ∪ₖ F Z) (α =ₖ β ∪ₖ F γ)) :=
  a.at3 b c (G := fun X Y Z => X =ₖ Y ∪ₖ F Z) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
    (fun X Z => qextEqUnionL X (F Z)) fun X Y => f.ext (qextEqUnionR X Y)
/-- If A belongs to F and x belongs to α under H, Fx belongs to A''α under H. -/
theorem qfunImgIn [Reducibility S] {A : Sym V (.rel l k)} {F : Sym V k → Sym V l} {α : Sym V (.cls k)}
    {x : Sym V k} (f : KRel S A F) (a : QThm S (imp H (x ∈ₖ α))) : QThm S (imp H (F x ∈ₖ A ʻʻₖ α)) :=
  qsyl (qexIn (G := fun y => QF.and (y ∈ₖ α) (symHolds (F x) A y)) (Kind.ext_and (qextMem α) (qextHoldsR _ _))
    (qsyl a (qmemGiven _ _)) (qcomp a (qsyl (qsyl a (qmemGiven _ _)) (f.here x)))) (qiffMpr (qsym37_1 _ _ _))
/-- If A belongs to F, G preserves identity, D takes α into α and G(Fx) = F(Dx), then y ∈ A''α under H gives
    Gy ∈ A''α under H. -/
theorem qfunImgStep [Reducibility S] {A : Sym V (.rel l k)} {F : Sym V k → Sym V l} {α : Sym V (.cls k)}
    {G : Sym V l → Sym V l} {D : Sym V k → Sym V k} {y : Sym V l} (f : KRel S A F) (g : KMap S G)
    (s : ∀ x, QThm S (imp (x ∈ₖ α) (D x ∈ₖ α))) (e : ∀ x, QThm S (G (F x) =ₖ F (D x)))
    (a : QThm S (imp H (y ∈ₖ A ʻʻₖ α))) : QThm S (imp H (G y ∈ₖ A ʻʻₖ α)) :=
  qexOut (qsyl a (qiffMp (f.mem _ _))) fun ξ =>
    let x := Arg.app k ξ
    qextPut (G := fun z => z ∈ₖ A ʻʻₖ α) (qextMem (A ʻʻₖ α))
      (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (g y (F x))) (qput (e x)))
      (qfunImgIn f (x := D x) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (s x)))
/-- If A belongs to F, xBp implies (Fx)C(Fp) for all x and yC(Fp) puts y in A''B⃗'p for all y,
    then C⃗'(Fp) = A''B⃗'p for the classes. -/
theorem qrefMapEq [Reducibility S] {A : Sym V (.rel l k)} {B : Sym V (.rel k k)} {C : Sym V (.rel l l)}
    {F : Sym V k → Sym V l} {p : Sym V k} (f : KRel S A F)
    (a : ∀ x, QThm S (imp (symHolds x B p) (symHolds (F x) C (F p))))
    (b : ∀ y, QThm S (imp (symHolds y C (F p)) (y ∈ₖ A ʻʻₖ symRefCls B p))) :
    QThm S (symRefCls C (F p) =ₖ A ʻʻₖ symRefCls B p) :=
  qsymEqI ((qkfunReferents _).1 _) (qsymGivenImg _ _) fun _ => qiffTrans (qmemReferents _ _ _)
    (qiffI (b _) (qexOut (qiffMp (f.mem _ _)) fun _ =>
      qextPut (G := fun y => symHolds y C (F p)) (qextHoldsL _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qmemReferents _ _ _))) (a _))))
/-- If H gives P and puts its field in α, then I ↾ α is a right and a left identity for P under H. -/
theorem qlimAtField [Reducibility S] {P : Sym V (.rel k k)} {α : Sym V (.cls k)}
    (g : QThm S (imp H (symGiven P))) (a : QThm S (imp H (symFldCls P ⊂ₖ α))) :
    QThm S (imp H (P ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ P)) ∧ QThm S (imp H ((𝐈ₖ ↾ₖ α) ❘ₖ P =ₖ P)) :=
  have d := qsubTrans (qput (QThm.mp (qsym33_161 P) (QL.t3_26 _ _))) a
  have c := qsubTrans (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))) a
  ⟨qsyl (qmprIff c (qrelCdom.atUnder g (qextSubL α))) (q50_62 P α),
    qsyl (qmprIff d (qrelDom.atUnder g (qextSubL α))) (q50_63 P α)⟩
/-- If P commutes with X and Y under H, then P commutes with X | Y under H. -/
theorem qcommuteProd [Reducibility S] {P X Y : Sym V (.rel k k)}
    (a : QThm S (imp H (P ❘ₖ X =ₖ X ❘ₖ P))) (b : QThm S (imp H (P ❘ₖ Y =ₖ Y ❘ₖ P))) :
    QThm S (imp H (P ❘ₖ (X ❘ₖ Y) =ₖ (X ❘ₖ Y) ❘ₖ P)) :=
  qeqTransUnder (qput (qsymEqSymm (qsym34_21 P X Y))) (qeqTransUnder (qsyl a (Double.symRProd.2.1 _ _ Y))
    (qeqTransUnder (qput (qsym34_21 X P Y)) (qeqTransUnder (qsyl b (Double.symRProd.2.2 X _ _))
      (qput (qsymEqSymm (qsym34_21 X Y P))))))
/-- If H gives P and puts its field in α, then P commutes with I ↾ α under H. -/
theorem qcommuteLimit [Reducibility S] {P : Sym V (.rel k k)} {α : Sym V (.cls k)}
    (g : QThm S (imp H (symGiven P))) (a : QThm S (imp H (symFldCls P ⊂ₖ α))) :
    QThm S (imp H (P ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ (𝐈ₖ ↾ₖ α) ❘ₖ P)) :=
  have e := qlimAtField g a
  qeqTransUnder e.1 (qsyl e.2 ((Arg.isKind _).symm _ _))
/-- If the description Φ gives α and R commutes with each member of the described class, the images of that
    class under | R and R | are equal. -/
theorem qcommuteImages [Reducibility S] {Φ : Sym V (.cls (.rel k k)) → QF V} {α : Sym V (.cls (.rel k k))}
    {R : Sym V (.rel k k)} (a : KIs S Φ α)
    (e : ∀ P, QThm S (imp (symDesc Φ fun β => P ∈ₖ β) (R ❘ₖ P =ₖ P ❘ₖ R))) :
    QThm S (symDesc Φ fun β => symDesc Φ fun γ => symProdR R ʻʻₖ β =ₖ symProdL R ʻʻₖ γ) :=
  a.eq a (qmapImg _) (qmapImg _) (qsymEqSymm (qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ =>
    qiffTrans ((qrelProdL R).mem _ α) (qiffTrans (q10_11_281 fun τ =>
      let P := Arg.app (.rel k k) τ
      QThm.mp (qsyl (qsyl (qiffMpr (a.at (qextMemCls P))) (e P)) (Kind.ext_eqR (Arg.isKind _) _ _ _))
        (qiffMp (QL.t5_32 _ _ _))) (qiffSymm ((qrelProdR R).mem _ α)))))
end PM
