import PM.KindGenerations
/-!
  Steps that the proofs of ✱95·4 to ✱95·71 use, for things of any kinds. No sign that ✱88 to ✱97 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- P | (T | R | U) | Q = (P | T) | R | (U | Q), for any P, Q, T, R and U. -/
theorem qfactorAssoc [Reducibility S] (P T : Sym V (.rel k k)) (R : Sym V (.rel k l)) (U Q : Sym V (.rel l l)) :
    QThm S (P ❘ₖ (T ❘ₖ R ❘ₖ U) ❘ₖ Q =ₖ P ❘ₖ T ❘ₖ R ❘ₖ (U ❘ₖ Q)) :=
  qsymEqTrans (KMap.put (qrelProdR Q).1.2 (qsymEqSymm (qsym34_21 P (T ❘ₖ R) U)))
    (qsymEqTrans (qsym34_21 (P ❘ₖ (T ❘ₖ R)) U Q) (KMap.put (qrelProdR (U ❘ₖ Q)).1.2 (qsymEqSymm (qsym34_21 P T R))))
/-- If H gives R, then I | R = R and R | I = R under H. -/
theorem qfactorIdent [Reducibility S] {R : Sym V (.rel k l)} (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (𝐈ₖ ❘ₖ R =ₖ R)) ∧ QThm S (imp H (R ❘ₖ 𝐈ₖ =ₖ R)) :=
  ⟨qsyl g (qgivenImp (qextProdSelfR _) (fun φ => qprodIdentLEq ((Arg.isKind _).red_p φ)) R),
   qsyl g (qgivenImp (qextProdSelfL _) (fun φ => qprodIdentREq ((Arg.isKind _).red_p φ)) R)⟩
/-- The converse domain of R | T is included in that of T for relations of any three kinds. -/
theorem qfactorCdom [Reducibility S] (R : Sym V (.rel j k)) (T : Sym V (.rel k l)) :
    QThm S (symCdomCls (R ❘ₖ T) ⊂ₖ symCdomCls T) :=
  QThm.mp (qsym37_16 T _) (qiffMpr (QThm.mp (qsym37_32c R T) (qextSubL _ _ _)))
/-- From ᗡ'R ⊂ D'Q under H, the same inclusion for the classes under H. -/
theorem qfactorCdomSub [Reducibility S] {R : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    (h : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symCdomCls R ⊂ₖ symDomCls Q)) :=
  qmpIff h (qrelCdom.at2Under qrelDom (qsyl h (qcdomGiven R _)) (qsyl h (qdescOut _ fun _ => qdomGiven Q _))
    (G := symSub) qextSubL qextSubR)
/-- From D'R ⊂ ᗡ'P under H, the same inclusion for the classes under H. -/
theorem qfactorDomSub [Reducibility S] {R : Sym V (.rel k l)} {P : Sym V (.rel j k)}
    (h : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDomCls R ⊂ₖ symCdomCls P)) :=
  qmpIff h (qrelDom.at2Under qrelCdom (qsyl h (qdomGiven R _)) (qsyl h (qdescOut _ fun _ => qcdomGiven P _))
    (G := symSub) qextSubL qextSubR)
/-- For any T, R and U, D'(T | R | U) = ᗡ'(Ŭ | R̆ | T̆) for the classes. -/
theorem qfactorReverse [Reducibility S] (T : Sym V (.rel k k)) (R : Sym V (.rel k l)) (U : Sym V (.rel l l)) :
    QThm S (symDomCls (T ❘ₖ R ❘ₖ U) =ₖ symCdomCls (Ŭₖ ❘ₖ R̆ₖ ❘ₖ T̆ₖ)) :=
  qsymEqTrans (qsym33_21 _) (KMap.put qkfunCdom.2 (qsymEqTrans (qsym34_2 (T ❘ₖ R) U)
    (qsymEqTrans (qprodPutR Ŭₖ (qsym34_2 T R)) (qsymEqSymm (qsym34_21 Ŭₖ R̆ₖ T̆ₖ)))))
/-- If H gives T, then T̆̆ = T under H. -/
theorem qfactorTwice [Reducibility S] {T : Sym V (.rel k l)} (g : QThm S (imp H (symGiven T))) :
    QThm S (imp H (T̆ₖ̆ₖ =ₖ T)) :=
  qsyl g (qgivenImp (G := fun X => X̆ₖ̆ₖ =ₖ X) (KMap.extEq (KMap.comp qkfunConv.2 qkfunConv.2) .id)
    (fun φ => qconvTwice ((Arg.isKind _).red_p φ)) T)
/-- Under H, if γ is nonempty and included in both α and β, then α ∩ β is nonempty. -/
theorem qfactorMeet [Reducibility S] {α β γ : Sym V (.cls k)} (n : QThm S (imp H (∃!ₖ γ)))
    (a : QThm S (imp H (γ ⊂ₖ α))) (b : QThm S (imp H (γ ⊂ₖ β))) : QThm S (imp H (∃!ₖ (α ∩ₖ β))) :=
  qexOut n fun φ => qsyl (qmeetIn (qsubTake (qweak a) (QL.t3_27 _ _)) (qsubTake (qweak b) (QL.t3_27 _ _)))
    (q10_24 (fun θ => Arg.app k θ ∈ₖ α ∩ₖ β) φ)
/-- ∃!ᗡ'R ∩ ᗡ'T under H, from xRy and zTy under H, with the descriptions; -/
theorem qcdomsShare [Reducibility S] {H : QF V} {R : Sym V (.rel k m)} {T : Sym V (.rel l m)} {x : Sym V k} {z : Sym V
  l}
    {y : Sym V m} (r : QThm S (imp H (symHolds x R y))) (t : QThm S (imp H (symHolds z T y))) :
    QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ T) fun β => ∃!ₖ (α ∩ₖ β))) :=
  qmprIff (qexIn (G := fun X => X ∈ₖ symCdomCls R ∩ₖ symCdomCls T) (qextMem _) (qsyl r (qholdsRight _ _ _))
    (qmeetIn (qcdomHas r) (qcdomHas t))) (qrelCdom.at2Under qrelCdom (qsyl r (qholdsGivenM _ _ _)) (qsyl t
      (qholdsGivenM _ _ _)) (G := fun α β => ∃!ₖ (α ∩ₖ β)) (fun β => (qmapInterL β).ext qextNonempty) fun α =>
        qextNonemptyInter α)
/-- and ∃!D'R ∩ D'T under H, from yRx and yTz under H. -/
theorem qdomsShare [Reducibility S] {H : QF V} {R : Sym V (.rel m k)} {T : Sym V (.rel m l)} {x : Sym V k} {z : Sym V l}
    {y : Sym V m} (r : QThm S (imp H (symHolds y R x))) (t : QThm S (imp H (symHolds y T z))) :
    QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => ∃!ₖ (α ∩ₖ β))) :=
  qmprIff (qexIn (G := fun X => X ∈ₖ symDomCls R ∩ₖ symDomCls T) (qextMem _) (qsyl r (qholdsLeft _ _ _))
    (qmeetIn (qdomHas r) (qdomHas t))) (qrelDom.at2Under qrelDom (qsyl r (qholdsGivenM _ _ _)) (qsyl t
      (qholdsGivenM _ _ _)) (G := fun α β => ∃!ₖ (α ∩ₖ β)) (fun β => (qmapInterL β).ext qextNonempty) fun α =>
        qextNonemptyInter α)
/-- X ∈ κ under H, from X ∈ α and α ⊂ κ under H, where α is one description in both. -/
theorem qdescSubTake [Reducibility S] {H : QF V} {Φ : Sym V (.cls k) → QF V} {X : Sym V k} {κ : Sym V (.cls k)}
    (x : QThm S (imp H (symDesc Φ fun α => X ∈ₖ α))) (s : QThm S (imp H (symDesc Φ fun α => α ⊂ₖ κ))) :
    QThm S (imp H (X ∈ₖ κ)) :=
  qsyl (qcomp x s) (qsyl (qdescJoin Φ (fun α => X ∈ₖ α) (G' := fun α => α ⊂ₖ κ) (qextSubL κ)) (qdescOut Φ fun _ =>
    qsubTake (QL.t3_27 _ _) (QL.t3_26 _ _)))
/-- X | A | B | C = X | (A | B | C), for any relations. -/
theorem qprodTail [Reducibility S] {n : Arg} (X : Sym V (.rel j k)) (A : Sym V (.rel k l)) (B : Sym V (.rel l m))
    (C : Sym V (.rel m n)) : QThm S (X ❘ₖ A ❘ₖ B ❘ₖ C =ₖ X ❘ₖ (A ❘ₖ B ❘ₖ C)) :=
  qsymEqTrans (KMap.put (qrelProdR C).1.2 (qsym34_21 X A B)) (qsym34_21 X (A ❘ₖ B) C)
/-- A | N | C = A' | N | C' under H, from A = A' and C = C' under H. -/
theorem qprodSides [Reducibility S] {H : QF V} {A A' : Sym V (.rel j k)} (N : Sym V (.rel k l)) {C C' : Sym V (.rel l
  m)}
    (a : QThm S (imp H (A =ₖ A'))) (c : QThm S (imp H (C =ₖ C'))) : QThm S (imp H (A ❘ₖ N ❘ₖ C =ₖ A' ❘ₖ N ❘ₖ C')) :=
  qeqTransUnder (qsyl (qsyl a ((qrelProdR N).1.2 _ _)) ((qrelProdR C).1.2 _ _)) (qsyl c ((qrelProdL (A' ❘ₖ N)).1.2 _ _))
/-- P | T | N | U | Q = P | (T | N | U) | Q, for any P, T, N, U and Q. -/
theorem qprodFive [Reducibility S] (P T : Sym V (.rel k k)) (N : Sym V (.rel k l)) (U Q : Sym V (.rel l l)) :
    QThm S (P ❘ₖ T ❘ₖ N ❘ₖ U ❘ₖ Q =ₖ P ❘ₖ (T ❘ₖ N ❘ₖ U) ❘ₖ Q) :=
  qsymEqTrans (qsym34_21 (P ❘ₖ T ❘ₖ N) U Q) (qsymEqSymm (qfactorAssoc P T N U Q))
/-- (I ↾ α) | R = R under H, if under H some φ! gives R and D'R ⊂ α. -/
theorem qlimDomUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {α : Sym V (.cls k)}
    (g : QThm S (imp H (symGiven R))) (s : QThm S (imp H (symDomCls R ⊂ₖ α))) :
    QThm S (imp H ((𝐈ₖ ↾ₖ α) ❘ₖ R =ₖ R)) :=
  qeqTransUnder (qput (qsymEqTrans (qsym35_354 𝐈ₖ α R) (qprodIdentLEq (qgivenLimDom α R))))
    (qrelEqUnder (qput (qgivenLimDom α R)) g fun φ θ => qiffIn
      (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qsym35_1 α R (Arg.app k φ) (Arg.app l θ))) (QL.t3_27 _ _)))
      (qsyl (qcomp (qsubTake (qweak s) (qdomHas (QL.t3_27 _ _))) (QL.t3_27 _ _)) (qiffMpr (qsym35_1 α R _ _))))
/-- R | (I ↾ β) = R under H, if under H some φ! gives R and ᗡ'R ⊂ β. -/
theorem qlimCdomUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {β : Sym V (.cls l)}
    (g : QThm S (imp H (symGiven R))) (s : QThm S (imp H (symCdomCls R ⊂ₖ β))) :
    QThm S (imp H (R ❘ₖ (𝐈ₖ ↾ₖ β) =ₖ R)) :=
  qeqTransUnder (qput (qsym35_23 R 𝐈ₖ β)) (qrelEqUnder (qput (qgivenLimCdom _ β)) g fun φ θ => qiffIn
    (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (qprodIdentR R φ θ)))
    (qlimIn (qsyl (QL.t3_27 _ _) (qiffMpr (qprodIdentR R φ θ))) (qsubTake (qweak s) (qcdomHas (QL.t3_27 _ _)))))
/-- α ⊂ β for the classes α and β that two descriptions name under H, from the proposition with the descriptions. -/
theorem qsubNamed [Reducibility S] {H : QF V} {A : Sym V (.rel (.cls m) k)} {B : Sym V (.rel (.cls m) l)}
    {F : Sym V k → Sym V (.cls m)} {E : Sym V l → Sym V (.cls m)} (h : KRel S A F) (h' : KRel S B E) {Y : Sym V k}
    {Z : Sym V l} (x : QThm S (imp H (symDesc (A ʻₖ Y) fun α => symDesc (B ʻₖ Z) fun β => α ⊂ₖ β))) :
    QThm S (imp H (F Y ⊂ₖ E Z)) :=
  qsyl x (qsyl (h.imp Y (Kind.ext_desc _ fun _ => qextSubL _)) (h'.imp Z (qextSubR _)))
/-- The proposition α ⊂ β with two descriptions under H, from that of the classes they name, Y and Z given under H. -/
theorem qsubNaming [Reducibility S] {H : QF V} {A : Sym V (.rel (.cls m) k)} {B : Sym V (.rel (.cls m) l)}
    {F : Sym V k → Sym V (.cls m)} {E : Sym V l → Sym V (.cls m)} (h : KRel S A F) (h' : KRel S B E) {Y : Sym V k}
    {Z : Sym V l} (g : QThm S (imp H (symGiven Y))) (g' : QThm S (imp H (symGiven Z)))
    (x : QThm S (imp H (F Y ⊂ₖ E Z))) :
    QThm S (imp H (symDesc (A ʻₖ Y) fun α => symDesc (B ʻₖ Z) fun β => α ⊂ₖ β)) :=
  qmprIff x (h.at2Under h' g g' (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _) fun _ => qextSubR _)
/-- Y is given under H, if under H a proposition with the description R'Y is had. -/
theorem qnamedGiven [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {Y : Sym V l} {G : Sym V k → QF V}
    (h : QThm S (imp H (symDesc (R ʻₖ Y) G))) : QThm S (imp H (symGiven Y)) :=
  qsyl h (qsyl (Kind.descE _) (qfnGiven R Y))
/-- α ∈ F''λ under H for the class F''λ of a relation with values F, from X ∈ λ and α = FX under H. -/
theorem qvalueIn [Reducibility S] {H : QF V} {A : Sym V (.rel k l)} {F : Sym V l → Sym V k} (h : KRel S A F)
    {α : Sym V k} {X : Sym V l} {lam : Sym V (.cls l)} (x : QThm S (imp H (X ∈ₖ lam))) (e : QThm S (imp H (α =ₖ F X))) :
    QThm S (imp H (α ∈ₖ A ʻʻₖ lam)) :=
  qmprIff (qexIn (G := fun Y => QF.and (Y ∈ₖ lam) (α =ₖ F Y)) (Kind.ext_and (qextMem _) (h.1.ext
    (Kind.ext_eqR (Arg.isKind _) α))) (qsyl x (qmemGiven _ _)) (qcomp x e)) (qput (h.mem α lam))
/-- α ⊂ β from α = β under H, where both are descriptions. -/
theorem qsubFromEq [Reducibility S] {H : QF V} {Φ Ψ : Sym V (.cls k) → QF V}
    (h : QThm S (imp H (symDesc Φ fun α => symDesc Ψ fun β => α =ₖ β))) :
    QThm S (imp H (symDesc Φ fun α => symDesc Ψ fun β => α ⊂ₖ β)) :=
  qsyl h (qdescMono Φ fun _ => qdescMono Ψ fun _ => qsubOfEq (QL.t2_08 _))
/-- α = β for the classes α and β that two descriptions name under H, from the proposition with the descriptions. -/
theorem qeqNamed [Reducibility S] {H : QF V} {A : Sym V (.rel (.cls m) k)} {B : Sym V (.rel (.cls m) l)}
    {F : Sym V k → Sym V (.cls m)} {E : Sym V l → Sym V (.cls m)} (h : KRel S A F) (h' : KRel S B E) {Y : Sym V k}
    {Z : Sym V l} (x : QThm S (imp H (symDesc (A ʻₖ Y) fun α => symDesc (B ʻₖ Z) fun β => α =ₖ β))) :
    QThm S (imp H (F Y =ₖ E Z)) :=
  qsyl x (qsyl (h.imp Y (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _)) (h'.imp Z (Kind.ext_eqR (Arg.isKind _)
    _)))
/-- The proposition α = β with two descriptions under H, from that of the classes they name, Y and Z given under H. -/
theorem qeqNaming [Reducibility S] {H : QF V} {A : Sym V (.rel (.cls m) k)} {B : Sym V (.rel (.cls m) l)}
    {F : Sym V k → Sym V (.cls m)} {E : Sym V l → Sym V (.cls m)} (h : KRel S A F) (h' : KRel S B E) {Y : Sym V k}
    {Z : Sym V l} (g : QThm S (imp H (symGiven Y))) (g' : QThm S (imp H (symGiven Z))) (x : QThm S (imp H (F Y =ₖ E Z)))
      :
    QThm S (imp H (symDesc (A ʻₖ Y) fun α => symDesc (B ʻₖ Z) fun β => α =ₖ β)) :=
  qmprIff x (h.at2Under h' g g' (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
    fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- P̆ ∈ Cls → 1 under H, from P ∈ 1 → Cls under H (✱71·21). -/
theorem qoneTurn [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} (h : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :
    QThm S (imp H (P̆ₖ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qmanyMake (qkfunConv.1 P) fun _ _ _ => qoneOut (qweak h) (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
    (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- D'P = C'P for the classes under H, from ᗡ'P ⊂ D'P under H (✱33·181). -/
theorem qdomIsField [Reducibility S] {H : QF V} {P : Sym V (.rel k k)}
    (a : QThm S (imp H (symCdomCls P ⊂ₖ symDomCls P))) : QThm S (imp H (symDomCls P =ₖ symFldCls P)) :=
  qclsEqUnder (qput (qkfunDom.1 _)) (qput (qkfunField.1 _)) fun _ => qiffIn (qsubTake (qput (QThm.mp (qsym33_161 P)
    (QL.t3_26 _ _))) (QL.t3_27 _ _)) (qjoinOut (qsubTake (qput (QThm.mp (qsym33_16 P) (qsubOfEq (QL.t2_08 _))))
      (QL.t3_27 _ _)) (QL.t3_27 _ _) (qsubTake (qweak (qweak a)) (QL.t3_27 _ _)))
/-- (γ − ᗡ'T) ∩ T̆''β = Λ, for any T, β and γ. -/
theorem qapartImg [Reducibility S] (T : Sym V (.rel l k)) (γ : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (symDiff γ (symCdomCls T) ∩ₖ T̆ₖ ʻʻₖ β =ₖ Λₖ) :=
  QThm.mp (q10_11 fun φ => qsyl (qiffMp (qsym22_32 γ (symCdomCls T) (Arg.app k φ))) (qsyl (QL.t3_27 _ _)
    (QThm.mp (qsubTake (qput (qsym37_16 T β)) (QL.t2_08 _)) (QL.t2_16 _ _)))) (qiffMpr (qsym24_39 _ _))
end PM
