import PM.Star40
/-!
  The notions of ✱31·01, ✱34, ✱35 and ✱36 for things of any kind: Cnv, R | S, α ↿ R, R ↾ β and P ⥏ α, with the
  propositions on them that the Dem.s and hints of ✱41 to ✱43 name, and relations that belong to a function.

  What was missing. PM/KindCalculus.lean and PM/KindRelations.lean have what ✱41 to ✱43 cite of ✱22 to ✱25 and of ✱32
  and ✱33·13 to ✱33·24, and PM/Star38.lean and PM/Star40.lean have ✱37·1, ✱37·6 and ✱37·63. The Dem.s and hints of ✱41
  to ✱43 (pp. 331–342) name besides, for relations of things of other kinds than terms, ✱31·13, ·131, ✱33·12, ·122,
  ·43, ·431, ✱34·1, ·21, ✱35·1, ·101, ·21, ·452, ·48, ·481, ·71, ✱36·11, ✱37·3, ·32, ·33, ·354, ·355, ·38 (used as
  ✱37·3) and ✱38·13 with ✱13·195. They are here, once for the kinds that `Arg` lists, with ✱37·35, which ✱41·342
  needs, and nothing else of these chapters but the forms they rest on. As in the two earlier files a proof here need
  not go PM's way for the original.

  Relations that belong to a function. `KRel S R F` says that F gives each Y an FY that a predicative function gives,
  and identical Y identical FY (`KFun`), and that XRY . ≡ . X = FY for X and Y that predicative functions give. With
  reducibility XRY . ⊃ . X = FY then holds for any X and Y (`KRel.half`); the converse (`KRel.val`), and R'Y = FY
  (`KRel.is`), are for a Y that a predicative function gives. R|, |R, R ‖ S, α↿, ↾α, Cnv, D, ᗡ, C, s, p, ṡ and ṗ are
  such relations. `KIs S Φ X` says that (ιX)(ΦX) is X. `KRel.imgE` is E!!R''β, which stands for ✱31·13, ✱33·12 and
  ✱33·122. `KRel.mem` is ✱38·13 for any such relation, `KRel.exImg` adds ✱13·195 to it, and `KRel.allImg` is ✱37·63.

  ✱30·02, R'S'z, has the inner description with the scope xR(S'z). `symFnVia R G Φ` is the condition of R'G(ιY)(ΦY), G
  a function of the symbol Y whose value is not itself a description, as ṡ'λ is (✱41·02): in C'ṡ'C'P G is ṡ'.

  Signs: those of the earlier files with a k, as in PM/KindCalculus.lean. The relations that ✱38·01 and ✱38·02 form
  from a double function have names here: `symProdL R` is R|, `symProdR R` is |R, `symLimDomL α` is α↿, `symLimDomR M`
  is ↿M, `symLimCdomL M` is M↾, `symLimCdomR α` is ↾α and `symLimFldR α` is ⥏α. Names of propositions: `qsym34_1` is
  the analogue of ✱34·1, and so on. None is a numbered proposition of PM.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l m n : Arg}
/-- ✱31·01 for any kinds: Cnv = Q̂P̂{xQy . ≡_{x,y} . yPx}. -/
@[reducible] def symCnv : Sym V (.rel (.rel l k) (.rel k l)) := fun Q P =>
  symAll fun X => symAll fun Y => iff (symHolds X Q Y) (symHolds Y P X)
/-- ✱34·01 for any kinds: R | T = X̂Ẑ{(∃Y) . XRY . YTZ}. -/
@[reducible] def symRProd (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) : Sym V (.rel k m) := fun X Z =>
  symEx fun Y => QF.and (symHolds X R Y) (symHolds Y T Z)
/-- ✱35·01 for any kinds: α ↿ R. -/
@[reducible] def symLimDom (α : Sym V (.cls k)) (R : Sym V (.rel k l)) : Sym V (.rel k l) := fun X Y =>
  QF.and (symMem X α) (symHolds X R Y)
/-- ✱35·02 for any kinds: R ↾ β. -/
@[reducible] def symLimCdom (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : Sym V (.rel k l) := fun X Y =>
  QF.and (symHolds X R Y) (symMem Y β)
/-- ✱36·01 for any kind, with ✱35·03: P ⥏ α = α ↿ P ↾ α. -/
@[reducible] def symLimFld (P : Sym V (.rel k k)) (α : Sym V (.cls k)) : Sym V (.rel k k) := fun X Y =>
  QF.and (QF.and (symMem X α) (symHolds X P Y)) (symMem Y α)
/-- R|, by ✱38·01: P̂Q̂(P = R | Q). -/
@[reducible] def symProdL (R : Sym V (.rel k l)) : Sym V (.rel (.rel k m) (.rel l m)) :=
  opLeft (k := .rel k l) (l := .rel l m) (m := .rel k m) symRProd R
/-- |R, by ✱38·02: P̂Q̂(P = Q | R). -/
@[reducible] def symProdR (R : Sym V (.rel l m)) : Sym V (.rel (.rel k m) (.rel k l)) :=
  opRight (k := .rel k l) (l := .rel l m) (m := .rel k m) symRProd R
/-- α↿, by ✱38·01. -/
@[reducible] def symLimDomL (α : Sym V (.cls k)) : Sym V (.rel (.rel k l) (.rel k l)) :=
  opLeft (k := .cls k) (l := .rel k l) (m := .rel k l) symLimDom α
/-- ↿M, by ✱38·02. -/
@[reducible] def symLimDomR (M : Sym V (.rel k l)) : Sym V (.rel (.rel k l) (.cls k)) :=
  opRight (k := .cls k) (l := .rel k l) (m := .rel k l) symLimDom M
/-- M↾, by ✱38·01. -/
@[reducible] def symLimCdomL (M : Sym V (.rel k l)) : Sym V (.rel (.rel k l) (.cls l)) :=
  opLeft (k := .rel k l) (l := .cls l) (m := .rel k l) symLimCdom M
/-- ↾β, by ✱38·02. -/
@[reducible] def symLimCdomR (β : Sym V (.cls l)) : Sym V (.rel (.rel k l) (.rel k l)) :=
  opRight (k := .rel k l) (l := .cls l) (m := .rel k l) symLimCdom β
/-- ⥏α, by ✱38·02. -/
@[reducible] def symLimFldR (α : Sym V (.cls k)) : Sym V (.rel (.rel k k) (.rel k k)) :=
  opRight (k := .rel k k) (l := .cls k) (m := .rel k k) symLimFld α
/-- ✱30·02: the condition of R'G(ιY)(ΦY), (ιY)(ΦY) having the scope XR{G(ιY)(ΦY)}. With GY = Y it is that of R'S'Z. -/
@[reducible] def symFnVia (R : Sym V (.rel k l)) (G : Sym V m → Sym V l) (Φ : Sym V m → QF V) : Sym V k → QF V :=
  fun X => symDesc Φ fun Y => symHolds X R (G Y)
end QF

/-! The signs for things of any kind (scoped to `PM`). -/
/-- Cnv -/
scoped notation "𝐂𝐧𝐯ₖ" => QF.symCnv
/-- `R ❘ₖ T`, grouped from the left (✱34·22) -/
scoped infixl:75 " ❘ₖ " => QF.symRProd
/-- `α ↿ₖ R` -/
scoped infixr:78 " ↿ₖ " => QF.symLimDom
/-- `R ↾ₖ β` -/
scoped infixl:78 " ↾ₖ " => QF.symLimCdom
/-- `P ⥏ₖ α` -/
scoped infixl:78 " ⥏ₖ " => QF.symLimFld

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-- For terms these are the macros of ✱31, ✱34, ✱35 and ✱36. -/
theorem check_kind_products (a b c : Ty) (P : V a → V a → QF V) (R : V a → V b → QF V) (T : V b → V c → QF V)
    (α : V a → QF V) (β : V b → QF V) :
    @symCnv V (.ind a) (.ind b) = Cnv ∧ @symRProd V (.ind a) (.ind b) (.ind c) R T = R ❘ T ∧
    @symLimDom V (.ind a) (.ind b) α R = α ↿ R ∧ @symLimCdom V (.ind a) (.ind b) R β = R ↾ β ∧
    @symLimFld V (.ind a) P α = P ⥏ α := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Functions of a symbol, and descriptions whose term is known -/

/-- Identical Y have identical FY. -/
def KMap (S : Sys V) (F : Sym V l → Sym V m) : Prop := ∀ Y Y', QThm S (imp (Y =ₖ Y') (F Y =ₖ F Y'))
/-- F(GY) -/
theorem KMap.comp {F : Sym V m → Sym V n} {G : Sym V l → Sym V m} (hF : KMap S F) (hG : KMap S G) :
    KMap S fun Y => F (G Y) := fun Y Y' => qsyl (hG Y Y') (hF _ _)
/-- Y itself -/
theorem KMap.id : KMap S fun Y : Sym V l => Y := fun _ _ => QL.t2_08 _
/-- FY = FY' from Y = Y'. -/
theorem KMap.put {F : Sym V l → Sym V m} (hF : KMap S F) {Y Y' : Sym V l} (h : QThm S (Y =ₖ Y')) :
    QThm S (F Y =ₖ F Y') := QThm.mp h (hF Y Y')
/-- G(FY) is extensional in Y if G is extensional. -/
theorem KMap.ext {F : Sym V l → Sym V m} (hF : KMap S F) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) :
    Kind.Ext S (Arg.el l) fun Y => G (F Y) := fun Y Y' => qsyl (hF Y Y') (hG _ _)
/-- s'κ -/
theorem qmapSum [Reducibility S] : KMap S fun κ : Sym V (.cls (.cls k)) => sʻκ := qsumCongr
/-- R''β -/
theorem qmapImg [Reducibility S] (R : Sym V (.rel k l)) : KMap S fun β => R ʻʻₖ β :=
  Kind.imgCongr (Arg.isKind k) (Arg.isCls k) (Arg.isCls l) (Arg.isRel k l) R
/-- R''β is given by a predicative function, and identical β have identical R''β. -/
theorem qkfunImg [Reducibility S] (R : Sym V (.rel k l)) : KFun S fun β => R ʻʻₖ β := ⟨qsymGivenImg R, qmapImg R⟩

/-- (ιX)(ΦX) = X: the description Φ has the term X. -/
def KIs (S : Sys V) (Φ : Sym V k → QF V) (X : Sym V k) : Prop := QThm S (symDesc Φ fun T => T =ₖ X)
section Known
variable {Φ : Sym V k → QF V} {Ψ : Sym V l → QF V} {X : Sym V k} {Y : Sym V l}
/-- X is then given by a predicative function. -/
theorem KIs.given [Reducibility S] (h : KIs S Φ X) : QThm S (symGiven X) :=
  QThm.mp h (qdescOut Φ fun φ => qsyl ((Arg.isKind k).symm _ _) (q10_24 (fun φ => X =ₖ Arg.app k φ) φ))
/-- G(ιX)(ΦX) . ≡ . GX, for an extensional G. -/
theorem KIs.at [Reducibility S] (h : KIs S Φ X) {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) :
    QThm S (iff (symDesc Φ G) (G X)) := (Arg.isKind k).descPut h hG
/-- E!(ιX)(ΦX) -/
theorem KIs.exists1 (h : KIs S Φ X) : QThm S (symE Φ) := QThm.mp h (Kind.descE _)
/-! In the rest of this section F and G preserve identity (`KMap`): identical X have identical FX. -/
/-- F(ιX)(ΦX) = Z from FX = Z, -/
theorem KIs.eqL [Reducibility S] (h : KIs S Φ X) {F : Sym V k → Sym V m} (hF : KMap S F) {Z : Sym V m}
    (e : QThm S (F X =ₖ Z)) : QThm S (symDesc Φ fun T => F T =ₖ Z) :=
  QThm.mp e (qiffMpr (h.at (hF.ext (Kind.ext_eqL (Arg.isKind m) Z))))
/-- Z = F(ιX)(ΦX) from Z = FX, -/
theorem KIs.eqR [Reducibility S] (h : KIs S Φ X) {F : Sym V k → Sym V m} (hF : KMap S F) {Z : Sym V m}
    (e : QThm S (Z =ₖ F X)) : QThm S (symDesc Φ fun T => Z =ₖ F T) :=
  QThm.mp e (qiffMpr (h.at (hF.ext (Kind.ext_eqR (Arg.isKind m) Z))))
/-- and F(ιX)(ΦX) = G(ιY)(ΨY) from FX = GY, the description written first having the larger scope. -/
theorem KIs.eq [Reducibility S] (h : KIs S Φ X) (h' : KIs S Ψ Y) {F : Sym V k → Sym V m} (hF : KMap S F)
    {G : Sym V l → Sym V m} (hG : KMap S G) (e : QThm S (F X =ₖ G Y)) :
    QThm S (symDesc Φ fun T => symDesc Ψ fun U => F T =ₖ G U) :=
  QThm.mp (h'.eqR hG e) (qiffMpr (h.at (Kind.ext_desc Ψ fun θ =>
    hF.ext (Kind.ext_eqL (Arg.isKind m) (G (Arg.app l θ))))))
/-- F(ιX)(ΦX) = Z gives FX = Z, -/
theorem KIs.outL [Reducibility S] (h : KIs S Φ X) {F : Sym V k → Sym V m} (hF : KMap S F) {Z : Sym V m}
    (e : QThm S (symDesc Φ fun T => F T =ₖ Z)) : QThm S (F X =ₖ Z) :=
  QThm.mp e (qiffMp (h.at (hF.ext (Kind.ext_eqL (Arg.isKind m) Z))))
/-- and F(ιX)(ΦX) = G(ιY)(ΨY) gives FX = GY. -/
theorem KIs.out [Reducibility S] (h : KIs S Φ X) (h' : KIs S Ψ Y) {F : Sym V k → Sym V m} (hF : KMap S F)
    {G : Sym V l → Sym V m} (hG : KMap S G) (e : QThm S (symDesc Φ fun T => symDesc Ψ fun U => F T =ₖ G U)) :
    QThm S (F X =ₖ G Y) :=
  QThm.mp (QThm.mp e (qiffMp (h.at (Kind.ext_desc Ψ fun θ => hF.ext (Kind.ext_eqL (Arg.isKind m) (G (Arg.app l θ)))))))
    (qiffMp (h'.at (hG.ext (Kind.ext_eqR (Arg.isKind m) (F X)))))
end Known

/-! ## Relations that belong to a function -/

/-- XRY . ≡ . X = FY, for X and Y that predicative functions give, FY being given by one. -/
def KRel (S : Sys V) (R : Sym V (.rel m l)) (F : Sym V l → Sym V m) : Prop :=
  KFun S F ∧ ∀ φ θ, QThm S (iff (symHolds (Arg.app m φ) R (Arg.app l θ)) (Arg.app m φ =ₖ F (Arg.app l θ)))
section Belongs
variable {R : Sym V (.rel m l)} {F : Sym V l → Sym V m}
/-- X̂Ŷ(X = FY) belongs to F. -/
theorem KFun.toRel [Reducibility S] (h : KFun S F) : KRel S (fun X Y => X =ₖ F Y) F :=
  ⟨h, fun φ θ => h.holds (Arg.app m φ) ((Arg.isKind l).red_p θ)⟩
/-- x♀ belongs to x ♀ y as a function of y, -/
theorem Double.left [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (h : Double S op) (x : Sym V k) :
    KRel S (opLeft op x) (op x) := KFun.toRel ⟨fun y => h.given x y, h.2.2 x⟩
/-- and ♀y to it as a function of x. -/
theorem Double.right [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (h : Double S op) (y : Sym V l) :
    KRel S (opRight op y) fun x => op x y := KFun.toRel ⟨fun x => h.given x y, fun x x' => h.2.1 x x' y⟩
/-- XRY . ≡ . X = FY, for any X and for a Y that a predicative function gives. -/
theorem KRel.val [Reducibility S] (h : KRel S R F) (X : Sym V m) {Y : Sym V l} (hY : QThm S (symGiven Y)) :
    QThm S (iff (symHolds X R Y) (X =ₖ F Y)) :=
  have a : ∀ φ, QThm S (iff (symHolds (Arg.app m φ) R Y) (Arg.app m φ =ₖ F Y)) := fun φ =>
    QThm.mp hY (qgivenImp (G := fun Y => iff (symHolds (Arg.app m φ) R Y) (Arg.app m φ =ₖ F Y))
      (Kind.ext_iff (qextHoldsR R _) (h.1.ext (Kind.ext_eqR (Arg.isKind m) _))) (h.2 φ) Y)
  qiffOfBoth (qsyl (qholdsGiven X R Y) (QL.t3_26 _ _)) ((Arg.isKind m).el_red X _)
    (qgivenImp (G := fun X => iff (symHolds X R Y) (X =ₖ F Y))
      (Kind.ext_iff (qextHoldsL R Y) (Kind.ext_eqL (Arg.isKind m) (F Y))) a X)
/-- XRY . ⊃ . X = FY, for any X and Y. -/
theorem KRel.half [Reducibility S] (h : KRel S R F) (X : Sym V m) (Y : Sym V l) :
    QThm S (imp (symHolds X R Y) (X =ₖ F Y)) :=
  qofHolds (G := fun X Y => X =ₖ F Y) (fun Y => Kind.ext_eqL (Arg.isKind m) (F Y))
    (fun X => h.1.ext (Kind.ext_eqR (Arg.isKind m) X)) R (fun φ θ => qiffMp (h.2 φ θ)) X Y
/-- R'Y = FY, for a Y that a predicative function gives (✱30·3). -/
theorem KRel.is [Reducibility S] (h : KRel S R F) {Y : Sym V l} (hY : QThm S (symGiven Y)) : KIs S (R ʻₖ Y) (F Y) :=
  (Arg.isKind m).descIs (h.1.1 Y) fun χ => h.val (Arg.app m χ) hY
/-- R'G(ιY)(ΦY) = F(GY'), if (ιY)(ΦY) = Y' (✱30·02), for a G whose values predicative functions give and that preserves
    identity (`KFun S G`). -/
theorem KRel.via [Reducibility S] (h : KRel S R F) {G : Sym V k → Sym V l} (hG : KFun S G) {Φ : Sym V k → QF V}
    {X : Sym V k} (hX : KIs S Φ X) : KIs S (symFnVia R G Φ) (F (G X)) :=
  (Arg.isKind m).descIs (h.1.1 _) fun χ => qiffTrans (hX.at (hG.ext (qextHoldsR R (Arg.app m χ))))
    (h.val (Arg.app m χ) (hG.1 X))
/-- The same for R'(ιY)(ΦY), G being Y. -/
theorem KRel.via1 [Reducibility S] (h : KRel S R F) {Φ : Sym V l → QF V} {Y : Sym V l} (hY : KIs S Φ Y) :
    KIs S (symFnVia R (fun Y => Y) Φ) (F Y) :=
  (Arg.isKind m).descIs (h.1.1 _) fun χ => qiffTrans (hY.at (qextHoldsR R (Arg.app m χ)))
    (h.val (Arg.app m χ) hY.given)
/-- E!!R''β, for any β. -/
theorem KRel.imgE [Reducibility S] (h : KRel S R F) (β : Sym V (.cls l)) : QThm S (E‼ₖ R ʻʻ β) :=
  q10_11 fun φ => QThm.mp (h.is ((Arg.isKind l).red_p φ)).exists1 (QL.t2_02 _ _)
/-- ✱38·13: `X ∈ R''β . ≡ . (∃Y) . Y ∈ β . X = FY` -/
theorem KRel.mem [Reducibility S] (h : KRel S R F) (X : Sym V m) (β : Sym V (.cls l)) :
    QThm S (iff (X ∈ₖ R ʻʻₖ β) (symEx fun Y => QF.and (Y ∈ₖ β) (X =ₖ F Y))) :=
  qiffTrans (qsym37_1 R β X) (q10_11_281 fun θ => qandCongrR _ (h.val X ((Arg.isKind l).red_p θ)))
/-- `(∃X) . X ∈ R''β . GX . ≡ . (∃Y) . Y ∈ β . G(FY)`, for an extensional G (✱38·13, ✱11·6, ✱13·195). -/
theorem KRel.exImg [Reducibility S] (h : KRel S R F) (β : Sym V (.cls l)) {G : Sym V m → QF V}
    (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (iff (symEx fun X => QF.and (X ∈ₖ R ʻʻₖ β) (G X)) (symEx fun Y => QF.and (Y ∈ₖ β) (G (F Y)))) :=
  qiffTrans (q10_11_281 fun φ => qandCongrL _ (h.mem (Arg.app m φ) β))
    (qiffTrans (qexThrough _ (fun φ θ => Arg.app m φ =ₖ F (Arg.app l θ)) fun φ => G (Arg.app m φ))
      (q10_11_281 fun θ => qandCongrR _ (qexAt hG (h.1.1 (Arg.app l θ)))))
/-- `X ∈ R''β . ⊃_X . GX : ≡ : Y ∈ β . ⊃_Y . G(FY)`, for an extensional G (✱37·63). -/
theorem KRel.allImg [Reducibility S] (h : KRel S R F) (β : Sym V (.cls l)) {G : Sym V m → QF V}
    (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (iff (symAll fun X => imp (X ∈ₖ R ʻʻₖ β) (G X)) (symAll fun Y => imp (Y ∈ₖ β) (G (F Y)))) :=
  qiffTrans (QThm.mp (h.imgE β) (qsym37_63 R β hG))
    (q10_11_271 fun θ => QThm.mp ((h.is ((Arg.isKind l).red_p θ)).at hG) (QL.t4_85 _ _ _))
end Belongs

/-- D, ᗡ, C, R⃗, R⃖ and R_∈ belong to the functions of PM/KindRelations.lean. -/
theorem qrelDom [Reducibility S] : KRel S (𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) symDomCls := qkfunDom.toRel
/-- ᗡ -/
theorem qrelCdom [Reducibility S] : KRel S (ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) symCdomCls := qkfunCdom.toRel
/-- C -/
theorem qrelField [Reducibility S] : KRel S (𝐂ₖ : Sym V (.rel (.cls k) (.rel k k))) symFldCls := qkfunField.toRel
/-- R⃗ -/
theorem qrelReferents [Reducibility S] (R : Sym V (.rel k l)) : KRel S R⃗ₖ (symRefCls R) := (qkfunReferents R).toRel
/-- R_∈ -/
theorem qrelEps [Reducibility S] (R : Sym V (.rel k l)) : KRel S (symEps R) fun β => R ʻʻₖ β := (qkfunImg R).toRel

/-! ## Identity of relations -/

/-- "✱11·11 . ✱21·43", for an identity of two relations that predicative functions give. -/
theorem qsymEqRI [Reducibility S] {R T : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T))
    (h : ∀ φ θ, QThm S (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) T (Arg.app l θ)))) :
    QThm S (R =ₖ T) := QThm.mp (q10_11 fun φ => q10_11 (h φ)) (qiffMpr (qsym21_43 hR hT))
/-- The same under a hypothesis. -/
theorem qsymEqRH [Reducibility S] {H : QF V} {R T : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (hT : QThm S (symGiven T)) (h : ∀ φ θ, QThm S (imp H
      (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) T (Arg.app l θ))))) :
    QThm S (imp H (R =ₖ T)) := qsyl (q10_11_21 fun φ => q10_11_21 (h φ)) (qiffMpr (qsym21_43 hR hT))

/-! ## ✱31: Cnv -/

/-- R̆ is extensional in both its terms, -/
theorem qextConv [Reducibility S] (R : Sym V (.rel k l)) :
    (∀ X, Kind.Ext S (Arg.el l) fun Y => R̆ₖ Y X) ∧ ∀ Y, Kind.Ext S (Arg.el k) (R̆ₖ Y) :=
  ⟨fun X => qextHoldsR R X, fun Y => qextHoldsL R Y⟩
/-- and so given by a predicative function; identical R have identical R̆, which is half of ✱31·32. -/
theorem qkfunConv [Reducibility S] : KFun S (symConv : Sym V (.rel k l) → Sym V (.rel l k)) :=
  have g : ∀ R : Sym V (.rel k l), QThm S (symGiven R̆ₖ) := fun R => qgivenRel (qextConv R).1 (qextConv R).2
  ⟨g, fun R T => qsymEqRH (g R) (g T) fun φ θ => qimpIffTransL (qsym31_11 R (Arg.app k θ) (Arg.app l φ))
    (qimpIffTransR (qextHoldsAny (Arg.app k θ) (Arg.app l φ) R T) (qiffSymm (qsym31_11 T (Arg.app k θ) (Arg.app l φ))))⟩
/-- Cnv belongs to P̆ as a function of P. For a P that a predicative function gives, `Q Cnv P . ≡ . Q = P̆`, ✱31·132. -/
theorem qrelCnv [Reducibility S] : KRel S (𝐂𝐧𝐯ₖ : Sym V (.rel (.rel l k) (.rel k l))) symConv :=
  ⟨qkfunConv, fun φ θ =>
    let P := Arg.app (.rel k l) θ
    have hQ := (Arg.isKind (S := S) (.rel l k)).red_p φ
    have hP := (Arg.isKind (S := S) (.rel k l)).red_p θ
    qiffTrans (qsym21_3 (ψ := 𝐂𝐧𝐯ₖ)
        (fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_iff (qextHoldsAny _ _) (Kind.ext_const _))
        (fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_iff (Kind.ext_const _) (qextHoldsAny _ _)) hQ hP)
      (qiffTrans (q10_11_271 fun χ => q10_11_271 fun η => qiffIffCongr (QL.t4_2 _)
          (qiffSymm (qsym31_11 P (Arg.app k η) (Arg.app l χ)))) (qiffSymm (qsym21_43 hQ (qkfunConv.1 P))))⟩
/-- ✱31·131: `Y(Cnv'P)X . ≡ . XPY`, for a P that a predicative function gives. -/
theorem qsym31_131 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun Q => symHolds Y Q X) (symHolds X P Y)) :=
  qiffTrans ((qrelCnv.is hP).at (qextHoldsAny Y X)) (qsym31_11 P X Y)

/-! ## ✱33·43, ✱33·431 -/

/-- ✱33·43, first part: `E!R'Y . ⊃ . Y ∈ ᗡ'R` -/
theorem qsym33_43 [Reducibility S] (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (imp (symE (R ʻₖ Y)) (Y ∈ₖ symCdomCls R)) :=
  qsyl (Arg.isKind k).exOf (qiffMpr (qsym33_131 R Y))
/-- ✱33·431: `(Y) . E!R'Y . ⊃ . β ⊂ ᗡ'R` -/
theorem qsym33_431 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (symAll fun Y => symE (R ʻₖ Y)) (β ⊂ₖ symCdomCls R)) :=
  q10_11_21 fun φ => qsyl (qsyl (q10_1 (fun φ => symE (R ʻₖ Arg.app l φ)) φ) (qsym33_43 R _)) (QL.t2_02 _ _)

/-! ## ✱34: the relative product -/

/-- R | T is extensional in both its terms, -/
theorem qextRProd [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) :
    (∀ Z, Kind.Ext S (Arg.el k) fun X => (R ❘ₖ T) X Z) ∧ ∀ X, Kind.Ext S (Arg.el m) ((R ❘ₖ T) X) :=
  ⟨fun _ => Kind.ext_ex fun η => Kind.ext_and (qextHoldsL R (Arg.app l η)) (Kind.ext_const _),
    fun _ => Kind.ext_ex fun η => Kind.ext_and (Kind.ext_const _) (qextHoldsR T (Arg.app l η))⟩
/-- and so given by a predicative function. -/
theorem qgivenRProd [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) : QThm S (symGiven (R ❘ₖ T)) :=
  qgivenRel (qextRProd R T).1 (qextRProd R T).2
/-- ✱34·1: `X(R | T)Z . ≡ . (∃Y) . XRY . YTZ` -/
theorem qsym34_1 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (X : Sym V k) (Z : Sym V m) :
    QThm S (iff (symHolds X (R ❘ₖ T) Z) (symEx fun Y => QF.and (symHolds X R Y) (symHolds Y T Z))) :=
  qsymHoldsAny (qextRProd R T).1 (qextRProd R T).2 (QThm.mp (q10_11 fun η =>
    qandMono (qsyl (qholdsGiven X R (Arg.app l η)) (QL.t3_26 _ _))
        (qsyl (qholdsGiven (Arg.app l η) T Z) (QL.t3_27 _ _)))
      (qiffMp (q10_23 _ _)))
/-- The condition on ♀ for |. -/
theorem Double.symRProd [Reducibility S] :
    Double (k := .rel k l) (l := .rel l m) (m := .rel k m) S QF.symRProd :=
  .ofRel qextRProd
    (fun _ z _ => Kind.ext_ex fun y => Kind.ext_and (qextHoldsAny (Arg.app k z) (Arg.app l y)) (Kind.ext_const _))
    fun _ _ w => Kind.ext_ex fun y => Kind.ext_and (Kind.ext_const _) (qextHoldsAny (Arg.app l y) (Arg.app m w))
/-- R| belongs to R | Q as a function of Q, -/
theorem qrelProdL [Reducibility S] (R : Sym V (.rel k l)) :
    KRel S (symProdL (m := m) R) fun Q => R ❘ₖ Q := Double.symRProd.left R
/-- and |R to Q | R. -/
theorem qrelProdR [Reducibility S] (R : Sym V (.rel l m)) :
    KRel S (symProdR (k := k) R) fun Q => Q ❘ₖ R := Double.symRProd.right R
/-- ✱34·21: `(P | Q) | R = P | (Q | R)` -/
theorem qsym34_21 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (R : Sym V (.rel m n)) :
    QThm S ((P ❘ₖ Q) ❘ₖ R =ₖ P ❘ₖ (Q ❘ₖ R)) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun φ θ =>
    let X := Arg.app k φ
    let W := Arg.app n θ
    calc symHolds X ((P ❘ₖ Q) ❘ₖ R) W
        ≡ symEx (fun Z => QF.and (symEx fun Y => QF.and (symHolds X P Y) (symHolds Y Q Z)) (symHolds Z R W)) :=
          qiffTrans (qsym34_1 (P ❘ₖ Q) R X W) (q10_11_281 fun ζ => qandCongrL _ (qsym34_1 P Q X (Arg.app m ζ)))
      _ ≡ symEx (fun Y => QF.and (symHolds X P Y) (symEx fun Z => QF.and (symHolds Y Q Z) (symHolds Z R W))) :=
          qexThrough _ (fun ζ η => symHolds (Arg.app l η) Q (Arg.app m ζ)) _
      _ ≡ symHolds X (P ❘ₖ (Q ❘ₖ R)) W := qiffSymm (qiffTrans (qsym34_1 P (Q ❘ₖ R) X W)
          (q10_11_281 fun η => qandCongrR _ (qsym34_1 Q R (Arg.app l η) W)))

/-! ## ✱35 and ✱36: limited relations -/

/-- α ↿ R is extensional in both its terms, -/
theorem qextLimDom [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => (α ↿ₖ R) X Y) ∧ ∀ X, Kind.Ext S (Arg.el l) ((α ↿ₖ R) X) :=
  ⟨fun Y => Kind.ext_and (qextMem α) (qextHoldsL R Y), fun X => Kind.ext_and (Kind.ext_const _) (qextHoldsR R X)⟩
/-- and R ↾ β, -/
theorem qextLimCdom [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => (R ↾ₖ β) X Y) ∧ ∀ X, Kind.Ext S (Arg.el l) ((R ↾ₖ β) X) :=
  ⟨fun Y => Kind.ext_and (qextHoldsL R Y) (Kind.ext_const _), fun X => Kind.ext_and (qextHoldsR R X) (qextMem β)⟩
/-- and P ⥏ α. -/
theorem qextLimFld [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => (P ⥏ₖ α) X Y) ∧ ∀ X, Kind.Ext S (Arg.el k) ((P ⥏ₖ α) X) :=
  ⟨fun Y => Kind.ext_and ((qextLimDom α P).1 Y) (Kind.ext_const _),
    fun X => Kind.ext_and ((qextLimDom α P).2 X) (qextMem α)⟩
/-- ✱35·1: `X(α ↿ R)Y . ≡ . X ∈ α . XRY` -/
theorem qsym35_1 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symHolds X (α ↿ₖ R) Y) (QF.and (X ∈ₖ α) (symHolds X R Y))) :=
  qsymHoldsAny (qextLimDom α R).1 (qextLimDom α R).2 (qsyl (QL.t3_27 _ _) (qholdsGiven X R Y))
/-- ✱35·101: `X(R ↾ β)Y . ≡ . XRY . Y ∈ β` -/
theorem qsym35_101 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symHolds X (R ↾ₖ β) Y) (QF.and (symHolds X R Y) (Y ∈ₖ β))) :=
  qsymHoldsAny (qextLimCdom R β).1 (qextLimCdom R β).2 (qsyl (QL.t3_26 _ _) (qholdsGiven X R Y))
/-- The condition on ♀ for ↿, -/
theorem Double.symLimDom [Reducibility S] :
    Double (k := .cls k) (l := .rel k l) (m := .rel k l) S QF.symLimDom :=
  .ofRel qextLimDom (fun _ z _ => Kind.ext_and (qextMemCls (Arg.app k z)) (Kind.ext_const _))
    fun _ z w => Kind.ext_and (Kind.ext_const _) (qextHoldsAny (Arg.app k z) (Arg.app l w))
/-- for ↾ -/
theorem Double.symLimCdom [Reducibility S] :
    Double (k := .rel k l) (l := .cls l) (m := .rel k l) S QF.symLimCdom :=
  .ofRel qextLimCdom (fun _ z w => Kind.ext_and (qextHoldsAny (Arg.app k z) (Arg.app l w)) (Kind.ext_const _))
    fun _ _ w => Kind.ext_and (Kind.ext_const _) (qextMemCls (Arg.app l w))
/-- and for ⥏. -/
theorem Double.symLimFld [Reducibility S] :
    Double (k := .rel k k) (l := .cls k) (m := .rel k k) S QF.symLimFld :=
  .ofRel qextLimFld
    (fun _ z w => Kind.ext_and (Kind.ext_and (Kind.ext_const _) (qextHoldsAny (Arg.app k z) (Arg.app k w)))
      (Kind.ext_const _))
    fun _ z w => Kind.ext_and (Kind.ext_and (qextMemCls (Arg.app k z)) (Kind.ext_const _)) (qextMemCls (Arg.app k w))
/-- α ↿ R and R ↾ β are given by predicative functions. -/
theorem qgivenLimDom [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) : QThm S (symGiven (α ↿ₖ R)) :=
  Double.symLimDom.given α R
/-- R ↾ β -/
theorem qgivenLimCdom [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S (symGiven (R ↾ₖ β)) :=
  Double.symLimCdom.given R β
/-- "✱36·11 . ✱35·21": `P ⥏ α = α ↿ (P ↾ α)` -/
theorem qsym36_11 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) : QThm S (P ⥏ₖ α =ₖ α ↿ₖ (P ↾ₖ α)) :=
  qsymEqRI (Double.symLimFld.given P α) (qgivenLimDom _ _) fun φ θ =>
    have h := qextLimFld (S := S) P α
    qiffTrans (qsym21_3 h.1 h.2 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ)) (qiffTrans (QL.t4_32 _ _ _)
      (qiffSymm (qiffTrans (qsym35_1 α (P ↾ₖ α) _ _) (qandCongrR _ (qsym35_101 P α _ _)))))

/-- XRY . ≡ . XRY . Y ∈ β, if ᗡ'R ⊂ β, for X and Y that predicative functions give. -/
theorem qsymCdomIn [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (imp (symCdomCls R ⊂ₖ β) (iff (symHolds (Arg.app k φ) R (Arg.app l θ))
      (QF.and (symHolds (Arg.app k φ) R (Arg.app l θ)) (Arg.app l θ ∈ₖ β)))) :=
  qsyl (qsyl (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ symCdomCls R) (Arg.app l θ ∈ₖ β)) θ) (QThm.mp (qsyl
    (q10_24 (fun φ => symHolds (Arg.app k φ) R (Arg.app l θ)) φ) (qiffMpr (qsym33_131 R (Arg.app l θ))))
        (QL.t2_06 _ _ _)))
    (qiffMp (QL.t4_71 _ _))
/-- XRY . ≡ . XRY . X ∈ α, if D'R ⊂ α, for X and Y that predicative functions give. -/
theorem qsymDomIn [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (imp (symDomCls R ⊂ₖ α) (iff (symHolds (Arg.app k φ) R (Arg.app l θ))
      (QF.and (symHolds (Arg.app k φ) R (Arg.app l θ)) (Arg.app k φ ∈ₖ α)))) :=
  qsyl (qsyl (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ symDomCls R) (Arg.app k φ ∈ₖ α)) φ) (QThm.mp (qsyl
    (q10_24 (fun θ => symHolds (Arg.app k φ) R (Arg.app l θ)) θ) (qiffMpr (qsym33_13 R (Arg.app k φ))))
        (QL.t2_06 _ _ _)))
    (qiffMp (QL.t4_71 _ _))
/-- ✱35·452: `ᗡ'R ⊂ β . ⊃ . R ↾ β = R`, for an R that a predicative function gives. -/
theorem qsym35_452 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)) :
    QThm S (imp (symCdomCls R ⊂ₖ β) (R ↾ₖ β =ₖ R)) :=
  qsymEqRH (qgivenLimCdom R β) hR fun φ θ => qimpIffTransL (qsym35_101 R β _ _) (qimpIffSymm (qsymCdomIn R β φ θ))
/-- ✱35·48: `ᗡ'P ⊂ β . ⊃ . P | (β ↿ R) = P | R` -/
theorem qsym35_48 [Reducibility S] (P : Sym V (.rel k l)) (β : Sym V (.cls l)) (R : Sym V (.rel l m)) :
    QThm S (imp (symCdomCls P ⊂ₖ β) (P ❘ₖ (β ↿ₖ R) =ₖ P ❘ₖ R)) :=
  qsymEqRH (qgivenRProd _ _) (qgivenRProd _ _) fun φ _ => qimpIffTransL (qiffTrans (qsym34_1 P (β ↿ₖ R) _ _)
      (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qsym35_1 β R _ _)) (qiffSymm (QL.t4_32 _ _ _))))
    (qimpIffTransR (Kind.qimpEx fun η => qsyl (qimpIffSymm (qsymCdomIn P β φ η)) (QL.t4_36 _ _ _))
      (qiffSymm (qsym34_1 P R _ _)))
/-- ✱35·481: `D'R ⊂ α . ⊃ . (P ↾ α) | R = P | R` -/
theorem qsym35_481 [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls l)) (R : Sym V (.rel l m)) :
    QThm S (imp (symDomCls R ⊂ₖ α) ((P ↾ₖ α) ❘ₖ R =ₖ P ❘ₖ R)) :=
  qsymEqRH (qgivenRProd _ _) (qgivenRProd _ _) fun _ θ => qimpIffTransL (qiffTrans (qsym34_1 (P ↾ₖ α) R _ _)
      (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qsym35_101 P α _ _)) (qiffTrans (QL.t4_32 _ _ _)
        (qandCongrR _ (QL.t4_3 _ _)))))
    (qimpIffTransR (Kind.qimpEx fun η => qsyl (qimpIffSymm (qsymDomIn R α η θ)) (qandCongrRImp _ _ _))
      (qiffSymm (qsym34_1 P R _ _)))
/-- ✱35·71: `Y ∈ β . ⊃_Y . R'Y = T'Y : ⊃ . R ↾ β = T ↾ β` -/
theorem qsym35_71 [Reducibility S] (R T : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (symAll fun Y => imp (Y ∈ₖ β) (symDesc (R ʻₖ Y) fun U => symDesc (T ʻₖ Y) fun W => U =ₖ W))
      (R ↾ₖ β =ₖ T ↾ₖ β)) :=
  qsymEqRH (qgivenLimCdom R β) (qgivenLimCdom T β) fun φ θ =>
    qimpIffTransL (qiffTrans (qsym35_101 R β _ _) (QL.t4_3 _ _)) (qimpIffTransR
      (qsyl (qsyl (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ β) (symDesc (R ʻₖ Arg.app l θ) fun U =>
          symDesc (T ʻₖ Arg.app l θ) fun W => U =ₖ W)) θ)
        (QThm.mp ((Arg.isKind k).descEqGives φ) (QL.t2_05 _ _ _))) (qiffMp (QL.t5_32 _ _ _)))
      (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym35_101 T β _ _))))

/-! ## ✱37 -/

/-- ✱37·3: the class of the things that have P | Q to Z is P''Q⃗'Z. -/
theorem qsym37_3 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (Z : Sym V m) :
    QThm S (symRefCls (P ❘ₖ Q) Z =ₖ P ʻʻₖ symRefCls Q Z) :=
  qsymEqI ((qkfunReferents _).1 Z) (qsymGivenImg P _) fun φ =>
    qiffTrans (qmemReferents (P ❘ₖ Q) (Arg.app k φ) Z) (qiffTrans (qsym34_1 P Q (Arg.app k φ) Z)
      (qiffSymm (qiffTrans (qsym37_1 P (symRefCls Q Z) (Arg.app k φ)) (q10_11_281 fun η =>
        qiffTrans (qandCongrL _ (qmemReferents Q (Arg.app l η) Z)) (QL.t4_3 _ _)))))
/-- ✱37·32: `D'(P | Q) = P''D'Q`, as an identity of classes, -/
theorem qsym37_32 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) :
    QThm S (symDomCls (P ❘ₖ Q) =ₖ P ʻʻₖ symDomCls Q) :=
  qsymEqI (qkfunDom.1 _) (qsymGivenImg P _) fun φ =>
    let X := Arg.app k φ
    calc (X ∈ₖ symDomCls (P ❘ₖ Q))
        ≡ symEx (fun Z => symEx fun Y => QF.and (symHolds X P Y) (symHolds Y Q Z)) :=
          qiffTrans (qsym33_13 (P ❘ₖ Q) X) (q10_11_281 fun ζ => qsym34_1 P Q X (Arg.app m ζ))
      _ ≡ symEx (fun Y => QF.and (symHolds X P Y) (symEx fun Z => symHolds Y Q Z)) := qiffTrans (q11_23 _) (q11_55 _ _)
      _ ≡ (X ∈ₖ P ʻʻₖ symDomCls Q) := qiffSymm (qiffTrans (qsym37_1 P (symDomCls Q) X) (q10_11_281 fun η =>
          qiffTrans (qandCongrL _ (qsym33_13 Q (Arg.app l η))) (QL.t4_3 _ _)))
/-- and `ᗡ'(P | Q) = Q̆''ᗡ'P`. -/
theorem qsym37_32c [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) :
    QThm S (symCdomCls (P ❘ₖ Q) =ₖ Q̆ₖ ʻʻₖ symCdomCls P) :=
  qsymEqI (qkfunCdom.1 _) (qsymGivenImg _ _) fun φ =>
    let Z := Arg.app m φ
    calc (Z ∈ₖ symCdomCls (P ❘ₖ Q))
        ≡ symEx (fun X => symEx fun Y => QF.and (symHolds X P Y) (symHolds Y Q Z)) :=
          qiffTrans (qsym33_131 (P ❘ₖ Q) Z) (q10_11_281 fun ζ => qsym34_1 P Q (Arg.app k ζ) Z)
      _ ≡ symEx (fun Y => QF.and (symEx fun X => symHolds X P Y) (symHolds Y Q Z)) :=
          qiffTrans (q11_23 _) (q10_11_281 fun _ => qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
            (qiffTrans (q10_35 _ _) (QL.t4_3 _ _)))
      _ ≡ (Z ∈ₖ Q̆ₖ ʻʻₖ symCdomCls P) := qiffSymm (qiffTrans (qsym37_105 Q (symCdomCls P) Z) (q10_11_281 fun η =>
          qandCongrL _ (qsym33_131 P (Arg.app l η))))
/-- ✱37·33: `(P | Q)''γ = P''Q''γ` -/
theorem qsym37_33 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (γ : Sym V (.cls m)) :
    QThm S ((P ❘ₖ Q) ʻʻₖ γ =ₖ P ʻʻₖ Q ʻʻₖ γ) :=
  qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun φ =>
    let X := Arg.app k φ
    calc (X ∈ₖ (P ❘ₖ Q) ʻʻₖ γ)
        ≡ symEx (fun Z => QF.and (Z ∈ₖ γ) (symEx fun Y => QF.and (symHolds X P Y) (symHolds Y Q Z))) :=
          qiffTrans (qsym37_1 (P ❘ₖ Q) γ X) (q10_11_281 fun ζ => qandCongrR _ (qsym34_1 P Q X (Arg.app m ζ)))
      _ ≡ symEx (fun Y => QF.and (symEx fun Z => QF.and (Z ∈ₖ γ) (symHolds Y Q Z)) (symHolds X P Y)) :=
          Kind.qexSwap (fun ζ => Arg.app m ζ ∈ₖ γ) (fun η => symHolds X P (Arg.app l η))
            fun η ζ => symHolds (Arg.app l η) Q (Arg.app m ζ)
      _ ≡ (X ∈ₖ P ʻʻₖ Q ʻʻₖ γ) := qiffSymm (qiffTrans (qsym37_1 P (Q ʻʻₖ γ) X) (q10_11_281 fun η =>
          qandCongrL _ (qsym37_1 Q γ (Arg.app l η))))
/-- ✱37·353: `(Z) . R'T'Z = P'Q'Z . ⊃ . R''T''γ = P''Q''γ`. ✱37·354 and ✱37·355 are cases of it: Q_∈ for Q, or P_∈ for
    P. -/
theorem qsym37_353 [Reducibility S] (R : Sym V (.rel k n)) (T : Sym V (.rel n m)) (P : Sym V (.rel k l))
    (Q : Sym V (.rel l m)) (γ : Sym V (.cls m)) :
    QThm S (imp (symAll fun Z => symDesc (symFnVia R (fun Y => Y) (T ʻₖ Z)) fun U =>
        symDesc (symFnVia P (fun Y => Y) (Q ʻₖ Z)) fun W => U =ₖ W) (R ʻʻₖ T ʻʻₖ γ =ₖ P ʻʻₖ Q ʻʻₖ γ)) :=
  Kind.s37_353 (Arg.isKind k) (Arg.isCls k) (Arg.isKind l) (Arg.isCls l) (Arg.isKind n) (Arg.isCls n) (Arg.isRel l m)
    (Arg.isRel n m) (Arg.isRel k n) R T P Q γ
/-- The same for relations that belong to functions, from A(BZ) = C(DZ) for each Z that a predicative function gives. -/
theorem KRel.img2 [Reducibility S] {R : Sym V (.rel k n)} {T : Sym V (.rel n m)} {P : Sym V (.rel k l)}
    {Q : Sym V (.rel l m)} {A : Sym V n → Sym V k} {B : Sym V m → Sym V n} {C : Sym V l → Sym V k}
    {D : Sym V m → Sym V l} (hR : KRel S R A) (hT : KRel S T B) (hP : KRel S P C) (hQ : KRel S Q D)
    (e : ∀ θ, QThm S (A (B (Arg.app m θ)) =ₖ C (D (Arg.app m θ)))) (γ : Sym V (.cls m)) :
    QThm S (R ʻʻₖ T ʻʻₖ γ =ₖ P ʻʻₖ Q ʻʻₖ γ) :=
  QThm.mp (q10_11 fun θ =>
    have g := (Arg.isKind (S := S) m).red_p θ
    (hR.via1 (hT.is g)).eq (hP.via1 (hQ.is g)) .id .id (e θ)) (qsym37_353 R T P Q γ)

/-- ✱37·35: `(Z) . R'Z = P'Q'Z . ⊃ . R''γ = P''Q''γ`, for relations that belong to functions, from
    AZ = C(DZ) for each Z that a predicative function gives. -/
theorem KRel.img1 [Reducibility S] {R : Sym V (.rel k m)} {P : Sym V (.rel k l)} {Q : Sym V (.rel l m)}
    {A : Sym V m → Sym V k} {C : Sym V l → Sym V k} {D : Sym V m → Sym V l} (hR : KRel S R A) (hP : KRel S P C)
    (hQ : KRel S Q D) (e : ∀ θ, QThm S (A (Arg.app m θ) =ₖ C (D (Arg.app m θ)))) (γ : Sym V (.cls m)) :
    QThm S (R ʻʻₖ γ =ₖ P ʻʻₖ Q ʻʻₖ γ) :=
  QThm.mp (q10_11 fun θ =>
      have g := (Arg.isKind (S := S) m).red_p θ
      (hR.is g).eq (hP.via1 (hQ.is g)) .id .id (e θ))
    (Kind.s37_35 (Arg.isKind k) (Arg.isCls k) (Arg.isKind l) (Arg.isCls l) (Arg.isRel l m) (Arg.isRel k m) R P Q γ)

/-! ## ✱40 at relations that belong to functions -/

/-- `X ∈ s'R''β . ≡ . (∃Y) . Y ∈ β . X ∈ FY`, at an X that φ gives (✱40·4). -/
theorem KRel.sumAt [Reducibility S] {R : Sym V (.rel (.cls k) l)} {F : Sym V l → Sym V (.cls k)} (h : KRel S R F)
    (β : Sym V (.cls l)) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ sʻR ʻʻₖ β) (symEx fun Y => QF.and (Y ∈ₖ β) (Arg.app k φ ∈ₖ F Y))) :=
  qiffTrans (QThm.mp (h.imgE β) (qsumDescAt R β φ)) (q10_11_281 fun θ => qandCongrR _
    ((h.is ((Arg.isKind l).red_p θ)).at (qextMemCls (Arg.app k φ))))
/-- `X ∈ p'R''β . ≡ : Y ∈ β . ⊃_Y . X ∈ FY`, likewise (✱40·41). -/
theorem KRel.productAt [Reducibility S] {R : Sym V (.rel (.cls k) l)} {F : Sym V l → Sym V (.cls k)} (h : KRel S R F)
    (β : Sym V (.cls l)) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ pʻR ʻʻₖ β) (symAll fun Y => imp (Y ∈ₖ β) (Arg.app k φ ∈ₖ F Y))) :=
  qiffTrans (qiffTrans (QThm.mp (QThm.mp (h.imgE β) (q40_41 R β)) (qextMemCls (Arg.app k φ) _ _)) (qsym20_3
      (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (qextMemDesc _)) ((Arg.isKind k).red_p φ)))
    (q10_11_271 fun θ => QThm.mp ((h.is ((Arg.isKind l).red_p θ)).at (qextMemCls (Arg.app k φ))) (QL.t4_85 _ _ _))

end PM
