import PM.KindHereditary
/-!
  Steps that the proofs of ✱93 use, for things of any kinds: classes α − β, α ∩ β and α ∩ γ − R''α as functions. No sign
  that ✱88 to ✱97 define occurs, and no proposition of PM has its number here. State of the file: complete. The
  relations Λ̇ and x ↓ y ⊍ y ↓ x at the end are for the refutations of printed forms in ✱93 to ✱97.
-/
namespace PM
namespace QF
/-- x ↓ y ⊍ y ↓ x: the relation that holds between x and y, and between y and x, only. -/
@[reducible] def symSwap {V : Ty → Type} {k : Arg} (x y : Arg.Sym V k) : Arg.Sym V (.rel k k) :=
  symRUnion (symPair x y) (symPair y x)
end QF
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- FY − GY, if F and G preserve identity, -/
theorem qmapDiff [Reducibility S] {F G : Sym V l → Sym V (.cls k)} (hF : KMap S F) (hG : KMap S G) :
    KMap S fun Y => symDiff (F Y) (G Y) := fun Y Y' => qeqTransUnder (qsyl (hF Y Y') (qmapDiffL _ _ _))
  (qsyl (hG Y Y') (qmapDiffR _ _ _))
/-- and some φ! gives it for each Y. -/
theorem qkfunDiff [Reducibility S] {F G : Sym V l → Sym V (.cls k)} (hF : KMap S F) (hG : KMap S G) :
    KFun S fun Y => symDiff (F Y) (G Y) := ⟨fun _ => qgivenInter _ _, qmapDiff hF hG⟩
/-- α ∩ γ, as a function of α, preserves identity. -/
theorem qmapMeetL [Reducibility S] (γ : Sym V (.cls k)) : KMap S fun α : Sym V (.cls k) => α ∩ₖ γ := fun α α' =>
  qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_33 _ _ _) (qimpIffTransR (qsyl
    (qextMemCls (Arg.app k φ) α α') (QL.t4_36 _ _ _)) (qiffSymm (qsym22_33 _ _ _)))
/-- ∼(xΛ̇y) for any x and y (✱25·105). -/
theorem qrnone [Reducibility S] (x : Sym V k) (y : Sym V l) :
    QThm S (.neg (symHolds x (Λ̇ₖ : Sym V (.rel k l)) y)) :=
  QThm.mp (qofHolds (G := fun _ _ => .neg (symHolds x (Λ̇ₖ : Sym V (.rel k l)) y)) (fun _ => Kind.ext_const _)
    (fun _ => Kind.ext_const _) Λ̇ₖ (fun φ θ => QThm.mp (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ))
      (QL.t2_21 _ _)) x y) (QL.t2_01 _)
/-- x ∼∈ C'Λ̇, for the class, for any x. -/
theorem qfieldNone [Reducibility S] (x : Sym V k) : QThm S (.neg (x ∈ₖ symFldCls (Λ̇ₖ : Sym V (.rel k k)))) :=
  QThm.mp (qexOut (qiffMp (qsym33_132 _ x)) fun _ => qorOut (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qput (qrnone _ _)))
    (qclash (QL.t3_27 _ _) (qput (qrnone _ _)))) (QL.t2_01 _)
/-- p . ≡ . q and r . ≡ . s give p ∨ r . ≡ . q ∨ s (✱4·39). -/
theorem qorCongr {p q r s : QF V} (h : QThm S (iff p q)) (h' : QThm S (iff r s)) :
    QThm S (iff (.or p r) (.or q s)) :=
  qiffTrans (QThm.mp h (QL.t4_37 _ _ _)) (QThm.mp h' (qorCongrRImp _ _ _))
/-- D'Λ̇ and ᗡ'Λ̇, for the classes, are contained in every class. -/
theorem qnullRelSides [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (symDomCls (Λ̇ₖ : Sym V (.rel k l)) ⊂ₖ α) ∧ QThm S (symCdomCls (Λ̇ₖ : Sym V (.rel k l)) ⊂ₖ β) :=
  ⟨q10_11 fun _ => qdomOut (QL.t2_08 _) fun _ => qclash (QL.t3_27 _ _) (qput (qrnone _ _)),
    q10_11 fun _ => qcdomOut (QL.t2_08 _) fun _ => qclash (QL.t3_27 _ _) (qput (qrnone _ _))⟩
/-- (∃φ) . Dφ implies what every Dφ implies, -/
theorem qassertsEx {τ : Ty} {D : V τ → QF V} {C : QF V} (h : ∀ x, QThm S (imp (D x) C)) : QThm S (imp (ex D) C) :=
  QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))
/-- and G(ιX)(ΦX) what every ΦX implies. -/
theorem qassertsDesc [Reducibility S] {Φ G : Sym V k → QF V} {C : QF V} (h : ∀ φ, QThm S (imp (Φ (Arg.app k φ)) C)) :
    QThm S (imp (symDesc Φ G) C) := qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (qassertsEx h)
/-- A proposition about R'x asserts that some φ! gives x. -/
theorem qassertsFn [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) (G : Sym V k → QF V) :
    QThm S (imp (symDesc (R ʻₖ x) G) (symGiven x)) := qsyl (Kind.descE _) (qfnGiven R x)
section Swap
variable {x y : Sym V k}
/-- a(x ↓ y ⊍ y ↓ x)b . ≡ : a = x . b = y . ∨ . a = y . b = x -/
theorem qswapAt [Reducibility S] (x y a b : Sym V k) : QThm S (iff (symHolds a (symSwap x y) b)
    (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ y) (b =ₖ x)))) :=
  qiffTrans (qsym23_34 _ _ a b) (qorCongr (qpairAt a x b y) (qpairAt a y b x))
/-- It holds from x to y and from y to x. -/
theorem qswapHolds [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symHolds x (symSwap x y) y) ∧ QThm S (symHolds y (symSwap x y) x) :=
  have ex := (Arg.isKind (S := S) k).reflX hx
  have ey := (Arg.isKind (S := S) k).reflX hy
  ⟨QThm.mp (QThm.mp (qandI ex ey) (QL.t2_2 _ _)) (qiffMpr (qswapAt x y x y)),
    QThm.mp (QThm.mp (qandI ey ex) (qorIn _ _)) (qiffMpr (qswapAt x y y x))⟩
/-- It is in Cls → 1 if y ≠ x. -/
theorem qswapMany [Reducibility S] (hne : QThm S (y ≠ₖ x)) : QThm S (imp H (symSwap x y ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qmanyMake (qgivenRUnion _ _) fun _ _ _ =>
    have l := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qswapAt x y _ _))
    have r := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qswapAt x y _ _))
    qorOut l
      (qorOut (qweak r) (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
        (qclash (qeqTransUnder (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qput hne)))
      (qorOut (qweak r) (qclash (qeqTransUnder (qturnUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
          (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qput hne))
        (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
/-- ∼{x(x ↓ y ⊍ y ↓ x)x} if y ≠ x and some φ! gives x. -/
theorem qswapNot [Reducibility S] (hne : QThm S (y ≠ₖ x)) : QThm S (.neg (symHolds x (symSwap x y) x)) :=
  QThm.mp (qorOut (qiffMp (qswapAt x y x x)) (qclash (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qput hne))
    (qclash (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qput hne))) (QL.t2_01 _)
/-- Its domain is contained in its converse domain, for the classes. -/
theorem qswapDom [Reducibility S] (x y : Sym V k) : QThm S (symDomCls (symSwap x y) ⊂ₖ symCdomCls (symSwap x y)) :=
  q10_11 fun _ => qdomOut (QL.t2_08 _) fun _ => qcdomHas (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qswapAt x y _ _)))
    (qsyl (qsyl (qiffMp (QL.t4_31 _ _)) (qiffMp (qorCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))) (qiffMpr (qswapAt x y _ _))))
end Swap
end PM
