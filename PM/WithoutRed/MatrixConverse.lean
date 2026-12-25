import PM.WithoutRed.MatrixFormulas
import PM.WithoutRed.Domain
/-!
  The converse of PM/WithoutRed/MatrixFormulas.lean, and a check that its hypothesis asks for something.

  With ✱12·1 and ✱12·11 the five propositions hold, by the library's proofs, which are PM's (`five_of_red`). In a system that grants matrices and assumes neither, they
  also follow from the conclusion: if every formula in one place or two defines a class or a relation that is given, then the five hold for individuals and all classes and
  relations built from them (`five_of_krep`). So in such a system the five hold if and only if `KRep` does (`krep_iff_five`). `KRep` is less than ✱12·1 and ✱12·11:
  PM/WithoutRed/MatrixStatement.lean says what escapes.

  Where only matrices are granted the five do not all hold (`not_five_matrices`): else x̂{(∃y) . xRy} would be given for a predicative relation R of individuals, and it need not be
  (`not_12_1_dom`, PM/WithoutRed/Domain.lean). docs/REDUCIBILITY_MAP_RELATIONS.md has ✱32·11, ✱33·11, ✱33·111 and ✱34·1 as no theorems
  of that system, even for individuals. That none of the five can be left out is not said.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## With the axiom -/
theorem five_of_red [Reducibility S] : Five S where
  arrow k l _ _ _ y := QThm.mp ((qrelReferents _).is ((Arg.isKind l).red_p y)) (desc_mono _ fun _ => (Arg.isKind (.cls k)).symm _ _)
  dom k l _ _ r := qrelDom.is ((Arg.isKind (.rel k l)).red_p r)
  cdom k l _ _ r := qrelCdom.is ((Arg.isKind (.rel k l)).red_p r)
  prod _ _ _ _ _ _ _ _ _ _ := qsym34_1 _ _ _ _
  sum _ _ _ _ _ := q42_12 _

/-! ## From what is given -/
/-- XRY for a relation R that is given -/
theorem holds_of_given (R : Sym V (.rel k l)) (hR : Given2 S fun (x : V k.ty) (y : V l.ty) => R (Arg.app k x) (Arg.app l y)) (x : V k.ty) (y : V l.ty) :
    QThm S (iff (symHolds (Arg.app k x) R (Arg.app l y)) (R (Arg.app k x) (Arg.app l y))) :=
  qiffTrans (Arg.isRel k l R _) (qiffSymm (ex_use hR fun r => mem_given.log (fun r => .all fun x => .all fun y => iff (R (Arg.app k x) (Arg.app l y)) (relL r x y))
    (R (Arg.app k x) (Arg.app l y)) (fun r => relL r x y) r fun r => q11_1 (fun x y => iff (R (Arg.app k x) (Arg.app l y)) (relL r x y)) x y))
theorem fiff_right {τ : Ty} (φ ψ χ : V τ → QF V) : QThm S (imp (fiff ψ χ) (iff (fiff φ ψ) (fiff φ χ))) :=
  impIff_all fun x => QThm.mp (q10_1 (fun x => iff (ψ x) (χ x)) x) (mid _ _ _ _)
where
  mid (e p q r : QF V) : QThm S (imp (imp e (iff q r)) (imp e (iff (iff p q) (iff p r)))) := byLogic% 20000
/-- A description of a class: if χ meets the condition just when it is β, and β is given, the description is β. -/
theorem desc_eq_given (hS : Matrices S) (Φ : Sym V (.cls k) → QF V) (β : Sym V (.cls k)) (hβ : Given1 S fun x : V k.ty => β (Arg.app k x))
    (h : ∀ χ : V (Arg.cls k).ty, QThm S (iff (Φ (Arg.app (.cls k) χ)) (Arg.app (.cls k) χ =ₖ β))) : QThm S (symDesc Φ fun γ => γ =ₖ β) :=
  ex_use hβ fun θ =>
    let K : QF V := .all fun x : V k.ty => iff (β (Arg.app k x)) (memL θ x)
    have a χ : QThm S (imp K (iff (Φ (Arg.app (.cls k) χ)) (Arg.app (.cls k) χ =ₖ Arg.app (.cls k) θ))) :=
      qimpIffTransL (qiffTrans (h χ) (eq_letter_cls hS χ β)) (qimpIffTransR (fiff_right (fun x => memL χ x) (fun x : V k.ty => β (Arg.app k x)) fun x => memL θ x)
        (qiffSymm (eq_letter_cls hS χ _)))
    have b : QThm S (imp K (Arg.app (.cls k) θ =ₖ β)) := qsyl (qiffMp (q10_32 _ _)) (qiffMpr (eq_letter_cls hS θ β))
    qsyl (qcomp (q10_11_21 a) b) (q10_24 (fun θ : V (Arg.cls k).ty => QF.and (.all fun χ => iff (Φ (Arg.app (.cls k) χ)) (Arg.app (.cls k) χ =ₖ Arg.app (.cls k) θ)) (Arg.app (.cls k) θ =ₖ β)) θ)

/-! Formulas -/
def KFrm.iff {Γ : Cx} (A B : KFrm V Γ) : KFrm V Γ := .neg (.or (.neg (.or (.neg A) B)) (.neg (.or (.neg B) A)))
def KFrm.and {Γ : Cx} (A B : KFrm V Γ) : KFrm V Γ := .neg (.or (.neg A) (.neg B))
def KFrm.ex {Γ : Cx} (k : Arg) (h : OfInd k) (A : KFrm V (.cons k h Γ)) : KFrm V Γ := .neg (.all k h (.neg A))
section Krep
variable [hj : OfInd j] [hk : OfInd k] [hl : OfInd l] [hm : OfInd m]
theorem five34_1_of (H : KRep S) (r : V (Arg.rel k l).ty) (r' : V (Arg.rel l m).ty) :
    Given2 S fun (x : V k.ty) (z : V m.ty) => (Arg.app (.rel k l) r ❘ₖ Arg.app (.rel l m) r') (Arg.app k x) (Arg.app m z) :=
  H.two k m hk hm (.ex l hl (.and (.holds hk hl (.place (.s (.s .one))) (.letter r) (.place .z)) (.holds hl hm (.place .z) (.letter r') (.place (.s .z)))))
/-- xRy, as a class of x -/
theorem col_of (H : KRep S) (r : V (Arg.rel k l).ty) (y : V l.ty) : Given1 S fun x : V k.ty => symRefCls (Arg.app (.rel k l) r) (Arg.app l y) (Arg.app k x) :=
  H.one k hk (.holds hk hl (.place .one) (.letter r) (.letter y))
theorem arrow_of (hS : Matrices S) (H : KRep S) (r : V (Arg.rel k l).ty) :
    Given2 S fun (α : V (Arg.cls k).ty) (y : V l.ty) => (Arg.app (.rel k l) r)⃗ₖ (Arg.app (.cls k) α) (Arg.app l y) :=
  (H.two (.cls k) l inferInstance hl (.all k hk (.iff (.mem hk (.place .z) (.place (.s (.s .one)))) (.holds hk hl (.place .z) (.letter r) (.place (.s .z)))))).congr fun α _ =>
    qiffTrans (eq_letter_cls hS α _) (q10_11_271 fun x => qiffIffCongr (qiffSymm (mem_letters x α)) (iff_refl' _))
theorem dom_of (H : KRep S) (r : V (Arg.rel k l).ty) : Given1 S fun x : V k.ty => symDomCls (Arg.app (.rel k l) r) (Arg.app k x) :=
  H.one k hk (.ex l hl (.holds hk hl (.place (.s .one)) (.letter r) (.place .z)))
theorem cdom_of (H : KRep S) (r : V (Arg.rel k l).ty) : Given1 S fun y : V l.ty => symCdomCls (Arg.app (.rel k l) r) (Arg.app l y) :=
  H.one l hl (.ex k hk (.holds hk hl (.place .z) (.letter r) (.place (.s .one))))
theorem domOf_of (hS : Matrices S) (H : KRep S) :
    Given2 S fun (α : V (Arg.cls k).ty) (r : V (Arg.rel k l).ty) => 𝐃ₖ (Arg.app (.cls k) α) (Arg.app (.rel k l) r) :=
  (H.two (.cls k) (.rel k l) inferInstance inferInstance (.all k hk (.iff (.mem hk (.place .z) (.place (.s (.s .one))))
    (.ex l hl (.holds hk hl (.place (.s .z)) (.place (.s (.s .z))) (.place .z)))))).congr fun α _ =>
      qiffTrans (eq_letter_cls hS α _) (q10_11_271 fun x => qiffIffCongr (qiffSymm (mem_letters x α)) (iff_refl' _))
theorem cdomOf_of (hS : Matrices S) (H : KRep S) :
    Given2 S fun (α : V (Arg.cls l).ty) (r : V (Arg.rel k l).ty) => ᗡₖ (Arg.app (.cls l) α) (Arg.app (.rel k l) r) :=
  (H.two (.cls l) (.rel k l) inferInstance inferInstance (.all l hl (.iff (.mem hl (.place .z) (.place (.s (.s .one))))
    (.ex k hk (.holds hk hl (.place .z) (.place (.s (.s .z))) (.place (.s .z))))))).congr fun α _ =>
      qiffTrans (eq_letter_cls hS α _) (q10_11_271 fun x => qiffIffCongr (qiffSymm (mem_letters x α)) (iff_refl' _))
/-- ṡ'λ, for a letter λ -/
theorem rsum_of (H : KRep S) (c : V (Arg.cls (.rel k l)).ty) :
    Given2 S fun (x : V k.ty) (y : V l.ty) => (ṡʻ(Arg.app (.cls (.rel k l)) c)) (Arg.app k x) (Arg.app l y) :=
  (H.two k l hk hl (.ex (.rel k l) inferInstance (.and (.mem inferInstance (.place .z) (.letter c)) (.holds hk hl (.place (.s (.s .one))) (.place .z) (.place (.s .z)))))).congr fun x y =>
    q10_11_281 fun P => iff_and (iff_refl' (Arg.app (.rel k l) P ∈ₖ Arg.app (.cls (.rel k l)) c)) (iff_refl' (symHolds (Arg.app k x) (Arg.app (.rel k l) P) (Arg.app l y)))
/-- ṡ -/
theorem rsumOf_of (hS : Matrices S) (H : KRep S) :
    Given2 S fun (r : V (Arg.rel k l).ty) (c : V (Arg.cls (.rel k l)).ty) => 𝐬̇ₖ (Arg.app (.rel k l) r) (Arg.app (.cls (.rel k l)) c) :=
  (H.two (.rel k l) (.cls (.rel k l)) inferInstance inferInstance (.all k hk (.all l hl (.iff (.holds hk hl (.place (.s .z)) (.place (.s (.s (.s .one)))) (.place .z))
    (.ex (.rel k l) inferInstance (.and (.mem inferInstance (.place .z) (.place (.s (.s (.s .z))))) (.holds hk hl (.place (.s (.s .z))) (.place .z) (.place (.s .z))))))))).congr fun r _ =>
      qiffTrans (eq_letter_rel hS r _) (q10_11_271 fun x => q10_11_271 fun y => qiffIffCongr (qiffSymm (holds_letters x r y)) (iff_refl' _))
/-- ✱42·12, from what is given -/
theorem five42_12_of (hS : Matrices S) (H : KRep S) (c : V (Arg.cls (.cls (.rel k l))).ty) :
    QThm S (ṡʻ𝐬̇ₖ ʻʻₖ (Arg.app (.cls (.cls (.rel k l))) c) =ₖ ṡʻsʻ(Arg.app (.cls (.cls (.rel k l))) c : Sym V (.cls (.cls (.rel k l))))) :=
  let lam : Sym V (.cls (.cls (.rel k l))) := Arg.app (.cls (.cls (.rel k l))) c
  let L (μ : V (Arg.cls (.rel k l)).ty) : QF V := Arg.app (.cls (.rel k l)) μ ∈ₖ lam
  let M (P : V (Arg.rel k l).ty) (μ : V (Arg.cls (.rel k l)).ty) : QF V := Arg.app (.rel k l) P ∈ₖ Arg.app (.cls (.rel k l)) μ
  let R (x : V k.ty) (P : V (Arg.rel k l).ty) (y : V l.ty) : QF V := symHolds (Arg.app k x) (Arg.app (.rel k l) P) (Arg.app l y)
  let G (P : V (Arg.rel k l).ty) (μ : V (Arg.cls (.rel k l)).ty) : QF V := .all fun x => .all fun y => iff (R x P y) (ex fun Q => QF.and (M Q μ) (R x Q y))
  -- s'λ, and ṡ''λ, are given; and what they say of P
  have s1 : Given1 S fun P : V (Arg.rel k l).ty => (sʻlam) (Arg.app (.rel k l) P) :=
    (H.one (.rel k l) inferInstance (.ex (.cls (.rel k l)) inferInstance (.and (.mem inferInstance (.place .z) (.letter c)) (.mem inferInstance (.place (.s .one)) (.place .z))))).congr fun P =>
      q10_11_281 fun μ => iff_and (iff_refl' (L μ)) (iff_refl' (M P μ))
  have e1 P : QThm S (iff (Arg.app (.rel k l) P ∈ₖ sʻlam) (ex fun μ => QF.and (L μ) (M P μ))) := mem_given _ s1 P
  have g P μ : QThm S (iff (symHolds (Arg.app (.rel k l) P) 𝐬̇ₖ (Arg.app (.cls (.rel k l)) μ)) (G P μ)) :=
    qiffTrans (holds_of_given _ (rsumOf_of hS H) P μ) (qiffTrans (eq_letter_rel hS P _) (q10_11_271 fun x => q10_11_271 fun y => qiffIffCongr (qiffSymm (holds_letters x P y)) (iff_refl' _)))
  have s2 : Given1 S fun P : V (Arg.rel k l).ty => (𝐬̇ₖ ʻʻₖ lam) (Arg.app (.rel k l) P) :=
    (H.one (.rel k l) inferInstance (.ex (.cls (.rel k l)) inferInstance (.and (.mem inferInstance (.place .z) (.letter c)) (.all k hk (.all l hl
      (.iff (.holds hk hl (.place (.s .z)) (.place (.s (.s (.s .one)))) (.place .z)) (.ex (.rel k l) inferInstance (.and (.mem inferInstance (.place .z) (.place (.s (.s (.s .z)))))
        (.holds hk hl (.place (.s (.s .z))) (.place .z) (.place (.s .z))))))))))).congr fun P => q10_11_281 fun μ => iff_and (iff_refl' _) (g P μ)
  have e2 P : QThm S (iff (Arg.app (.rel k l) P ∈ₖ (𝐬̇ₖ ʻʻₖ lam)) (ex fun μ => QF.and (L μ) (G P μ))) := qiffTrans (mem_given _ s2 P) (q10_11_281 fun μ => iff_and (iff_refl' _) (g P μ))
  -- for each μ there is such a P, and so both sides come to: some Q in some μ of λ holds
  have there μ : QThm S (ex fun P => G P μ) := QThm.mp (rsum_of H μ) (q10_11_28 fun P => q10_11_27 fun x => q10_11_27 fun y =>
    qsyl (qiffMp (QL.t4_21 _ _)) (QThm.mp (holds_letters x P y) (turn _ _ _)))
  have same x y : QThm S (iff ((ṡʻ𝐬̇ₖ ʻʻₖ lam) (Arg.app k x) (Arg.app l y)) ((ṡʻsʻlam) (Arg.app k x) (Arg.app l y))) :=
    qiffTrans (q10_11_281 fun P => iff_and (e2 P) (iff_refl' _)) (qiffTrans (qiffI
      (QThm.mp (q10_11 fun P => log1 L G M (fun P => R x P y) P fun μ => q11_1 (fun x y => iff (R x P y) (ex fun Q => QF.and (M Q μ) (R x Q y))) x y) (qiffMp (q10_23 _ _)))
      (QThm.mp (q10_11 fun Q => log2 L G M (fun P => R x P y) Q there fun P μ => q11_1 (fun x y => iff (R x P y) (ex fun Q => QF.and (M Q μ) (R x Q y))) x y) (qiffMp (q10_23 _ _))))
      (q10_11_281 fun P => iff_and (qiffSymm (e1 P)) (iff_refl' _)))
  have given : Given2 S fun (x : V k.ty) (y : V l.ty) => (ṡʻsʻlam) (Arg.app k x) (Arg.app l y) :=
    (H.two k l hk hl (.ex (.rel k l) inferInstance (.and (.ex (.cls (.rel k l)) inferInstance (.and (.mem inferInstance (.place .z) (.letter c)) (.mem inferInstance (.place (.s .z)) (.place .z))))
      (.holds hk hl (.place (.s (.s .one))) (.place .z) (.place (.s .z)))))).congr fun _ _ => q10_11_281 fun P => iff_and (e1 P) (iff_refl' _)
  QThm.mp (q11_11 same) (qiffMpr (eq_coext2 hS.low _ _ (given.congr same)))
where
  turn (e p q : QF V) : QThm S (imp (iff e p) (imp (iff p q) (iff e q))) := byLogic% 20000
  log1 {σ τ : Ty} (L : V τ → QF V) (G M : V σ → V τ → QF V) (r : V σ → QF V) (P : V σ) (h : ∀ μ, QThm S (imp (G P μ) (iff (r P) (ex fun Q => QF.and (M Q μ) (r Q))))) :
      QThm S (imp (QF.and (ex fun μ => QF.and (L μ) (G P μ)) (r P)) (ex fun Q => QF.and (ex fun μ => QF.and (L μ) (M Q μ)) (r Q))) :=
    QThm.mp (QThm.mp (q10_11 fun μ => QThm.mp (qandI (h μ) (up L M r μ)) (join _ _ _ _ _)) (qiffMp (q10_23 _ _))) (QL.t3_31 _ _ _)
  up {σ τ : Ty} (L : V τ → QF V) (M : V σ → V τ → QF V) (r : V σ → QF V) (μ : V τ) :
      QThm S (imp (QF.and (L μ) (ex fun Q => QF.and (M Q μ) (r Q))) (ex fun Q => QF.and (ex fun μ => QF.and (L μ) (M Q μ)) (r Q))) := byLogic% 20000
  join (g r e l t : QF V) : QThm S (imp (QF.and (imp g (iff r e)) (imp (QF.and l e) t)) (imp (QF.and l g) (imp r t))) := byLogic% 20000
  log2 {σ τ : Ty} (L : V τ → QF V) (G M : V σ → V τ → QF V) (r : V σ → QF V) (Q : V σ) (hG : ∀ μ, QThm S (ex fun P => G P μ))
      (h : ∀ P μ, QThm S (imp (G P μ) (iff (r P) (ex fun Q => QF.and (M Q μ) (r Q))))) :
      QThm S (imp (QF.and (ex fun μ => QF.and (L μ) (M Q μ)) (r Q)) (ex fun P => QF.and (ex fun μ => QF.and (L μ) (G P μ)) (r P))) :=
    QThm.mp (QThm.mp (q10_11 fun μ => ex_use (hG μ) fun P => QThm.mp (qandI (h P μ) (qandI (q10_24 (fun Q => QF.and (M Q μ) (r Q)) Q)
      (qandI (q10_24 (fun μ => QF.and (L μ) (G P μ)) μ) (q10_24 (fun P => QF.and (ex fun μ => QF.and (L μ) (G P μ)) (r P)) P)))) (six _ _ _ _ _ _ _ _)) (qiffMp (q10_23 _ _))) (QL.t3_31 _ _ _)
  six (g rp e l m rq a t : QF V) : QThm S (imp (QF.and (imp g (iff rp e)) (QF.and (imp (QF.and m rq) e) (QF.and (imp (QF.and l g) a) (imp (QF.and a rp) t))))
    (imp g (imp (QF.and l m) (imp rq t)))) := byLogic% 40000
end Krep
/-- **The converse, in the same system**: if every formula in one place or two defines something given, the five propositions hold. -/
theorem five_of_krep (hS : Matrices S) (H : KRep S) : Five S where
  arrow _ _ _ _ r y := QThm.mp (desc_eq_given hS _ _ (col_of H r y) fun χ => holds_of_given _ (arrow_of hS H r) χ y) (desc_mono _ fun _ => qiffMp (eq_turn hS _ _))
  dom _ _ _ _ r := desc_eq_given hS _ _ (dom_of H r) fun χ => holds_of_given _ (domOf_of hS H) χ r
  cdom _ _ _ _ r := desc_eq_given hS _ _ (cdom_of H r) fun χ => holds_of_given _ (cdomOf_of hS H) χ r
  prod _ _ _ _ _ _ r r' x z := holds_of_given _ (five34_1_of H r r') x z
  sum _ _ _ _ c := five42_12_of hS H c
/-- **The five propositions hold if and only if every such formula defines something given**, in a system that grants matrices; neither ✱12·1 nor ✱12·11 is assumed. -/
theorem krep_iff_five (hS : Matrices S) : KRep S ↔ Five S := ⟨five_of_krep hS, krep_of_five hS⟩
/-- With the axiom, and matrices, every such formula defines something given. -/
theorem krep_of_red [Reducibility S] (hS : Matrices S) : KRep S := krep_of_five hS five_of_red

/-- **Something is assumed**: where only matrices are granted, the five do not all hold. -/
theorem not_five_matrices : ¬ ∀ V : Ty → Type, Five (sysMatrices (V := V)) := fun h =>
  not_12_1_dom (fun _ => sysMatrices) (fun _ => matrixIndividuals_matrices) fun V R =>
    rep1_congr _ _ (fun x => q10_11_281 fun y => qiffSymm (holds_letters (k := .ind .ind) (l := .ind .ind) x R y))
      ((krep_of_five matrices_sys (h V)).ind.1 (.ex (.ind .ind) .ind (.holds .ind .ind (.place (.s .one)) (.letter R) (.place .z))))
end WithoutRed
end PM
