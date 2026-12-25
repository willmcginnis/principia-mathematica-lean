import PM.Star73
/-!
  Relations with limited fields, for ✱74·1 to ✱74·531 (PM/Star74.lean): what the proofs there use beside the
  propositions of ✱70 to ✱73.

  α ↿ Q ↾ β as a function of α and of β, and when α ↿ Q or Q ↾ β is the same relation; the way back from an image,
  ✱72·57 for the class that D'Q is and for its like with ᗡ'Q; ✱35·66 and ✱37·322 for things of any kind; D'(Q_∈);
  R̆'R'y; the hypothesis of ✱74·521 turned into that of ✱74·52. `qdomOver` (PM/Star73.lean) has ✱37·321 only for a T
  whose converse domain is of the kind of the domain of R; `qdomOverAny` has it for any T. No sign of the system, no
  rule and no primitive is added.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

section Turn
variable {H : QF V}
/-- Under H, if H implies X = Y, then Y = X, for any X and Y. -/
theorem qturnUnder [Reducibility S] {X Y : Sym V k} (h : QThm S (imp H (X =ₖ Y))) : QThm S (imp H (Y =ₖ X)) :=
  qsyl h ((Arg.isKind k).symm X Y)
/-- Under H, if H implies α = β, then α ⊂ β, for any α and β. -/
theorem qsubOfEq [Reducibility S] {α β : Sym V (.cls k)} (h : QThm S (imp H (α =ₖ β))) : QThm S (imp H (α ⊂ₖ β)) :=
  qmpIff (qput (qsym22_42 α)) (qsyl h (qextSubR α _ _))
/-- `R ∈ Cls → 1 . ⊃ : xRy . xRz . ⊃ . y = z`, for any R, x, y and z: ✱71·171. -/
theorem qmanyAny [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y z : Sym V l) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z))) :=
  qsyl (qsyl (qconvMany R) (qoneGives (QL.t2_08 _))) (qimpImpTrans
    (qput (qandMono (qiffMpr (qsym31_11 R x y)) (qiffMpr (qsym31_11 R x z)))) (quniqAny R̆ₖ y z x))
end Turn

section Limits
variable {H : QF V} (Q : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
/-- `β = γ . ⊃ . α ↿ Q ↾ β = α ↿ Q ↾ γ`, for any α, Q, β and γ. -/
theorem qLimBothPut [Reducibility S] : KMap S fun β => symLimBoth α Q β := fun β γ =>
  qsymEqRH (qgivenLimBoth α Q β) (qgivenLimBoth α Q γ) fun _ θ => qimpIffTransL (qsym35_102 α Q β _ _)
    (qimpIffTransR (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qextMemCls (Arg.app l θ) β γ))
      (qiffSymm (qsym35_102 α Q γ _ _)))
/-- `α = γ . ⊃ . α ↿ Q ↾ β = γ ↿ Q ↾ β`, for any α, Q, β and γ. -/
theorem qLimBothPutL [Reducibility S] : KMap S fun α => symLimBoth α Q β := fun α γ =>
  qsymEqRH (qgivenLimBoth α Q β) (qgivenLimBoth γ Q β) fun φ _ => qimpIffTransL (qsym35_102 α Q β _ _)
    (qimpIffTransR (Kind.qimpAndIffCongr (Kind.qimpAndIffCongr (qextMemCls (Arg.app k φ) α γ) (qput (QL.t4_2 _)))
      (qput (QL.t4_2 _))) (qiffSymm (qsym35_102 γ Q β _ _)))
/-- Under H, if H implies Q̆''α ⊂ β, then α ↿ Q = α ↿ Q ↾ β, for any Q, α and β: ✱74·2 under H. -/
theorem qbothOfDom [Reducibility S] (h : QThm S (imp H (Q̆ₖ ʻʻₖ α ⊂ₖ β))) :
    QThm S (imp H (α ↿ₖ Q =ₖ symLimBoth α Q β)) :=
  qsymEqRH (H := H) (qgivenLimDom α Q) (qgivenLimBoth α Q β) fun φ θ => qimpIffTransL (qsym35_1 α Q _ _)
    (qimpIffTransR (qsyl (qsyl h (qsyl (qiffMp (qsym37_171 Q α β)) (q11_1 (fun φ θ => imp (QF.and (Arg.app k φ ∈ₖ α)
      (symHolds (Arg.app k φ) Q (Arg.app l θ))) (Arg.app l θ ∈ₖ β)) φ θ))) (qiffMp (QL.t4_71 _ _)))
      (qiffSymm (qsym35_102 α Q β _ _)))
/-- Under H, if H implies Q''β ⊂ α, then Q ↾ β = α ↿ Q ↾ β, for any Q, α and β: ✱74·201 under H. -/
theorem qbothOfCdom [Reducibility S] (h : QThm S (imp H (Q ʻʻₖ β ⊂ₖ α))) :
    QThm S (imp H (Q ↾ₖ β =ₖ symLimBoth α Q β)) :=
  qsymEqRH (H := H) (qgivenLimCdom Q β) (qgivenLimBoth α Q β) fun φ θ => qimpIffTransL (qsym35_101 Q β _ _)
    (qimpIffTransR (qsyl (qimpImpTrans (qput (qsyl (QL.t3_22 _ _) (qimgHas Q (Arg.app k φ) (Arg.app l θ) β)))
      (qsyl h (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ Q ʻʻₖ β) (Arg.app k φ ∈ₖ α)) φ))) (qiffMp (QL.t4_71 _ _)))
      (qiffSymm (qiffTrans (qsym35_102 α Q β _ _) (qiffTrans (QL.t4_32 _ _ _) (QL.t4_3 _ _)))))
/-- Under H, `A = Q ↾ γ = α ↿ Q ↾ γ`, if H implies β = γ and `A = Q ↾ β = α ↿ Q ↾ β`, for any A, Q, α, β and γ. -/
theorem qchainPut [Reducibility S] {A : Sym V (.rel k l)} {β γ : Sym V (.cls l)} (e : QThm S (imp H (β =ₖ γ)))
    (h : QThm S (imp H (QF.and (A =ₖ Q ↾ₖ β) (Q ↾ₖ β =ₖ symLimBoth α Q β)))) :
    QThm S (imp H (QF.and (A =ₖ Q ↾ₖ γ) (Q ↾ₖ γ =ₖ symLimBoth α Q γ))) :=
  have l := qsyl e ((qkfunLimCdom Q).2 _ _)
  qcomp (qeqTransUnder (qsyl h (QL.t3_26 _ _)) l) (qeqTransUnder (qturnUnder l)
    (qeqTransUnder (qsyl h (QL.t3_27 _ _)) (qsyl e (qLimBothPut Q α _ _))))
end Limits

section Back
variable (Q : Sym V (.rel k l)) (κ : Sym V (.cls k)) (lam : Sym V (.cls l))
/-- `κ ↿ Q ∈ Cls → 1 . κ = Q''λ . ⊃ . λ ∩ ᗡ'Q = Q̆''κ`, for the class that ᗡ'Q is and any Q, κ and λ: ✱74·151. -/
theorem qreturnCdom [Reducibility S] : QThm S (imp (QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam))
    (lam ∩ₖ symCdomCls Q =ₖ Q̆ₖ ʻʻₖ κ)) :=
  let H := QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam)
  have eL := fun C => (qmapInterR (S := S) lam).ext (Kind.ext_eqL (Arg.isKind _) C)
  have a : QThm S (imp H (Q̆ₖ ↾ₖ κ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qmpIff (qsyl (QL.t3_26 _ _) (qconvMany (κ ↿ₖ Q)))
    (qput (QThm.mp (qsym35_51 κ Q) (qextMem _ _ _)))
  have b : QThm S (imp H (κ =ₖ Q̆ₖ̆ₖ ʻʻₖ lam)) := qeqTransUnder (QL.t3_27 _ _) (qput (qsymEqSymm (qimgConvTwice Q lam)))
  have c := qsyl (qsyl (qcomp a b) (q72_57 (qkfunConv.1 Q) κ lam)) (qiffMp ((qrelDom.is (qkfunConv.1 Q)).at (eL _)))
  qsyl c (qiffMp (QThm.mp (qsym33_2 Q) (eL _ _ _)))
/-- `Q ↾ λ ∈ 1 → Cls . λ = Q̆''κ . ⊃ . κ ∩ D'Q = Q''λ`, for the class that D'Q is and any Q, κ and λ: ✱72·57, which
    ✱74·15 repeats. -/
theorem qreturnDom [Reducibility S] : QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ κ))
    (κ ∩ₖ symDomCls Q =ₖ Q ʻʻₖ lam)) :=
  have a := qmpIff (qsyl (QL.t3_26 _ (lam =ₖ Q̆ₖ ʻʻₖ κ)) (qiffMp (q71_21 (qgivenLimCdom Q lam))))
    (qput (QThm.mp (qsym35_52 Q lam) (qextMem (S := S) _ _ _)))
  qeqTransUnder (qeqTransUnder (qput (QThm.mp (qsym33_21 Q) (qmapInterR κ _ _)))
    (qsyl (qcomp a (QL.t3_27 _ _)) (qreturnCdom Q̆ₖ lam κ))) (qput (qimgConvTwice Q lam))
/-- `Q̆''(α ∩ D'Q) = Q̆''α`, for the class that D'Q is and any Q and α: ✱37·26 for Q̆. -/
theorem qimgDomWithin [Reducibility S] (α : Sym V (.cls k)) : QThm S (Q̆ₖ ʻʻₖ (α ∩ₖ symDomCls Q) =ₖ Q̆ₖ ʻʻₖ α) :=
  qimgWithin (fun φ θ => qsym31_11 Q (Arg.app k θ) (Arg.app l φ)) (fun θ => qsym33_13 Q (Arg.app k θ)) α
end Back

section Whole
variable {H : QF V}
/-- `R ↾ β = R . ≡ . ᗡ'R ⊂ β`, for the class that ᗡ'R is, if some φ! gives R: ✱35·66. -/
theorem qlimAllIff [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)) :
    QThm S (iff (R ↾ₖ β =ₖ R) (symCdomCls R ⊂ₖ β)) :=
  have s := QThm.mp (qsym22_43 β (symCdomCls R)) (qiffMpr (QThm.mp (qsym35_64 R β) (qextSubL β _ _)))
  qiffI (qmpIff (qput s) (qsyl (qkfunCdom.2 (R ↾ₖ β) R) (qextSubL β _ _)))
    (qlimAll (qput hR) (QL.t2_08 _))
/-- Under H, if H implies ᗡ'R ⊂ D'T, then D'(R | T) = D'R, for the classes that these are and any R and T: ✱37·321. -/
theorem qdomOverAny [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
    (h : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T))) : QThm S (imp H (symDomCls (R ❘ₖ T) =ₖ symDomCls R)) :=
  qeqTransUnder (qput (qsym37_32 R T)) (qsym37_27 R h)
/-- Under H, if H implies D'T ⊂ ᗡ'R, then ᗡ'(R | T) = ᗡ'T, for the classes that these are and any R and T: ✱37·322. -/
theorem qcdomOver [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
    (h : QThm S (imp H (symDomCls T ⊂ₖ symCdomCls R))) : QThm S (imp H (symCdomCls (R ❘ₖ T) =ₖ symCdomCls T)) :=
  qeqTransUnder (qput (qsym37_32c R T)) (qeqTransUnder (qsym37_27 T̆ₖ
    (qmpIff h (qput (QThm.mp (qsym33_21 T) (qextSubL _ _ _))))) (qput (qsym33_2 T)))
/-- `α ∈ D'R_∈ . ≡ . (∃β) . α = R''β`, for any R and α: ✱37·23 for one α. -/
theorem qinDomEps [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐃ₖ ʻₖ symEps R) fun μ => α ∈ₖ μ) (symEx fun β => α =ₖ R ʻʻₖ β)) :=
  qiffTrans (qinDom (symEps R) α) (qiffTrans (qsym33_13 (symEps R) α)
    (q10_11_281 fun θ => (qrelEps R).val α ((Arg.isKind _).red_p θ)))
/-- Under H, `B'A'y = y`, if H implies E!A'y and `xAy . xAz . ⊃ . z = y`, for any A and y and for a B with
    `zBx . ≡ . xAz`. -/
theorem qbackValue [Reducibility S] {A : Sym V (.rel k l)} {B : Sym V (.rel l k)} {y : Sym V l}
    (hB : ∀ φ θ, QThm S (iff (symHolds (Arg.app l θ) B (Arg.app k φ)) (symHolds (Arg.app k φ) A (Arg.app l θ))))
    (e : QThm S (imp H (symE (A ʻₖ y)))) (u : ∀ φ θ, QThm S (imp H (imp (QF.and (symHolds (Arg.app k φ) A y)
      (symHolds (Arg.app k φ) A (Arg.app l θ))) (Arg.app l θ =ₖ y)))) :
    QThm S (imp H (symDesc (symFnVia B (fun x => x) (A ʻₖ y)) fun u => u =ₖ y)) :=
  have g := qsyl e (qfnGiven A y)
  qmprIff (qreflUnder g) (qdescPutUnder (Kind.ext_eqL (Arg.isKind l) y) g fun θ =>
    qimpIffTrans (qsyl e ((Arg.isKind k).d30_33 fun x => symHolds (Arg.app l θ) B x))
      (qimpIffTransL (q10_11_281 fun φ => qandCongrR _ (hB φ θ)) (qiffUnder
        (qsyl (q10_11_21 fun φ => u φ θ) (qiffMp (q10_23 _ _)))
        (QThm.mp (qsyl (qandMono (qsyl e (Arg.isKind k).exOf) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _)
            (qexR fun φ => qsyl (qcomp (QL.t3_27 _ _) (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _)
              (qextHoldsR A (Arg.app k φ) (Arg.app l θ) y)))) (q10_24 (fun φ => QF.and
              (symHolds (Arg.app k φ) A y) (symHolds (Arg.app k φ) A (Arg.app l θ))) φ)))) (QL.t3_3 _ _ _)))))
/-- `S ↾ S̆''β ∈ Cls → 1 . β ⊂ D'S . ⊃ . (S̆''β) ↿ S̆ ∈ 1 → Cls . β ⊂ ᗡ'S̆`, for any S and β. -/
theorem qlimHypConv [Reducibility S] (T : Sym V (.rel k l)) (β : Sym V (.cls k)) : QThm S (imp
    (QF.and (T ↾ₖ (T̆ₖ ʻʻₖ β) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ T) fun γ => β ⊂ₖ γ))
    (QF.and ((T̆ₖ ʻʻₖ β) ↿ₖ T̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T̆ₖ) fun γ => β ⊂ₖ γ))) :=
  qandMono (qmpIff (qconvMany (T ↾ₖ (T̆ₖ ʻʻₖ β))) (qput (QThm.mp (qsym35_52 T (T̆ₖ ʻʻₖ β)) (qextMem _ _ _))))
    (qcdomPut (qput (qkfunConv.1 T)) (qextSubR β) (qsubDom T β))
end Whole
end PM
