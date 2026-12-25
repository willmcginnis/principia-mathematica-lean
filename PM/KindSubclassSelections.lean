import PM.KindProductSteps
/-!
  Steps for classes of referents and selections from sub-classes in ✱85.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l : Arg} {H : QF V}

/-- If Q ↾ λ ∈ Cls → 1, then ∈ ↾ Q⃗''λ ∈ Cls → 1. -/
theorem qrefMany [Reducibility S] (Q : Sym V (.rel k l)) (lam : Sym V (.cls l)) :
    QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (ϵₖ ↾ₖ (Q⃗ₖ ʻʻₖ lam) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qmanyMake (qgivenLimCdom _ _) fun φ θ χ =>
    let x := Arg.app k φ
    let A := Arg.app (.cls k) θ
    let B := Arg.app (.cls k) χ
    let T := ϵₖ ↾ₖ (Q⃗ₖ ʻʻₖ lam)
    let U := QF.and (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (symHolds x T A) (symHolds x T B))
    have a : QThm S (imp U (symHolds x T A)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have b : QThm S (imp U (symHolds x T B)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    qexOut (qsyl (qlimR a) (qiffMp ((qrelReferents Q).mem A lam))) fun ψ =>
    qexOut (qweak (qsyl (qlimR b) (qiffMp ((qrelReferents Q).mem B lam)))) fun ω =>
      let y := Arg.app l ψ
      let z := Arg.app l ω
      let W := QF.and (QF.and U (QF.and (y ∈ₖ lam) (A =ₖ symRefCls Q y)))
        (QF.and (z ∈ₖ lam) (B =ₖ symRefCls Q z))
      have u : QThm S (imp W (QF.and (y ∈ₖ lam) (A =ₖ symRefCls Q y))) := qweak (QL.t3_27 _ _)
      have w : QThm S (imp W (QF.and (z ∈ₖ lam) (B =ₖ symRefCls Q z))) := QL.t3_27 _ _
      have ea := qsyl u (QL.t3_27 _ _)
      have eb := qsyl w (QL.t3_27 _ _)
      have r := qeqTake ea (qweak (qweak (qsyl (qlimL a) (qiffMp (q62_1 _ _)))))
      have s := qeqTake eb (qweak (qweak (qsyl (qlimL b) (qiffMp (q62_1 _ _)))))
      have e := qmanyOut (qweak (qweak (QL.t3_26 _ _)))
        (qlimIn (qsyl r (qiffMp (qmemReferents _ _ _))) (qsyl u (QL.t3_26 _ _)))
        (qlimIn (qsyl s (qiffMp (qmemReferents _ _ _))) (qsyl w (QL.t3_26 _ _)))
      qeqTransUnder ea (qeqTransUnder (qsyl e ((qkfunReferents Q).2 _ _)) (qturnUnder eb))

/-- If a predicative function gives κ, then κ = ∈⃗''κ. -/
theorem qmembersImage [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (κ =ₖ ϵₖ⃗ₖ ʻʻₖ κ) :=
  qsymEqI hκ ((qkfunImg _).1 _) fun φ =>
    let A := Arg.app (.cls k) φ
    have g := (Arg.isKind (S := S) (.cls k)).red_p φ
    qiffI (qsyl (qcomp (QL.t2_08 _) (qput (QThm.mp (QThm.mp (qmembersSelf g) (qiffMp (qsym13_16 _ _)))
      (qiffMpr ((qrelReferents ϵₖ).val A g))))) (qimgHas _ _ _ _))
      (qexOut (qiffMp ((qrelReferents ϵₖ).mem A κ)) fun θ =>
        qextPut (G := fun X => X ∈ₖ κ) (qextMem κ) (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qput (qmembersSelf ((Arg.isKind _).red_p θ)))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))

/-- If H implies E!R'y and xRy, then G(R'y) is Gx under H for an extensional G. -/
theorem qvalueAtH [Reducibility S] {R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (e : QThm S (imp H (symE (R ʻₖ y)))) (r : QThm S (imp H (symHolds x R y)))
    {G : Sym V k → QF V} (g : Kind.Ext S (Arg.el k) G) :
    QThm S (imp H (iff (symDesc (R ʻₖ y) G) (G x))) :=
  qsyl (qmprIff r (qsyl e (qsym30_4 (qextHoldsL R y) (qholdsLeft x R y)))) (qdescWhere _ g x)

/-- If H implies κ ↿ T ∈ Cls → 1, δ ∈ κ and δTβ, then G{(R | T̆)'δ} is G(R'β) under H for any R and G. -/
theorem qbackProdAt [Reducibility S] {κ : Sym V (.cls k)} {T : Sym V (.rel k l)} {δ : Sym V k} {β : Sym V l}
    (u : QThm S (imp H (κ ↿ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (d : QThm S (imp H (δ ∈ₖ κ))) (t : QThm S (imp H (symHolds δ T β)))
    (R : Sym V (.rel j l)) (G : Sym V j → QF V) :
    QThm S (imp H (iff (symDesc ((R ❘ₖ T̆ₖ) ʻₖ δ) G) (symDesc (R ʻₖ β) G))) :=
  qdescCongrUnder G fun φ => qiffIn
    (qprodOut (QL.t3_27 _ _) fun θ =>
      let x := Arg.app j φ
      let y := Arg.app l θ
      have a := QL.t3_27 (S := S) (QF.and H (symHolds x (R ❘ₖ T̆ₖ) δ)) (QF.and (symHolds x R y) (symHolds y T̆ₖ δ))
      have e := qmanyOut (qweak (qweak u))
        (qsyl (qcomp (qweak (qweak d)) (qconvOut (qsyl a (QL.t3_27 _ _)))) (qiffMpr (qsym35_1 _ _ _ _)))
        (qweak (qweak (qsyl (qcomp d t) (qiffMpr (qsym35_1 _ _ _ _)))))
      qextGet (G := fun z => symHolds x R z) (qextHoldsR R x) e (qsyl a (QL.t3_26 _ _)))
    (qprodIn (QL.t3_27 _ _) (qweak (qconvIn t)))

/-- If H implies (T''λ) ↿ T ∈ Cls → 1 and λ ⊂ ᗡ'T for the class, then (R | T̆)''T''λ = R''λ under H for any R. -/
theorem qbackProdImage [Reducibility S] {T : Sym V (.rel k l)} {lam : Sym V (.cls l)}
    (u : QThm S (imp H ((T ʻʻₖ lam) ↿ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (s : QThm S (imp H (lam ⊂ₖ symCdomCls T)))
    (R : Sym V (.rel j l)) : QThm S (imp H ((R ❘ₖ T̆ₖ) ʻʻₖ T ʻʻₖ lam =ₖ R ʻʻₖ lam)) :=
  have e := qsyl (qcomp u (qeqSelf (qput ((qkfunImg T).1 lam)))) (qreturnCdom T _ lam)
  have a : QThm S (imp H (lam ⊂ₖ lam ∩ₖ symCdomCls T)) := q10_11_21 fun _ =>
    qded (qmeetIn (QL.t3_27 _ _) (qsubTake (qweak s) (QL.t3_27 _ _)))
  have b := qmpIff (qcomp (qput (QThm.mp (qsym22_43 lam (symCdomCls T)) (qsym37_2 R _ _)))
    (qsyl a (qsym37_2 R _ _))) (qsym22_41 (qput ((qkfunImg _).1 _)) (qput ((qkfunImg _).1 _)))
  qeqTransUnder (qput (qsym37_33 _ _ _)) (qeqTransUnder (qsyl (qturnUnder e) (qmapImg R _ _)) b)

/-- If H implies R ⪽ ∈, s'ᗡ''T'β ⊂ β, γTβ, PRγ and xPy, then H implies y ∈ β. -/
theorem qrelMemberArg [Reducibility S] {T : Sym V (.rel (.cls (.rel j k)) (.cls k))}
    {R : Sym V (.rel (.rel j k) (.cls (.rel j k)))} {β : Sym V (.cls k)} {γ : Sym V (.cls (.rel j k))}
    {P : Sym V (.rel j k)} {x : Sym V j} {y : Sym V k} (r : QThm S (imp H (R ⪽ₖ ϵₖ)))
    (s : QThm S (imp H (symDesc (T ʻₖ β) fun δ => sʻᗡₖ ʻʻₖ δ ⊂ₖ β))) (t : QThm S (imp H (symHolds γ T β)))
    (p : QThm S (imp H (symHolds P R γ))) (a : QThm S (imp H (symHolds x P y))) :
    QThm S (imp H (y ∈ₖ β)) :=
  have b := qmpIff s (qvalueAtH (qsyl s (Kind.descE _)) t ((qmapImg ᗡₖ).ext (qmapSum.ext (qextSubL β))))
  have c := qsyl (qsyl (qrSubTake r p) (qiffMp (q62_1 _ _))) (q41_13 γ P)
  qsubTake b (qeqTake (qput (qcdomRSum γ)) (qcdomHas (qrSubTake c a)))
end PM
