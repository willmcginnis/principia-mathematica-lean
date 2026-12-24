import PM.KindRelations
/-!
  ✱40: products and sums of classes of classes (1910 print, pp. 319–330; summary pp. 319–320, numbered items pp.
  320–330). The print has 65 numbered items: the definitions ✱40·01 and ✱40·02 (p. 320) and 63 propositions, ✱40·1 to
  ✱40·81. All 63 are proved here.

    ✱40·01   p'κ = x̂(α ∈ κ . ⊃_α . x ∈ α)        Df   (`QF.symProduct κ`, `pʻκ`)
    ✱40·02   s'κ = x̂{(∃α) . α ∈ κ . x ∈ α}       Df   (`QF.symSum κ`, `sʻκ`)
  "It is required for the significance of p'κ and s'κ that κ should be a class of classes" (p. 319). Each is a macro,
  as in the earlier files.

  Kinds of argument. The members of κ are classes of things of any kind (`Arg`, PM/Star38.lean): p'κ and s'κ take a
  class of classes of terms, of classes, of relations and so on. ✱42 applies ✱40 to a class of classes of classes and to
  relations between relations. R relates things of any two kinds; where PM needs R''α to be a class of classes
  (✱40·3 to ✱40·33, p. 324; ✱40·4 to ✱40·451), R relates classes to something. R and R̆, or R⃗ and R⃖, on one class ask
  for a relation of things of one kind (✱40·61, ·62, ·65, ·68, ·681, ·69), as do C'R and R̆''α ⊂ α (✱40·56, ·57, ·8,
  ·81). The propositions of ✱22, ✱24, ✱32, ✱33 and ✱37 that PM cites are used as their analogues for any kinds, from
  PM/KindCalculus.lean, PM/KindRelations.lean and PM/Star38.lean; for terms the analogue is the proposition cited, with
  a class in place of D'R, ᗡ'R or C'R. Signs with a k, ∈ₖ, ⊂ₖ, =ₖ, ʻʻₖ and so on, are PM's signs for things of any kind.
  For classes of terms the definitions are written out in the notation of the earlier files in `check_star40_01`.

  Conditions that PM does not print. Three of the 63 have one.
  - ✱40·1: some φ! gives x (`symGiven x`). It is a theorem for terms, for classes of terms and for relations between
    terms (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`), and for the classes of classes of terms and of relations
    between terms that `ClsExpr` and `RelExpr` build (`Arg.given_clsExpr`, `Arg.given_relExpr`). For any other class it
    holds when its defining function is extensional (`Arg.given_of_ext`), which PM treats as automatic (✱20·11, p.
    200), and for any other relation when it is extensional in both terms (`qgivenRel`). It is for the implication from
    right to left: when κ = Λ, x ∈ p'κ says that x is so given (`check_star40_1_given_needed`).
  - ✱40·62: some φ! gives R, a theorem for relations between terms, and for any relation that is extensional in both
    terms (`qgivenRel`). C'R is (ιγ)(γCR), and a proposition about it asserts that R is so given
    (`check_star40_62_given_needed`). ✱40·63, ·64, ·65 and ·69 have D'R, ᗡ'R or C'R too, and need no premise: there
    each member that has the description asserts as much, or the other gives it.
  - ✱40·7: `Double`, the condition on ♀ of ✱38, of which PM prints one part, (x, y) . E!(x ♀ y) (p. 311). The printed
    part is not needed for ✱40·7: the proposition was also proved, outside this file, from the other two parts alone,
    that x ♀ y respects the identity of x and of y. ✱40·71 needs nothing of ♀.

  Each of the three is not a theorem for every Lean function without its condition (the counter-models at the end). In
  the other 60, and for the other letters of these, κ, λ, α, β, R, P, Q, S and x may be any Lean functions that stand
  for symbols of their kinds.

  Scope, as in PM/Star33.lean and PM/Star37.lean: the smallest printed proposition a description occurs in, and of
  several the one written first has the larger scope. So in x ∈ R'y, R'y ⊂ α and R'y ⊂ S'y the descriptions have that
  proposition as their scope, and in ✱40·63 to ✱40·65 and ✱40·69 D'R, ᗡ'R and C'R have the ∃! as theirs. A chain of
  identities or equivalences is the product of its links (✱40·42, ·57, ·67, ·71).

  Statements and Dem. lines were read from the page images of a scan of the 1910 print (pp. 319–330) and compared with
  the Gutenberg #78050 transcription, and the print is followed, but for one sign: ✱40·18 is printed with ≡ between two
  classes, and Whitehead and Russell's "Additional Errata to Volume I" (Vol II) correct it to =. In statements the
  transcription has "⊢ : = V" for "⊢ : V" in ✱40·221, no s in the conclusion of ✱40·24, a Latin a for the α under the
  circumflex in ✱40·25, a bar for the sign of the converse in ✱40·52 and ✱40·61, an arrow over the P of C'P and twice →
  for ← in ✱40·69, no y in the last member of ✱40·71, :: for : in ✱40·22, and too few dots in ✱40·41 to ✱40·451,
  ✱40·66, ✱40·67 and ✱40·81. In the print's Dem.s:
  - ✱40·27, fourth line: "✱40·1" stands for ✱40·11 (p. 324). The published lists do not have it.
  - ✱40·69: the arrow is → for ← in line (1), at the last P, and in line (2), at both (p. 329). The "Additional Errata"
    correct them.

  What each proof has in common with PM's Dem. or hint, and where it departs, is in its docstring.
  `data/star40_ledger.json` records, per proposition, which cited propositions are used, which are not and what stands
  in their place, and which further ones the proof uses. In the Dem.s x, α and γ are real letters that are then made
  apparent (✱10·11·21); here they are first letters that some φ! gives, and a real letter of the statement is had
  from these by `qofMem`. Steps done silently are those of PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q40_1` is ✱40·1, and so on. PM's λ is `l`, and PM's relation S is `T`, `S` being the system of rules.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱40·01 `p'κ = x̂(α ∈ κ . ⊃_α . x ∈ α)` Df: the product of κ, "the common part of all the members of κ" (p. 317). -/
@[reducible] def symProduct (κ : Sym V (.cls (.cls k))) : Sym V (.cls k) := fun x =>
  symAll fun α => imp (symMem α κ) (symMem x α)
/-- ✱40·02 `s'κ = x̂{(∃α) . α ∈ κ . x ∈ α}` Df: the sum of κ (p. 320). -/
@[reducible] def symSum (κ : Sym V (.cls (.cls k))) : Sym V (.cls k) := fun x =>
  symEx fun α => QF.and (symMem α κ) (symMem x α)
end QF

/-- `pʻκ` (✱40·01) -/
scoped prefix:80 "pʻ" => QF.symProduct
/-- `sʻκ` (✱40·02) -/
scoped prefix:80 "sʻ" => QF.symSum

variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- p'κ is extensional, -/
theorem qextProduct [Reducibility S] (κ : Sym V (.cls (.cls k))) : Kind.Ext S (Arg.el k) (pʻκ) :=
  Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextMem (Arg.app (.cls k) θ))
/-- and s'κ. -/
theorem qextSum [Reducibility S] (κ : Sym V (.cls (.cls k))) : Kind.Ext S (Arg.el k) (sʻκ) :=
  Kind.ext_ex fun θ => Kind.ext_and (Kind.ext_const _) (qextMem (Arg.app (.cls k) θ))
/-- So predicative functions give them, whatever κ is. -/
theorem qgivenProduct [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (symGiven (pʻκ)) :=
  Arg.given_of_ext (qextProduct κ)
/-- s'κ -/
theorem qgivenSum [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (symGiven (sʻκ)) :=
  Arg.given_of_ext (qextSum κ)
/-- X = Y and Y = Z give X = Z. -/
theorem qsymEqTrans [Reducibility S] {X Y Z : Sym V k} (h1 : QThm S (X =ₖ Y)) (h2 : QThm S (Y =ₖ Z)) :
    QThm S (X =ₖ Z) := QThm.mp (qandI h1 h2) ((Arg.isKind k).trans X Y Z)
/-- X = Y gives Y = X. -/
theorem qsymEqSymm [Reducibility S] {X Y : Sym V k} (h : QThm S (X =ₖ Y)) : QThm S (Y =ₖ X) :=
  QThm.mp h ((Arg.isKind k).symm X Y)
/-- "⊃ ⊢ . Prop" for ψ = X̂(χX), from X ∈ ψ . ≡ . χX under a hypothesis. -/
theorem qsymEqMemH [Reducibility S] {H : QF V} {ψ χ : Sym V (.cls k)} (hψ : Kind.Ext S (Arg.el k) ψ)
    (h : ∀ φ, QThm S (imp H (iff (Arg.app k φ ∈ₖ ψ) (χ (Arg.app k φ))))) : QThm S (imp H (ψ =ₖ χ)) :=
  (Arg.isCls k).eqH (Arg.isKind k) hψ fun φ =>
    qimpIffTransL (qiffSymm (qsym20_3 hψ ((Arg.isKind k).red_p φ))) (h φ)

/-- (∃x) : p . ⊃ . φx : ⊃ : p . ⊃ . (∃x) . φx. This half of ✱10·37 needs no y. -/
theorem qexImpOut {τ : Ty} (p : QF V) (φ : V τ → QF V) : QThm S (imp (ex fun x => imp p (φ x)) (imp p (ex φ))) :=
  QThm.mp (q10_11 fun x => QThm.mp (q10_24 φ x) (QL.t2_05 _ _ _)) (qiffMp (q10_23 _ _))
/-- p ⊃ r and q ⊃ s give p . q . ⊃ . r . s (✱3·47). -/
theorem qandMono {p q r s : QF V} (h1 : QThm S (imp p r)) (h2 : QThm S (imp q s)) :
    QThm S (imp (QF.and p q) (QF.and r s)) := QThm.mp (qandI h1 h2) (QL.t3_47 _ _ _ _)
/-- From p . Bx . ⊃ . C for every x, p . (∃x) . Bx . ⊃ . C. -/
theorem qexR {τ : Ty} {p C : QF V} {B : V τ → QF V} (h : ∀ x, QThm S (imp (QF.and p (B x)) C)) :
    QThm S (imp (QF.and p (ex B)) C) := qsyl (qiffMpr (q10_35 _ _)) (QThm.mp (q10_11 h) (qiffMp (q10_23 _ _)))
/-- `(∃x) : (∃y) . Cy . Gxy : Fx : ≡ : (∃y) : Cy : (∃x) . Gxy . Fx` (✱11·6). -/
theorem qexThrough {σ τ : Ty} (C : V τ → QF V) (G : V σ → V τ → QF V) (F : V σ → QF V) :
    QThm S (iff (ex fun x => QF.and (ex fun y => QF.and (C y) (G x y)) (F x))
      (ex fun y => QF.and (C y) (ex fun x => QF.and (G x y) (F x)))) :=
  qiffTrans (q10_11_281 fun _ => qandCongrL _ (q10_11_281 fun _ => QL.t4_3 _ _))
    (qiffTrans (q11_6 G C F) (q10_11_281 fun _ => QL.t4_3 _ _))

/-- (∃X) . X = Y . GX . ≡ . GY, for an extensional G and a Y that a predicative function gives (✱13·195). -/
theorem qexAt [Reducibility S] {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) {Y : Sym V k}
    (hY : QThm S (symGiven Y)) : QThm S (iff (symEx fun X => QF.and (X =ₖ Y) (G X)) (G Y)) :=
  qiffTrans (q10_11_281 fun _ => qandCongrL _ (qiffI ((Arg.isKind k).symm _ _) ((Arg.isKind k).symm _ _)))
    (Kind.ex54 hG hY)

/-! ### descriptions of things of any kind, for ✱40·4 to ✱40·45 -/
section Descriptions
variable {Φ Ψ Χ : Sym V k → QF V} {G G' : Sym V k → QF V}
/-- ✱14·205: `G(ιX)(ΦX) . ≡ . (∃X) . X = (ιX)(ΦX) . GX`, for an extensional G. -/
theorem qsym14_205 [Reducibility S] (Φ : Sym V k → QF V) (hG : Kind.Ext S (Arg.el k) G) :
    QThm S (iff (symDesc Φ G) (symEx fun X => QF.and (symDesc Φ fun Y => X =ₖ Y) (G X))) :=
  qiffSymm (qiffTrans (qexThrough _ (fun χ θ => symEq (Arg.app k χ) (Arg.app k θ)) fun χ => G (Arg.app k χ))
    (q10_11_281 fun θ => qandCongrR _ (qexAt hG ((Arg.isKind k).red_p θ))))
/-- `E!(ιX)(ΦX) . ⊃ :. X = (ιX)(ΦX) . ⊃_X . GX : ≡ . G(ιX)(ΦX)`, for an extensional G (✱13·191). -/
theorem qdescAll [Reducibility S] (Φ : Sym V k → QF V) (hG : Kind.Ext S (Arg.el k) G) :
    QThm S (imp (symE Φ) (iff (symAll fun X => imp (symDesc Φ fun Y => X =ₖ Y) (G X)) (symDesc Φ G))) :=
  QThm.mp (q10_11 fun θ => qimpIffTrans (Kind.qimpAll fun χ =>
      qsyl ((Arg.isKind k).descUnder (Kind.ext_eqR (Arg.isKind k) (Arg.app k χ)) θ) (QL.t4_84 _ _ _))
    (qimpIffTransL ((Arg.isKind k).s191 hG ((Arg.isKind k).red_p θ)) (qimpIffSymm ((Arg.isKind k).descUnder hG θ))))
    (qiffMp (q10_23 _ _))
/-- What GX implies for every X under P, G(ιX)(ΦX) implies for (ιX)(ΦX) under P. -/
theorem qdescMonoH {P : QF V} (Φ : Sym V k → QF V)
    (h : ∀ φ, QThm S (imp P (imp (G (Arg.app k φ)) (G' (Arg.app k φ))))) :
    QThm S (imp P (imp (symDesc Φ G) (symDesc Φ G'))) :=
  qsyl (q10_11_21 fun θ => qsyl (h θ) (qsyl (QThm.mp (QL.t2_08 _) (QL.t3_2 _ _)) (QL.t3_47 _ _ _ _))) (q10_28 _ _)
/-- The same with no P. -/
theorem qdescMono (Φ : Sym V k → QF V) (h : ∀ φ, QThm S (imp (G (Arg.app k φ)) (G' (Arg.app k φ)))) :
    QThm S (imp (symDesc Φ G) (symDesc Φ G')) :=
  q10_11_28 fun θ => QThm.mp (qandI (QL.t2_08 _) (h θ)) (QL.t3_47 _ _ _ _)
/-- What GX implies for every X, G(ιX)(ΦX) implies. -/
theorem qdescOut {C : QF V} (Φ : Sym V k → QF V) (h : ∀ φ, QThm S (imp (G (Arg.app k φ)) C)) :
    QThm S (imp (symDesc Φ G) C) := QThm.mp (q10_11 fun θ => qsyl (QL.t3_27 _ _) (h θ)) (qiffMp (q10_23 _ _))
/-- Two propositions about (ιX)(ΦX) are one about it, the second being extensional. -/
theorem qdescJoin [Reducibility S] (Φ : Sym V k → QF V) (G : Sym V k → QF V) (hG : Kind.Ext S (Arg.el k) G') :
    QThm S (imp (QF.and (symDesc Φ G) (symDesc Φ G')) (symDesc Φ fun X => QF.and (G X) (G' X))) :=
  QThm.mp (QThm.mp (q10_11 fun θ => QThm.mp
      (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
          (qimpMpH (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
            (qsyl ((Arg.isKind k).descUnder hG θ) (QL.t3_26 _ _))))))
        (q10_24 (fun θ => QF.and (.all fun χ => iff (Φ (Arg.app k χ)) (symEq (Arg.app k χ) (Arg.app k θ)))
          (QF.and (G (Arg.app k θ)) (G' (Arg.app k θ)))) θ)) (QL.t3_3 _ _ _)) (qiffMp (q10_23 _ _))) (QL.t3_31 _ _ _)
/-- A proposition about (ιX)(ΦX) and (ιY)(ΨY) asserts E!(ιY)(ΨY) (✱14·21). -/
theorem qdescE2 (Φ Ψ : Sym V k → QF V) (F : Sym V k → Sym V k → QF V) :
    QThm S (imp (symDesc Φ fun X => symDesc Ψ (F X)) (symE Ψ)) := qdescOut Φ fun _ => Kind.descE _
end Descriptions

section ClassDescriptions
variable {Φ Ψ Χ : Sym V (.cls k) → QF V}
/-- (ια)(Φα) ⊂ (ιβ)(Ψβ) . (ιβ)(Ψβ) ⊂ γ . ⊃ . (ια)(Φα) ⊂ γ (✱22·44) -/
theorem qdescSubTrans [Reducibility S] (Φ Ψ : Sym V (.cls k) → QF V) (γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc Φ fun α => symDesc Ψ fun β => α ⊂ₖ β) (symDesc Ψ fun β => β ⊂ₖ γ))
      (symDesc Φ fun α => α ⊂ₖ γ)) :=
  QThm.mp (QThm.mp (qdescMonoH Φ fun θ => QThm.mp (QThm.mp (qsyl
      (qdescJoin Ψ (fun β => Arg.app (.cls k) θ ⊂ₖ β) (qextSubL γ)) (qdescOut Ψ fun _ => qsym22_44 _ _ _))
    (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)
/-- (ια)(Φα) ⊂ (ιβ)(Ψβ) . γ ⊂ (ια)(Φα) . ⊃ . γ ⊂ (ιβ)(Ψβ) (✱22·44) -/
theorem qdescSubTransL [Reducibility S] (Φ Ψ : Sym V (.cls k) → QF V) (γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc Φ fun α => symDesc Ψ fun β => α ⊂ₖ β) (symDesc Φ fun α => γ ⊂ₖ α))
      (symDesc Ψ fun β => γ ⊂ₖ β)) :=
  qsyl (qdescJoin Φ _ (qextSubR γ)) (qdescOut Φ fun _ => qsyl (QL.t3_22 _ _)
    (QThm.mp (qdescMonoH Ψ fun _ => QThm.mp (qsym22_44 _ _ _) (QL.t3_3 _ _ _)) (QL.t3_31 _ _ _)))
/-- `(ιρ)(Φρ) = (ιπ)(Ψπ) ∪ (ισ)(Χσ)` asserts that each of the three exists (✱14·21). -/
theorem qdescUnionE (Φ Ψ Χ : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc Φ fun ρ => symDesc Ψ fun π => symDesc Χ fun σ => ρ =ₖ π ∪ₖ σ)
      (QF.and (symE Φ) (QF.and (symE Ψ) (symE Χ)))) :=
  qcomp (Kind.descE _) (qcomp (qdescE2 Φ Ψ _) (qdescOut Φ fun _ => qdescE2 Ψ Χ _))
/-- From it, `X ∈ (ιρ)(Φρ) . ≡ : X ∈ (ιπ)(Ψπ) . ∨ . X ∈ (ισ)(Χσ)` (✱22·34). -/
theorem qdescUnionMem [Reducibility S] (Φ Ψ Χ : Sym V (.cls k) → QF V) (X : Sym V k) :
    QThm S (imp (symDesc Φ fun ρ => symDesc Ψ fun π => symDesc Χ fun σ => ρ =ₖ π ∪ₖ σ)
      (iff (symDesc Φ fun ρ => X ∈ₖ ρ) (.or (symDesc Ψ fun π => X ∈ₖ π) (symDesc Χ fun σ => X ∈ₖ σ)))) :=
  have hK := Arg.isKind (S := S) (.cls k)
  have hX := qextMemCls (S := S) X
  QThm.mp (q10_11 fun θ => qexR fun η => qsyl (qiffMpr (QL.t4_32 _ _ _)) (qexR fun ζ =>
      have dP := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (hK.descUnder (Φ := Φ) hX θ))
      have dQ := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (hK.descUnder (Φ := Ψ) hX η))
      have dR := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (hK.descUnder (Φ := Χ) hX ζ))
      qimpIffTrans dP (qimpIffTrans (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (hX _ _))
        (qimpIffTransL (qsym22_34 (Arg.app (.cls k) η) (Arg.app (.cls k) ζ) X)
          (qimpIffSymm (qsyl (qcomp dQ dR) (QL.t4_39 _ _ _ _)))))))
    (qiffMp (q10_23 _ _))
end ClassDescriptions

/-! ## ✱40·1 to ✱40·19 -/

/-- ✱40·1 `⊢ :. x ∈ p'κ . ≡ : α ∈ κ . ⊃_α . x ∈ α` [✱20·3 . (✱40·01)], with ✱20·3 for things of any kind. x has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star40_1_without_given`). The premise is for the
    implication from right to left; the other holds for any x (`check_star40_1_half`). -/
theorem q40_1 [Reducibility S] (κ : Sym V (.cls (.cls k))) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (x ∈ₖ pʻκ) (symAll fun α => imp (α ∈ₖ κ) (x ∈ₖ α))) := qsym20_3 (qextProduct κ) hx

/-- ✱40·1 at an x that φ! gives. -/
theorem qproductAt [Reducibility S] (κ : Sym V (.cls (.cls k))) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ pʻκ) (symAll fun α => imp (α ∈ₖ κ) (Arg.app k φ ∈ₖ α))) :=
  q40_1 κ ((Arg.isKind k).red_p φ)

/-- ✱40·11 `⊢ : x ∈ s'κ . ≡ . (∃α) . α ∈ κ . x ∈ α` [✱20·3 . (✱40·02)], as ✱40·1. x may be any Lean function, since
    x ∈ α asserts that some φ! gives it. -/
theorem q40_11 [Reducibility S] (κ : Sym V (.cls (.cls k))) (x : Sym V k) :
    QThm S (iff (x ∈ₖ sʻκ) (symEx fun α => QF.and (α ∈ₖ κ) (x ∈ₖ α))) :=
  qsymMem (qextSum κ) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qmemGiven x _)) (qiffMp (q10_23 _ _)))

/-- ✱40·12 `⊢ : α ∈ κ . ⊃ . p'κ ⊂ α`. PM's Dem., line by line, for an α that some φ! gives. For any other α the
    proposition follows, since α ∈ κ asserts that one gives it (`qofMem`). -/
theorem q40_12 [Reducibility S] (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ κ) (pʻκ ⊂ₖ α)) :=
  qofMem (qextSubR (pʻκ)) κ (fun θ => q10_11_21 fun φ =>                            -- (1).✱10·11·21.✱22·1
    have h : QThm S (imp (Arg.app k φ ∈ₖ pʻκ) (imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ))) :=
      qsyl (qiffMp (qproductAt κ φ)) (q10_1 _ θ)                                  -- ✱40·1.✱10·1
    QThm.mp h (QL.t2_04 _ _ _)) α                                                 -- [Comm] (1)

/-- ✱40·13 `⊢ : α ∈ κ . ⊃ . α ⊂ s'κ`. PM's Dem., line by line, for an α that some φ! gives, and for any other as in
    ✱40·12. -/
theorem q40_13 [Reducibility S] (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ κ) (α ⊂ₖ sʻκ)) :=
  qofMem (qextSubL (sʻκ)) κ (fun θ => q10_11_21 fun φ =>                            -- (1).✱10·11·21.✱22·1
    have h : QThm S (imp (QF.and (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ)) (Arg.app k φ ∈ₖ sʻκ)) :=
      qsyl (q10_24 (fun θ => QF.and (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ)) θ)
        (qiffMpr (q40_11 κ (Arg.app k φ)))                                        -- ✱40·11.✱10·24
    QThm.mp h (QL.t3_3 _ _ _)) α                                                  -- [Exp] (1)

/-- ✱40·14 `⊢ : α ∈ κ . x ∈ p'κ . ⊃ . x ∈ α` [✱40·12 . Imp]. p'κ ⊂ α is about an apparent x, and ✱22·46 takes it to
    the real x. -/
theorem q40_14 [Reducibility S] (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (imp (QF.and (α ∈ₖ κ) (x ∈ₖ pʻκ)) (x ∈ₖ α)) :=
  qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q40_12 κ α))) (qsym22_46 (pʻκ) α x)

/-- ✱40·141 `⊢ : α ∈ κ . x ∈ α . ⊃ . x ∈ s'κ` [✱40·11 . ✱10·24]. The two steps of the hint, for an α that some φ!
    gives, and for any other as in ✱40·12. -/
theorem q40_141 [Reducibility S] (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (imp (QF.and (α ∈ₖ κ) (x ∈ₖ α)) (x ∈ₖ sʻκ)) :=
  QThm.mp (qofMem (G := fun α => imp (x ∈ₖ α) (x ∈ₖ sʻκ)) (Kind.ext_imp (qextMemCls x) (Kind.ext_const _)) κ
    (fun θ => QThm.mp (qsyl (q10_24 (fun θ => QF.and (Arg.app (.cls k) θ ∈ₖ κ) (x ∈ₖ Arg.app (.cls k) θ)) θ)
      (qiffMpr (q40_11 κ x))) (QL.t3_3 _ _ _)) α) (QL.t3_31 _ _ _)

/-- ✱40·15 `⊢ :. β ⊂ p'κ . ≡ : γ ∈ κ . ⊃_γ . β ⊂ γ`. PM's Dem., line by line. ✱22·1 is the definition of ⊂. -/
theorem q40_15 [Reducibility S] (κ : Sym V (.cls (.cls k))) (β : Sym V (.cls k)) :
    QThm S (iff (β ⊂ₖ pʻκ) (symAll fun γ => imp (γ ∈ₖ κ) (β ⊂ₖ γ))) :=
  calc (β ⊂ₖ pʻκ)
      ≡ symAll (fun x => imp (x ∈ₖ β) (symAll fun γ => imp (γ ∈ₖ κ) (x ∈ₖ γ))) :=
        q10_11_271 fun φ => QThm.mp (qproductAt κ φ) (QL.t4_85 _ _ _)              -- ✱40·1
    _ ≡ symAll (fun x => symAll fun γ => imp (QF.and (x ∈ₖ β) (γ ∈ₖ κ)) (x ∈ₖ γ)) := qiffSymm (q11_62 _ _ _)
                                                                                  -- [✱11·62]
    _ ≡ symAll (fun x => symAll fun γ => imp (QF.and (γ ∈ₖ κ) (x ∈ₖ β)) (x ∈ₖ γ)) :=
        QThm.mp (q11_11 fun _ _ => QThm.mp (QL.t4_3 _ _) (QL.t4_84 _ _ _)) (q11_33 _ _)  -- [✱4·3·84.✱11·33]
    _ ≡ symAll (fun γ => imp (γ ∈ₖ κ) (symAll fun x => imp (x ∈ₖ β) (x ∈ₖ γ))) :=
        qiffTrans (q11_2 _) (q11_62 _ _ _)                                        -- [✱11·2·62]

/-- ✱40·151 `⊢ :. s'κ ⊂ β . ≡ : γ ∈ κ . ⊃_γ . γ ⊂ β`. PM's Dem., line by line; the order (γ, x) of the third line is
    had by ✱11·2. -/
theorem q40_151 [Reducibility S] (κ : Sym V (.cls (.cls k))) (β : Sym V (.cls k)) :
    QThm S (iff (sʻκ ⊂ₖ β) (symAll fun γ => imp (γ ∈ₖ κ) (γ ⊂ₖ β))) :=
  calc (sʻκ ⊂ₖ β)
      ≡ symAll (fun x => imp (symEx fun γ => QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (x ∈ₖ β)) :=
        q10_11_271 fun φ => QThm.mp (q40_11 κ (Arg.app k φ)) (QL.t4_84 _ _ _)       -- ✱40·11
    _ ≡ symAll (fun γ => symAll fun x => imp (QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (x ∈ₖ β)) :=
        qiffTrans (q10_11_271 fun _ => qiffSymm (q10_23 _ _)) (q11_2 _)           -- [✱10·23]
    _ ≡ symAll (fun γ => imp (γ ∈ₖ κ) (symAll fun x => imp (x ∈ₖ γ) (x ∈ₖ β))) := q11_62 _ _ _  -- [✱11·62]

/-- ✱40·16 `⊢ : κ ⊂ λ . ⊃ . p'λ ⊂ p'κ`. PM's Dem., line by line. -/
theorem q40_16 [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (imp (κ ⊂ₖ l) (pʻl ⊂ₖ pʻκ)) :=
  q10_11_21 fun φ =>                                                              -- (2).✱10·11·21
    have h1 : ∀ θ, QThm S (imp (κ ⊂ₖ l) (imp (imp (Arg.app (.cls k) θ ∈ₖ l) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ))
        (imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ)))) := fun θ =>
      qsyl (q10_1 (fun θ => imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app (.cls k) θ ∈ₖ l)) θ)  -- ✱10·1
        (QL.t2_06 _ _ _)                                                          -- [Syll] (1)
    qsyl (qsyl (q10_11_21 h1) (q10_27 _ _))                                       -- (1).✱10·11·21 [✱10·27]
      (qiffMpr (qimpIffCongr (qproductAt l φ) (qproductAt κ φ)))                  -- [✱40·1] (2)

/-- ✱40·161 `⊢ : κ ⊂ λ . ⊃ . s'κ ⊂ s'λ`. PM's Dem., line by line. -/
theorem q40_161 [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (imp (κ ⊂ₖ l) (sʻκ ⊂ₖ sʻl)) :=
  q10_11_21 fun φ =>                                                              -- (1).✱10·11·21
    have h1 : ∀ θ, QThm S (imp (κ ⊂ₖ l) (imp (QF.and (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ))
        (QF.and (Arg.app (.cls k) θ ∈ₖ l) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ)))) := fun θ =>
      qsyl (q10_1 (fun θ => imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app (.cls k) θ ∈ₖ l)) θ)  -- ✱10·1
        (QL.t3_45 _ _ _)                                                          -- [Fact]
    qsyl (qsyl (q10_11_21 h1) (q10_28 _ _))                                       -- [✱10·11·28]
      (qiffMpr (qimpIffCongr (q40_11 κ (Arg.app k φ)) (q40_11 l (Arg.app k φ))))    -- [✱40·11] (1)

/-- ✱40·17 `⊢ . p'κ ∪ p'λ ⊂ p'(κ ∩ λ)`. PM's Dem., line by line. -/
theorem q40_17 [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (pʻκ ∪ₖ pʻl ⊂ₖ pʻ(κ ∩ₖ l)) :=
  q10_11 fun φ =>                                                                 -- (1).✱10·11
    let x := Arg.app k φ
    calc (x ∈ₖ pʻκ ∪ₖ pʻl)
        ≡ .or (x ∈ₖ pʻκ) (x ∈ₖ pʻl) := qsym22_34 _ _ x                            -- ✱22·34
      _ ≡ .or (symAll fun γ => imp (γ ∈ₖ κ) (x ∈ₖ γ)) (symAll fun γ => imp (γ ∈ₖ l) (x ∈ₖ γ)) :=
          qorIffCongr (qproductAt κ φ) (qproductAt l φ)                           -- [✱40·1]
      _ ⊃ symAll (fun γ => .or (imp (γ ∈ₖ κ) (x ∈ₖ γ)) (imp (γ ∈ₖ l) (x ∈ₖ γ))) := q10_41 _ _  -- [✱10·41]
      _ ≡ symAll (fun γ => imp (QF.and (γ ∈ₖ κ) (γ ∈ₖ l)) (x ∈ₖ γ)) := q10_11_271 fun _ => QL.t4_79 _ _ _  -- [✱4·79]
      _ ≡ symAll (fun γ => imp (γ ∈ₖ κ ∩ₖ l) (x ∈ₖ γ)) :=
          q10_11_271 fun θ => QThm.mp (qiffSymm (qsym22_33 κ l (Arg.app (.cls k) θ))) (QL.t4_84 _ _ _)  -- [✱22·33]
      _ ≡ (x ∈ₖ pʻ(κ ∩ₖ l)) := qiffSymm (qproductAt _ φ)                          -- [✱40·1] (1)

/-- ✱40·171 `⊢ . s'κ ∪ s'λ = s'(κ ∪ λ)`. PM's Dem., line by line; ✱4·4 is used with the common factor second. -/
theorem q40_171 [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (sʻκ ∪ₖ sʻl =ₖ sʻ(κ ∪ₖ l)) :=
  qsymEqI (qgivenUnion _ _) (qgivenSum _) fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ sʻκ ∪ₖ sʻl)
        ≡ .or (x ∈ₖ sʻκ) (x ∈ₖ sʻl) := qsym22_34 _ _ x                            -- ✱22·34
      _ ≡ .or (symEx fun γ => QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (symEx fun γ => QF.and (γ ∈ₖ l) (x ∈ₖ γ)) :=
          qorIffCongr (q40_11 κ x) (q40_11 l x)                                   -- [✱40·11]
      _ ≡ symEx (fun γ => .or (QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (QF.and (γ ∈ₖ l) (x ∈ₖ γ))) := q10_42 _ _  -- [✱10·42]
      _ ≡ symEx (fun γ => QF.and (.or (γ ∈ₖ κ) (γ ∈ₖ l)) (x ∈ₖ γ)) :=
          q10_11_281 fun _ => qiffSymm (qandOrL _ _ _)                            -- [✱4·4]
      _ ≡ symEx (fun γ => QF.and (γ ∈ₖ κ ∪ₖ l) (x ∈ₖ γ)) :=
          q10_11_281 fun θ => qandCongrL _ (qiffSymm (qsym22_34 κ l (Arg.app (.cls k) θ)))  -- [✱22·34]
      _ ≡ (x ∈ₖ sʻ(κ ∪ₖ l)) := qiffSymm (q40_11 _ x)                              -- [✱40·11]

/-- ✱40·18 `⊢ . p'(κ ∪ λ) = p'κ ∩ p'λ`. The print has ≡ for = (p. 322), which Whitehead and Russell's "Additional
    Errata to Volume I" correct. PM's Dem., line by line; of "[✱10·22·221]" ✱10·22 is used. -/
theorem q40_18 [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (pʻ(κ ∪ₖ l) =ₖ pʻκ ∩ₖ pʻl) :=
  qsymEqI (qgivenProduct _) (qgivenInter _ _) fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ pʻ(κ ∪ₖ l))
        ≡ symAll (fun γ => imp (γ ∈ₖ κ ∪ₖ l) (x ∈ₖ γ)) := qproductAt _ φ          -- ✱40·1
      _ ≡ symAll (fun γ => imp (.or (γ ∈ₖ κ) (γ ∈ₖ l)) (x ∈ₖ γ)) :=
          q10_11_271 fun θ => QThm.mp (qsym22_34 κ l (Arg.app (.cls k) θ)) (QL.t4_84 _ _ _)  -- [✱22·34]
      _ ≡ symAll (fun γ => QF.and (imp (γ ∈ₖ κ) (x ∈ₖ γ)) (imp (γ ∈ₖ l) (x ∈ₖ γ))) :=
          q10_11_271 fun _ => qiffSymm (QL.t4_77 _ _ _)                           -- [✱4·77]
      _ ≡ QF.and (symAll fun γ => imp (γ ∈ₖ κ) (x ∈ₖ γ)) (symAll fun γ => imp (γ ∈ₖ l) (x ∈ₖ γ)) := q10_22 _ _
                                                                                  -- [✱10·22·221]
      _ ≡ QF.and (x ∈ₖ pʻκ) (x ∈ₖ pʻl) := qiffSymm (qandIffCongr (qproductAt κ φ) (qproductAt l φ))  -- [✱40·1]
      _ ≡ (x ∈ₖ pʻκ ∩ₖ pʻl) := qiffSymm (qsym22_33 _ _ x)                         -- [✱22·33]

/-- ✱40·181 `⊢ . s'(κ ∩ λ) ⊂ s'κ ∩ s'λ`. PM's Dem., line by line; for "[✱10·5]" the factor x ∈ γ is first given to
    both γ ∈ κ and γ ∈ λ. -/
theorem q40_181 [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (sʻ(κ ∩ₖ l) ⊂ₖ sʻκ ∩ₖ sʻl) :=
  q10_11 fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ sʻ(κ ∩ₖ l))
        ≡ symEx (fun γ => QF.and (γ ∈ₖ κ ∩ₖ l) (x ∈ₖ γ)) := q40_11 _ x            -- ✱40·11
      _ ≡ symEx (fun γ => QF.and (QF.and (γ ∈ₖ κ) (γ ∈ₖ l)) (x ∈ₖ γ)) :=
          q10_11_281 fun θ => qandCongrL _ (qsym22_33 κ l (Arg.app (.cls k) θ))     -- [✱22·33]
      _ ⊃ QF.and (symEx fun γ => QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (symEx fun γ => QF.and (γ ∈ₖ l) (x ∈ₖ γ)) :=
          qsyl (q10_11_28 fun _ => qcomp (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _))
            (QThm.mp (QL.t3_27 _ _) (QL.t3_45 _ _ _))) (q10_5 _ _)                -- [✱10·5]
      _ ≡ (x ∈ₖ sʻκ ∩ₖ sʻl) := qiffSymm (qiffTrans (qsym22_33 _ _ x) (qandIffCongr (q40_11 κ x) (q40_11 l x)))
                                                                                  -- [✱40·11.✱22·33]

/-- ✱40·19 `⊢ :: x ∈ s'κ . ≡ :. γ ∈ κ . ⊃_γ . γ ⊂ β : ⊃_β . x ∈ β`. "This proposition is the extension of ✱22·6" (p.
    322). PM's Dem., line by line. In (2) ✱10·1 is used at the class s'κ, which some φ! gives. x may be any Lean
    function. -/
theorem q40_19 [Reducibility S] (κ : Sym V (.cls (.cls k))) (x : Sym V k) :
    QThm S (iff (x ∈ₖ sʻκ) (symAll fun β => imp (symAll fun γ => imp (γ ∈ₖ κ) (γ ⊂ₖ β)) (x ∈ₖ β))) :=
  have h1 : QThm S (iff (symAll fun β => imp (symAll fun γ => imp (γ ∈ₖ κ) (γ ⊂ₖ β)) (x ∈ₖ β))
      (symAll fun β => imp (sʻκ ⊂ₖ β) (x ∈ₖ β))) :=
    q10_11_271 fun θ => QThm.mp (qiffSymm (q40_151 κ (Arg.app (.cls k) θ))) (QL.t4_84 _ _ _)  -- ✱40·151 (1)
  have h2 : QThm S (imp (symAll fun β => imp (sʻκ ⊂ₖ β) (x ∈ₖ β)) (x ∈ₖ sʻκ)) :=
    qsyl (Kind.all_at (G := fun β => imp (sʻκ ⊂ₖ β) (x ∈ₖ β)) (Kind.ext_imp (qextSubR (sʻκ)) (qextMemCls x))
        (qgivenSum κ))                                                            -- ✱10·1
      (QThm.mp (qsym22_42 (sʻκ)) (QL.t2_27 _ _))                                  -- [✱22·42] (2)
  have h3 : QThm S (imp (x ∈ₖ sʻκ) (symAll fun β => imp (sʻκ ⊂ₖ β) (x ∈ₖ β))) :=
    q10_11_21 fun θ => QThm.mp (qsym22_46 (sʻκ) (Arg.app (.cls k) θ) x) (QL.t3_3 _ _ _)  -- ✱22·46 [Exp] [✱10·11·21] (3)
  qiffTrans (qiffI h3 h2) (qiffSymm h1)                                           -- (2).(3) (4); (1).(4)

/-! ## ✱40·2 to ✱40·27 -/

/-- ✱40·2 `⊢ : κ = Λ . ⊃ . p'κ = V`. PM's Dem., line by line, with ✱24·51 from right to left. ✱24·5 is the
    definition of ∃!. -/
theorem q40_2 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp (κ =ₖ Λₖ) (pʻκ =ₖ 𝐕ₖ)) :=
  have h1 : ∀ φ, QThm S (imp (κ =ₖ Λₖ) (Arg.app k φ ∈ₖ pʻκ)) := fun φ =>
    calc (κ =ₖ Λₖ)
        ⊃ .neg (symEx fun α => α ∈ₖ κ) := qsym24_51 κ                              -- ✱24·5·51
      _ ⊃ symAll (fun α => imp (α ∈ₖ κ) (Arg.app k φ ∈ₖ α)) := q10_53 _ _          -- [✱10·53]
      _ ≡ (Arg.app k φ ∈ₖ pʻκ) := qiffSymm (qproductAt κ φ)                       -- [✱40·1] (1)
  qsyl (q10_11_21 h1) (qiffMp (qsym24_14 (qgivenProduct κ)))                       -- (1).✱10·11·21 [✱24·14]

/-- ✱40·21 `⊢ : κ = Λ . ⊃ . s'κ = Λ`. "The two Λ's are of different types, since κ is of the type next above that of
    s'κ" (p. 323), as the kinds of the two Λₖ are here. PM's Dem., line by line. -/
theorem q40_21 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp (κ =ₖ Λₖ) (sʻκ =ₖ Λₖ)) :=
  have h1 : ∀ φ, QThm S (imp (κ =ₖ Λₖ) (Arg.app k φ ∼∈ₖ sʻκ)) := fun φ =>
    calc (κ =ₖ Λₖ)
        ⊃ .neg (symEx fun α => α ∈ₖ κ) := qsym24_51 κ                              -- ✱24·51
      _ ⊃ .neg (symEx fun α => QF.and (α ∈ₖ κ) (Arg.app k φ ∈ₖ α)) :=
          QThm.mp (qsyl (q10_5 _ _) (QL.t3_26 _ _)) (QL.t2_16 _ _)                 -- [✱10·5.Transp]
      _ ≡ (Arg.app k φ ∼∈ₖ sʻκ) := qiffNeg (qiffSymm (q40_11 κ (Arg.app k φ)))      -- [✱40·11.Transp] (1)
  qsyl (q10_11_21 h1) (qiffMp (qsym24_15 (qgivenSum κ)))                           -- (1).✱10·11·21 [✱24·15]

/-- ✱40·22 `⊢ : Λ ∈ κ . ⊃ . p'κ = Λ`. "The two Λ's are of the same type" (p. 323). PM's Dem., line by line. -/
theorem q40_22 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp (Λₖ ∈ₖ κ) (pʻκ =ₖ Λₖ)) :=
  calc (Λₖ ∈ₖ κ)
      ⊃ (pʻκ ⊂ₖ Λₖ) := q40_12 κ Λₖ                                                -- ✱40·12
    _ ≡ (pʻκ =ₖ Λₖ) := qiffSymm (qsym24_13 (qgivenProduct κ))                      -- [✱24·13]

/-- ✱40·221 `⊢ : V ∈ κ . ⊃ . s'κ = V`. PM's Dem., line by line; ✱24·141 gives V = s'κ, which is turned. -/
theorem q40_221 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp (𝐕ₖ ∈ₖ κ) (sʻκ =ₖ 𝐕ₖ)) :=
  calc (𝐕ₖ ∈ₖ κ)
      ⊃ (𝐕ₖ ⊂ₖ sʻκ) := q40_13 κ 𝐕ₖ                                                -- ✱40·13
    _ ≡ (𝐕ₖ =ₖ sʻκ) := qsym24_141 (qgivenSum κ)                                    -- [✱24·141]
    _ ⊃ (sʻκ =ₖ 𝐕ₖ) := (Arg.isKind (.cls k)).symm _ _

/-- ✱40·23 `⊢ : ∃!κ . ⊃ . p'κ ⊂ s'κ`. PM's Dem., line by line. -/
theorem q40_23 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp (∃!ₖ κ) (pʻκ ⊂ₖ sʻκ)) :=
  QThm.mp (q10_11 fun θ => qsyl (qcomp (q40_12 κ (Arg.app (.cls k) θ)) (q40_13 κ (Arg.app (.cls k) θ)))  -- ✱40·12·13
    (qsym22_44 _ (Arg.app (.cls k) θ) _)) (qiffMp (q10_23 _ _))                      -- [✱22·44] [✱10·11·23]

/-- ✱40·24 `⊢ :. ∃!κ : γ ∈ κ . ⊃_γ . β ⊂ γ : ⊃ . β ⊂ s'κ`. PM's Dem., line by line. -/
theorem q40_24 [Reducibility S] (κ : Sym V (.cls (.cls k))) (β : Sym V (.cls k)) :
    QThm S (imp (QF.and (∃!ₖ κ) (symAll fun γ => imp (γ ∈ₖ κ) (β ⊂ₖ γ))) (β ⊂ₖ sʻκ)) :=
  qsyl (qcomp (qsyl (QL.t3_27 _ _) (qiffMpr (q40_15 κ β)))                         -- ✱40·15 (1)
      (qsyl (QL.t3_26 _ _) (q40_23 κ)))                                           -- ✱40·23 (2)
    (qsym22_44 β (pʻκ) (sʻκ))                                                     -- (1).(2) [✱22·44]

/-- ✱40·25 `⊢ : x ∈ s'κ . ≡ . ∃!κ ∩ α̂(x ∈ α)`. PM's Dem., line by line, from the second member to the first. -/
theorem q40_25 [Reducibility S] (κ : Sym V (.cls (.cls k))) (x : Sym V k) :
    QThm S (iff (x ∈ₖ sʻκ) (∃!ₖ κ ∩ₖ fun α => x ∈ₖ α)) :=
  qiffSymm <|
    calc (∃!ₖ κ ∩ₖ fun α => x ∈ₖ α)
        ≡ symEx (fun γ => QF.and (γ ∈ₖ κ) (γ ∈ₖ fun α => x ∈ₖ α)) :=
          q10_11_281 fun θ => qsym22_33 κ (fun α => x ∈ₖ α) (Arg.app (.cls k) θ)    -- ✱22·33
      _ ≡ symEx (fun γ => QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) :=
          q10_11_281 fun θ => qandCongrR _ (qsym20_3 (qextMemCls x) ((Arg.isKind (.cls k)).red_p θ))  -- [✱20·3]
      _ ≡ (x ∈ₖ sʻκ) := qiffSymm (q40_11 κ x)                                     -- [✱40·11]

/-- ✱40·26 `⊢ : ∃!s'κ . ≡ . (∃α) . α ∈ κ . ∃!α`. PM's Dem., line by line. ✱24·5 is the definition of ∃!. -/
theorem q40_26 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (∃!ₖ sʻκ) (symEx fun α => QF.and (α ∈ₖ κ) (∃!ₖ α))) :=
  calc (∃!ₖ sʻκ)
      ≡ symEx (fun x => symEx fun α => QF.and (α ∈ₖ κ) (x ∈ₖ α)) := q10_11_281 fun φ => q40_11 κ (Arg.app k φ)
                                                                                  -- ✱40·11
    _ ≡ symEx (fun α => QF.and (α ∈ₖ κ) (symEx fun x => x ∈ₖ α)) := qiffTrans (q11_23 _) (q11_55 _ _)  -- [✱11·23·55]

/-- α ∩ β = Λ . ≡ . β ∩ α = Λ (✱22·51) -/
theorem qnullComm [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (α ∩ₖ β =ₖ Λₖ) (β ∩ₖ α =ₖ Λₖ)) :=
  QThm.mp (qsymEqI (qgivenInter α β) (qgivenInter β α) fun φ => qiffTrans (qsym22_33 α β (Arg.app k φ))
    (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym22_33 β α (Arg.app k φ))))) ((Arg.isKind (.cls k)).congrL _ _ _)

/-- ✱40·27 `⊢ :. α ∩ s'κ = Λ . ≡ : γ ∈ κ . ⊃_γ . α ∩ γ = Λ`. PM's Dem., line by line. ✱24·311 is for s'κ ∩ α = Λ,
    and the factors are exchanged by ✱22·51's lines there and before the last line (`qnullComm`), which PM leaves out.
    "[✱40·1]" is ✱40·11. -/
theorem q40_27 [Reducibility S] (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) :
    QThm S (iff (α ∩ₖ sʻκ =ₖ Λₖ) (symAll fun γ => imp (γ ∈ₖ κ) (α ∩ₖ γ =ₖ Λₖ))) :=
  calc (α ∩ₖ sʻκ =ₖ Λₖ)
      ≡ (sʻκ ⊂ₖ −ₖα) := qiffTrans (qnullComm α (sʻκ)) (qiffSymm (qsym24_311 (sʻκ) α))  -- ✱24·311
    _ ≡ symAll (fun x => imp (x ∈ₖ sʻκ) (x ∼∈ₖ α)) :=
        q10_11_271 fun φ => QThm.mp (qsym22_35 α ((Arg.isKind k).red_p φ)) (QL.t4_85 _ _ _)  -- [✱22·1·35]
    _ ≡ symAll (fun x => imp (symEx fun γ => QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (x ∼∈ₖ α)) :=
        q10_11_271 fun φ => QThm.mp (q40_11 κ (Arg.app k φ)) (QL.t4_84 _ _ _)       -- [✱40·1]
    _ ≡ symAll (fun x => symAll fun γ => imp (QF.and (γ ∈ₖ κ) (x ∈ₖ γ)) (x ∼∈ₖ α)) :=
        q10_11_271 fun _ => qiffSymm (q10_23 _ _)                                 -- [✱10·23]
    _ ≡ symAll (fun γ => imp (γ ∈ₖ κ) (symAll fun x => imp (x ∈ₖ γ) (x ∼∈ₖ α))) :=
        qiffTrans (q11_2 _) (q11_62 _ _ _)                                        -- [✱11·2·62]
    _ ≡ symAll (fun γ => imp (γ ∈ₖ κ) (α ∩ₖ γ =ₖ Λₖ)) :=
        q10_11_271 fun θ => QThm.mp (qiffSymm (qiffTrans (qnullComm α (Arg.app (.cls k) θ))
          (qsym24_39 (Arg.app (.cls k) θ) α))) (QL.t4_85 _ _ _)                     -- [✱24·39]

/-! ## ✱40·3 to ✱40·38: R''α, R'''κ -/

/-- κ = λ . ⊃ . p'κ = p'λ -/
theorem qproductCongr [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (imp (κ =ₖ l) (pʻκ =ₖ pʻl)) :=
  (Arg.isCls k).eqH (Arg.isKind k) (qextProduct κ) fun _ => Kind.qimpAll fun θ =>
    qsyl (qextMemCls (Arg.app (.cls k) θ) κ l) (QL.t4_84 _ _ _)
/-- κ = λ . ⊃ . s'κ = s'λ -/
theorem qsumCongr [Reducibility S] (κ l : Sym V (.cls (.cls k))) : QThm S (imp (κ =ₖ l) (sʻκ =ₖ sʻl)) :=
  (Arg.isCls k).eqH (Arg.isKind k) (qextSum κ) fun _ => Kind.qimpEx fun θ =>
    qsyl (qextMemCls (Arg.app (.cls k) θ) κ l) (QL.t4_36 _ _ _)

/-- ✱40·3 `⊢ . p'R''(α ∪ β) = p'R''α ∩ p'R''β` [✱37·22 . ✱40·18]. ✱40·18 is used at R''α and R''β, and p' is taken
    of the two members of ✱37·22 (`qproductCongr`). -/
theorem q40_3 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α β : Sym V (.cls l)) :
    QThm S (pʻR ʻʻₖ (α ∪ₖ β) =ₖ pʻR ʻʻₖ α ∩ₖ pʻR ʻʻₖ β) :=
  qsymEqTrans (QThm.mp (qsym37_22 R α β) (qproductCongr _ _)) (q40_18 _ _)          -- ✱37·22 . ✱40·18

/-- ✱40·31 `⊢ . s'R''(α ∪ β) = s'R''α ∪ s'R''β` [✱37·22 . ✱40·171]. As ✱40·3, with ✱40·171 turned. -/
theorem q40_31 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α β : Sym V (.cls l)) :
    QThm S (sʻR ʻʻₖ (α ∪ₖ β) =ₖ sʻR ʻʻₖ α ∪ₖ sʻR ʻʻₖ β) :=
  qsymEqTrans (QThm.mp (qsym37_22 R α β) (qsumCongr _ _)) (qsymEqSymm (q40_171 _ _))  -- ✱37·22 . ✱40·171

/-- ✱40·32 `⊢ . p'R''α ∪ p'R''β ⊂ p'R''(α ∩ β)`. PM's Dem., line by line. -/
theorem q40_32 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α β : Sym V (.cls l)) :
    QThm S (pʻR ʻʻₖ α ∪ₖ pʻR ʻʻₖ β ⊂ₖ pʻR ʻʻₖ (α ∩ₖ β)) :=
  have h1 : QThm S (pʻ(R ʻʻₖ α ∩ₖ R ʻʻₖ β) ⊂ₖ pʻR ʻʻₖ (α ∩ₖ β)) :=
    QThm.mp (qsym37_21 R α β) (q40_16 _ _)                                        -- ✱37·21 [✱40·16] (1)
  QThm.mp (qandI (q40_17 (R ʻʻₖ α) (R ʻʻₖ β)) h1) (qsym22_44 _ _ _)                -- ✱40·17 (2); (1).(2).✱22·44

/-- ✱40·33 `⊢ . s'R''(α ∩ β) ⊂ s'R''α ∩ s'R''β` [✱37·21 . ✱40·161 . ✱40·181]. The two inclusions are joined by
    ✱22·44, which the hint does not name. -/
theorem q40_33 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α β : Sym V (.cls l)) :
    QThm S (sʻR ʻʻₖ (α ∩ₖ β) ⊂ₖ sʻR ʻʻₖ α ∩ₖ sʻR ʻʻₖ β) :=
  QThm.mp (qandI (QThm.mp (qsym37_21 R α β) (q40_161 _ _)) (q40_181 (R ʻʻₖ α) (R ʻʻₖ β))) (qsym22_44 _ _ _)

/-- ✱40·35 `⊢ . p'R'''κ = x̂{β ∈ κ . ⊃_β . x ∈ R''β}`. PM's Dem., line by line. For "[✱13·191]" β ∈ κ is first taken
    outside (γ) by ✱11·62. -/
theorem q40_35 [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) :
    QThm S (pʻR ʻʻʻₖ κ =ₖ fun x => symAll fun β => imp (β ∈ₖ κ) (x ∈ₖ R ʻʻₖ β)) :=
  qsymEqMem (qextProduct _) fun φ =>                                              -- (1).✱10·11.✱20·3
    let x := Arg.app k φ
    calc (x ∈ₖ pʻR ʻʻʻₖ κ)
        ≡ symAll (fun γ => imp (γ ∈ₖ R ʻʻʻₖ κ) (x ∈ₖ γ)) := qproductAt _ φ        -- ✱40·1
      _ ≡ symAll (fun γ => imp (symEx fun β => QF.and (β ∈ₖ κ) (γ =ₖ R ʻʻₖ β)) (x ∈ₖ γ)) :=
          q10_11_271 fun η => QThm.mp (qsym37_103 R (Arg.app (.cls k) η) κ) (QL.t4_84 _ _ _)  -- [✱37·103]
      _ ≡ symAll (fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ =ₖ R ʻʻₖ β)) (x ∈ₖ γ)) :=
          qiffTrans (q10_11_271 fun _ => qiffSymm (q10_23 _ _)) (q11_2 _)         -- [✱10·23]
      _ ≡ symAll (fun β => imp (β ∈ₖ κ) (x ∈ₖ R ʻʻₖ β)) :=
          qiffTrans (q11_62 _ _ _) (q10_11_271 fun θ => QThm.mp ((Arg.isKind (.cls k)).s191 (qextMemCls x)
            (qsymGivenImg R (Arg.app (.cls l) θ))) (QL.t4_85 _ _ _))                -- [✱13·191] (1)

/-- ✱40·36 `⊢ . s'R'''κ = x̂{(∃β) . β ∈ κ . x ∈ R''β}` [Similar proof]. The proof of ✱40·35 with ✱40·11 for ✱40·1,
    ✱11·6 for ✱10·23 and ✱13·195 for ✱13·191. -/
theorem q40_36 [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) :
    QThm S (sʻR ʻʻʻₖ κ =ₖ fun x => symEx fun β => QF.and (β ∈ₖ κ) (x ∈ₖ R ʻʻₖ β)) :=
  qsymEqMem (qextSum _) fun φ =>                                                  -- (1).✱10·11.✱20·3
    let x := Arg.app k φ
    calc (x ∈ₖ sʻR ʻʻʻₖ κ)
        ≡ symEx (fun γ => QF.and (γ ∈ₖ R ʻʻʻₖ κ) (x ∈ₖ γ)) := q40_11 _ x          -- ✱40·11
      _ ≡ symEx (fun γ => QF.and (symEx fun β => QF.and (β ∈ₖ κ) (γ =ₖ R ʻʻₖ β)) (x ∈ₖ γ)) :=
          q10_11_281 fun η => qandCongrL _ (qsym37_103 R (Arg.app (.cls k) η) κ)    -- [✱37·103]
      _ ≡ symEx (fun β => QF.and (β ∈ₖ κ) (symEx fun γ => QF.and (γ =ₖ R ʻʻₖ β) (x ∈ₖ γ))) := qexThrough _ _ _
                                                                                  -- [✱11·6]
      _ ≡ symEx (fun β => QF.and (β ∈ₖ κ) (x ∈ₖ R ʻʻₖ β)) :=
          q10_11_281 fun θ => qandCongrR _ (qexAt (qextMemCls x) (qsymGivenImg R (Arg.app (.cls l) θ)))
                                                                                  -- [✱13·195] (1)

/-- `x ∈ p'R'''κ . ≡ : β ∈ κ . ⊃_β . x ∈ R''β`, at an x that φ gives: ✱40·35 with ✱20·3. -/
theorem qproductEpsAt [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ pʻR ʻʻʻₖ κ) (symAll fun β => imp (β ∈ₖ κ) (Arg.app k φ ∈ₖ R ʻʻₖ β))) :=
  qiffTrans (QThm.mp (q40_35 R κ) (qextMemCls (Arg.app k φ) _ _)) (qsym20_3
    (Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextMem (R ʻʻₖ Arg.app (.cls l) θ)))
        ((Arg.isKind k).red_p φ))
/-- `x ∈ s'R'''κ . ≡ . (∃β) . β ∈ κ . x ∈ R''β`: ✱40·36 with ✱20·3. -/
theorem qsumEpsAt [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ sʻR ʻʻʻₖ κ) (symEx fun β => QF.and (β ∈ₖ κ) (Arg.app k φ ∈ₖ R ʻʻₖ β))) :=
  qiffTrans (QThm.mp (q40_36 R κ) (qextMemCls (Arg.app k φ) _ _)) (qsym20_3
    (Kind.ext_ex fun θ => Kind.ext_and (Kind.ext_const _) (qextMem (R ʻʻₖ Arg.app (.cls l) θ)))
        ((Arg.isKind k).red_p φ))

/-- ✱40·37 `⊢ . R''p'κ ⊂ p'R'''κ`. PM's Dem., with two steps made another way. "[✱10·33]" and "[✱11·26]" take xRy
    into the scope of (β) and exchange (∃y) and (β); here (β) is brought out in one step, by ✱10·1 under (∃y), since
    ✱10·33 in Lean asks for a class β to be given. Of ✱10·37 one half is used, and proved without a y (`qexImpOut`). -/
theorem q40_37 [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) :
    QThm S (R ʻʻₖ pʻκ ⊂ₖ pʻR ʻʻʻₖ κ) :=
  q10_11 fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ R ʻʻₖ pʻκ)
        ≡ symEx (fun y => QF.and (y ∈ₖ pʻκ) (symHolds x R y)) := qsym37_1 R (pʻκ) x  -- ✱37·1
      _ ≡ symEx (fun y => QF.and (symAll fun β => imp (β ∈ₖ κ) (y ∈ₖ β)) (symHolds x R y)) :=
          q10_11_281 fun η => qandCongrL _ (qproductAt κ η)                       -- [✱40·1]
      _ ⊃ symAll (fun β => symEx fun y => QF.and (imp (β ∈ₖ κ) (y ∈ₖ β)) (symHolds x R y)) :=
          q10_11_21 fun θ => q10_11_28 fun η => QThm.mp (q10_1 (fun θ => imp (Arg.app (.cls l) θ ∈ₖ κ)
            (Arg.app l η ∈ₖ Arg.app (.cls l) θ)) θ) (QL.t3_45 _ _ _)                -- [✱10·33] [✱11·26]
      _ ⊃ symAll (fun β => symEx fun y => imp (β ∈ₖ κ) (QF.and (y ∈ₖ β) (symHolds x R y))) :=
          q10_11_27 fun _ => q10_11_28 fun _ => qsyl (QL.t3_22 _ _) (QL.t5_31 _ _ _)  -- [✱5·31]
      _ ⊃ symAll (fun β => imp (β ∈ₖ κ) (symEx fun y => QF.and (y ∈ₖ β) (symHolds x R y))) :=
          q10_11_27 fun _ => qexImpOut _ _                                        -- [✱10·37]
      _ ≡ symAll (fun β => imp (β ∈ₖ κ) (x ∈ₖ R ʻʻₖ β)) :=
          q10_11_271 fun θ => QThm.mp (qiffSymm (qsym37_1 R (Arg.app (.cls l) θ) x)) (QL.t4_85 _ _ _)  -- [✱37·1]
      _ ≡ (x ∈ₖ pʻR ʻʻʻₖ κ) := qiffSymm (qproductEpsAt R κ φ)                     -- [✱40·35]

/-- ✱40·38 `⊢ . R''s'κ = s'R'''κ`. PM's Dem., line by line. -/
theorem q40_38 [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) :
    QThm S (R ʻʻₖ sʻκ =ₖ sʻR ʻʻʻₖ κ) :=
  qsymEqI (qsymGivenImg R _) (qgivenSum _) fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ R ʻʻₖ sʻκ)
        ≡ symEx (fun y => QF.and (y ∈ₖ sʻκ) (symHolds x R y)) := qsym37_1 R (sʻκ) x  -- ✱37·1
      _ ≡ symEx (fun y => QF.and (symEx fun α => QF.and (α ∈ₖ κ) (y ∈ₖ α)) (symHolds x R y)) :=
          q10_11_281 fun η => qandCongrL _ (q40_11 κ (Arg.app l η))                -- [✱40·11]
      _ ≡ symEx (fun α => QF.and (α ∈ₖ κ) (symEx fun y => QF.and (y ∈ₖ α) (symHolds x R y))) := qexThrough _ _ _
                                                                                  -- [✱11·6]
      _ ≡ symEx (fun α => QF.and (α ∈ₖ κ) (x ∈ₖ R ʻʻₖ α)) :=
          q10_11_281 fun θ => qandCongrR _ (qiffSymm (qsym37_1 R (Arg.app (.cls l) θ) x))  -- [✱37·1]
      _ ≡ (x ∈ₖ sʻR ʻʻʻₖ κ) := qiffSymm (qsumEpsAt R κ φ)                         -- [✱40·36]

/-! ## ✱40·4 to ✱40·451: R'y a class -/

/-- Under E!!R''β: `α ∈ R''β . ≡ . (∃y) . y ∈ β . α = R'y`, at an α that θ gives: ✱37·6 with ✱20·3. -/
theorem qimgAt [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (θ : V k.ty) :
    QThm S (imp (E‼ₖ R ʻʻ β) (iff (Arg.app k θ ∈ₖ R ʻʻₖ β)
      (symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun γ => Arg.app k θ =ₖ γ)))) :=
  qimpIffTransR (qsyl (Kind.s37_6 (Arg.isKind k) (Arg.isCls k) (Arg.isRel k l) R β) (qextMemCls (Arg.app k θ) _ _))
    (qsym20_3 (Kind.ext_ex fun η => Kind.ext_and (Kind.ext_const _) (qextEqDesc (R ʻₖ Arg.app l η)))
        ((Arg.isKind k).red_p θ))
/-- ✱37·63, for an extensional ψ. -/
theorem qsym37_63 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) {ψ : Sym V k → QF V}
    (hψ : Kind.Ext S (Arg.el k) ψ) : QThm S (imp (E‼ₖ R ʻʻ β) (iff (symAll fun γ => imp (γ ∈ₖ R ʻʻₖ β) (ψ γ))
      (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) ψ)))) :=
  Kind.s37_63 (Arg.isKind k) (Arg.isCls k) (Arg.isRel k l) R β hψ

/-- ✱40·4 `⊢ : E!!R''β . ⊃ . s'R''β = x̂{(∃y) . y ∈ β . x ∈ R'y}`. "This proposition is only significant when D'R ⊂
    Cls" (p. 325): R relates classes to something. PM's Dem., line by line. -/
theorem q40_4 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) :
    QThm S (imp (E‼ₖ R ʻʻ β)
      (sʻR ʻʻₖ β =ₖ fun x => symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun α => x ∈ₖ α))) :=
  qsymEqMemH (qextSum _) fun φ =>
    let x := Arg.app k φ
    let H : QF V := E‼ₖ R ʻʻ β
    show QThm S (imp H (iff (x ∈ₖ sʻR ʻʻₖ β)
      (symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun α => x ∈ₖ α)))) from
    calc (x ∈ₖ sʻR ʻʻₖ β)
        ≡ symEx (fun α => QF.and (α ∈ₖ R ʻʻₖ β) (x ∈ₖ α)) := q40_11 _ x           -- ✱40·11
      _ ≡[H] symEx (fun α => QF.and (symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun γ => α =ₖ γ)) (x ∈ₖ α)) :=
          Kind.qimpEx fun θ => qsyl (qimgAt R β θ) (QL.t4_36 _ _ _)                -- ✱37·6 (1)
      _ ≡ symEx (fun y => QF.and (y ∈ₖ β) (symEx fun α => QF.and (symDesc (R ʻₖ y) fun γ => α =ₖ γ) (x ∈ₖ α))) :=
          qexThrough _ _ _                                                        -- [✱11·6]
      _ ≡ symEx (fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun α => x ∈ₖ α)) :=
          q10_11_281 fun _ => qandCongrR _ (qiffSymm (qsym14_205 _ (qextMemCls x)))  -- [✱14·205]

/-- ✱40·41 `⊢ : E!!R''β . ⊃ . p'R''β = x̂{y ∈ β . ⊃_y . x ∈ R'y}` [Similar proof]. The proof of ✱40·4 with ✱40·1 for
    ✱40·11, ✱10·23 and ✱11·62 for ✱11·6, and, for ✱14·205, ✱13·191 at the class R'y (`qdescAll`). -/
theorem q40_41 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) :
    QThm S (imp (E‼ₖ R ʻʻ β)
      (pʻR ʻʻₖ β =ₖ fun x => symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun α => x ∈ₖ α))) :=
  qsymEqMemH (qextProduct _) fun φ =>
    let x := Arg.app k φ
    let H : QF V := E‼ₖ R ʻʻ β
    show QThm S (imp H (iff (x ∈ₖ pʻR ʻʻₖ β)
      (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun α => x ∈ₖ α)))) from
    calc (x ∈ₖ pʻR ʻʻₖ β)
        ≡ symAll (fun α => imp (α ∈ₖ R ʻʻₖ β) (x ∈ₖ α)) := qproductAt _ φ         -- ✱40·1
      _ ≡[H] symAll (fun α => imp (symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun γ => α =ₖ γ)) (x ∈ₖ α)) :=
          Kind.qimpAll fun θ => qsyl (qimgAt R β θ) (QL.t4_84 _ _ _)               -- ✱37·6 (1)
      _ ≡ symAll (fun y => imp (y ∈ₖ β) (symAll fun α => imp (symDesc (R ʻₖ y) fun γ => α =ₖ γ) (x ∈ₖ α))) :=
          qiffTrans (qiffTrans (q10_11_271 fun _ => qiffSymm (q10_23 _ _)) (q11_2 _)) (q11_62 _ _ _)
      _ ≡[H] symAll (fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun α => x ∈ₖ α)) :=
          Kind.qimpAll fun η => qsyl (qsyl (q10_1 (fun η => imp (Arg.app l η ∈ₖ β) (symE (R ʻₖ Arg.app l η))) η)
            (QThm.mp (qdescAll _ (qextMemCls x)) (QL.t2_05 _ _ _))) (qiffMp (QL.t5_74 _ _ _))

/-- `x ∈ x̂{(∃y) . y ∈ α . x ∈ T'y}` read by ✱20·3, for an x that φ gives, after ✱40·4. -/
theorem qsumDescAt [Reducibility S] (T : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) (φ : V k.ty) :
    QThm S (imp (E‼ₖ T ʻʻ α) (iff (Arg.app k φ ∈ₖ sʻT ʻʻₖ α)
      (symEx fun y => QF.and (y ∈ₖ α) (symDesc (T ʻₖ y) fun γ => Arg.app k φ ∈ₖ γ)))) :=
  qimpIffTransR (qsyl (q40_4 T α) (qextMemCls (Arg.app k φ) _ _)) (qsym20_3
    (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_desc _ fun θ => qextMem (Arg.app (.cls k) θ)))
    ((Arg.isKind k).red_p φ))

/-- ✱40·42 `⊢ : (x) . R'x = P'x ∪ Q'x . ⊃ . s'R''α = s'(P''α ∪ Q''α) = s'P''α ∪ s'Q''α`. PM's Dem., with the lines
    "[Hp]" and "[✱22·34]" taken as one (`qdescUnionMem`), and ✱20·42, which its last line cites, not used.
    PM's chain ends with s'(P''α ∪ Q''α); the two links of the statement are had from it and from ✱40·171. -/
theorem q40_42 [Reducibility S] (R P Q : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) :
    QThm S (imp
        (symAll fun x => symDesc (R ʻₖ x) fun ρ => symDesc (P ʻₖ x) fun π => symDesc (Q ʻₖ x) fun σ => ρ =ₖ π ∪ₖ σ)
      (QF.and (sʻR ʻʻₖ α =ₖ sʻ(P ʻʻₖ α ∪ₖ Q ʻʻₖ α)) (sʻ(P ʻʻₖ α ∪ₖ Q ʻʻₖ α) =ₖ sʻP ʻʻₖ α ∪ₖ sʻQ ʻʻₖ α))) :=
  let U : Sym V l → QF V := fun x =>
    symDesc (R ʻₖ x) fun ρ => symDesc (P ʻₖ x) fun π => symDesc (Q ʻₖ x) fun σ => ρ =ₖ π ∪ₖ σ
  let H : QF V := symAll U
  let A : Sym V (.rel (.cls k) l) → Sym V (.cls k) := fun T x =>
    symEx fun y => QF.and (y ∈ₖ α) (symDesc (T ʻₖ y) fun γ => x ∈ₖ γ)
  have at1 : ∀ η, QThm S (imp H (U (Arg.app l η))) := fun η => q10_1 (fun η => U (Arg.app l η)) η
  have e : QThm S (imp H (QF.and (E‼ₖ R ʻʻ α) (QF.and (E‼ₖ P ʻʻ α) (E‼ₖ Q ʻʻ α)))) :=     -- ✱14·21 (1)
    have r := fun η => qsyl (at1 η) (qdescUnionE (R ʻₖ Arg.app l η) (P ʻₖ Arg.app l η) (Q ʻₖ Arg.app l η))
    qcomp (q10_11_21 fun η => qsyl (qsyl (r η) (QL.t3_26 _ _)) (QL.t2_02 _ _))
      (qcomp (q10_11_21 fun η => qsyl (qsyl (r η) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t2_02 _ _))
        (q10_11_21 fun η => qsyl (qsyl (r η) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (QL.t2_02 _ _)))
  have h : QThm S (imp H (sʻR ʻʻₖ α =ₖ sʻP ʻʻₖ α ∪ₖ sʻQ ʻʻₖ α)) :=
    qsymEqH (qgivenSum _) (qgivenUnion _ _) fun φ =>
      let x := Arg.app k φ
      show QThm S (imp H (iff (x ∈ₖ sʻR ʻʻₖ α) (x ∈ₖ sʻP ʻʻₖ α ∪ₖ sʻQ ʻʻₖ α))) from
      calc (x ∈ₖ sʻR ʻʻₖ α)
          ≡[H] A R x := qsyl (qsyl e (QL.t3_26 _ _)) (qsumDescAt R α φ)            -- (1).✱40·4
        _ ≡[H] symEx (fun y => QF.and (y ∈ₖ α)
                (.or (symDesc (P ʻₖ y) fun π => x ∈ₖ π) (symDesc (Q ʻₖ y) fun σ => x ∈ₖ σ))) :=
            Kind.qimpEx fun η => qsyl (qsyl (at1 η) (qdescUnionMem _ _ _ x)) (qandCongrRImp _ _ _)  -- [Hp] [✱22·34]
        _ ≡ .or (A P x) (A Q x) := qiffTrans (q10_11_281 fun _ => QL.t4_4 _ _ _) (qiffSymm (q10_42 _ _))
                                                                                  -- [✱4·4.✱10·42]
        _ ≡[H] .or (x ∈ₖ sʻP ʻʻₖ α) (x ∈ₖ sʻQ ʻʻₖ α) := qimpIffSymm (qsyl (qcomp
            (qsyl (qsyl e (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsumDescAt P α φ))
            (qsyl (qsyl e (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsumDescAt Q α φ))) (QL.t4_39 _ _ _ _))  -- [(1).✱40·4]
        _ ≡ (x ∈ₖ sʻP ʻʻₖ α ∪ₖ sʻQ ʻʻₖ α) := qiffSymm (qsym22_34 _ _ x)           -- [✱22·34]
  have t := qsymEqSymm (q40_171 (S := S) (P ʻʻₖ α) (Q ʻʻₖ α))                      -- [✱40·171]
  qcomp (qsyl (qcomp h (QThm.mp (qsymEqSymm t) (QL.t2_02 _ _))) ((Arg.isKind (.cls k)).trans _ _ _))
    (QThm.mp t (QL.t2_02 _ _))

/-- ✱40·43 `⊢ :: E!!R''β . ⊃ :. s'R''β ⊂ α . ≡ : y ∈ β . ⊃_y . R'y ⊂ α`. PM's two lines, taken from the first member
    to the last. -/
theorem q40_43 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)) :
    QThm S (imp (E‼ₖ R ʻʻ β) (iff (sʻR ʻʻₖ β ⊂ₖ α)
      (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun γ => γ ⊂ₖ α)))) :=
  qimpIffTransL (q40_151 (R ʻʻₖ β) α) (qsym37_63 R β (qextSubL α))                  -- [✱40·151] ✱37·63

/-- ✱40·44 `⊢ :: E!!R''β . ⊃ :. α ⊂ p'R''β . ≡ : y ∈ β . ⊃_y . α ⊂ R'y`. As ✱40·43. -/
theorem q40_44 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)) :
    QThm S (imp (E‼ₖ R ʻʻ β) (iff (α ⊂ₖ pʻR ʻʻₖ β)
      (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun γ => α ⊂ₖ γ)))) :=
  qimpIffTransL (q40_15 (R ʻʻₖ β) α) (qsym37_63 R β (qextSubR α))                   -- [✱40·15] ✱37·63

/-- p . ⊃ . C under H, for any p, from p . ⊃ . A and p . ⊃ . B under H, and A . B . ⊃ . C (✱4·76). -/
theorem qunderBoth {H p A B C : QF V} (h1 : QThm S (imp H (imp p A))) (h2 : QThm S (imp H (imp p B)))
    (h : QThm S (imp (QF.and A B) C)) : QThm S (imp H (imp p C)) :=
  qsyl (qcomp h1 h2) (qsyl (qiffMp (QL.t4_76 _ _ _)) (QThm.mp h (QL.t2_05 _ _ _)))

/-- ✱40·45 `⊢ :. y ∈ β . ⊃_y . R'y ⊂ S'y : ⊃ . s'R''β ⊂ s'S''β`. PM's Dem., line by line. PM's S is `T`. -/
theorem q40_45 [Reducibility S] (R T : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) :
    QThm S (imp (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun ρ => symDesc (T ʻₖ y) fun σ => ρ ⊂ₖ σ))
      (sʻR ʻʻₖ β ⊂ₖ sʻT ʻʻₖ β)) :=
  let U : Sym V l → QF V := fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun ρ => symDesc (T ʻₖ y) fun σ => ρ ⊂ₖ σ)
  let H : QF V := symAll U
  have at1 : ∀ η, QThm S (imp H (U (Arg.app l η))) := fun η => q10_1 (fun η => U (Arg.app l η)) η
  have e1 : QThm S (imp H (E‼ₖ R ʻʻ β)) := q10_11_21 fun η => qimpImpTransR (at1 η) (Kind.descE _)  -- ✱14·21 (1)
  have h2 : ∀ η, QThm S (imp H (imp (Arg.app l η ∈ₖ β) (symDesc (T ʻₖ Arg.app l η) fun σ => σ ⊂ₖ sʻT ʻʻₖ β))) :=
      fun η =>
    qunderBoth (qimpImpTransR (at1 η) (qdescE2 _ _ _)) (QThm.mp (QL.t2_08 _) (QL.t2_02 _ _))  -- ✱14·21 (1)
      (qsyl (qsym37_62 T β η) (qdescMono _ fun ζ => q40_13 (T ʻʻₖ β) (Arg.app (.cls k) ζ)))  -- [✱37·62.✱40·13]
  have h3 : QThm S (imp H (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun ρ => ρ ⊂ₖ sʻT ʻʻₖ β))) :=
    q10_11_21 fun η => qunderBoth (at1 η) (h2 η) (qdescSubTrans _ _ _)             -- [Hp]
  qimpMpH h3 (qsyl (qsyl e1 (q40_43 R β (sʻT ʻʻₖ β))) (QL.t3_27 _ _))               -- [✱40·43.(1)]

/-- ✱40·451 `⊢ :. y ∈ β . ⊃_y . R'y ⊂ S'y : ⊃ . p'R''β ⊂ p'S''β`. PM's Dem., line by line. E!!S''β, which ✱40·44
    asks for, is had by ✱14·21 as well. PM's S is `T`. -/
theorem q40_451 [Reducibility S] (R T : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) :
    QThm S (imp (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun ρ => symDesc (T ʻₖ y) fun σ => ρ ⊂ₖ σ))
      (pʻR ʻʻₖ β ⊂ₖ pʻT ʻʻₖ β)) :=
  let U : Sym V l → QF V := fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun ρ => symDesc (T ʻₖ y) fun σ => ρ ⊂ₖ σ)
  let H : QF V := symAll U
  have at1 : ∀ η, QThm S (imp H (U (Arg.app l η))) := fun η => q10_1 (fun η => U (Arg.app l η)) η
  have h1 : ∀ η, QThm S (imp H (imp (Arg.app l η ∈ₖ β) (symDesc (R ʻₖ Arg.app l η) fun ρ => pʻR ʻʻₖ β ⊂ₖ ρ))) :=
      fun η =>
    qunderBoth (qimpImpTransR (at1 η) (Kind.descE _)) (QThm.mp (QL.t2_08 _) (QL.t2_02 _ _))
      (qsyl (qsym37_62 R β η) (qdescMono _ fun ζ => q40_12 (R ʻʻₖ β) (Arg.app (.cls k) ζ)))  -- ✱14·21.✱37·62.✱40·12
  have h2 : QThm S (imp H (symAll fun y => imp (y ∈ₖ β) (symDesc (T ʻₖ y) fun σ => pʻR ʻʻₖ β ⊂ₖ σ))) :=
    q10_11_21 fun η => qunderBoth (at1 η) (h1 η) (qdescSubTransL _ _ _)            -- [Hp]
  have e2 : QThm S (imp H (E‼ₖ T ʻʻ β)) := q10_11_21 fun η => qimpImpTransR (at1 η) (qdescE2 _ _ _)
  qimpMpH h2 (qsyl (qsyl e2 (q40_44 T β (pʻR ʻʻₖ β))) (QL.t3_27 _ _))               -- [✱40·44]

/-! ## ✱40·5 to ✱40·57: R⃗''β, R⃖''β, C''λ -/

/-- x̂{(∃y) . Cy . Fyx} and x̂{(∃y) . Cy . Gyx} are identical if Fyx . ≡ . Gyx, F being extensional in x. -/
theorem qsymEqEx [Reducibility S] {C : V l.ty → QF V} {F G : V l.ty → Sym V k → QF V}
    (hF : ∀ η, Kind.Ext S (Arg.el k) (F η)) (h : ∀ φ η, QThm S (iff (F η (Arg.app k φ)) (G η (Arg.app k φ)))) :
    QThm S (symEq (k := .cls k) (fun x => ex fun η => QF.and (C η) (F η x)) fun x => ex fun η => QF.and (C η)
        (G η x)) :=
  (Arg.isCls k).eqI (Arg.isKind k) (Kind.ext_ex fun η => Kind.ext_and (Kind.ext_const _) (hF η)) fun φ =>
    q10_11_281 fun η => qandCongrR _ (h φ η)
/-- The same for x̂{Cy . ⊃_y . Fyx}. -/
theorem qsymEqAll [Reducibility S] {C : V l.ty → QF V} {F G : V l.ty → Sym V k → QF V}
    (hF : ∀ η, Kind.Ext S (Arg.el k) (F η)) (h : ∀ φ η, QThm S (iff (F η (Arg.app k φ)) (G η (Arg.app k φ)))) :
    QThm S (symEq (k := .cls k) (fun x => .all fun η => imp (C η) (F η x)) fun x => .all fun η => imp (C η) (G η x)) :=
  (Arg.isCls k).eqI (Arg.isKind k) (Kind.ext_all fun η => Kind.ext_imp (Kind.ext_const _) (hF η)) fun φ =>
    q10_11_271 fun η => QThm.mp (h φ η) (QL.t4_85 _ _ _)
/-- x ∈ (ια)(Φα) is extensional in x. -/
theorem qextMemDesc [Reducibility S] (Φ : Sym V (.cls k) → QF V) :
    Kind.Ext S (Arg.el k) fun x => symDesc Φ fun α => x ∈ₖ α :=
  Kind.ext_desc Φ fun θ => qextMem (Arg.app (.cls k) θ)

/-- ✱40·5 `⊢ . s'R⃗''β = R''β`. PM's Dem., line by line, with ✱40·4 at R⃗. -/
theorem q40_5 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S (sʻR⃗ₖ ʻʻₖ β =ₖ R ʻʻₖ β) :=
  qsymEqTrans (QThm.mp ((qkfunReferents R).imgE β) (q40_4 R⃗ₖ β))                    -- ✱32·12.✱40·4
    (qsymEqEx (fun _ => qextMemDesc _) fun φ η => qsym32_18 R (Arg.app k φ) ((Arg.isKind l).red_p η))
                                                                                  -- [✱32·18] [(✱37·01)]

/-- ✱40·51 `⊢ . p'R⃗''β = x̂{y ∈ β . ⊃_y . xRy}` [✱32·12 . ✱40·41 . ✱32·18]. As ✱40·5, with ✱40·41. -/
theorem q40_51 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (pʻR⃗ₖ ʻʻₖ β =ₖ fun x => symAll fun y => imp (y ∈ₖ β) (symHolds x R y)) :=
  qsymEqTrans (QThm.mp ((qkfunReferents R).imgE β) (q40_41 R⃗ₖ β))                   -- ✱32·12.✱40·41
    (qsymEqAll (fun _ => qextMemDesc _) fun φ η => qsym32_18 R (Arg.app k φ) ((Arg.isKind l).red_p η))  -- ✱32·18

/-- ✱40·52 `⊢ . s'R⃖''β = R̆''β` [Proof as in ✱40·5]. ✱32·121 and ✱32·181 take the place of ✱32·12 and ✱32·18, and
    ✱31·11 is used for R̆. -/
theorem q40_52 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) : QThm S (sʻR⃖ₖ ʻʻₖ β =ₖ R̆ₖ ʻʻₖ β) :=
  qsymEqTrans (QThm.mp ((qkfunRelata R).imgE β) (q40_4 R⃖ₖ β))                       -- ✱32·121.✱40·4
    (qsymEqEx (fun _ => qextMemDesc _) fun φ η =>
      qiffTrans (qsym32_181 R ((Arg.isKind k).red_p η) (Arg.app l φ))
          (qiffSymm (qsym31_11 R (Arg.app k η) (Arg.app l φ))))

/-- ✱40·53 `⊢ . p'R⃖''β = ŷ{x ∈ β . ⊃_x . xRy}` [Proof as in ✱40·51]. ✱32·121 and ✱32·181 take the place of ✱32·12
    and ✱32·18. -/
theorem q40_53 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) :
    QThm S (pʻR⃖ₖ ʻʻₖ β =ₖ fun y => symAll fun x => imp (x ∈ₖ β) (symHolds x R y)) :=
  qsymEqTrans (QThm.mp ((qkfunRelata R).imgE β) (q40_41 R⃖ₖ β))                      -- ✱32·121.✱40·41
    (qsymEqAll (fun _ => qextMemDesc _) fun φ η => qsym32_181 R ((Arg.isKind k).red_p η) (Arg.app l φ))  -- ✱32·181

/-- `x ∈ p'R⃗''β . ≡ : y ∈ β . ⊃_y . xRy`, at an x that φ gives: ✱40·51 with ✱20·3. -/
theorem qproductRefAt [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ pʻR⃗ₖ ʻʻₖ β) (symAll fun y => imp (y ∈ₖ β) (symHolds (Arg.app k φ) R y))) :=
  qiffTrans (QThm.mp (q40_51 R β) (qextMemCls (Arg.app k φ) _ _)) (qsym20_3
    (Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextHoldsL R (Arg.app l θ))) ((Arg.isKind k).red_p φ))
/-- `y ∈ p'R⃖''β . ≡ : x ∈ β . ⊃_x . xRy`, at a y that φ gives: ✱40·53 with ✱20·3. -/
theorem qproductRelAt [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (φ : V l.ty) :
    QThm S (iff (Arg.app l φ ∈ₖ pʻR⃖ₖ ʻʻₖ β) (symAll fun x => imp (x ∈ₖ β) (symHolds x R (Arg.app l φ)))) :=
  qiffTrans (QThm.mp (q40_53 R β) (qextMemCls (Arg.app l φ) _ _)) (qsym20_3
    (Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextHoldsR R (Arg.app k θ))) ((Arg.isKind l).red_p φ))

/-- ✱40·54 `⊢ . p'R⃗''β = x̂(β ⊂ R⃖'x)` [✱40·51 . ✱32·181]. R⃖'x has β ⊂ R⃖'x as its scope; the class ŷ(xRy) is put
    for it. -/
theorem q40_54 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (pʻR⃗ₖ ʻʻₖ β =ₖ fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => β ⊂ₖ γ) :=
  qsymEqMem (qextProduct _) fun φ => qiffTrans (qproductRefAt R β φ)              -- ✱40·51
    (qiffSymm (qiffTrans ((qkfunRelata R).at (qextSubR β) ((Arg.isKind k).red_p φ))
      (q10_11_271 fun η => QThm.mp (qmemRelata R (Arg.app k φ) (Arg.app l η)) (QL.t4_85 _ _ _))))  -- ✱32·181

/-- ✱40·55 `⊢ . p'R⃖''α = ŷ(α ⊂ R⃗'y)` [✱40·53 . ✱32·18]. As ✱40·54. -/
theorem q40_55 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) :
    QThm S (pʻR⃖ₖ ʻʻₖ α =ₖ fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => α ⊂ₖ γ) :=
  qsymEqMem (qextProduct _) fun φ => qiffTrans (qproductRelAt R α φ)              -- ✱40·53
    (qiffSymm (qiffTrans ((qkfunReferents R).at (qextSubR α) ((Arg.isKind l).red_p φ))
      (q10_11_271 fun η => QThm.mp (qmemReferents R (Arg.app k η) (Arg.app l φ)) (QL.t4_85 _ _ _))))  -- ✱32·18

/-- ✱40·56 `⊢ . s'C''λ = F''λ` [✱33·5 . ✱40·5]. "λ should be a class of relations" (p. 327), here of relations
    between things of one kind. C''λ = F⃗''λ is had from ✱33·5 by ✱37·13, which the hint does not name. -/
theorem q40_56 [Reducibility S] (l : Sym V (.cls (.rel k k))) : QThm S (sʻ𝐂ₖ ʻʻₖ l =ₖ 𝐅ₖ ʻʻₖ l) :=
  have h : QThm S (𝐂ₖ ʻʻₖ l =ₖ 𝐅ₖ⃗ₖ ʻʻₖ l) := QThm.mp qsym33_5                       -- ✱33·5
    (Kind.s37_13 (Arg.isKind (.cls k)) (Arg.isCls (.cls k)) (Arg.isRel (.cls k) (.rel k k)) _ _ l)
  qsymEqTrans (QThm.mp h (qsumCongr _ _)) (q40_5 𝐅ₖ l)                              -- ✱40·5

/-- α = α' . ⊃ . α ∪ β = α' ∪ β, as a property of γ = α ∪ β -/
theorem qextEqUnionL [Reducibility S] (γ β : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun α => γ =ₖ α ∪ₖ β :=
  fun α α' => qsyl ((Arg.isCls k).eqH (Arg.isKind k) (qextUnion α β) fun φ =>
    qsyl (qcomp (qextMemCls (Arg.app k φ) α α') (QThm.mp (QL.t4_2 _) (QL.t2_02 _ _))) (QL.t4_39 _ _ _ _))
    ((Arg.isKind (.cls k)).congrR _ _ γ)
/-- β = β' . ⊃ . α ∪ β = α ∪ β', likewise -/
theorem qextEqUnionR [Reducibility S] (γ α : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun β => γ =ₖ α ∪ₖ β :=
  fun β β' => qsyl ((Arg.isCls k).eqH (Arg.isKind k) (qextUnion α β) fun φ =>
    qsyl (qcomp (QThm.mp (QL.t4_2 _) (QL.t2_02 _ _)) (qextMemCls (Arg.app k φ) β β')) (QL.t4_39 _ _ _ _))
    ((Arg.isKind (.cls k)).congrR _ _ γ)
/-- ✱33·16 with C'R, D'R and ᗡ'R as descriptions, for an R that a predicative function gives. -/
theorem qsym33_16d [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => γ =ₖ α ∪ₖ β) :=
  let G2 : Sym V (.cls k) → Sym V (.cls k) → QF V := fun γ α => symDesc (ᗡₖ ʻₖ R) fun β => γ =ₖ α ∪ₖ β
  let G1 : Sym V (.cls k) → QF V := fun γ => symDesc (𝐃ₖ ʻₖ R) (G2 γ)
  have hK := Arg.isKind (S := S) (.cls k)
  have e2 : ∀ γ, Kind.Ext S (Arg.el (.cls k)) (G2 γ) := fun γ => Kind.ext_desc _ fun ζ => qextEqUnionL γ
      (Arg.app (.cls k) ζ)
  have e1 : Kind.Ext S (Arg.el (.cls k)) G1 := Kind.ext_desc _ fun θ => Kind.ext_desc _ fun ζ =>
    Kind.ext_eqL hK (Arg.app (.cls k) θ ∪ₖ Arg.app (.cls k) ζ)
  have a1 : QThm S (iff (symDesc (𝐂ₖ ʻₖ R) G1) (G1 (symFldCls R))) := qkfunField.at e1 hR
  have a2 : QThm S (iff (G1 (symFldCls R)) (G2 (symFldCls R) (symDomCls R))) := qkfunDom.at (e2 _) hR
  have a3 : QThm S (iff (G2 (symFldCls R) (symDomCls R)) (symFldCls R =ₖ symDomCls R ∪ₖ symCdomCls R)) :=
    qkfunCdom.at (qextEqUnionR _ _) hR
  QThm.mp (qsym33_16 R) (qiffMpr (qiffTrans a1 (qiffTrans a2 a3)))

/-- ✱40·57 `⊢ . s'C''λ = s'(D''λ ∪ ᗡ''λ) = s'D''λ ∪ s'ᗡ''λ` [✱40·42 . ✱33·16]. "We take R = C, P = D, Q = ᗡ" in
    ✱40·42 (p. 326). -/
theorem q40_57 [Reducibility S] (l : Sym V (.cls (.rel k k))) :
    QThm S (QF.and (sʻ𝐂ₖ ʻʻₖ l =ₖ sʻ(𝐃ₖ ʻʻₖ l ∪ₖ ᗡₖ ʻʻₖ l)) (sʻ(𝐃ₖ ʻʻₖ l ∪ₖ ᗡₖ ʻʻₖ l) =ₖ sʻ𝐃ₖ ʻʻₖ l ∪ₖ sʻᗡₖ ʻʻₖ l)) :=
  QThm.mp (q10_11 fun θ => qsym33_16d ((Arg.isKind (.rel k k)).red_p θ)) (q40_42 𝐂ₖ 𝐃ₖ ᗡₖ l)

/-! ## ✱40·6 to ✱40·69 -/

/-- ✱40·6 `⊢ . p'R⃗''Λ = V . p'R⃖''Λ = V` [✱37·29 . ✱40·2]. The two V, and the two Λ, need not be of one kind: R may
    relate things of two kinds. -/
theorem q40_6 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (QF.and (pʻR⃗ₖ ʻʻₖ Λₖ =ₖ 𝐕ₖ) (pʻR⃖ₖ ʻʻₖ Λₖ =ₖ 𝐕ₖ)) :=
  qandI (QThm.mp (qsym37_29 R⃗ₖ) (q40_2 _)) (QThm.mp (qsym37_29 R⃖ₖ) (q40_2 _))

/-- ✱40·61 `⊢ : ∃!β . ⊃ . p'R⃗''β ⊂ R''β . p'R⃖''β ⊂ R̆''β`. PM's Dem., line by line. For ✱37·73 the two
    propositions that PM gives as its proof are used, ✱37·45 and ✱32·12 (or ✱32·121). -/
theorem q40_61 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ β) (QF.and (pʻR⃗ₖ ʻʻₖ β ⊂ₖ R ʻʻₖ β) (pʻR⃖ₖ ʻʻₖ β ⊂ₖ R̆ₖ ʻʻₖ β))) :=
  have h1 : QThm S (imp (∃!ₖ β) (pʻR⃗ₖ ʻʻₖ β ⊂ₖ R ʻʻₖ β)) :=                          -- (1)
    calc (∃!ₖ β)
        ≡ (∃!ₖ R⃗ₖ ʻʻₖ β) := qiffSymm (qsym37_45 (fun θ => qsym32_12 R ((Arg.isKind k).red_p θ)) β)  -- ✱37·73
      _ ⊃ (pʻR⃗ₖ ʻʻₖ β ⊂ₖ sʻR⃗ₖ ʻʻₖ β) := q40_23 _                                    -- [✱40·23]
      _ ≡ (pʻR⃗ₖ ʻʻₖ β ⊂ₖ R ʻʻₖ β) := QThm.mp (q40_5 R β) (qextSubR _ _ _)           -- [✱40·5]
  have h2 : QThm S (imp (∃!ₖ β) (pʻR⃖ₖ ʻʻₖ β ⊂ₖ R̆ₖ ʻʻₖ β)) :=                         -- Similarly (2)
    calc (∃!ₖ β)
        ≡ (∃!ₖ R⃖ₖ ʻʻₖ β) := qiffSymm (qsym37_45 (fun θ => qsym32_121 R ((Arg.isKind k).red_p θ)) β)
      _ ⊃ (pʻR⃖ₖ ʻʻₖ β ⊂ₖ sʻR⃖ₖ ʻʻₖ β) := q40_23 _
      _ ≡ (pʻR⃖ₖ ʻʻₖ β ⊂ₖ R̆ₖ ʻʻₖ β) := QThm.mp (q40_52 R β) (qextSubR _ _ _)
  qcomp h1 h2                                                                     -- (1).(2)

/-- ✱40·62 with the class x̂{(∃y) : xRy . ∨ . yRx} for C'R, for any R. -/
theorem qfield40_62 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ β) (QF.and (pʻR⃗ₖ ʻʻₖ β ⊂ₖ symFldCls R) (pʻR⃖ₖ ʻʻₖ β ⊂ₖ symFldCls R))) :=
  have h1 : QThm S (R ʻʻₖ β ⊂ₖ symFldCls R) := QThm.mp (qandI (qsym37_15 R β)
    (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qsym22_44 _ _ _)                      -- ✱37·15.✱33·161
  have h2 : QThm S (R̆ₖ ʻʻₖ β ⊂ₖ symFldCls R) := QThm.mp (qandI (qsym37_16 R β)
    (QThm.mp (qsym33_161 R) (QL.t3_27 _ _))) (qsym22_44 _ _ _)                      -- ✱37·16.✱33·161
  qsyl (q40_61 R β) (QThm.mp (qandI                                               -- ✱40·61
    (qsyl (qcomp (QL.t2_08 _) (QThm.mp h1 (QL.t2_02 _ _))) (qsym22_44 _ _ _))
    (qsyl (qcomp (QL.t2_08 _) (QThm.mp h2 (QL.t2_02 _ _))) (qsym22_44 _ _ _))) (QL.t3_47 _ _ _ _))

/-- ✱40·62 `⊢ : ∃!β . ⊃ . p'R⃗''β ⊂ C'R . p'R⃖''β ⊂ C'R` [✱40·61 . ✱37·15·16 . ✱33·161]. The hint's steps, for the
    class x̂{(∃y) : xRy . ∨ . yRx} (`qfield40_62`), which is then put for C'R. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star40_62_without_given`); every relation between terms has it
    (`check_star40_62_terms`). -/
theorem q40_62 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (β : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ β) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => pʻR⃗ₖ ʻʻₖ β ⊂ₖ γ)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => pʻR⃖ₖ ʻʻₖ β ⊂ₖ γ))) :=
  qsyl (qfield40_62 R β) (qiffMpr (qandIffCongr (qkfunField.at (qextSubR _) hR) (qkfunField.at (qextSubR _) hR)))

/-- ∃!(β − γ) is extensional in γ. -/
theorem qextNonemptyDiff [Reducibility S] (β : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun γ => ∃!ₖ β −ₖ γ :=
  Kind.ext_ex fun φ => Kind.ext_of_iff (fun γ => qsym22_32 β γ (Arg.app k φ)) (Kind.ext_and (Kind.ext_const _)
    fun γ γ' => qsyl (qextMemCls (Arg.app k φ) γ γ') (qiffMp (QL.t4_11 _ _)))

/-- ✱40·63 `⊢ : ∃!β − ᗡ'R . ⊃ . p'R⃗''β = Λ`. ᗡ'R has ∃!β − ᗡ'R as its scope. PM's Dem., line by line, with the
    class x̂(xRy) for R⃗'y. For (1) the lines of ✱33·41 are taken from ✱33·131, and for (2) ✱37·704 is had from
    ✱37·62 and ✱32·12, as PM has it. R may be any Lean function: the hypothesis asserts that some φ! gives it. -/
theorem q40_63 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => ∃!ₖ β −ₖ γ) (pʻR⃗ₖ ʻʻₖ β =ₖ Λₖ)) :=
  have h1 : ∀ φ, QThm S (imp (Arg.app l φ ∼∈ₖ symCdomCls R) (symRefCls R (Arg.app l φ) =ₖ Λₖ)) := fun φ => qiffMp <|
    calc (Arg.app l φ ∼∈ₖ symCdomCls R)
        ≡ .neg (symEx fun x => symHolds x R (Arg.app l φ)) := qiffNeg (qsym33_131 R (Arg.app l φ))
      _ ≡ symAll (fun x => .neg (symHolds x R (Arg.app l φ))) := q10_252 _
      _ ≡ symAll (fun x => x ∼∈ₖ symRefCls R (Arg.app l φ)) :=
          q10_11_271 fun θ => qiffNeg (qiffSymm (qmemReferents R (Arg.app k θ) (Arg.app l φ)))
      _ ≡ (symRefCls R (Arg.app l φ) =ₖ Λₖ) := qsym24_15 ((qkfunReferents R).1 (Arg.app l φ))  -- ✱33·41.Transp (1)
  have h2 : ∀ φ, QThm S (imp (Arg.app l φ ∈ₖ β) (symRefCls R (Arg.app l φ) ∈ₖ R⃗ₖ ʻʻₖ β)) := fun φ =>
    qsyl (qsyl (QThm.mp (qsym32_12 R ((Arg.isKind l).red_p φ)) (QL.t3_2 _ _)) (qsym37_62 R⃗ₖ β φ))
      (qiffMp ((qkfunReferents R).at (qextMem (R⃗ₖ ʻʻₖ β)) ((Arg.isKind l).red_p φ)))  -- ✱37·704 (2)
  have h3 : ∀ φ, QThm S (imp (Arg.app l φ ∈ₖ β −ₖ symCdomCls R) (pʻR⃗ₖ ʻʻₖ β =ₖ Λₖ)) := fun φ =>
    calc (Arg.app l φ ∈ₖ β −ₖ symCdomCls R)
        ⊃ QF.and (symRefCls R (Arg.app l φ) ∈ₖ R⃗ₖ ʻʻₖ β) (symRefCls R (Arg.app l φ) =ₖ Λₖ) :=
          qsyl (qiffMp (qsym22_32 β (symCdomCls R) (Arg.app l φ))) (QThm.mp (qandI (h2 φ) (h1 φ)) (QL.t3_47 _ _ _ _))
      _ ⊃ (Λₖ ∈ₖ R⃗ₖ ʻʻₖ β) := QThm.mp (qsyl (qextMem (R⃗ₖ ʻʻₖ β) (symRefCls R (Arg.app l φ)) Λₖ) (QL.t3_26 _ _))
          (qsyl (QL.t2_04 _ _ _) (QL.t3_31 _ _ _))                                 -- [✱20·57]
      _ ⊃ (pʻR⃗ₖ ʻʻₖ β =ₖ Λₖ) := q40_22 _                                          -- [✱40·22] (3)
  qsyl (qkfunCdom.imp (qextNonemptyDiff β) R) (QThm.mp (q10_11 h3) (qiffMp (q10_23 _ _)))  -- (3).✱10·11·23

/-- ✱40·64 `⊢ : ∃!β − D'R . ⊃ . p'R⃖''β = Λ` [Proof as in ✱40·63]. The lines of ✱40·63, with ✱33·13 for ✱33·131 and
    ✱32·121 for ✱32·12. -/
theorem q40_64 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => ∃!ₖ β −ₖ γ) (pʻR⃖ₖ ʻʻₖ β =ₖ Λₖ)) :=
  have h1 : ∀ φ, QThm S (imp (Arg.app k φ ∼∈ₖ symDomCls R) (symRelCls R (Arg.app k φ) =ₖ Λₖ)) := fun φ => qiffMp <|
    calc (Arg.app k φ ∼∈ₖ symDomCls R)
        ≡ .neg (symEx fun y => symHolds (Arg.app k φ) R y) := qiffNeg (qsym33_13 R (Arg.app k φ))
      _ ≡ symAll (fun y => .neg (symHolds (Arg.app k φ) R y)) := q10_252 _
      _ ≡ symAll (fun y => y ∼∈ₖ symRelCls R (Arg.app k φ)) :=
          q10_11_271 fun θ => qiffNeg (qiffSymm (qmemRelata R (Arg.app k φ) (Arg.app l θ)))
      _ ≡ (symRelCls R (Arg.app k φ) =ₖ Λₖ) := qsym24_15 ((qkfunRelata R).1 (Arg.app k φ))  -- ✱33·4.Transp (1)
  have h2 : ∀ φ, QThm S (imp (Arg.app k φ ∈ₖ β) (symRelCls R (Arg.app k φ) ∈ₖ R⃖ₖ ʻʻₖ β)) := fun φ =>
    qsyl (qsyl (QThm.mp (qsym32_121 R ((Arg.isKind k).red_p φ)) (QL.t3_2 _ _)) (qsym37_62 R⃖ₖ β φ))
      (qiffMp ((qkfunRelata R).at (qextMem (R⃖ₖ ʻʻₖ β)) ((Arg.isKind k).red_p φ)))   -- ✱37·705 (2)
  have h3 : ∀ φ, QThm S (imp (Arg.app k φ ∈ₖ β −ₖ symDomCls R) (pʻR⃖ₖ ʻʻₖ β =ₖ Λₖ)) := fun φ =>
    calc (Arg.app k φ ∈ₖ β −ₖ symDomCls R)
        ⊃ QF.and (symRelCls R (Arg.app k φ) ∈ₖ R⃖ₖ ʻʻₖ β) (symRelCls R (Arg.app k φ) =ₖ Λₖ) :=
          qsyl (qiffMp (qsym22_32 β (symDomCls R) (Arg.app k φ))) (QThm.mp (qandI (h2 φ) (h1 φ)) (QL.t3_47 _ _ _ _))
      _ ⊃ (Λₖ ∈ₖ R⃖ₖ ʻʻₖ β) := QThm.mp (qsyl (qextMem (R⃖ₖ ʻʻₖ β) (symRelCls R (Arg.app k φ)) Λₖ) (QL.t3_26 _ _))
          (qsyl (QL.t2_04 _ _ _) (QL.t3_31 _ _ _))                                 -- [✱20·57]
      _ ⊃ (pʻR⃖ₖ ʻʻₖ β =ₖ Λₖ) := q40_22 _                                          -- [✱40·22] (3)
  qsyl (qkfunDom.imp (qextNonemptyDiff β) R) (QThm.mp (q10_11 h3) (qiffMp (q10_23 _ _)))

/-- α ⊂ γ . ⊃ : ∃!(β − γ) . ⊃ . ∃!(β − α) -/
theorem qdiffMono [Reducibility S] {α γ : Sym V (.cls k)} (h : QThm S (α ⊂ₖ γ)) (β : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ β −ₖ γ) (∃!ₖ β −ₖ α)) :=
  q10_11_28 fun φ => qsyl (qiffMp (qsym22_32 β γ (Arg.app k φ))) (qsyl (QThm.mp (qandI (QL.t2_08 _)
    (QThm.mp (QThm.mp h (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ γ)) φ)) (QL.t2_16 _ _)))
        (QL.t3_47 _ _ _ _))
    (qiffMpr (qsym22_32 β α (Arg.app k φ))))

/-- ✱40·65 `⊢ : ∃!β − C'R . ⊃ . p'R⃗''β = Λ . p'R⃖''β = Λ` [✱40·63·64 . ✱33·16]. For "✱33·16" the two parts of
    ✱33·161, which follow from it, are used: a term that is not in C'R is in neither D'R nor ᗡ'R. R may be any Lean
    function, as in ✱40·63. -/
theorem q40_65 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => ∃!ₖ β −ₖ γ) (QF.and (pʻR⃗ₖ ʻʻₖ β =ₖ Λₖ) (pʻR⃖ₖ ʻʻₖ β =ₖ Λₖ))) :=
  let H : QF V := symDesc (𝐂ₖ ʻₖ R) fun γ => ∃!ₖ β −ₖ γ
  have g : QThm S (imp H (symGiven R)) := qsyl (Kind.descE _) (qfnGiven 𝐂ₖ R)
  have c : QThm S (imp H (∃!ₖ β −ₖ symFldCls R)) := qkfunField.imp (qextNonemptyDiff β) R
  have d1 := qsyl c (qdiffMono (QThm.mp (qsym33_161 R) (QL.t3_27 _ _)) β)          -- ✱33·16
  have d2 := qsyl c (qdiffMono (QThm.mp (qsym33_161 R) (QL.t3_26 _ _)) β)
  qcomp (qsyl (qimpMpH d1 (qsyl g (qsyl (qkfunCdom.atH (qextNonemptyDiff β) R) (QL.t3_27 _ _)))) (q40_63 R β))
    (qsyl (qimpMpH d2 (qsyl g (qsyl (qkfunDom.atH (qextNonemptyDiff β) R) (QL.t3_27 _ _)))) (q40_64 R β))

/-- ✱40·66 `⊢ :. α ⊂ p'R⃗''β . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy`. PM's Dem., line by line. -/
theorem q40_66 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (α ⊂ₖ pʻR⃗ₖ ʻʻₖ β)
      (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y))) :=
  calc (α ⊂ₖ pʻR⃗ₖ ʻʻₖ β)
      ≡ (α ⊂ₖ fun x => symAll fun y => imp (y ∈ₖ β) (symHolds x R y)) := QThm.mp (q40_51 R β) (qextSubR α _ _)
                                                                                  -- ✱40·51
    _ ≡ symAll (fun x => imp (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ β) (symHolds x R y))) :=
        q10_11_271 fun φ => QThm.mp (qsym20_3 (Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _)
          (qextHoldsL R (Arg.app l θ))) ((Arg.isKind k).red_p φ)) (QL.t4_85 _ _ _)   -- [✱20·3]
    _ ≡ symAll (fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)) := qiffSymm (q11_62 _ _ _)
                                                                                  -- [✱11·62]

/-- ✱40·67 `⊢ :. β ⊂ p'R⃖''α . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy : ≡ . α ⊂ p'R⃗''β` [Proof as in ✱40·66]. The first
    equivalence as in ✱40·66, with ✱40·53 for ✱40·51 and with the order of x and y changed by ✱11·2; the second is
    ✱40·66. -/
theorem q40_67 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (QF.and
      (iff (β ⊂ₖ pʻR⃖ₖ ʻʻₖ α) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)))
      (iff (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)) (α ⊂ₖ pʻR⃗ₖ ʻʻₖ β))) :=
  have h : QThm S (iff (β ⊂ₖ pʻR⃖ₖ ʻʻₖ α)
      (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y))) :=
    calc (β ⊂ₖ pʻR⃖ₖ ʻʻₖ α)
        ≡ (β ⊂ₖ fun y => symAll fun x => imp (x ∈ₖ α) (symHolds x R y)) := QThm.mp (q40_53 R α) (qextSubR β _ _)
                                                                                  -- ✱40·53
      _ ≡ symAll (fun y => imp (y ∈ₖ β) (symAll fun x => imp (x ∈ₖ α) (symHolds x R y))) :=
          q10_11_271 fun φ => QThm.mp (qsym20_3 (Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _)
            (qextHoldsR R (Arg.app k θ))) ((Arg.isKind l).red_p φ)) (QL.t4_85 _ _ _)  -- [✱20·3]
      _ ≡ symAll (fun y => symAll fun x => imp (QF.and (y ∈ₖ β) (x ∈ₖ α)) (symHolds x R y)) := qiffSymm (q11_62 _ _ _)
                                                                                  -- [✱11·62]
      _ ≡ symAll (fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)) :=
          qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (QL.t4_3 _ _) (QL.t4_84 _ _ _))
  qandI h (qiffSymm (q40_66 R α β))

/-- ✱40·68 `⊢ . α ∩ p'P⃖''α ⊂ P̆''p'P⃖''α`. PM's Dem., line by line. ✱10·26 is used at x itself. -/
theorem q40_68 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (α ∩ₖ pʻP⃖ₖ ʻʻₖ α ⊂ₖ P̆ₖ ʻʻₖ pʻP⃖ₖ ʻʻₖ α) :=
  q10_11 fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ α ∩ₖ pʻP⃖ₖ ʻʻₖ α)
        ≡ QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (symHolds y P x)) :=
          qiffTrans (qsym22_33 _ _ x) (qandCongrR _ (qproductRelAt P α φ))        -- ✱40·53
      _ ⊃ QF.and (symHolds x P x) (symAll fun y => imp (y ∈ₖ α) (symHolds y P x)) :=
          qcomp (qsyl (QL.t3_22 _ _) (q10_26 (fun θ => Arg.app k θ ∈ₖ α) (fun θ => symHolds (Arg.app k θ) P x) φ))
            (QL.t3_27 _ _)                                                        -- [✱10·26]
      _ ⊃ symEx (fun z => QF.and (symHolds z P x) (symAll fun y => imp (y ∈ₖ α) (symHolds y P z))) :=
          q10_24 (fun θ => QF.and (symHolds (Arg.app k θ) P x)
            (symAll fun y => imp (y ∈ₖ α) (symHolds y P (Arg.app k θ)))) φ          -- [✱10·24]
      _ ≡ (x ∈ₖ P̆ₖ ʻʻₖ pʻP⃖ₖ ʻʻₖ α) := qiffSymm (qiffTrans (qsym37_105 P (pʻP⃖ₖ ʻʻₖ α) x) (q10_11_281 fun θ =>
          qiffTrans (qandCongrL _ (qproductRelAt P α θ)) (QL.t4_3 _ _)))          -- [✱40·53.✱37·105]

/-- ✱40·681 `⊢ . α ∩ p'P⃗''α ⊂ P''p'P⃗''α` [Proof as in ✱40·68]. The lines of ✱40·68, with ✱40·51 for ✱40·53 and
    ✱37·1 for ✱37·105. -/
theorem q40_681 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (α ∩ₖ pʻP⃗ₖ ʻʻₖ α ⊂ₖ P ʻʻₖ pʻP⃗ₖ ʻʻₖ α) :=
  q10_11 fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ α ∩ₖ pʻP⃗ₖ ʻʻₖ α)
        ≡ QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (symHolds x P y)) :=
          qiffTrans (qsym22_33 _ _ x) (qandCongrR _ (qproductRefAt P α φ))        -- ✱40·51
      _ ⊃ QF.and (symHolds x P x) (symAll fun y => imp (y ∈ₖ α) (symHolds x P y)) :=
          qcomp (qsyl (QL.t3_22 _ _) (q10_26 (fun θ => Arg.app k θ ∈ₖ α) (fun θ => symHolds x P (Arg.app k θ)) φ))
            (QL.t3_27 _ _)                                                        -- [✱10·26]
      _ ⊃ symEx (fun z => QF.and (symHolds x P z) (symAll fun y => imp (y ∈ₖ α) (symHolds z P y))) :=
          q10_24 (fun θ => QF.and (symHolds x P (Arg.app k θ))
            (symAll fun y => imp (y ∈ₖ α) (symHolds (Arg.app k θ) P y))) φ          -- [✱10·24]
      _ ≡ (x ∈ₖ P ʻʻₖ pʻP⃗ₖ ʻʻₖ α) := qiffSymm (qiffTrans (qsym37_1 P (pʻP⃗ₖ ʻʻₖ α) x) (q10_11_281 fun θ =>
          qiffTrans (qandCongrL _ (qproductRefAt P α θ)) (QL.t4_3 _ _)))          -- [✱40·51.✱37·1]

/-- ✱40·682 `⊢ : ∃!α ∩ p'P⃖''β . ⊃ . β ⊂ P''α`. PM's Dem., with "[✱11·61]" made by ✱10·1 under (∃x) and one half of
    ✱10·37 (`qexImpOut`): ✱11·61 in Lean asks for a term to be given. -/
theorem q40_682 [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α ∩ₖ pʻP⃖ₖ ʻʻₖ β) (β ⊂ₖ P ʻʻₖ α)) :=
  calc (∃!ₖ α ∩ₖ pʻP⃖ₖ ʻʻₖ β)
      ≡ symEx (fun x => QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ β) (symHolds y P x))) :=
        q10_11_281 fun φ => qiffTrans (qsym22_33 _ _ (Arg.app l φ)) (qandCongrR _ (qproductRelAt P β φ))  -- ✱40·53
    _ ⊃ symEx (fun x => symAll fun y => imp (y ∈ₖ β) (QF.and (x ∈ₖ α) (symHolds y P x))) :=
        q10_11_28 fun φ => q10_11_21 fun θ => qsyl (qandMono (QL.t2_08 _) (q10_1 (fun θ =>
          imp (Arg.app k θ ∈ₖ β) (symHolds (Arg.app k θ) P (Arg.app l φ))) θ))
          (qsyl (QL.t5_31 _ _ _) (QThm.mp (QL.t3_22 _ _) (QL.t2_05 _ _ _)))        -- [✱5·31]
    _ ⊃ symAll (fun y => imp (y ∈ₖ β) (symEx fun x => QF.and (x ∈ₖ α) (symHolds y P x))) :=
        q10_11_21 fun θ => qsyl (q10_11_28 fun φ => q10_1 (fun θ => imp (Arg.app k θ ∈ₖ β)
          (QF.and (Arg.app l φ ∈ₖ α) (symHolds (Arg.app k θ) P (Arg.app l φ)))) θ) (qexImpOut _ _)  -- [✱11·61]
    _ ≡ (β ⊂ₖ P ʻʻₖ α) := q10_11_271 fun θ => QThm.mp (qiffSymm (qsym37_1 P α (Arg.app k θ))) (QL.t4_85 _ _ _)
                                                                                  -- [✱37·1]

/-- ✱40·69 `⊢ : ∃!C'P ∩ p'P⃖''α . ≡ . ∃̇!P . ∃!p'P⃖''α`. The arrows are as the "Additional Errata" have them. PM's
    lines (1) to (4), for the class that is put for C'P, with these differences. (2) uses the lines of ✱40·62 for
    that class, which need no premise on P. (3) has the hypothesis ∼∃!α where PM has α = Λ, so that α may be any
    Lean function; that every x is then in p'P⃖''α comes from ✱40·53 and ✱10·53, not from ✱40·6. P may be any Lean
    function: each member asserts that some φ! gives it. -/
theorem q40_69 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ P) fun γ => ∃!ₖ γ ∩ₖ pʻP⃖ₖ ʻʻₖ α) (QF.and (∃̇!ₖ P) (∃!ₖ pʻP⃖ₖ ʻʻₖ α))) :=
  let p := pʻP⃖ₖ ʻʻₖ α
  let C := symFldCls P
  have hG : Kind.Ext S (Arg.el (.cls k)) fun γ => ∃!ₖ γ ∩ₖ p := Kind.ext_ex fun φ =>
    Kind.ext_of_iff (fun γ => qsym22_33 γ p (Arg.app k φ)) (Kind.ext_and (qextMemCls (Arg.app k φ)) (Kind.ext_const _))
  have h1 : QThm S (imp (symDesc (𝐂ₖ ʻₖ P) fun γ => ∃!ₖ γ ∩ₖ p) (QF.and (∃̇!ₖ P) (∃!ₖ p))) :=
    calc symDesc (𝐂ₖ ʻₖ P) (fun γ => ∃!ₖ γ ∩ₖ p)
        ⊃ (∃!ₖ C ∩ₖ p) := qkfunField.imp hG P
      _ ⊃ QF.and (∃!ₖ C) (∃!ₖ p) := qsym24_561 C p                                 -- ✱24·561
      _ ≡ QF.and (∃̇!ₖ P) (∃!ₖ p) := qandCongrL _ (qsym33_24 P)                     -- ✱33·24 (1)
  have h2 : QThm S (imp (QF.and (∃!ₖ α) (∃!ₖ p)) (∃!ₖ C ∩ₖ p)) :=                   -- ✱40·62 (2)
    QThm.mp (qsyl (q10_11_21 fun φ => qsyl (qsyl (qfield40_62 P α) (QL.t3_27 _ _))
        (qsyl (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ p) (Arg.app k φ ∈ₖ C)) φ)
          (qsyl (qsyl (qcomp (QL.t2_08 _) (QThm.mp (QL.t2_08 _) (QL.t2_02 _ _))) (qiffMp (QL.t4_76 _ _ _)))
            (QThm.mp (qiffMpr (qsym22_33 C p (Arg.app k φ))) (QL.t2_05 _ _ _))))) (q10_28 _ _)) (QL.t3_31 _ _ _)
  have h3 : QThm S (imp (.neg (∃!ₖ α)) (imp (∃̇!ₖ P) (∃!ₖ C ∩ₖ p))) :=               -- ✱40·6 [✱33·24] (3)
    have v : QThm S (imp (.neg (∃!ₖ α)) (symAll fun x => x ∈ₖ p)) := q10_11_21 fun φ =>
      qsyl (q10_53 (fun θ => Arg.app k θ ∈ₖ α) fun θ => symHolds (Arg.app k θ) P (Arg.app k φ))
          (qiffMpr (qproductRelAt P α φ))
    qsyl v (QThm.mp (QThm.mp (qandI (qsyl (QL.t3_26 _ _) (qiffMpr (qsym33_24 P))) (QL.t3_27 _ _)) (qsyl (QL.t3_43 _ _ _)
      (QThm.mp (qexR fun φ => qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q10_1 (fun φ => Arg.app k φ ∈ₖ p) φ)))
        (qsyl (qiffMpr (qsym22_33 C p (Arg.app k φ))) (q10_24 (fun φ => Arg.app k φ ∈ₖ C ∩ₖ p) φ)))
        (qsyl (QThm.mp (QL.t3_22 _ _) (QL.t2_06 _ _ _)) (QL.t2_05 _ _ _))))) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _)))
  have h4 : QThm S (imp (QF.and (∃̇!ₖ P) (∃!ₖ p)) (∃!ₖ C ∩ₖ p)) :=                   -- (2).(3).✱4·83 (4)
    qsyl (qcomp (qsyl (QL.t3_27 _ _) (QThm.mp (QThm.mp h2 (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)))
      (qsyl (QL.t3_26 _ _) (QThm.mp h3 (QL.t2_04 _ _ _)))) (qiffMp (QL.t4_83 _ _))
  have g : QThm S (imp (∃̇!ₖ P) (symGiven P)) := QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ =>
    qholdsGivenM (Arg.app k φ) P (Arg.app k θ)) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))
  qiffI h1 (qimpMpH h4 (qsyl (qsyl (QL.t3_26 _ _) g) (qsyl (qkfunField.atH hG P) (QL.t3_27 _ _))))  -- (1).(4)

/-! ## ✱40·7 and ✱40·71: the sign ♀ -/

/-- ✱40·7 `⊢ . s'α♀,,''β = ẑ{(∃x, y) . x ∈ α . y ∈ β . z = x ♀ y}`. PM's Dem., line by line, with the order of (∃γ)
    and (∃y) changed by ✱11·6 before "[✱38·131]"; at the line of ✱13·19 that proposition is not used, the class ♀y''α
    being given by a predicative function. ♀ has the condition `Double`, of which PM prints a part
    (PM/Star38.lean); PM's part alone is not enough for every Lean function (`not_qthm_star40_7_tagged`). -/
theorem q40_7 [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (h : Double S op) (α : Sym V (.cls k))
    (β : Sym V (.cls l)) : QThm S (sʻopLeft (opImg op) α ʻʻₖ β =ₖ
      fun z => symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ β)) (z =ₖ op x y)) :=
  qsymEqMem (qextSum _) fun φ =>
    let z := Arg.app m φ
    let A : Sym V l → Sym V (.cls m) := fun y => opRight op y ʻʻₖ α
    have h3 : ∀ θ, QThm S (iff (Arg.app (.cls m) θ ∈ₖ opLeft (opImg op) α ʻʻₖ β)
        (symEx fun y => QF.and (y ∈ₖ β) (Arg.app (.cls m) θ =ₖ A y))) := fun θ =>
      qiffTrans (QThm.mp (qsymEqTrans (QThm.mp (q38_3 h α β) (QL.t3_26 _ _)) (QThm.mp (q38_3 h α β) (QL.t3_27 _ _)))
        (qextMemCls (Arg.app (.cls m) θ) _ _)) (qsym20_3 (qextFam (l := l) _) ((Arg.isKind (.cls m)).red_p θ))
    calc (z ∈ₖ sʻopLeft (opImg op) α ʻʻₖ β)
        ≡ symEx (fun γ => QF.and (symEx fun y => QF.and (y ∈ₖ β) (γ =ₖ A y)) (z ∈ₖ γ)) :=
          qiffTrans (q40_11 _ z) (q10_11_281 fun θ => qandCongrL _ (h3 θ))        -- ✱40·11.✱38·3
      _ ≡ symEx (fun y => QF.and (y ∈ₖ β) (symEx fun γ => QF.and (γ =ₖ A y) (z ∈ₖ γ))) := qexThrough _ _ _
      _ ≡ symEx (fun y => QF.and (y ∈ₖ β) (symEx fun γ => QF.and (γ =ₖ A y)
            (symEx fun x => QF.and (x ∈ₖ α) (z =ₖ op x y)))) :=
          q10_11_281 fun η => qandCongrR _ (q10_11_281 fun θ => qiffTrans (QThm.mp (qextMemCls z (Arg.app (.cls m) θ)
            (A (Arg.app l η))) (qiffMp (QL.t5_32 _ _ _))) (qandCongrR _ (q38_131 h z (Arg.app l η) α)))  -- [✱38·131]
      _ ≡ symEx (fun y => QF.and (y ∈ₖ β) (symEx fun x => QF.and (x ∈ₖ α) (z =ₖ op x y))) :=
          q10_11_281 fun η => qandCongrR _ (qiffTrans (qex_and_perm _ _) (qand_true_left (QThm.mp
            (qsymGivenImg (opRight op (Arg.app l η)) α) (q10_11_28 fun _ => (Arg.isKind (.cls m)).symm _ _))))
                                                                                  -- the line of [✱13·19]
      _ ≡ symEx (fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ β)) (z =ₖ op x y)) :=
          qiffTrans (qiffSymm (q11_55 _ _)) (qiffTrans (q11_23 _) (q10_11_281 fun _ => q10_11_281 fun _ =>
            qiffTrans (qandPerm _ _ _) (qiffSymm (QL.t4_32 _ _ _))))

/-- ✱40·71 `⊢ . s'♀,,y''κ = (s'κ)♀,,y = ♀y''s'κ`. The first link is ✱40·38 turned, and the second ✱38·2. ✱38·31,
    which PM cites beside ✱40·38, is not used: ♀,,y''κ is ♀y'''κ by the definitions, so that nothing is asked of ♀.
    With ✱38·31 ♀ has its condition (`check_star40_71_by_star38_31`). -/
theorem q40_71 [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (κ : Sym V (.cls (.cls k))) (y : Sym V l) :
    QThm S (QF.and (sʻopRight (opImg op) y ʻʻₖ κ =ₖ opImg op (sʻκ) y) (opImg op (sʻκ) y =ₖ opRight op y ʻʻₖ sʻκ)) :=
  have h1 : QThm S (sʻopRight (opImg op) y ʻʻₖ κ =ₖ opRight op y ʻʻₖ sʻκ) :=
    qsymEqSymm (q40_38 (opRight op y) κ)                                          -- ✱40·38
  have h2 : QThm S (opImg op (sʻκ) y =ₖ opRight op y ʻʻₖ sʻκ) := q38_2 op (sʻκ) y     -- [✱38·2]
  qandI (qsymEqTrans h1 (qsymEqSymm h2)) h2

/-! ## ✱40·8 and ✱40·81 -/

/-- Under α ∈ κ . ⊃_α . R̆''α ⊂ α: `α ∈ κ . ⊃ : x ∈ α . xRy . ⊃ . y ∈ α` (✱37·171), the first line of both Dem.s. -/
theorem qhereditaryAt [Reducibility S] (R : Sym V (.rel k k)) (κ : Sym V (.cls (.cls k))) (θ : V (Ty.pred1 k.ty))
    (φ η : V k.ty) : QThm S (imp (symAll fun α => imp (α ∈ₖ κ) (R̆ₖ ʻʻₖ α ⊂ₖ α))
      (imp (Arg.app (.cls k) θ ∈ₖ κ) (imp (QF.and (Arg.app k φ ∈ₖ Arg.app (.cls k) θ)
        (symHolds (Arg.app k φ) R (Arg.app k η))) (Arg.app k η ∈ₖ Arg.app (.cls k) θ)))) :=
  qimpImpTransR (q10_1 (fun θ => imp (Arg.app (.cls k) θ ∈ₖ κ) (R̆ₖ ʻʻₖ Arg.app (.cls k) θ ⊂ₖ Arg.app (.cls k) θ)) θ)
    (qsyl (qiffMp (qsym37_171 R (Arg.app (.cls k) θ) (Arg.app (.cls k) θ))) (q11_1 (fun φ η =>
      imp (QF.and (Arg.app k φ ∈ₖ Arg.app (.cls k) θ) (symHolds (Arg.app k φ) R (Arg.app k η)))
        (Arg.app k η ∈ₖ Arg.app (.cls k) θ)) φ η))

/-- ✱40·8 `⊢ :. α ∈ κ . ⊃_α . R̆''α ⊂ α : ⊃ . R̆''s'κ ⊂ s'κ`. PM's Dem., with "[✱11·62]" and "[✱40·13]" made under
    the hypotheses α ∈ κ, x ∈ α and xRy, by ✱40·141 for ✱40·13. -/
theorem q40_8 [Reducibility S] (R : Sym V (.rel k k)) (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (symAll fun α => imp (α ∈ₖ κ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (R̆ₖ ʻʻₖ sʻκ ⊂ₖ sʻκ)) :=
  let H : QF V := symAll fun α => imp (α ∈ₖ κ) (R̆ₖ ʻʻₖ α ⊂ₖ α)
  have h2 : ∀ θ φ η, QThm S (imp H (imp (QF.and (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ))
      (imp (symHolds (Arg.app k φ) R (Arg.app k η)) (Arg.app k η ∈ₖ sʻκ)))) := fun θ φ η =>
    let α := Arg.app (.cls k) θ
    let K : QF V := QF.and (QF.and H (QF.and (α ∈ₖ κ) (Arg.app k φ ∈ₖ α))) (symHolds (Arg.app k φ) R (Arg.app k η))
    have a : QThm S (imp K (α ∈ₖ κ)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
    have b : QThm S (imp K (Arg.app k φ ∈ₖ α)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    have d : QThm S (imp K (Arg.app k η ∈ₖ α)) := qimpMpH (qcomp b (QL.t3_27 _ _))
      (qimpMpH a (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qhereditaryAt R κ θ φ η)))  -- ✱37·171 [✱11·62]
    QThm.mp (QThm.mp (qsyl (qcomp a d) (q40_141 κ α (Arg.app k η))) (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)  -- [✱40·13]
  have h3 : ∀ φ η, QThm S (imp H (imp (QF.and (Arg.app k φ ∈ₖ sʻκ) (symHolds (Arg.app k φ) R (Arg.app k η)))
      (Arg.app k η ∈ₖ sʻκ))) := fun φ η =>
    qsyl (qsyl (q10_11_21 fun θ => h2 θ φ η) (qiffMp (q10_23 _ _)))                 -- [✱40·11.✱10·23]
      (qsyl (QThm.mp (qiffMp (q40_11 κ (Arg.app k φ))) (QL.t2_06 _ _ _)) (QL.t3_31 _ _ _))
  qsyl (q10_11_21 fun φ => q10_11_21 fun η => h3 φ η) (qiffMpr (qsym37_171 R (sʻκ) (sʻκ)))  -- [✱37·171]

/-- ✱40·81 `⊢ :. α ∈ κ . ⊃_α . R̆''α ⊂ α : ⊃ . R̆''p'κ ⊂ p'κ`. PM's Dem., line by line. -/
theorem q40_81 [Reducibility S] (R : Sym V (.rel k k)) (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (symAll fun α => imp (α ∈ₖ κ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (R̆ₖ ʻʻₖ pʻκ ⊂ₖ pʻκ)) :=
  let H : QF V := symAll fun α => imp (α ∈ₖ κ) (R̆ₖ ʻʻₖ α ⊂ₖ α)
  have h1 : ∀ θ φ η, QThm S (imp H (imp (symHolds (Arg.app k φ) R (Arg.app k η))
      (imp (imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ))
        (imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app k η ∈ₖ Arg.app (.cls k) θ))))) := fun θ φ η =>
    qimpImpTransR (qsyl (qimpImpTransR (qhereditaryAt R κ θ φ η) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _)))  -- ✱37·171
        (QL.t2_04 _ _ _))                                                         -- [Exp.Comm]
      (QL.t2_77 _ _ _)                                                            -- [✱2·77] (1)
  have h2 : ∀ φ η, QThm S (imp H (imp (QF.and (Arg.app k φ ∈ₖ pʻκ) (symHolds (Arg.app k φ) R (Arg.app k η)))
      (Arg.app k η ∈ₖ pʻκ))) := fun φ η =>
    have a : QThm S
        (imp H (imp (symHolds (Arg.app k φ) R (Arg.app k η)) (imp (Arg.app k φ ∈ₖ pʻκ) (Arg.app k η ∈ₖ pʻκ)))) :=
      qimpImpTransR (qsyl (q10_11_21 fun θ => h1 θ φ η) (qiffMp (q10_21 _ _)))     -- (1).✱10·11·21·27
        (qsyl (q10_27 _ _) (qiffMpr (qimpIffCongr (qproductAt κ φ) (qproductAt κ η))))
    qsyl a (qsyl (QL.t2_04 _ _ _) (QL.t3_31 _ _ _))                                -- [Imp] (2)
  qsyl (q10_11_21 fun φ => q10_11_21 fun η => h2 φ η) (qiffMpr (qsym37_171 R (pʻκ) (pʻκ)))  -- (2).✱37·171

/-! ## The definitions and some instances checked -/

/-- ✱40·01 and ✱40·02 for a class of classes of terms, in the notation of the earlier files. -/
theorem check_star40_01 (a : Ty) : @symProduct V (.ind a) = (fun κ x => clsAll fun α => imp (α ∈ κ) (x ∈ α)) ∧
    @symSum V (.ind a) = fun κ x => clsEx fun α => QF.and (α ∈ κ) (x ∈ α) := ⟨rfl, rfl⟩

/-- ✱40·1 for terms, as printed: no premise on x, and κ any Lean function of a class. -/
theorem check_star40_1_terms [Reducibility S] {a : Ty} (κ : (V a → QF V) → QF V) (x : V a) :
    QThm S (iff (x ∈ fun x => clsAll fun α => imp (α ∈ κ) (x ∈ α)) (clsAll fun α => imp (α ∈ κ) (x ∈ α))) :=
  q40_1 (k := .ind a) κ (Arg.given_ind x)

/-- ✱40·62 for a relation between terms, as printed: no premise on R. -/
theorem check_star40_62_terms [Reducibility S] {a : Ty} (R : V a → V a → QF V) (β : V a → QF V) :
    let p : ((V a → QF V) → QF V) → V a → QF V := fun κ x => clsAll fun α => imp (α ∈ κ) (x ∈ α)
    QThm S (imp (clsNonempty β) (QF.and (descCls (𝐂 ʻ R) fun γ => p (R⃗ ʻʻ β) ⊂ γ)
      (descCls (𝐂 ʻ R) fun γ => p (R⃖ ʻʻ β) ⊂ γ))) := q40_62 (k := .ind a) (Arg.given_rel R) β

/-- ✱40·7 at |: "suppose α and β are both classes of relations; then s'α|,,''β will be all relative products R | S
    obtained by choosing R in the class α and S in the class β" (p. 330). λ and μ are any classes of relations. -/
theorem check_star40_7_relProd [Reducibility S] {a b c : Ty} (lam : (V a → V b → QF V) → QF V)
    (μ : (V b → V c → QF V) → QF V) :
    QThm S (relClsEq
      (sʻopLeft (k := .cls (.rel (.ind a) (.ind b))) (l := .rel (.ind b) (.ind c)) (m := .cls (.rel (.ind a) (.ind c)))
        (opImg QF.relProd) lam ʻʻₖ μ)
      fun T => relEx fun R => relEx fun S' => QF.and (QF.and (relClsMem R lam) (relClsMem S' μ)) (relEq T (R ❘ S'))) :=
  q40_7 (k := .rel (.ind a) (.ind b)) (l := .rel (.ind b) (.ind c)) (m := .rel (.ind a) (.ind c)) .relProd lam μ

/-- "Thus ⊢ : ∃!κ . ≡ . p'κ ⊂ s'κ" (p. 323). y is a thing of the kind of the members of κ's members: as in ✱24·52,
    the statement needs that there is one. -/
theorem check_star40_23_iff [Reducibility S] (κ : Sym V (.cls (.cls k))) (y : V k.ty) :
    QThm S (iff (∃!ₖ κ) (pʻκ ⊂ₖ sʻκ)) :=
  let x := Arg.app k y
  have h1 : QThm S (imp (.neg (∃!ₖ κ)) (x ∈ₖ pʻκ)) := qsyl (q10_53 _ _) (qiffMpr (qproductAt κ y))
  have h2 : QThm S (imp (x ∈ₖ sʻκ) (∃!ₖ κ)) := qsyl (qiffMp (q40_11 κ x)) (qsyl (q10_5 _ _) (QL.t3_26 _ _))
  have h3 : QThm S (imp (pʻκ ⊂ₖ sʻκ) (imp (.neg (∃!ₖ κ)) (∃!ₖ κ))) :=
    qsyl (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ pʻκ) (Arg.app k φ ∈ₖ sʻκ)) y) (qimpCongr h1 h2)
  qiffI (q40_23 κ) (qsyl h3 (QL.t2_18 _))

/-- "If β = Λ, p'R⃗''β = V and R''β = Λ" (p. 320), said of ✱40·61. -/
theorem check_star40_61_null [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (β =ₖ Λₖ) (QF.and (pʻR⃗ₖ ʻʻₖ β =ₖ 𝐕ₖ) (R ʻʻₖ β =ₖ Λₖ))) :=
  have c : ∀ {m : Arg} (T : Sym V (.rel m l)), QThm S (imp (β =ₖ Λₖ) (T ʻʻₖ β =ₖ Λₖ)) := fun {m} T =>
    qsyl (qcomp (Kind.imgCongr (Arg.isKind m) (Arg.isCls m) (Arg.isCls l) (Arg.isRel m l) T β Λₖ)
      (QThm.mp (qsym37_29 T) (QL.t2_02 _ _))) ((Arg.isKind (.cls m)).trans _ _ _)
  qcomp (qsyl (c R⃗ₖ) (q40_2 _)) (c R)

/-- ✱40·71's first link by ✱38·31, which PM cites and which has the condition on ♀. -/
theorem check_star40_71_by_star38_31 [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (h : Double S op)
    (κ : Sym V (.cls (.cls k))) (y : Sym V l) :
    QThm S (sʻopRight (opImg op) y ʻʻₖ κ =ₖ opRight op y ʻʻₖ sʻκ) :=
  have e := q38_31 h κ y
  have e1 := QThm.mp e (QL.t3_26 _ _)
  qsymEqTrans (QThm.mp (qsymEqTrans (qsymEqTrans (QThm.mp e1 (QL.t3_26 _ _)) (QThm.mp e1 (QL.t3_27 _ _)))
    (QThm.mp e (QL.t3_27 _ _))) (qsumCongr _ _)) (qsymEqSymm (q40_38 (opRight op y) κ))

/-! ## What the premises are for -/

/-- The implication of ✱40·1 from left to right, for any x. -/
theorem check_star40_1_half [Reducibility S] (κ : Sym V (.cls (.cls k))) (x : Sym V k) :
    QThm S (imp (x ∈ₖ pʻκ) (symAll fun α => imp (α ∈ₖ κ) (x ∈ₖ α))) :=
  qofMem (qextProduct κ) (pʻκ) (fun φ => qiffMp (qproductAt κ φ)) x

/-- If ✱40·1 holds at κ = Λ, then x is given by a predicative function. -/
theorem check_star40_1_given_needed [Reducibility S] (x : Sym V k)
    (h : QThm S (iff (x ∈ₖ pʻΛₖ) (symAll fun α => imp (α ∈ₖ (Λₖ : Sym V (.cls (.cls k)))) (x ∈ₖ α)))) :
    QThm S (symGiven x) :=
  QThm.mp (QThm.mp (q10_11 fun θ => QThm.mp (qsym24_105 (Arg.app (.cls k) θ)) (QL.t2_21 _ _)) (qiffMpr h))
      (qmemGiven x _)

/-- If ✱40·62 holds for R at a β that has a member, then R is given by a predicative function. -/
theorem check_star40_62_given_needed [Reducibility S] (R : Sym V (.rel k k)) {β : Sym V (.cls k)}
    (hβ : QThm S (∃!ₖ β)) (h : QThm S (imp (∃!ₖ β) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => pʻR⃗ₖ ʻʻₖ β ⊂ₖ γ)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => pʻR⃖ₖ ʻʻₖ β ⊂ₖ γ)))) : QThm S (symGiven R) :=
  QThm.mp (QThm.mp (QThm.mp hβ h) (QL.t3_26 _ _)) (qsyl (Kind.descE _) (qfnGiven 𝐂ₖ R))

section CounterModels
/-- ✱40·1 is not a theorem for all Lean functions κ and x, x being a class of classes, in any system. -/
theorem not_qthm_star40_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.cls (.cls (.ind .ind)))))) (x : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (x ∈ₖ pʻκ) (symAll fun α => imp (α ∈ₖ κ) (x ∈ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _
      (check_star40_1_given_needed (k := .cls (.cls (.ind .ind))) tagExpr (qthm_withRed (h _ tagExpr)))

/-- That identical classes have equivalent `tagExpr` is not a theorem of any system. -/
theorem not_qthm_tagExpr_ext {S : Sys tagModel.den}
    (e : ∀ φ θ : tagModel.den (Ty.pred1 .ind), QThm S
        (imp (clsEq (pf θ) (pf φ)) (iff (tagExpr (pf θ)) (tagExpr (pf φ))))) :
    False :=
  not_qthm_tagExpr S (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ =>
    QThm.mp (qsyl (e φ θ) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))) (q10_27 _ _))

/-- X̂Ŷ(tagExpr X), a relation between classes of terms that no predicative function gives. -/
@[reducible] def taggedRel : Sym tagModel.den (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) := fun X _ => tagExpr X

/-- That some φ! gives it is not a theorem of any system. -/
theorem not_qthm_taggedRel_given (S : Sys tagModel.den) : ¬ QThm S (symGiven taggedRel) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let k : Arg := .cls (.ind .ind)
  let o : tagModel.den (Ty.pred1 .ind) := tagModel.lam1 fun _ => true
  have r := fun φ => QThm.mp (qthm_withRed h) ((Arg.isRel k k).holdsRed (Arg.isKind k) (Arg.isKind k) taggedRel φ o)
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qimpIffTransL (qiffSymm (r θ)) (qimpIffTransR (qextHoldsL taggedRel (Arg.app k o) (pf θ) (pf φ)) (r φ))

/-- ✱40·62 is not a theorem for every Lean function R of two classes of terms, in any system. -/
theorem not_qthm_star40_62_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls (.ind .ind)) (.cls (.ind .ind))))
        (β : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (∃!ₖ β) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => pʻR⃗ₖ ʻʻₖ β ⊂ₖ γ)
        (symDesc (𝐂ₖ ʻₖ R) fun γ => pʻR⃖ₖ ʻʻₖ β ⊂ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let k : Arg := .cls (.ind .ind)
  not_qthm_taggedRel_given _ (check_star40_62_given_needed taggedRel (β := 𝐕ₖ)
    (QThm.mp Kind.exists_pred1 (q10_11_28 fun φ => QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (QL.t2_02 _ _)))
    (qthm_withRed (h _ _)))

/-- ✱40·7 is not a theorem for α ♀ β = ẑ(tagExpr α) (`taggedOp`, PM/Star38.lean), of which PM's printed condition
    E!(x ♀ y) holds (`check_star38_tagged_E`), in any system. All the letters are classes of classes of terms that
    predicative functions give: x ♀ y must be the same for identical x. -/
theorem not_qthm_star40_7_tagged (S : Sys tagModel.den) :
    ¬ ∀ α β : Sym tagModel.den (.cls (.cls (.ind .ind))),
      QThm S (sʻopLeft (l := .cls (.ind .ind)) (m := .cls (.cls (.ind .ind)))
          (opImg (k := .cls (.ind .ind)) (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) taggedOp) α ʻʻₖ β =ₖ
        fun z => symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ β)) (z =ₖ taggedOp x y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let S' : Sys tagModel.den := ⟨S.compr, true, S.style⟩
  let k : Arg := .cls (.ind .ind)
  let o : tagModel.den (Ty.pred1 .ind) := tagModel.lam1 fun _ => true
  let N : Sym tagModel.den k := Arg.app k o
  let W : Sym tagModel.den (.cls k) := 𝐕ₖ
  let T : Sym tagModel.den (.rel k k) := opRight (k := k) (l := k) (m := k) taggedOp N
  let F : Sym tagModel.den k → Sym tagModel.den (.cls k) := fun _ => T ʻʻₖ W
  let z : Sym tagModel.den k := taggedOp N N
  have hF : KFun S' F := ⟨fun _ => qsymGivenImg T W, fun _ _ =>
    QThm.mp ((Arg.isKind (.cls k)).reflX (qsymGivenImg T W)) (QL.t2_02 _ _)⟩
  have hz : QThm S' (symGiven z) := Arg.given_cls z
  have mV : ∀ φ, QThm S' (Arg.app k φ ∈ₖ W) := fun φ => qsym24_104 ((Arg.isKind k).red_p φ)
  -- z is a member of the right side
  have r : QThm S' (z ∈ₖ sʻ(fun γ y => γ =ₖ F y) ʻʻₖ W) :=
    QThm.mp (QThm.mp (QThm.mp (qandI (qandI (mV o) (mV o)) ((Arg.isKind k).reflX hz)) (qsyl
        (q10_24 (fun η => QF.and (QF.and (N ∈ₖ W) (Arg.app k η ∈ₖ W)) (z =ₖ taggedOp N (Arg.app k η))) o)
        (q10_24 (fun φ => symEx fun y => QF.and (QF.and (Arg.app k φ ∈ₖ W) (y ∈ₖ W))
            (z =ₖ taggedOp (Arg.app k φ) y)) o)))
      (qiffMpr (qsym20_3
          (ψ := fun z => symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ W) (y ∈ₖ W)) (z =ₖ taggedOp x y))
        (Kind.ext_ex fun _ => Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
            (Kind.ext_eqL (Arg.isKind k) _)) hz)))
      (qiffMpr (QThm.mp (qthm_withRed (h W W)) (qextMemCls z _ _)))
  -- and so some φ! gives T, x̂ŷ(x = taggedOp y)
  have g1 : QThm S' (imp (z ∈ₖ F N) (symGiven T)) := qsyl (qiffMp (qsym37_1 T W z)) (QThm.mp (q10_11 fun _ =>
    qsyl (QL.t3_27 _ _) (qholdsGivenM z T _)) (qiffMp (q10_23 _ _)))
  have g0 : ∀ θ η, QThm S' (imp (symHolds (Arg.app (.cls k) θ) (fun γ y => γ =ₖ F y) (Arg.app k η))
      (Arg.app (.cls k) θ =ₖ F N)) := fun θ η => qiffMp (hF.holds (Arg.app (.cls k) θ) ((Arg.isKind k).red_p η))
  have g2 : ∀ θ, QThm S' (imp (Arg.app (.cls k) θ ∈ₖ (fun γ y => γ =ₖ F y) ʻʻₖ W) (Arg.app (.cls k) θ =ₖ F N)) :=
      fun θ =>
    qsyl (qiffMp (qsym37_1 _ W (Arg.app (.cls k) θ))) (QThm.mp (q10_11 fun η => qsyl (QL.t3_27 _ _) (g0 θ η))
      (qiffMp (q10_23 _ _)))
  have g : QThm S' (symGiven T) := QThm.mp r (qsyl (qiffMp (q40_11 _ z)) (QThm.mp (q10_11 fun θ =>
    qsyl (QThm.mp (qsyl (g2 θ) (qsyl (qextMemCls z _ _) (QL.t3_26 _ _))) (QL.t3_31 _ _ _)) g1) (qiffMp (q10_23 _ _))))
  have t := fun φ θ => QThm.mp g ((Arg.isRel k k).holdsRed (Arg.isKind k) (Arg.isKind k) T φ θ)
  -- so that identical x and y have identical taggedOp
  have c : ∀ φ θ, QThm S' (imp (symEq (k := k) (Arg.app k θ) (Arg.app k φ))
      (symEq (k := k) (taggedOp (Arg.app k θ) N) (taggedOp (Arg.app k φ) N))) :=
    fun φ θ => qsyl (q10_11_21 fun η => qimpIffTransL (qiffSymm (t η θ))
        (qimpIffTransR (qextHoldsR T (Arg.app k η) _ _) (t η φ)))
      (qiffMp ((Arg.isKind k).s183 (Arg.given_cls (taggedOp (Arg.app k θ) N)) (taggedOp (Arg.app k φ) N)))
  let u : tagModel.den .ind := ()
  have d : ∀ φ θ, QThm S' (imp (symEq (k := k) (taggedOp (pf θ) N) (taggedOp (pf φ) N))
      (iff (tagExpr (pf θ)) (tagExpr (pf φ)))) := fun φ θ =>
    qimpIffTransL (qiffSymm (q20_3 (fun _ => tagExpr (pf θ)) u)) (qimpIffTransR
      ((Kind.isCls_cls.memEq u) (taggedOp (pf θ) N) (taggedOp (pf φ) N)) (q20_3 (fun _ => tagExpr (pf φ)) u))
  not_qthm_tagExpr_ext (S := S') fun φ θ => qsyl (c φ θ) (d φ θ)
end CounterModels

end PM
