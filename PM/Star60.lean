import PM.KindParts
/-!
  ✱60: the sub-classes of a given class (1910 print, pp. 406–411; summary p. 406, numbered items pp. 407–411). The
  print has 51 numbered items: the definitions ✱60·01 to ✱60·04 (p. 407) and 47 propositions, ✱60·1 to ✱60·72. All 47
  are proved here.

    ✱60·01   Cl = κ̂α̂{κ = β̂(β ⊂ α)}               Df   (`QF.symCl`, `𝐂𝐥ₖ`)
    ✱60·02   Cl ex = κ̂α̂{κ = β̂(β ⊂ α . ∃!β)}       Df   (`QF.symClEx`, `𝐂𝐥𝐞𝐱ₖ`)
    ✱60·03   Cls² = Cl'Cls                       Df   (`QF.symCls2`, `𝐂𝐥𝐬²ₖ`)
    ✱60·04   Cls³ = Cl'Cls²                      Df   (`QF.symCls3`, `𝐂𝐥𝐬³ₖ`)
  Cl'α is the class of all sub-classes of α, α itself and Λ among them, and Cl ex'α the class of those that are not
  empty. Cls² and Cls³ are descriptions, as Cl'Cls is one. They occur in ✱60·7, ✱60·71 and ✱60·72 only.

  Kinds of argument. α, β, γ, δ and ρ are classes of things of any one kind (`Arg`, PM/Star38.lean), and κ is a class
  of such classes. The kind is a parameter of each proposition; in ✱60·362, ·37, ·39, ·6, ·61 and ·62 it is that of x
  and y.

  Cl and Cl ex belong to functions of α (`qrelCl`, `qrelClEx`; PM/KindParts.lean): for an α that some φ! gives, Cl'α is
  the class β̂(β ⊂ α). What the proofs share with those of ✱61 is in PM/KindParts.lean.

  Conditions that PM does not print. In 24 of the 47 it is, of one or two letters, that some φ! gives the letter
  (`symGiven`), of a class α that (∃φ) . α = ẑ(φ!z). PM proves this of every class (✱20·151), and its letters for a
  class stand for nothing else. A Lean letter may be any Lean function of its type, and of some of these it is not a
  theorem (`taggedCls`, PM/Star50.lean).
  - α in ✱60·1, ·11 to ·15, ·24, ·3, ·31, ·34, ·5, ·501, ·51, ·61 and ·7; α and β in ·2 and ·45; γ in ·4; β and γ in
    ·43; β in ·52 and ·53; x in ·362 and ·37; x and y in ·39: 28 letters.
  - Where the letter is a term or a class of terms it is a theorem (`Arg.given_ind`, `Arg.given_cls`;
    `check_star60_terms`). PM/Star50.lean and PM/Star51.lean say for which other letters it is.
  - Without its condition none of the 24 is a theorem for every Lean function (the counter-models at the end, one for
    each letter). The other 23 ask nothing of their letters: each member of an equivalence, or a hypothesis, asserts
    what is wanted, or no letter of the proposition needs it.
  - In ✱60·1, ·11, ·2, ·43, ·45, ·52 and ·53 it is for one of the two implications only; the other holds without it
    (`check_star60_halves`). For fixed letters it is enough in these seven and in ✱60·4 that one side imply the
    condition: the right member in ✱60·1, ·11, ·2 and ·43, the left member in ✱60·45, ·52 and ·53, and the whole
    hypothesis in ✱60·4 (`check_star60_1_less` and those after it).

  Scope, as in PM/Star51.lean: each printed Cl'α, Cl ex'α, ι'x, 0 and Cls² has the smallest printed proposition around
  it as its scope; the description written first has the larger scope. In Cl'ι'x, ι'ι'x, Cl'(ι'x ∪ ι'y), ι'(ι'x ∪ ι'y)
  and Cl'Cls² the inner descriptions have the scope of ✱30·02. s'κ, p'κ and Cl''κ are classes here and no descriptions
  (PM/Star40.lean). "β, γ ∈ Cl'α" is β ∈ Cl'α . γ ∈ Cl'α (✱20·04). Products and sums of several terms are grouped from
  the left (✱4·34, ✱22·7).

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed. One slip was found in it, in the last line of the Dem. of
  ✱60·53, "γ ∈ p'Cl''κ" for β ∈ p'Cl''κ, which the authors correct in Vol II ("Additional Errata to Volume I", p.
  [viii]). The transcription has that correction, and differs from the print in three statements: it has "∃!" for the E!
  of ✱60·14 and ✱60·15, and the statement of ✱60·371 in the place of that of ✱60·38. The second edition changes no
  statement of ✱60 (1925, pp. 389–392).

  The ledger `data/star60_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q60_1` is ✱60·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱60·01 `Cl = κ̂α̂{κ = β̂(β ⊂ α)}` Df (p. 407): "the relation to a class α of the class of all its sub-classes" (p.
    406). -/
@[reducible] def symCl : Sym V (.rel (.cls (.cls k)) (.cls k)) := fun κ α => symEq κ fun β => symSub β α
/-- ✱60·02 `Cl ex = κ̂α̂{κ = β̂(β ⊂ α . ∃!β)}` Df (p. 407): the relation to α of the class of its sub-classes that are
    not empty. -/
@[reducible] def symClEx : Sym V (.rel (.cls (.cls k)) (.cls k)) := fun κ α =>
  symEq κ fun β => QF.and (symSub β α) (symNonempty β)
/-- ✱60·03 `Cls² = Cl'Cls` Df (p. 407): the condition of the description Cl'Cls. -/
@[reducible] def symCls2 : Sym V (.cls (.cls (.cls k))) → QF V := symFn symCl symCls
/-- ✱60·04 `Cls³ = Cl'Cls²` Df (p. 407): the condition of the description Cl'Cls², in which Cl'Cls has the scope of
    ✱30·02. -/
@[reducible] def symCls3 : Sym V (.cls (.cls (.cls (.cls k)))) → QF V := symFnVia symCl (fun μ => μ) symCls2
end QF

/-- Cl (✱60·01) -/
scoped notation "𝐂𝐥ₖ" => QF.symCl
/-- Cl ex (✱60·02) -/
scoped notation "𝐂𝐥𝐞𝐱ₖ" => QF.symClEx
/-- Cls² (✱60·03) -/
scoped notation "𝐂𝐥𝐬²ₖ" => QF.symCls2
/-- Cls³ (✱60·04) -/
scoped notation "𝐂𝐥𝐬³ₖ" => QF.symCls3

variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-! ## The functions to which Cl and Cl ex belong -/

/-- Cl belongs to β̂(β ⊂ α) as a function of α. -/
theorem qrelCl [Reducibility S] :
    KRel S (𝐂𝐥ₖ : Sym V (.rel (.cls (.cls k)) (.cls k))) (symParts fun β α => β ⊂ₖ α) := qrelPart qextSubL qextSubR
/-- β ⊂ α . ∃!β is extensional in β. -/
theorem qextSubEx [Reducibility S] (α : Sym V (.cls k)) :
    Kind.Ext S (Arg.el (.cls k)) fun β => QF.and (β ⊂ₖ α) (∃!ₖ β) := Kind.ext_and (qextSubL α) qextNonempty
/-- Cl ex belongs to β̂(β ⊂ α . ∃!β) as a function of α. -/
theorem qrelClEx [Reducibility S] :
    KRel S (𝐂𝐥𝐞𝐱ₖ : Sym V (.rel (.cls (.cls k)) (.cls k))) (symParts fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)) :=
  qrelPart qextSubEx fun β => Kind.ext_and (qextSubR β) (Kind.ext_const _)
/-- ✱24·58 with its two factors joined: `β ⊂ α . ∃!β . ⊃ . ∃!α` -/
theorem qsubNonempty [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp (QF.and (β ⊂ₖ α) (∃!ₖ β)) (∃!ₖ α)) :=
  qexR fun φ => qsyl (qsyl (QL.t3_22 _ _) (qsym22_46 β α _)) (q10_24 (fun φ => Arg.app k φ ∈ₖ α) φ)
/-- So β ⊂ α . ∃!β asserts that predicative functions give β and α. -/
theorem qsubGiven [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (β ⊂ₖ α) (∃!ₖ β)) (QF.and (symGiven β) (symGiven α))) :=
  qcomp (qsyl (QL.t3_27 _ _) (qnonemptyGiven β)) (qsyl (qsubNonempty α β) (qnonemptyGiven α))

/-! ## ✱60·1 to ✱60·24 -/

/-- ✱60·1 `⊢ : κ Cl α . ≡ . κ = β̂(β ⊂ α)` [✱21·3 . (✱60·01)] ✱21·3 is there for things of any kind (`KRel.val`). α has
    the premise that some φ! gives it, which PM does not print; it is for the implication from right to left
    (`not_qthm_star60_1_without_given`). -/
theorem q60_1 [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symHolds κ 𝐂𝐥ₖ α) (κ =ₖ fun β => β ⊂ₖ α)) := qrelCl.val κ hα
/-- ✱60·11 `⊢ : κ Cl ex α . ≡ . κ = β̂(β ⊂ α . ∃!β)` [✱21·3 . (✱60·02)] As ✱60·1, with its premise for α
    (`not_qthm_star60_11_without_given`). -/
theorem q60_11 [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symHolds κ 𝐂𝐥𝐞𝐱ₖ α) (κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β))) := qrelClEx.val κ hα
/-- ✱60·12 `⊢ . Cl'α = β̂(β ⊂ α)` [✱30·3 . ✱60·1] α has the premise of ✱60·1, since Cl'α is a description
    (`not_qthm_star60_12_without_given`). -/
theorem q60_12 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => κ =ₖ fun β => β ⊂ₖ α) :=
  (Arg.isKind _).descIs (qrelCl.1.1 α) fun χ => q60_1 (Arg.app _ χ) hα
/-- ✱60·13 `⊢ . Cl ex'α = β̂(β ⊂ α . ∃!β)` [✱30·3 . ✱60·11] α has the premise of ✱60·12
    (`not_qthm_star60_13_without_given`). -/
theorem q60_13 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β)) :=
  (Arg.isKind _).descIs (qrelClEx.1.1 α) fun χ => q60_11 (Arg.app _ χ) hα
/-- ✱60·14 `⊢ . E!Cl'α` [✱60·12 . ✱14·21] α has the premise of ✱60·12 (`not_qthm_star60_14_without_given`). -/
theorem q60_14 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (symE (𝐂𝐥ₖ ʻₖ α)) :=
  QThm.mp (q60_12 hα) (Kind.descE _)
/-- ✱60·15 `⊢ . E!Cl ex'α` [✱60·13 . ✱14·21] α has the premise of ✱60·12 (`not_qthm_star60_15_without_given`). -/
theorem q60_15 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (symE (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) :=
  QThm.mp (q60_13 hα) (Kind.descE _)

/-- ✱60·2 `⊢ : β ∈ Cl'α . ≡ . β ⊂ α` [✱60·12 . ✱20·33] α and β have the premise that some φ! gives them, which PM does
    not print; it is for the implication from right to left (`not_qthm_star60_2_without_given_alpha`,
    `not_qthm_star60_2_without_given_beta`). -/
theorem q60_2 [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (β ⊂ₖ α)) := qrelCl.partMem qextSubL hα hβ
/-- ✱60·21 `⊢ : β ∈ Cl ex'α . ≡ . β ⊂ α . ∃!β` [✱60·13 . ✱20·33] Nothing is asked of α and β: each member asserts that
    some φ! gives them (`qsubGiven`). -/
theorem q60_21 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => β ∈ₖ κ) (QF.and (β ⊂ₖ α) (∃!ₖ β))) :=
  qrelClEx.partAny qextSubEx (qsubGiven α β)
/-- ✱60·22 `⊢ : β ∈ Cl ex'α . ≡ . β ∈ Cl'α . ∃!β` [✱60·2·21] ✱60·2 is used under what each member asserts, that some φ!
    gives α and β (`KRel.partEx`). Nothing is asked of them. -/
theorem q60_22 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => β ∈ₖ κ) (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (∃!ₖ β))) :=
  qrelCl.partEx qextSubL qrelClEx qextNonempty (qsubGiven α β)
/-- ✱60·23 `⊢ : β ∈ Cl ex'α . ≡ . β ∈ Cl'α − ι'Λ` [✱60·22 . ✱53·52] ✱53·52 is used for the class that Cl'α is, in its
    scope; the factor ∃!β is first brought there (`qdescAnd`). Nothing is asked of α and β. -/
theorem q60_23 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => β ∈ₖ κ)
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => β ∈ₖ κ −ₖ μ)) :=
  qiffTrans (q60_22 α β) (qiffTrans (qdescAnd _ _ _) (qdescIff _ fun _ => q53_52 β _))  -- ✱60·22 [✱53·52]
/-- ✱60·24 `⊢ . Cl ex'α = Cl'α − ι'Λ` [✱60·23 . ✱20·43] The hint, for the classes, which are then put for the
    descriptions. α has the premise of ✱60·12 (`not_qthm_star60_24_without_given`). -/
theorem q60_24 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ α) fun lam =>
      symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => κ =ₖ lam −ₖ μ) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  have i := qrelIota.is (qgivenNull (S := S) (V := V) (k := k))
  have c := qrelCl.is hα
  have e := qrelClEx.is hα
  QThm.mp (qsymEqI (qrelClEx.1.1 α) (qgivenInter _ _) fun φ =>
      qiffTrans (qiffSymm (e.at (qextMemCls _))) (qiffTrans (q60_23 α (Arg.app (.cls k) φ))  -- ✱60·23.✱20·43
        (c.at2 i (fun μ => (qmapInterL (−ₖμ)).ext (qextMemCls _)) fun κ => (qmapDiffR κ).ext (qextMemCls _))))
    (qiffMpr (e.at3 c i (fun _ _ => Kind.ext_eqL hC _) (fun κ μ => (qmapInterL (−ₖμ)).ext (Kind.ext_eqR hC κ))
      fun κ lam => (qmapDiffR lam).ext (Kind.ext_eqR hC κ)))

/-! ## ✱60·3 to ✱60·361 -/

/-- ✱60·3 `⊢ . Λ ∈ Cl'α` [✱24·12 . ✱60·2] α has the premise of ✱60·12 (`not_qthm_star60_3_without_given`). -/
theorem q60_3 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => Λₖ ∈ₖ κ) := QThm.mp (qsym24_12 α) (qiffMpr (q60_2 hα qgivenNull))
/-- ✱60·31 `⊢ . ∃!Cl'α` [✱60·3 . ✱10·24] α has the premise of ✱60·12 (`not_qthm_star60_31_without_given`). -/
theorem q60_31 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => ∃!ₖ κ) := QThm.mp (q60_3 hα) (qdescMono _ fun _ => qexOfMem Λₖ _)
/-- ✱60·32 for the classes that Cl'Λ and ι'Λ are. PM's Dem., line by line. -/
theorem qclNull [Reducibility S] : QThm S ((fun β : Sym V (.cls k) => β ⊂ₖ Λₖ) =ₖ symUnit Λₖ) :=
  qsymEqI (qrelCl.1.1 Λₖ) (qkfunUnit.1 Λₖ) fun φ => qiffTrans (qrelCl.partAt Λₖ φ)
    (qiffTrans (qiffSymm (qsym24_13 ((Arg.isKind (.cls k)).red_p φ)))              -- ✱60·2.✱24·13
      (qiffSymm (qmemUnit _ Λₖ)))                                                 -- [✱51·15]
/-- ✱60·32 `⊢ . Cl'Λ = ι'Λ`. PM's Dem., line by line, for the classes (`qclNull`), which are then put for the
    descriptions. -/
theorem q60_32 [Reducibility S] : QThm S (symDesc (𝐂𝐥ₖ ʻₖ (Λₖ : Sym V (.cls k))) fun κ =>
    symDesc (ιₖ ʻₖ Λₖ) fun μ => κ =ₖ μ) :=
  (qrelCl.is qgivenNull).eq (qrelIota.is qgivenNull) .id .id qclNull
/-- ✱60·321 `⊢ : α = Λ . ≡ . Cl'α = ι'α`. PM's Dem. for the classes (`KRel.partOnly`). In (2) PM reads the identity as
    β ⊂ α . ≡_β . β = α and takes Λ for β; here Λ is taken at once, as a member of the two classes. Nothing is asked of
    α: each member asserts that some φ! gives it. -/
theorem q60_321 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α =ₖ Λₖ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ α) fun μ => κ =ₖ μ)) :=
  qrelCl.partOnly qextSubL qgivenNull qsym24_12 qclNull α
/-- Cl ex'Λ = Λ for the class that Cl ex'Λ is. PM's Dem. of ✱60·33, but for line (1): at every value of the apparent
    variable β, ✱60·21 gives β ⊂ Λ . ∃!β and ✱24·13 replaces β ⊂ Λ by β = Λ. PM goes by way of β ∈ ι'Λ. -/
theorem qclExNull [Reducibility S] : QThm S ((fun β : Sym V (.cls k) => QF.and (β ⊂ₖ Λₖ) (∃!ₖ β)) =ₖ Λₖ) :=
  QThm.mp (q10_11 fun φ => QThm.mp (QL.t3_24 _) (qiffMpr (qiffNeg (qiffTrans (qrelClEx.partAt Λₖ φ)
      (qandIffCongr (qiffSymm (qsym24_13 ((Arg.isKind (.cls k)).red_p φ)))         -- ✱60·21.✱24·13·54 (1)
        (QThm.mp ((Arg.isKind (.cls k)).red_p φ) (qsym24_54Under (QL.t2_08 _))))))))  -- (1).✱3·24 (2)
    (qiffMp (qsym24_15 (qrelClEx.1.1 Λₖ)))                                        -- (2).✱10·11.✱24·15
/-- ✱60·33 `⊢ . Cl ex'Λ = Λ ∩ Cls`. PM's Dem. for the class, but for a step in line (1) (`qclExNull`). "Λ ∩ Cls" is
    written "to indicate that the Λ concerned is of higher type than the Λ on the left" (p. 408); that it is Λ is
    `qinterCls`, which PM leaves out. -/
theorem q60_33 [Reducibility S] :
    QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (Λₖ : Sym V (.cls k))) fun κ => κ =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ) :=
  (qrelClEx.is qgivenNull).eqL .id (qsymEqTrans qclExNull (qsymEqSymm (qinterCls qgivenNull)))
/-- ✱60·34 `⊢ . α ∈ Cl'α` [✱22·42 . ✱60·2] α has the premise of ✱60·12 (`not_qthm_star60_34_without_given`). -/
theorem q60_34 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => α ∈ₖ κ) := QThm.mp (qsym22_42 α) (qiffMpr (q60_2 hα hα))
/-- ✱60·35 `⊢ : ∃!α . ⊃ . α ∈ Cl ex'α` [✱60·22·34] ✱60·34 is taken under ∃!α, which asserts that some φ! gives α, so
    that nothing is asked of α. -/
theorem q60_35 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => α ∈ₖ κ)) :=
  qsyl (qcomp (qmprIff (qput (qsym22_42 α)) (qrelCl.partUnder qextSubL (qnonemptyGiven α) (qnonemptyGiven α)))
    (QL.t2_08 _)) (qiffMpr (q60_22 α α))
/-- ✱60·36 `⊢ : ∃!α . ⊃ . ∃!Cl ex'α` [✱60·35 . ✱10·24] -/
theorem q60_36 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => ∃!ₖ κ)) :=
  qsyl (q60_35 α) (qdescMono _ fun _ => qexOfMem α _)
/-- ✱60·361 `⊢ : ∃!α . ≡ . ∃!Cl ex'α` [✱60·36·33] ✱60·33 is used for the class (`qclExNull`), with ✱24·51
    (`KRel.partNone`). ∃!Cl ex'α asserts that some φ! gives α; under that condition ∼∃!α implies α = Λ, and then Cl
    ex'α has no members. Nothing is asked of α. -/
theorem q60_361 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (∃!ₖ α) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => ∃!ₖ κ)) :=
  qiffI (q60_36 α) (qrelClEx.partNone qclExNull (qsyl (qsym24_51Under (QL.t2_08 _)) (QL.t3_26 _ _)))

/-! ## ✱60·362 to ✱60·391: the sub-classes of ι'x and of ι'x ∪ ι'y -/

section Unit
variable {x : Sym V k}
/-- ✱60·362 for the classes, for an x that a predicative function gives: [✱51·401 . ✱60·2]. -/
theorem qclUnit [Reducibility S] (hx : QThm S (symGiven x)) :
    QThm S ((fun β => β ⊂ₖ symUnit x) =ₖ symUnit (Λₖ : Sym V (.cls k)) ∪ₖ symUnit (symUnit x)) :=
  qsymEqI (qrelCl.1.1 _) (qgivenUnion _ _) fun φ => qiffTrans (qrelCl.partAt _ φ)
    (qiffTrans (qsubUnit ((Arg.isKind (.cls k)).red_p φ) hx) (qiffSymm (qmemCouple _ _ _)))
/-- ✱60·362 `⊢ . Cl'ι'x = ι'Λ ∪ ι'ι'x` [✱51·401 . ✱60·2] The hint, for the classes (`qclUnit`); ✱51·232 takes the
    members of the sum. In Cl'ι'x and ι'ι'x the inner ι'x has the scope of ✱30·02. x has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star60_362_without_given`). -/
theorem q60_362 [Reducibility S] (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂𝐥ₖ (fun β => β) (ιₖ ʻₖ x)) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ =>
      symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun ν => κ =ₖ μ ∪ₖ ν) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  QThm.mp (qclUnit hx) (qiffMpr ((qrelCl.via1 (qrelIota.is hx)).at3 (qrelIota.is qgivenNull)
    (qrelIota.via1 (qrelIota.is hx)) (fun _ _ => Kind.ext_eqL hC _)
    (fun κ ν => (qmapUnionL ν).ext (Kind.ext_eqR hC κ)) fun κ μ => (qmapUnionR μ).ext (Kind.ext_eqR hC κ)))
/-- ✱60·37 for the classes, for an x that a predicative function gives. PM's Dem., with the two factors exchanged for
    ✱51·4. -/
theorem qclExUnit [Reducibility S] (hx : QThm S (symGiven x)) :
    QThm S ((fun β => QF.and (β ⊂ₖ symUnit x) (∃!ₖ β)) =ₖ symUnit (symUnit x)) :=
  have i := qrelIota.is hx
  qsymEqI (qrelClEx.1.1 _) (qkfunUnit.1 _) fun φ => qiffTrans (qrelClEx.partAt _ φ) (qiffTrans (QL.t4_3 _ _)  -- ✱60·21
    (qiffTrans (qiffTrans (qandCongrR _ (qiffSymm (i.at (qextSubR _)))) (qiffTrans (q51_4 _ x)  -- [✱51·4]
      (i.at (Kind.ext_eqR (Arg.isKind (.cls k)) _)))) (qiffSymm (qmemUnit _ _))))  -- [✱51·15]
/-- ✱60·37 `⊢ . Cl ex'ι'x = ι'ι'x`. PM's Dem. for the classes (`qclExUnit`). x has the premise of ✱60·362
    (`not_qthm_star60_37_without_given`). -/
theorem q60_37 [Reducibility S] (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂𝐥𝐞𝐱ₖ (fun β => β) (ιₖ ʻₖ x)) fun κ =>
      symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun μ => κ =ₖ μ) :=
  (qrelClEx.via1 (qrelIota.is hx)).eq (qrelIota.via1 (qrelIota.is hx)) .id .id (qclExUnit hx)
end Unit
/-- ✱60·371 `⊢ : α ∈ 1 . ⊃ . Cl'α ⊂ 0 ∪ 1`. PM's Dem. for the classes that ι'x, Cl'α and 0 are, with ✱60·2 at the
    beginning. 0 is a description, ι'Λ (✱54·01). Nothing is asked of α. -/
theorem q60_371 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc 𝟎ₖ fun ζ => κ ⊂ₖ ζ ∪ₖ 𝟏ₖ)) :=
  let C : Sym V (.cls k) → QF V := fun α => symParts (fun β α => β ⊂ₖ α) α ⊂ₖ symUnit Λₖ ∪ₖ 𝟏ₖ
  have e : QThm S (imp (α ∈ₖ 𝟏ₖ) (C α)) := qoneElim (qrelCl.1.ext (qextSubL _)) (fun φ => q10_11 fun θ =>
    let x := Arg.app (V := V) k φ
    let β := Arg.app (V := V) (.cls k) θ
    have gx := (Arg.isKind (S := S) k).red_p φ
    have a : QThm S (imp (β =ₖ symUnit x) (β ∈ₖ 𝟏ₖ)) := qmprIff (qput (qunitOne gx)) (qextMem 𝟏ₖ β (symUnit x))
    qsyl (qiffMp (qiffTrans (qrelCl.partAt _ θ) (qsubUnit ((Arg.isKind (.cls k)).red_p θ) gx)))  -- ✱51·401.✱60·2
      (qsyl (QThm.mp (qandI (qiffMpr (qmemUnit β Λₖ)) a) (QL.t3_48 _ _ _ _))       -- [✱54·102.✱52·22]
        (qiffMpr (qsym22_34 _ _ β)))) α                                           -- [✱22·34] (1) (1).✱10·11·23.✱52·1
  qmprIff e (qimpIffTransR (qrelCl.atUnder (qoneGiven α) (Kind.ext_desc _ fun _ => qextSubL _))
    (qzeroIs.at ((qmapUnionL 𝟏ₖ).ext (qextSubR _))))
/-- ✱60·38 `⊢ : α ∈ 1 . ≡ . Cl ex'α = ι'α`. PM's Dem. for the classes that ι'x, ι'α and Cl ex'α are (`qpartSelfAt`,
    `KRel.partSelf`), except that (3) is had for each value of the apparent variable x directly, not by ✱10·1, and (2)
    from α ∈ ι'α, which gives α ∈ Cl ex'α, where PM has ✱60·361 and ✱51·161. Nothing is asked of α: each member asserts
    that some φ! gives it. -/
theorem q60_38 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ α) fun μ => κ =ₖ μ)) :=
  let P : Sym V (.cls k) → Sym V (.cls (.cls k)) := symParts fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)
  have h1 : QThm S (imp (α ∈ₖ 𝟏ₖ) (P α =ₖ symUnit α)) :=                          -- ✱60·37 [✱10·11·23] [✱52·1] (1)
    qoneElim (C := fun α => P α =ₖ symUnit α) (KMap.extEq qrelClEx.1.2 qkfunUnit.2)
      (fun φ => qclExUnit ((Arg.isKind k).red_p φ)) α
  have h3 : ∀ φ, QThm S (imp (P α =ₖ symUnit α) (iff (Arg.app k φ ∈ₖ α) (symUnit (Arg.app k φ) =ₖ α))) := fun φ =>
    have gx := (Arg.isKind (S := S) k).red_p φ
    qimpIffTransL (qiffTrans (QThm.mp gx (qunitSub (QL.t2_08 _) α))                -- [✱51·2] (3)
        (QThm.mp (QThm.mp gx (qexUnit (S := S) (QL.t2_08 _))) (QL.t4_73 _ _)))     -- [✱51·161]
      (qpartSelfAt qextSubEx (qkfunUnit.1 (Arg.app k φ)))                         -- ✱60·21.✱10·1
  qrelClEx.partSelf qextSubEx (qoneGiven α) h1 (QL.t3_27 _ _) (qimpIffTransR (Kind.qimpEx h3)  -- (3).✱10·11·21·281
    (qiffSymm (qiffTrans (q52_1 α) (q10_11_281 fun φ => qiffTrans                 -- [✱52·1]
      ((qrelIota.is ((Arg.isKind k).red_p φ)).at (Kind.ext_eqR (Arg.isKind (.cls k)) α)) (qsym13_16 _ _)))))

section Two
variable {x y : Sym V k}
/-- ✱60·39 for the classes, for x and y that predicative functions give: [✱54·4 . ✱60·2]. -/
theorem qclCouple [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S ((fun β => β ⊂ₖ symUnit x ∪ₖ symUnit y) =ₖ symUnit (Λₖ : Sym V (.cls k)) ∪ₖ symUnit (symUnit x) ∪ₖ
      symUnit (symUnit y) ∪ₖ symUnit (symUnit x ∪ₖ symUnit y)) :=
  qsymEqI (qrelCl.1.1 _) (qgivenUnion _ _) fun φ => qiffTrans (qrelCl.partAt _ φ)
    (qiffTrans (qsubCouple ((Arg.isKind (.cls k)).red_p φ) hx hy) (qiffSymm (qmemFour _ _ _ _ _)))
/-- ✱60·39 `⊢ . Cl'(ι'x ∪ ι'y) = ι'Λ ∪ ι'ι'x ∪ ι'ι'y ∪ ι'(ι'x ∪ ι'y)` [✱54·4 . ✱60·2] The hint, for the classes
    (`qclCouple`). The sum of four is grouped from the left. x and y have the premise of ✱60·362
    (`not_qthm_star60_39_without_given_x`, `not_qthm_star60_39_without_given_y`). -/
theorem q60_39 [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symDesc (symFnUnion 𝐂𝐥ₖ x y) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ =>
      symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun ν => symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ y)) fun ρ =>
        symDesc (symFnUnion ιₖ x y) fun σ => κ =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  have r := fun κ => Kind.ext_eqR hC κ
  QThm.mp (qclCouple hx hy) (qiffMpr (qiffTrans ((qrelCl.viaUnion hx hy).at (Kind.ext_desc _ fun _ =>
      Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
    (qiffTrans ((qrelIota.is qgivenNull).at (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun σ =>
      (((qmapUnionL (Arg.app _ σ)).comp ((qmapUnionL _).comp (qmapUnionL _)))).ext (r _)))
    ((qrelIota.via1 (qrelIota.is hx)).at3 (qrelIota.via1 (qrelIota.is hy)) (qrelIota.viaUnion hx hy)
      (fun ρ σ => ((qmapUnionL σ).comp ((qmapUnionL ρ).comp (qmapUnionR _))).ext (r _))
      (fun _ σ => ((qmapUnionL σ).comp (qmapUnionR _)).ext (r _)) fun _ _ => (qmapUnionR _).ext (r _)))))
end Two
/-- ✱60·391 `⊢ : α ∈ 2 . ⊃ . Cl'α ⊂ 0 ∪ 1 ∪ 2` [✱54·411 . ✱60·2] The hint, for the classes that Cl'α and 0 are. The sum
    of three is grouped from the left. Nothing is asked of α. -/
theorem q60_391 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc 𝟎ₖ fun ζ => κ ⊂ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)) :=
  have e : QThm S (imp (α ∈ₖ 𝟐ₖ) (symParts (fun β α => β ⊂ₖ α) α ⊂ₖ symUnit Λₖ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)) := q10_11_21 fun φ =>
    qsyl (q54_411 α ((Arg.isKind (.cls k)).red_p φ)) (qimpCongr (qiffMp (qrelCl.partAt α φ))
      (qiffMp (qzeroIs.at (((qmapUnionL 𝟐ₖ).comp (qmapUnionL 𝟏ₖ)).ext (qextMemCls _)))))
  qmprIff e (qimpIffTransR (qrelCl.atUnder (qmemGiven α _) (Kind.ext_desc _ fun _ => qextSubL _))
    (qzeroIs.at (((qmapUnionL 𝟐ₖ).comp (qmapUnionL 𝟏ₖ)).ext (qextSubR _))))

/-! ## ✱60·4 to ✱60·45 -/

/-- ✱60·4 `⊢ : β ∈ Cl'α . γ ⊂ β . ⊃ . γ ∈ Cl'α` [✱60·2 . ✱22·44] γ has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star60_4_without_given`). Nothing is asked of α and β, since β ∈ Cl'α asserts that some φ!
    gives them. -/
theorem q60_4 [Reducibility S] (α β : Sym V (.cls k)) {γ : Sym V (.cls k)} (hγ : QThm S (symGiven γ)) :
    QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β)) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ)) :=
  qrelCl.partDown qextSubL (qput hγ) (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QThm.mp (qsym22_44 γ β α) (QL.t3_3 _ _ _)))
/-- ✱60·41 `⊢ : β ∈ Cl'α . ⊃ . β ∩ γ ∈ Cl'α` [✱60·4 . ✱22·43] Nothing is asked of γ: a predicative function gives β ∩
    γ. -/
theorem q60_41 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∩ₖ γ ∈ₖ κ)) :=
  qsyl (qcomp (QL.t2_08 _) (qput (qsym22_43 β γ))) (q60_4 α β (qgivenInter β γ))
/-- ✱60·42 `⊢ : β ∈ Cl'α . γ ⊂ β . ∃!γ . ⊃ . γ ∈ Cl ex'α` [✱60·4·22] The lines of ✱60·4 under the hypothesis, in which
    ∃!γ asserts that some φ! gives γ (`KRel.partDown`). The product of three is grouped from the left. -/
theorem q60_42 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β)) (∃!ₖ γ))
      (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => γ ∈ₖ κ)) :=
  qsyl (qcomp (qrelCl.partDown qextSubL (qsyl (QL.t3_27 _ _) (qnonemptyGiven γ)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QThm.mp (qsym22_44 γ β α) (QL.t3_3 _ _ _)))) (QL.t3_27 _ _))
    (qiffMpr (q60_22 α γ))
/-- ✱60·43 `⊢ : β, γ ∈ Cl'α . ≡ . β ∪ γ ∈ Cl'α` [✱22·59 . ✱60·2] "β, γ ∈ Cl'α" is β ∈ Cl'α . γ ∈ Cl'α (✱20·04). β and γ
    have the premise that some φ! gives them, which PM does not print; it is for the implication from right to left
    (`not_qthm_star60_43_without_given_beta`, `not_qthm_star60_43_without_given_gamma`). Nothing is asked of α. -/
theorem q60_43 [Reducibility S] (α : Sym V (.cls k)) {β γ : Sym V (.cls k)} (hβ : QThm S (symGiven β))
    (hγ : QThm S (symGiven γ)) :
    QThm S (iff (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ)) :=
  qrelCl.partJoin qextSubL (qsym22_59 β γ α) hβ hγ (qgivenUnion β γ)
/-- ✱60·44 `⊢ : β ∈ Cl'α . γ ∈ Cl ex'α . ⊃ . β ∪ γ ∈ Cl ex'α` [✱60·43 . ✱24·56 . ✱60·22] The lines of ✱60·43 under the
    hypothesis, which asserts that some φ! gives the letters (`KRel.partJoinIn`). -/
theorem q60_44 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ)) :=
  have c := qiffMp (q60_22 (S := S) α γ)
  qsyl (qcomp
    (qrelCl.partJoinIn qextSubL (qsym22_59 β γ α) (qgivenUnion β γ) (QL.t3_26 _ _)  -- ✱60·43
      (qsyl (QL.t3_27 _ _) (qsyl c (QL.t3_26 _ _))))
    (qsyl (qsyl (QL.t3_27 _ _) (qsyl c (QL.t3_27 _ _))) (qsyl (QThm.add _ _) (qiffMpr (qsym24_56 β γ)))))  -- ✱24·56
    (qiffMpr (q60_22 α (β ∪ₖ γ)))                                                 -- ✱60·22

/-- The second member of ✱60·45: (∃γ, δ) . γ ∈ Cl'α . δ ∈ Cl'β . ρ = γ ∪ δ. -/
@[reducible] def QF.symSplit (α β ρ : Sym V (.cls k)) : QF V := symEx fun γ => symEx fun δ =>
  QF.and (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ β) fun κ => δ ∈ₖ κ)) (ρ =ₖ γ ∪ₖ δ)
/-- ✱60·45, line (4), for any α, β and ρ. -/
theorem qclSplitOf [Reducibility S] (α β ρ : Sym V (.cls k)) :
    QThm S (imp (symSplit α β ρ) (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ)) :=
  QThm.mp (q11_11 fun _ _ => qmprIff
    (qmprIff (qsyl (qsyl (QL.t3_26 _ _) (qandMono (qrelCl.partOut qextSubL α _) (qrelCl.partOut qextSubL β _)))  -- ✱60·2
      (qsym22_72 _ _ α β)) (qsyl (QL.t3_27 _ _) (qextSubL (α ∪ₖ β) ρ _)))         -- [✱22·72]
    (qrelCl.partUnder qextSubL (qput (qgivenUnion α β)) (qsyl (QL.t3_27 _ _) (qeqGivenL ρ _)))) (qiffMp (q11_35 _ _))
                                                                                  -- [✱60·2] (4)
/-- ✱60·45 `⊢ : ρ ∈ Cl'(α ∪ β) . ≡ . (∃γ, δ) . γ ∈ Cl'α . δ ∈ Cl'β . ρ = γ ∪ δ`. PM's Dem., with lines (1) to (3)
    for the values of the apparent variable ρ. ρ ∈ Cl'(α ∪ β) asserts that some φ! gives ρ, which takes (3) to any
    ρ; (4) is proved for any ρ (`qclSplitOf`). For ρ ∩ α ⊂ α in (2) ✱22·43 is not enough, which gives ρ ∩ α ⊂ ρ;
    ✱3·27 is used where it has ✱3·26. α and β have the premise that some φ! gives them, which PM does not print; it
    is for the implication from left to right (`not_qthm_star60_45_without_given_alpha`,
    `not_qthm_star60_45_without_given_beta`). -/
theorem q60_45 [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β))
    (ρ : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (symEx fun γ => symEx fun δ =>
      QF.and (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ β) fun κ => δ ∈ₖ κ)) (ρ =ₖ γ ∪ₖ δ))) :=
  have hK := Arg.isKind (S := S) (.cls k)
  let B : Sym V (.cls k) → Sym V (.cls k) → Sym V (.cls k) → QF V := fun ρ γ δ =>
    QF.and (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ β) fun κ => δ ∈ₖ κ)) (ρ =ₖ γ ∪ₖ δ)
  have e1 : ∀ ρ δ, Kind.Ext S (Arg.el (.cls k)) fun γ => B ρ γ δ := fun ρ δ => Kind.ext_and (Kind.ext_and
    (Kind.ext_desc _ fun _ => qextMem _) (Kind.ext_const _)) ((qmapUnionL δ).ext (Kind.ext_eqR hK ρ))
  have e2 : ∀ ρ γ, Kind.Ext S (Arg.el (.cls k)) (B ρ γ) := fun ρ γ => Kind.ext_and (Kind.ext_and (Kind.ext_const _)
    (Kind.ext_desc _ fun _ => qextMem _)) ((qmapUnionR γ).ext (Kind.ext_eqR hK ρ))
  have a : ∀ φ, QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => Arg.app (.cls k) φ ∈ₖ κ)
      (symSplit α β (Arg.app (.cls k) φ))) := fun φ =>
    let ρ := Arg.app (V := V) (.cls k) φ
    have gρ := hK.red_p φ
    have h1 : QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (ρ =ₖ (ρ ∩ₖ α) ∪ₖ (ρ ∩ₖ β))) := qsyl
      (qrelCl.partOut qextSubL _ _) (qeqTransUnder (qsyl (qiffMp (QThm.mp gρ (qsym22_621 (α ∪ₖ β) (QL.t2_08 _))))
        (hK.symm _ _)) (qput (qsymEqSymm (qsym22_68 ρ α β))))                      -- ✱60·2.✱22·621·68 (1)
    have n : ∀ α, QThm S (ρ ∩ₖ α ⊂ₖ α) := fun α => q10_11 fun _ => qsyl (qiffMp (qsym22_33 ρ α _)) (QL.t3_27 _ _)
    have h2 := qandI (QThm.mp (n α) (qiffMpr (q60_2 hα (qgivenInter ρ α))))        -- ✱60·2.✱22·43 (2)
      (QThm.mp (n β) (qiffMpr (q60_2 hβ (qgivenInter ρ β))))
    qsyl (qcomp (qput h2) h1) (qsyl (Kind.ex_at (e2 ρ (ρ ∩ₖ α)) (qgivenInter ρ β))  -- (1).(2).✱10·24 (3)
      (Kind.ex_at (G := fun γ => symEx fun δ => B ρ γ δ) (Kind.ext_ex fun _ => e1 ρ _) (qgivenInter ρ α)))
  qiffI (qimpMpH (QL.t2_08 _) (qsyl (qsyl (qrelCl.partGiven _ ρ) (QL.t3_26 _ _))   -- (3).(4)
    (qgivenImp (G := fun ρ => imp (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (symSplit α β ρ))
      (Kind.ext_imp (Kind.ext_desc _ fun _ => qextMem _) (Kind.ext_ex fun _ => Kind.ext_ex fun _ =>
        Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL hK _))) a ρ))) (qclSplitOf α β ρ)

/-! ## ✱60·5 to ✱60·57: s and p -/

/-- s'Cl'α = α for the class that Cl'α is, for an α that a predicative function gives. PM's Dem. of ✱60·5
    (`KRel.partPoint`, with x ∈ β for Tβ), with ✱22·46 and its factors exchanged for ✱22·441 in (2). -/
theorem qclSum [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (sʻ(symParts (fun β α => β ⊂ₖ α) α) =ₖ α) :=
  qsymEqI (qgivenSum _) hα fun _ => qiffTrans (q40_11 _ _) (qrelCl.partPoint qextSubL (qextMemCls _) hα  -- ✱40·11.✱60·2
    (fun _ => qsyl (QL.t3_22 _ _) (qsym22_46 _ α _))                              -- [✱22·441] (2)
    (qput (qsym22_42 α)))                                                         -- ✱22·42 [✱10·24] (3)
/-- ✱60·5 `⊢ . s'Cl'α = α`. PM's Dem. for the class (`qclSum`). α has the premise of ✱60·12
    (`not_qthm_star60_5_without_given`). -/
theorem q60_5 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => sʻκ =ₖ α) := (qrelCl.is hα).eqL qmapSum (qclSum hα)
/-- s'Cl ex'α = α for the class that Cl ex'α is, for an α that a predicative function gives. PM's Dem. of ✱60·501, with
    ✱22·46 as in `qclSum`; in (3) ∃!α is had from x ∈ α and joined to α ⊂ α, without ✱4·7. -/
theorem qclExSum [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (sʻ(symParts (fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)) α) =ₖ α) :=
  qsymEqI (qgivenSum _) hα fun _ => qiffTrans (q40_11 _ _) (qrelClEx.partPoint qextSubEx (qextMemCls _) hα  -- (1)
    (fun _ => qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _) (qsym22_46 _ α _)))  -- [✱22·441] (2)
    (qcomp (qput (qsym22_42 α)) (qexOfMem _ α)))                                  -- ✱22·42 [✱10·24.✱24·5.✱4·7] (3)
/-- ✱60·501 `⊢ . s'Cl ex'α = α`. PM's Dem. for the class (`qclExSum`). α has the premise of ✱60·12
    (`not_qthm_star60_501_without_given`). -/
theorem q60_501 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => sʻκ =ₖ α) := (qrelClEx.is hα).eqL qmapSum (qclExSum hα)
/-- ✱60·51 `⊢ . p'Cl'α = Λ` [✱40·22 . ✱60·3] α has the premise of ✱60·12 (`not_qthm_star60_51_without_given`). -/
theorem q60_51 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => pʻκ =ₖ Λₖ) := QThm.mp (q60_3 hα) (qdescMono _ fun _ => q40_22 _)
/-- ✱60·52 `⊢ : s'κ ⊂ β . ≡ . κ ⊂ Cl'β` [✱40·151 . ✱60·2] β has the premise that some φ! gives it, which PM does not
    print; it is for the implication from left to right (`not_qthm_star60_52_without_given`). Nothing is asked of κ. -/
theorem q60_52 [Reducibility S] (κ : Sym V (.cls (.cls k))) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (iff (sʻκ ⊂ₖ β) (symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ ⊂ₖ μ)) :=
  qiffTrans (q40_151 κ β) (qrelCl.partSub κ hβ)
/-- ✱60·53 `⊢ : β ⊂ p'κ . ≡ . β ∈ p'Cl''κ`. PM's Dem., but that for ✱40·41, ✱60·14 and the step from Cl'γ to its class,
    ✱40·1 and ✱37·63 for a relation that belongs to a function are used (`KRel.partProduct`). β has the premise that
    some φ! gives it, which PM does not print; it is for the implication from left to right
    (`not_qthm_star60_53_without_given`). Nothing is asked of κ. In the last line the print has γ for β (p. 410), which
    the authors correct, and is false so (`check_star60_53_last_line`). -/
theorem q60_53 [Reducibility S] (κ : Sym V (.cls (.cls k))) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (iff (β ⊂ₖ pʻκ) (β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ)) :=
  qiffTrans (q40_15 κ β) (qrelCl.partProduct qextSubL κ hβ)
/-- ✱60·54 `⊢ . Cl'p'κ = p'Cl''κ` [✱60·53·2] Nothing is asked of κ: a predicative function gives p'κ. -/
theorem q60_54 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ pʻκ) fun μ => μ =ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ) :=
  (qrelCl.is (qgivenProduct κ)).eqL .id (qsymEqI (qrelCl.1.1 _) (qgivenProduct _) fun φ =>
    qiffTrans (qrelCl.partAt _ φ) (q60_53 κ ((Arg.isKind (.cls k)).red_p φ)))
/-- ✱60·55 `⊢ : Cl'α = Cl'β . ≡ . α = β`. PM's Dem. for the classes that Cl'α and Cl'β are (`KRel.partEq`); for ✱30·37
    it uses that identical α have identical classes β̂(β ⊂ α), and identical κ identical s'κ. Nothing is asked of α and
    β: each member asserts that some φ! gives them. -/
theorem q60_55 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ =ₖ μ) (α =ₖ β)) :=
  qrelCl.partEq qmapSum (fun φ => qclSum ((Arg.isKind (.cls k)).red_p φ)) α β
/-- ✱60·56 `⊢ : Cl ex'α = Cl ex'β . ≡ . α = β` [Proof as in ✱60·55] With ✱60·501 for the class (`qclExSum`). -/
theorem q60_56 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ β) fun μ => κ =ₖ μ) (α =ₖ β)) :=
  qrelClEx.partEq qmapSum (fun φ => qclExSum ((Arg.isKind (.cls k)).red_p φ)) α β
/-- ✱60·57 `⊢ . κ ⊂ Cl's'κ`. PM's Dem., but that ✱40·13 is generalized first and ✱60·2 used after it, for the class
    (`KRel.partSub`). Nothing is asked of κ. -/
theorem q60_57 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (symDesc (𝐂𝐥ₖ ʻₖ sʻκ) fun μ => κ ⊂ₖ μ) :=
  QThm.mp (q10_11 fun _ => q40_13 κ _) (qiffMp (qrelCl.partSub κ (qgivenSum κ)))

/-! ## ✱60·6 to ✱60·72 -/

/-- x ∈ α . ⊃ . ŷ(y = x) ∈ Cl ex'α, for any x and α. -/
theorem qunitEx [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (x ∈ₖ α) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symUnit x ∈ₖ κ)) :=
  qsyl (qcomp (qmpIff (QL.t2_08 _) (qunitSub (qmemGiven x α) α)) (qexUnit (qmemGiven x α)))  -- ✱51·2·161
    (qiffMpr (q60_21 α (symUnit x)))                                              -- ✱60·21
/-- ✱60·6 `⊢ : x ∈ α . ⊃ . ι'x ∈ Cl ex'α` [✱51·2·161 . ✱60·21] The hint, for the class that ι'x is (`qunitEx`). Nothing
    is asked of x and α, since x ∈ α asserts that some φ! gives them. -/
theorem q60_6 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => β ∈ₖ κ)) :=
  qmprIff (qunitEx x α) (qiotaUnder (qmemGiven x α) (Kind.ext_desc _ fun _ => qextMem _))
/-- ✱60·61 `⊢ . ι''α ⊂ Cl ex'α` [✱37·61 . ✱51·12 . ✱60·6] ✱60·6 is used for the classes (`qunitEx`), and for ✱37·61 and
    ✱51·12 there is ✱37·63 for a relation that belongs to a function, as ι does. α has the premise of ✱60·12
    (`not_qthm_star60_61_without_given`). -/
theorem q60_61 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => ιₖ ʻʻₖ α ⊂ₖ κ) :=
  have d := qrelClEx.is hα
  QThm.mp (QThm.mp (q10_11 fun φ => qsyl (qunitEx (Arg.app k φ) α) (qiffMp (d.at (qextMemCls _))))
    (qiffMpr (qrelIota.allImg α (qextMem _)))) (qiffMpr (d.at (qextSubR _)))
/-- ✱60·62 `⊢ : x, y ∈ α . ⊃ . ι'x ∪ ι'y ∈ Cl ex'α` [✱60·6·44] The hint, for the classes that ι'x and ι'y are. "x, y ∈
    α" is x ∈ α . y ∈ α (✱20·04). ✱60·22 is needed too, to have ι'x ∈ Cl'α. -/
theorem q60_62 [Reducibility S] (x y : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ =>
      symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ)) :=
  qmprIff (qsyl (qandMono (qsyl (qunitEx x α) (qsyl (qiffMp (q60_22 α _)) (QL.t3_26 _ _))) (qunitEx y α))
      (q60_44 α (symUnit x) (symUnit y)))
    (qiotaUnionUnder (qsyl (QL.t3_26 _ _) (qmemGiven x α)) (qsyl (QL.t3_27 _ _) (qmemGiven y α))
      (G := fun δ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => δ ∈ₖ κ) (Kind.ext_desc _ fun _ => qextMem _))
/-- ✱60·7 `⊢ . Cl'α ∈ Cls²`. PM reaches β ∈ Cls from β ∈ Cl'α by way of β ⊂ α, reading β as ẑ(ψ!z) (✱22·1, ✱20·1·3).
    Here β ∈ Cl'α asserts at once that some ψ! gives β, and ✱20·4 is PM's last step. Cls² is the description Cl'Cls. α
    has the premise of ✱60·12 (`not_qthm_star60_7_without_given`). -/
theorem q60_7 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc 𝐂𝐥𝐬²ₖ fun μ => κ ∈ₖ μ) :=
  QThm.mp (QThm.mp (q10_11 fun φ => qsyl (qmemGiven _ _) (qiffMpr (qsym20_4 (Arg.app (.cls k) φ))))  -- [✱20·4] (1)
      (qiffMpr (qsym20_3 (qextSubL 𝐂𝐥𝐬ₖ) (qrelCl.1.1 α))))                       -- (1).✱60·2.(✱60·03)
    (qiffMpr ((qrelCl.is hα).at2 (qrelCl.is qgivenCls) (fun μ => qextMem μ) fun κ => qextMemCls κ))
/-- ✱60·71 `⊢ . Cls² = Cl'Cls` [(✱60·03)] By the definition Cls² stands for Cl'Cls, so that the two members are one
    description, and the identity is that of its class with itself. -/
theorem q60_71 [Reducibility S] : QThm S (symDesc (𝐂𝐥𝐬²ₖ : Sym V (.cls (.cls (.cls k))) → QF V) fun κ =>
    symDesc (𝐂𝐥ₖ ʻₖ 𝐂𝐥𝐬ₖ) fun μ => κ =ₖ μ) :=
  (qrelCl.is qgivenCls).eq (qrelCl.is qgivenCls) .id .id ((Arg.isKind _).reflX (qrelCl.1.1 _))
/-- ✱60·72 `⊢ . Cls³ = Cl'Cls²` [(✱60·04)] As ✱60·71; in Cl'Cls² the inner description Cls² has the scope of ✱30·02. -/
theorem q60_72 [Reducibility S] : QThm S (symDesc (𝐂𝐥𝐬³ₖ : Sym V (.cls (.cls (.cls (.cls k)))) → QF V) fun κ =>
    symDesc (symFnVia 𝐂𝐥ₖ (fun μ => μ) 𝐂𝐥𝐬²ₖ) fun μ => κ =ₖ μ) :=
  have h := qrelCl.via1 (S := S) (qrelCl.is (qgivenCls (S := S) (V := V) (k := k)))
  h.eq h .id .id ((Arg.isKind _).reflX (qrelCl.1.1 _))

/-! ## The notions for terms -/

/-- For classes of terms Cl is κ̂α̂{κ = β̂(β ⊂ α)} and Cl ex is κ̂α̂{κ = β̂(β ⊂ α . ∃!β)} in the notation of the
    earlier files. -/
theorem check_star60_01 (a : Ty) :
    (@symCl V (.ind a) = fun κ α => clsClsEq κ fun β => β ⊂ α) ∧
    @symClEx V (.ind a) = fun κ α => clsClsEq κ fun β => QF.and (β ⊂ α) (clsNonempty β) := ⟨rfl, rfl⟩
/-- ✱60·2, ✱60·4, ✱60·43, ✱60·45, ✱60·52 and ✱60·53 for classes α, β, γ and ρ of terms and any class κ of such classes,
    without a premise. -/
theorem check_star60_terms [Reducibility S] {a : Ty} (α β γ ρ : Sym V (.cls (.ind a)))
    (κ : Sym V (.cls (.cls (.ind a)))) :
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (β ⊂ₖ α)) ∧
    QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β)) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ)) ∧
    QThm S (iff (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ)) ∧
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (symSplit α β ρ)) ∧
    QThm S (iff (sʻκ ⊂ₖ β) (symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ ⊂ₖ μ)) ∧
    QThm S (iff (β ⊂ₖ pʻκ) (β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ)) :=
  have g : ∀ α : Sym V (.cls (.ind a)), QThm S (symGiven α) := Arg.given_cls
  ⟨q60_2 (g α) (g β), q60_4 α β (g γ), q60_43 α (g β) (g γ), q60_45 (g α) (g β) ρ, q60_52 κ (g β), q60_53 κ (g β)⟩

/-! ## What the premises are for -/

section Halves
/-- G(Cl'α) is extensional in α, whatever G is. -/
theorem qextClOf [Reducibility S] (G : Sym V (.cls (.cls k)) → QF V) :
    Kind.Ext S (Arg.el (.cls k)) fun α => symDesc (𝐂𝐥ₖ ʻₖ α) G :=
  qextDescCond (fun κ α => symHolds κ 𝐂𝐥ₖ α) (fun κ => qextHoldsR 𝐂𝐥ₖ κ) G
/-- G(Cl'α) asserts that a predicative function gives α. -/
theorem qclGiven [Reducibility S] (α : Sym V (.cls k)) (G : Sym V (.cls (.cls k)) → QF V) :
    QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ α) G) (symGiven α)) := qsyl (Kind.descE _) (qiffMp (qrelCl.existsIff α))
/-- The implications of ✱60·1, ✱60·11, ✱60·2 and ✱60·43 from left to right, and of ✱60·45, ✱60·52 and ✱60·53 from right
    to left, hold without a premise. -/
theorem check_star60_halves [Reducibility S] (κ : Sym V (.cls (.cls k))) (α β γ ρ : Sym V (.cls k)) :
    QThm S (imp (symHolds κ 𝐂𝐥ₖ α) (κ =ₖ fun β => β ⊂ₖ α)) ∧
    QThm S (imp (symHolds κ 𝐂𝐥𝐞𝐱ₖ α) (κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β))) ∧
    QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (β ⊂ₖ α)) ∧
    QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ)) ∧
    QThm S (imp (symSplit α β ρ) (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ)) ∧
    QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ ⊂ₖ μ) (sʻκ ⊂ₖ β)) ∧
    QThm S (imp (β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ) (β ⊂ₖ pʻκ)) :=
  ⟨qrelCl.half κ α, qrelClEx.half κ α, qrelCl.partOut qextSubL α β,
    qrelCl.partJoinIn qextSubL (qsym22_59 β γ α) (qgivenUnion β γ) (QL.t3_26 _ _) (QL.t3_27 _ _), qclSplitOf α β ρ,
    qiffHalf (A := fun β => sʻκ ⊂ₖ β) (B := fun β => symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ ⊂ₖ μ) (qextSubR _) (qextClOf _)
      (fun φ => q60_52 κ ((Arg.isKind (.cls k)).red_p φ)) (qclGiven β _),
    qiffHalf (A := fun β => β ⊂ₖ pʻκ) (B := fun β => β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ) (qextSubL _) (qextMem _)
      (fun φ => q60_53 κ ((Arg.isKind (.cls k)).red_p φ)) (qmemGiven β _)⟩

variable {κ : Sym V (.cls (.cls k))} {α β γ ρ : Sym V (.cls k)}
/-- ✱60·1 for fixed κ and α, if κ = β̂(β ⊂ α) implies that a predicative function gives α. -/
theorem check_star60_1_less [Reducibility S] (hα : QThm S (imp (κ =ₖ fun β => β ⊂ₖ α) (symGiven α))) :
    QThm S (iff (symHolds κ 𝐂𝐥ₖ α) (κ =ₖ fun β => β ⊂ₖ α)) :=
  qiffLess (A := fun α => symHolds κ 𝐂𝐥ₖ α) (B := fun α => κ =ₖ symParts (fun β α => β ⊂ₖ α) α) (qextHoldsR _ κ)
    (qrelCl.1.ext (Kind.ext_eqR (Arg.isKind _) κ)) (fun φ => q60_1 κ ((Arg.isKind (.cls k)).red_p φ))
    (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)) hα
/-- ✱60·11 likewise, with κ = β̂(β ⊂ α . ∃!β). -/
theorem check_star60_11_less [Reducibility S]
    (hα : QThm S (imp (κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β)) (symGiven α))) :
    QThm S (iff (symHolds κ 𝐂𝐥𝐞𝐱ₖ α) (κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β))) :=
  qiffLess (A := fun α => symHolds κ 𝐂𝐥𝐞𝐱ₖ α) (B := fun α => κ =ₖ symParts (fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)) α)
    (qextHoldsR _ κ) (qrelClEx.1.ext (Kind.ext_eqR (Arg.isKind _) κ))
    (fun φ => q60_11 κ ((Arg.isKind (.cls k)).red_p φ)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)) hα
/-- ✱60·2 for fixed α and β, if β ⊂ α implies that predicative functions give β and α. -/
theorem check_star60_2_less [Reducibility S] (h : QThm S (imp (β ⊂ₖ α) (QF.and (symGiven β) (symGiven α)))) :
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (β ⊂ₖ α)) := qrelCl.partAny qextSubL h
/-- ✱60·4 for fixed α, β and γ, if β ∈ Cl'α . γ ⊂ β implies that a predicative function gives γ. -/
theorem check_star60_4_less [Reducibility S]
    (hγ : QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β)) (symGiven γ))) :
    QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β)) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ)) :=
  qrelCl.partDown qextSubL hγ (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QThm.mp (qsym22_44 γ β α) (QL.t3_3 _ _ _)))
/-- ✱60·43 for fixed α, β and γ, if β ∪ γ ∈ Cl'α implies that predicative functions give β and γ. -/
theorem check_star60_43_less [Reducibility S]
    (h : QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ) (QF.and (symGiven β) (symGiven γ)))) :
    QThm S (iff (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ)) :=
  have m : Kind.Ext S (Arg.el (.cls k)) fun β => symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ := Kind.ext_desc _ fun _ => qextMem _
  qiffOfBoth (r := QF.and (symGiven β) (symGiven γ))
    (qandMono (qsyl (qrelCl.partGiven α β) (QL.t3_26 _ _)) (qsyl (qrelCl.partGiven α γ) (QL.t3_26 _ _))) h
    (qliftUnder (G := fun β γ => iff (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∈ₖ κ)
        (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => γ ∈ₖ κ)) (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ))
      (fun γ => Kind.ext_iff (Kind.ext_and m (Kind.ext_const _)) ((qmapUnionL γ).ext m))
      (fun β => Kind.ext_iff (Kind.ext_and (Kind.ext_const _) m) ((qmapUnionR β).ext m))
      (fun φ θ => q60_43 α ((Arg.isKind (.cls k)).red_p φ) ((Arg.isKind (.cls k)).red_p θ)) (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱60·45 for fixed α, β and ρ, if ρ ∈ Cl'(α ∪ β) implies that predicative functions give α and β. -/
theorem check_star60_45_less [Reducibility S]
    (h : QThm S (imp (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (QF.and (symGiven α) (symGiven β)))) :
    QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (symSplit α β ρ)) :=
  have e : ∀ δ : Sym V (.cls k), Kind.Ext S (Arg.el (.cls k)) fun α => symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => δ ∈ₖ κ :=
    fun _ => qextClOf _
  qiffOfBoth (r := QF.and (symGiven α) (symGiven β)) h
    (QThm.mp (q11_11 fun _ _ => qsyl (QL.t3_26 _ _) (qandMono (qclGiven α _) (qclGiven β _))) (qiffMp (q11_35 _ _)))
    (qliftUnder (G := fun α β => iff (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ) (symSplit α β ρ))
      (fun β => Kind.ext_iff ((qmapUnionL β).ext (e ρ)) (Kind.ext_ex fun _ => Kind.ext_ex fun _ =>
        Kind.ext_and (Kind.ext_and (e _) (Kind.ext_const _)) (Kind.ext_const _)))
      (fun α => Kind.ext_iff ((qmapUnionR α).ext (e ρ)) (Kind.ext_ex fun _ => Kind.ext_ex fun _ =>
        Kind.ext_and (Kind.ext_and (Kind.ext_const _) (e _)) (Kind.ext_const _)))
      (fun φ θ => q60_45 ((Arg.isKind (.cls k)).red_p φ) ((Arg.isKind (.cls k)).red_p θ) ρ) (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱60·52 for fixed κ and β, if s'κ ⊂ β implies that a predicative function gives β. -/
theorem check_star60_52_less [Reducibility S] (hβ : QThm S (imp (sʻκ ⊂ₖ β) (symGiven β))) :
    QThm S (iff (sʻκ ⊂ₖ β) (symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ ⊂ₖ μ)) :=
  qiffLess (A := fun β => sʻκ ⊂ₖ β) (B := fun β => symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => κ ⊂ₖ μ) (qextSubR _) (qextClOf _)
    (fun φ => q60_52 κ ((Arg.isKind (.cls k)).red_p φ)) hβ (qclGiven β _)
/-- ✱60·53 for fixed κ and β, if β ⊂ p'κ implies that a predicative function gives β. -/
theorem check_star60_53_less [Reducibility S] (hβ : QThm S (imp (β ⊂ₖ pʻκ) (symGiven β))) :
    QThm S (iff (β ⊂ₖ pʻκ) (β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ)) :=
  qiffLess (A := fun β => β ⊂ₖ pʻκ) (B := fun β => β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ) (qextSubL _) (qextMem _)
    (fun φ => q60_53 κ ((Arg.isKind (.cls k)).red_p φ)) hβ (qmemGiven β _)
end Halves

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- V and Λ, of classes of individuals -/
local notation "V₂" => (𝐕ₖ : Sym tagModel.den (Arg.cls cl))
local notation "Λ₂" => (Λₖ : Sym tagModel.den (Arg.cls cl))
/-- Λ, of classes of such classes -/
local notation "Λ₃" => (Λₖ : Sym tagModel.den (Arg.cls (Arg.cls cl)))

/-- ✱60·1 is not a theorem for every Lean function α, in any system, at κ = β̂(β ⊂ α): the member on the right holds of
    it, and the other asserts that some φ! gives α. -/
theorem not_qthm_star60_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (iff (symHolds (symParts (fun β α => β ⊂ₖ α) α) 𝐂𝐥ₖ α)
        (symParts (fun β α => β ⊂ₖ α) α =ₖ fun β => β ⊂ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp ((Arg.isKind _).reflX (qrelCl.1.1 taggedCls))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱60·11 is not a theorem for every Lean function α, in any system, likewise. -/
theorem not_qthm_star60_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (iff (symHolds (symParts (fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)) α) 𝐂𝐥𝐞𝐱ₖ α)
        (symParts (fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)) α =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp ((Arg.isKind _).reflX (qrelClEx.1.1 taggedCls))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱60·12 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => κ =ₖ fun β => β ⊂ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·13 is not a theorem for every Lean function α, in any system: it is a proposition about Cl ex'α. -/
theorem not_qthm_star60_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·14 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symE (𝐂𝐥ₖ ʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qfnGiven _ _))
/-- ✱60·15 is not a theorem for every Lean function α, in any system: it is a proposition about Cl ex'α. -/
theorem not_qthm_star60_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symE (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qfnGiven _ _))
/-- ✱60·2 is not a theorem for every Lean function α, in any system, at β = Λ: Λ ⊂ α holds, and Λ ∈ Cl'α asserts that
    some φ! gives α; -/
theorem not_qthm_star60_2_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => Λ₂ ∈ₖ κ) (Λ₂ ⊂ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp (qsym24_12 taggedCls) (qiffMpr (qthm_withRed (h taggedCls)))))
/-- nor for every β, at α = V: β ⊂ V holds, and β ∈ Cl'V asserts that some φ! gives β. -/
theorem not_qthm_star60_2_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl), QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => β ∈ₖ κ) (β ⊂ₖ V₂)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qsym24_11 taggedCls) (qiffMpr (qthm_withRed (h taggedCls))))
    (qdescOut _ fun _ => qmemGiven _ _))
/-- ✱60·24 is not a theorem for every Lean function α, in any system: it is a proposition about Cl ex'α. -/
theorem not_qthm_star60_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ α) fun lam =>
        symDesc (ιₖ ʻₖ Λ₂) fun μ => κ =ₖ lam −ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·3 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_3_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => Λ₂ ∈ₖ κ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·31 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => ∃!ₖ κ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·34 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_34_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => α ∈ₖ κ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·362 is not a theorem for every Lean function x of a class of classes, in any system: it is a proposition about
    ι'x. -/
theorem not_qthm_star60_362_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnVia 𝐂𝐥ₖ (fun β => β) (ιₖ ʻₖ x)) fun κ => symDesc (ιₖ ʻₖ Λ₃) fun μ =>
        symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun ν => κ =ₖ μ ∪ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qviaGiven _))
/-- ✱60·37 is not a theorem for every Lean function x of a class of classes, in any system: as ✱60·362. -/
theorem not_qthm_star60_37_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl), QThm S (symDesc (symFnVia 𝐂𝐥𝐞𝐱ₖ (fun β => β) (ιₖ ʻₖ x)) fun κ =>
        symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun μ => κ =ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qviaGiven _))
/-- ✱60·39 is not a theorem for every Lean function x of a class of classes, in any system, although a predicative
    function gives the other letter; -/
theorem not_qthm_star60_39_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl), QThm S (symDesc (symFnUnion 𝐂𝐥ₖ x V₂) fun κ => symDesc (ιₖ ʻₖ Λ₃) fun μ =>
        symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun ν => symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ V₂)) fun ρ =>
          symDesc (symFnUnion ιₖ x V₂) fun σ => κ =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qunionGiven _) (QL.t3_26 _ _)))
/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star60_39_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl), QThm S (symDesc (symFnUnion 𝐂𝐥ₖ V₂ y) fun κ => symDesc (ιₖ ʻₖ Λ₃) fun μ =>
        symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ V₂)) fun ν => symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ y)) fun ρ =>
          symDesc (symFnUnion ιₖ V₂ y) fun σ => κ =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qunionGiven _) (QL.t3_27 _ _)))
/-- ✱60·4 is not a theorem for every Lean function γ, in any system, at α = β = V: V ∈ Cl'V and γ ⊂ V hold, and γ ∈
    Cl'V asserts that some φ! gives γ. -/
theorem not_qthm_star60_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ γ : Sym tagModel.den (.cls cl), QThm S (imp (QF.and (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => V₂ ∈ₖ κ) (γ ⊂ₖ V₂))
        (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => γ ∈ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI (q60_34 qgivenUniv) (qsym24_11 taggedCls))
    (qthm_withRed (h taggedCls))) (qdescOut _ fun _ => qmemGiven _ _))
/-- ✱60·43 is not a theorem for every Lean function β, in any system, at α = γ = V: β ∪ V ∈ Cl'V holds, and β ∈ Cl'V
    asserts that some φ! gives β; -/
theorem not_qthm_star60_43_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl),
      QThm S (iff (QF.and (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => β ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => V₂ ∈ₖ κ))
        (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => β ∪ₖ V₂ ∈ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (q60_2 qgivenUniv (qgivenUnion _ _))))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => qmemGiven _ _)))
/-- nor for every γ, at α = β = V, likewise. -/
theorem not_qthm_star60_43_without_given_gamma (S : Sys tagModel.den) :
    ¬ ∀ γ : Sym tagModel.den (.cls cl),
      QThm S (iff (QF.and (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => V₂ ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => γ ∈ₖ κ))
        (symDesc (𝐂𝐥ₖ ʻₖ V₂) fun κ => V₂ ∪ₖ γ ∈ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (q60_2 qgivenUniv (qgivenUnion _ _))))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qmemGiven _ _)))
/-- ✱60·45 is not a theorem for every Lean function α, in any system, at ρ = Λ and β = V: Λ ∈ Cl'(α ∪ V) holds, and γ ∈
    Cl'α asserts that some φ! gives α; -/
theorem not_qthm_star60_45_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ (α ∪ₖ V₂)) fun κ => Λ₂ ∈ₖ κ) (symSplit α V₂ Λ₂)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (q60_3 (qgivenUnion _ _)) (qiffMp (qthm_withRed (h taggedCls))))
    (QThm.mp (q11_11 fun _ _ => qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qclGiven _ _)) (qiffMp (q11_35 _ _))))
/-- nor for every β, at ρ = Λ and α = V, likewise. -/
theorem not_qthm_star60_45_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (𝐂𝐥ₖ ʻₖ (V₂ ∪ₖ β)) fun κ => Λ₂ ∈ₖ κ) (symSplit V₂ β Λ₂)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (q60_3 (qgivenUnion _ _)) (qiffMp (qthm_withRed (h taggedCls))))
    (QThm.mp (q11_11 fun _ _ => qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qclGiven _ _)) (qiffMp (q11_35 _ _))))
/-- ✱60·5 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_5_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => sʻκ =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·501 is not a theorem for every Lean function α, in any system: it is a proposition about Cl ex'α. -/
theorem not_qthm_star60_501_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => sʻκ =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·51 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_51_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => pʻκ =ₖ Λ₂) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·52 is not a theorem for every Lean function β, in any system, at κ = Λ: s'Λ ⊂ β holds, and Λ ⊂ Cl'β is a
    proposition about Cl'β. -/
theorem not_qthm_star60_52_without_given (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl), QThm S (iff (sʻΛ₃ ⊂ₖ β) (symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => Λ₃ ⊂ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp (QThm.mp (qnoneIn _) (qiffMpr (q40_151 Λ₃ taggedCls)))
    (qiffMp (qthm_withRed (h taggedCls)))))
/-- ✱60·53 is not a theorem for every Lean function β, in any system, at κ = Λ: β ⊂ p'Λ holds, and β ∈ p'Cl''Λ asserts
    that some φ! gives β. -/
theorem not_qthm_star60_53_without_given (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl), QThm S (iff (β ⊂ₖ pʻΛ₃) (β ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ Λ₃)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qnoneIn _) (qiffMpr (q40_15 Λ₃ taggedCls)))
    (qiffMp (qthm_withRed (h taggedCls)))) (qmemGiven _ _))
/-- ✱60·61 is not a theorem for every Lean function α, in any system: it is a proposition about Cl ex'α. -/
theorem not_qthm_star60_61_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => ιₖ ʻʻₖ α ⊂ₖ κ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱60·7 is not a theorem for every Lean function α, in any system: it is a proposition about Cl'α. -/
theorem not_qthm_star60_7_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc 𝐂𝐥𝐬²ₖ fun μ => κ ∈ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
end CounterModels
end PM
