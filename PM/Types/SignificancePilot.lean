import PM.Types.Significance
/-!
  The pilot on significance at work: relative types as signs (✱63 to ✱65), typically ambiguous signs, and inference
  (docs/SIGNIFICANCE.md; claim B17 of docs/PM_CLAIMS.md). PM/Types/Significance.lean has the definitions.

  PM says by relative types of what type a letter is. Of a type τ it holds that "'x ∈ τ' is true whenever it is
  significant" (p. 419). So a proposition like x ∈ t₀'α is never false, and what it tells about x and α lies in when it
  is significant. Here both halves are theorems. For each formula below, `compat…` says under which assignments it can
  be read, and `everywhere…` that what it then asserts is a theorem. The second holds with any signs of the fragment in
  the places of the letters.

  - ✱63·5: each of its four members, and the whole, can be read just when α is a class of things of the kind of x
    (`compat63_5_members`, `compat63_5`). ✱63·16, "vital to the whole theory of types" (p. 421): just when x and y are
    of one kind (`compat63_16`).
  - p. 421 on ✱63·13: x = x . y = y can be read whatever x and y are, so nothing follows about their types; from x = a
    and y = a it does (`remark63_13`).
  - ✱63·108, f(y ∈ t'x) . ⊃ . y ∈ t'x, as it is used: where a formula in which y ∈ t'x occurs can be read, y ∈ t'x is a
    theorem (`use63_108`). The step on p. 436 that PM takes by it, in the proof of ✱65·2, is `step65_2`: an equivalence,
    whose left side is not true whenever it is significant (`not_everywhere_line65_2`).
  - ✱65·2: just when R relates things of the kind of x to things of the kind of y (`compat65_2`).
  - ✱64·231: the parts about D'R and ᗡ'R for relations between any two kinds, and with C'R only for relations within one
    kind (`compat64_231_dom`, `compat64_231`), as PM says on p. 429.
  - ✱65·13 with 1 for β, PM's own example (pp. 434 and 435): x has to be a class, α a class of such classes, and each of
    the three 1's "that 1 which is of the same type as α" (`compat65_13_one`). And "t'x ∩ 1 = 1" (`everywhere_one`).
  - One determination or two. V ∈ V (not PM's example; we have not found it in Vol. I) can be read, and is then true, if
    the second V is a class of things of the kind of the first; with one determination for both it cannot be read at all
    (`compat_univ_mem`, `not_compat_univ_self`). "t'α ≠ t₀'α" is not significant (Vol. II, p. 35; `not_compat_t_ne_t0`).
  - Inference. ✱10·14 at x ∈ α and x ∈ β: its hypothesis can be read where the whole cannot (`compat10_14_hyp`,
    `compat10_14`, `everywhere10_14`). Vol. II, p. 35 has the other direction: an implication and its hypothesis are
    both true whenever they are significant, and the conclusion does not follow without the types. PM's example there is
    ∃!Nc'α. Nc is not a sign of the fragment, and ∃!2 takes its place: ι'ι'x ∪ ι'Λ is a couple, and if it is one, there
    are couples (`fallacy`). The implication itself needs one determination for its two 2's (`two_determinations`). The
    hypothesis can be read only where 2 is a class of couples of classes (`compat_couple`), and there the conclusion is
    a theorem (`couple_infers`).

  What is said of ✱63 to ✱65 here is said of these formulas in the fragment. It does not take the place of the chapters:
  their propositions with a general φ, with descriptions or with other operations are not in it.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif
variable {V : Ty → Type} {S : Sys V} {Γ : Kinds}

/-! ## Relative types as signs -/

/-- t₀'α = α ∪ −α (✱63·02) -/
abbrev Sign.t0 (α : Sign) : Sign := .union α (.compl α)
/-- t'x = ι'x ∪ −ι'x (✱63·01) -/
abbrev Sign.t (x : Sign) : Sign := .t0 (.unit x)
/-- t²'x = t't'x (✱63·04) -/
abbrev Sign.t2 (x : Sign) : Sign := .t (.t x)
/-- t₀'α is a class of the kind of α, -/
def Reads.t0 {α : Sign} {k : Arg} (a : Reads Γ α (.cls k)) : Reads Γ α.t0 (.cls k) := .union a (.compl a)
/-- t'x is a class of things of the kind of x, -/
def Reads.t {x : Sign} {k : Arg} (a : Reads Γ x k) : Reads Γ x.t (.cls k) := (Reads.unit a).t0
/-- and t²'x is a class of such classes. -/
def Reads.t2 {x : Sign} {k : Arg} (a : Reads Γ x k) : Reads Γ x.t2 (.cls (.cls k)) := a.t.t

section Lemmas
variable [Reducibility S] {k l : Arg}
/-- X ∈ α ∪ −α, for an X that a predicative function gives (✱63·1) -/
theorem mem_type {X : Sym V k} (hX : QThm S (symGiven X)) (α : Sym V (.cls k)) : QThm S (X ∈ₖ (α ∪ₖ −ₖα)) :=
  QThm.mp (QThm.mp (QL.t2_11 (X ∈ₖ α)) (qiffMp (qorIffCongr (QL.t4_2 _) (qiffSymm (qsym22_35 α hX)))))
    (qiffMpr (qsym22_34 α (−ₖα) X))
/-- (α ∪ −α) ∩ β = β -/
theorem inter_type (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S ((α ∪ₖ −ₖα) ∩ₖ β =ₖ β) :=
  qsymEqI (qgivenInter _ _) hβ fun φ =>
    qiffTrans (qsym22_33 _ _ _) (qand_true_left (mem_type ((Arg.isKind k).red_p φ) α))
/-- α ∩ β = β ∩ α (✱22·51) -/
theorem interComm (α β : Sym V (.cls k)) : QThm S (α ∩ₖ β =ₖ β ∩ₖ α) :=
  qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun _ => qiffTrans (qsym22_33 _ _ _) (qiffTrans (QL.t4_3 _ _)
    (qiffSymm (qsym22_33 _ _ _)))
/-- R limited to (α ∪ −α) and (β ∪ −β) is R. -/
theorem limBoth_type (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (symLimBoth (α ∪ₖ −ₖα) R (β ∪ₖ −ₖβ)) (Arg.app l θ))
      (symHolds (Arg.app k φ) R (Arg.app l θ))) :=
  qiffTrans (qsym35_102 _ _ _ _ _) (qiffTrans (QL.t4_3 _ _) (qiffTrans
    (qand_true_left (mem_type ((Arg.isKind l).red_p θ) β)) (qand_true_left (mem_type ((Arg.isKind k).red_p φ) α))))
end Lemmas

/-! What is true of relative types whenever it is significant, for any signs. -/

/-- t ∈ t₀'u -/
theorem everywhere_mem (t u : Sign) : Everywhere (.mem t u.t0) := fun _ _ _ _ r _ hρ => match r with
  | .mem a (.union b (.compl b')) => by cases b.eq_of b'; exact mem_type (a.given hρ) _
/-- t ⊂ t₀'u -/
theorem everywhere_sub (t u : Sign) : Everywhere (.sub t u.t0) := fun _ _ _ _ r _ _ => match r with
  | .sub _ (.union b (.compl b')) => by
    cases b.eq_of b'; exact q10_11 fun φ => qput (mem_type ((Arg.isKind _).red_p φ) _)
/-- t₀'t = t₀'u -/
theorem everywhere_eq (t u : Sign) : Everywhere (.eq t.t0 u.t0) := fun _ _ _ _ r _ _ => match r with
  | .eq (.union a (.compl a')) (.union b (.compl b')) => by
    cases a.eq_of a'; cases b.eq_of b'
    exact qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun φ =>
      qiffOf2 (mem_type ((Arg.isKind _).red_p φ) _) (mem_type ((Arg.isKind _).red_p φ) _)
/-- ∃!t't ∩ t₀'u -/
theorem everywhere_ex (t u : Sign) : Everywhere (.ex (.inter t.t u.t0)) := fun _ _ _ _ r _ hρ => match r with
  | .ex (.inter (.union (.unit a) (.compl (.unit a'))) (.union b (.compl b'))) => by
    cases a.eq_of a'; cases b.eq_of b'
    exact QThm.mp (QThm.mp (qandI (mem_type (a.given hρ) _) (mem_type (a.given hρ) _)) (qiffMpr (qsym22_33 _ _ _)))
      (Kind.ex_at (qextMem _) (a.given hρ))

/-! ## ✱63·5 and ✱63·16 -/

/-- ✱63·5: x ∈ t₀'α . ≡ . α ∈ t²'x . ≡ . α ⊂ t'x . ≡ . t'x = t₀'α -/
def form63_5 (x α : Sign) : Form :=
  .and (.iff (.mem x α.t0) (.mem α x.t2)) (.and (.iff (.mem α x.t2) (.sub α x.t)) (.iff (.sub α x.t) (.eq x.t α.t0)))
/-- Each of the four can be read just when α is a class of things of the kind of x. -/
theorem compat63_5_members (x α : Nat) :
    (Compat Γ (.mem (.letter x) (Sign.letter α).t0) ↔ Γ.letter α = .cls (Γ.letter x)) ∧
    (Compat Γ (.mem (.letter α) (Sign.letter x).t2) ↔ Γ.letter α = .cls (Γ.letter x)) ∧
    (Compat Γ (.sub (.letter α) (Sign.letter x).t) ↔ Γ.letter α = .cls (Γ.letter x)) ∧
    (Compat Γ (.eq (Sign.letter x).t (Sign.letter α).t0) ↔ Γ.letter α = .cls (Γ.letter x)) :=
  ⟨⟨fun ⟨r⟩ => match r with | .mem a b => b.kd_eq.trans (congrArg Arg.cls a.kd_eq.symm),
      fun h => ⟨.mem (.letter x rfl) (Reads.letter α h).t0⟩⟩,
    ⟨fun ⟨r⟩ => match r with | .mem a b => a.kd_eq.trans (congrArg mem1 b.kd_eq).symm,
      fun h => ⟨.mem (.letter α h) (Reads.letter x rfl).t2⟩⟩,
    ⟨fun ⟨r⟩ => match r with | .sub a b => a.kd_eq.trans b.kd_eq.symm,
      fun h => ⟨.sub (.letter α h) (Reads.letter x rfl).t⟩⟩,
    ⟨fun ⟨r⟩ => match r with | .eq a b => b.kd_eq.trans a.kd_eq.symm,
      fun h => ⟨.eq (Reads.letter x rfl).t (Reads.letter α h).t0⟩⟩⟩
/-- **✱63·5 can be read just when α is a class of things of the kind of x**, as each of its members can. -/
theorem compat63_5 (x α : Nat) : Compat Γ (form63_5 (.letter x) (.letter α)) ↔ Γ.letter α = .cls (Γ.letter x) :=
  have ⟨h1, h2, h3, h4⟩ := compat63_5_members (Γ := Γ) x α
  ⟨fun h => h1.1 (compat_iff.1 (compat_and.1 h).1).1, fun h => compat_and.2 ⟨compat_iff.2 ⟨h1.2 h, h2.2 h⟩,
    compat_and.2 ⟨compat_iff.2 ⟨h2.2 h, h3.2 h⟩, compat_iff.2 ⟨h3.2 h, h4.2 h⟩⟩⟩⟩
/-- And then it is true. -/
theorem everywhere63_5 (x α : Sign) : Everywhere (form63_5 x α) :=
  have a := everywhere_mem x α; have b := everywhere_mem α (.unit x.t)
  have c := everywhere_sub α (.unit x); have d := everywhere_eq (.unit x) α
  (a.iff b).and ((b.iff c).and (c.iff d))

/-- ✱63·16: x ∈ t'y . ≡ . y ∈ t'x . ≡ . ∃!t'x ∩ t'y . ≡ . t'x = t'y -/
def form63_16 (x y : Sign) : Form :=
  .and (.iff (.mem x y.t) (.mem y x.t)) (.and (.iff (.mem y x.t) (.ex (.inter x.t y.t)))
    (.iff (.ex (.inter x.t y.t)) (.eq x.t y.t)))
/-- Each of the four can be read just when x and y are of one kind. -/
theorem compat63_16_members (x y : Nat) :
    (Compat Γ (.mem (.letter x) (Sign.letter y).t) ↔ Γ.letter x = Γ.letter y) ∧
    (Compat Γ (.mem (.letter y) (Sign.letter x).t) ↔ Γ.letter x = Γ.letter y) ∧
    (Compat Γ (.ex (.inter (Sign.letter x).t (Sign.letter y).t)) ↔ Γ.letter x = Γ.letter y) ∧
    (Compat Γ (.eq (Sign.letter x).t (Sign.letter y).t) ↔ Γ.letter x = Γ.letter y) :=
  ⟨⟨fun ⟨r⟩ => match r with | .mem a b => a.kd_eq.trans (congrArg mem1 b.kd_eq).symm,
      fun h => ⟨.mem (.letter x h) (Reads.letter y rfl).t⟩⟩,
    ⟨fun ⟨r⟩ => match r with | .mem a b => (congrArg mem1 b.kd_eq).trans a.kd_eq.symm,
      fun h => ⟨.mem (.letter y h.symm) (Reads.letter x rfl).t⟩⟩,
    ⟨fun ⟨r⟩ => match r with | .ex (.inter a b) => (congrArg mem1 a.kd_eq).trans (congrArg mem1 b.kd_eq).symm,
      fun h => ⟨.ex (.inter (Reads.letter x h).t (Reads.letter y rfl).t)⟩⟩,
    ⟨fun ⟨r⟩ => match r with | .eq a b => congrArg mem1 (a.kd_eq.trans b.kd_eq.symm),
      fun h => ⟨.eq (Reads.letter x h).t (Reads.letter y rfl).t⟩⟩⟩
/-- **✱63·16 can be read just when x and y are of one kind.** -/
theorem compat63_16 (x y : Nat) : Compat Γ (form63_16 (.letter x) (.letter y)) ↔ Γ.letter x = Γ.letter y :=
  have ⟨h1, h2, h3, h4⟩ := compat63_16_members (Γ := Γ) x y
  ⟨fun h => h1.1 (compat_iff.1 (compat_and.1 h).1).1, fun h => compat_and.2 ⟨compat_iff.2 ⟨h1.2 h, h2.2 h⟩,
    compat_and.2 ⟨compat_iff.2 ⟨h2.2 h, h3.2 h⟩, compat_iff.2 ⟨h3.2 h, h4.2 h⟩⟩⟩⟩
/-- And then it is true. -/
theorem everywhere63_16 (x y : Sign) : Everywhere (form63_16 x y) :=
  have a := everywhere_mem x (.unit y); have b := everywhere_mem y (.unit x)
  have c := everywhere_ex x (.unit y); have d := everywhere_eq (.unit x) (.unit y)
  (a.iff b).and ((b.iff c).and (c.iff d))

/-- p. 421, on ✱63·13 (φx . φy . ⊃ . y ∈ t'x): "we have always x = x and y = y; but we must not regard these as values
    of one function ẑ = ẑ, because such a function is typically ambiguous. On the other hand, x = a and y = a are values
    of one function ẑ = a, because here the presence of a renders the function typically determinate." Here:
    x = x . y = y can be read under every assignment, among them one under which y ∈ t'x cannot; and where x = a . y = a
    can be read, y ∈ t'x can. -/
theorem remark63_13 (x y a : Nat) (hxy : x ≠ y) :
    (∀ Γ, Compat Γ (.and (.eq (.letter x) (.letter x)) (.eq (.letter y) (.letter y)))) ∧
    (∃ Γ, ¬ Compat Γ (.mem (.letter y) (Sign.letter x).t)) ∧
    (∀ Γ, Compat Γ (.and (.eq (.letter x) (.letter a)) (.eq (.letter y) (.letter a))) →
      Compat Γ (.mem (.letter y) (Sign.letter x).t)) := by
  refine ⟨fun Γ => ⟨(PReads.eq (.letter x rfl) (.letter x rfl)).and (.eq (.letter y rfl) (.letter y rfl))⟩,
    ⟨⟨fun n => if n = x then .cls (.ind .ind) else .ind .ind, fun _ => .ind .ind⟩, fun h => ?_⟩, fun Γ h => ?_⟩
  · have e := (compat63_16_members _ _).2.1.1 h
    change (if x = x then Arg.cls (.ind .ind) else .ind .ind) = if y = x then .cls (.ind .ind) else .ind .ind at e
    rw [ite_eq_left rfl, ite_eq_right fun h => hxy h.symm] at e
    cases e
  · have ⟨⟨r⟩, ⟨r'⟩⟩ := compat_and.1 h
    exact (compat63_16_members _ _).2.1.2 (match r, r' with
      | .eq c d, .eq c' d' => (c.kd_eq.trans (d.unique d')).trans c'.kd_eq.symm)

/-! ## ✱63·108 and its use in ✱65·2 -/

/-- q occurs in p. -/
inductive Part (q : Form) : Form → Prop where
  | self : Part q q
  | neg {p : Form} : Part q p → Part q (.neg p)
  | left {p p' : Form} : Part q p → Part q (.or p p')
  | right {p p' : Form} : Part q p' → Part q (.or p p')
  | all (n : Nat) {p : Form} : Part q p → Part q (.all n p)
/-- Where p can be read, so can every formula that occurs in it. -/
theorem Part.compat {q p : Form} (h : Part q p) (hp : Compat Γ p) : Compat Γ q := by
  induction h with
  | self => exact hp
  | neg _ ih => exact ih (compat_neg.1 hp)
  | left _ ih => exact ih (compat_or.1 hp).1
  | right _ ih => exact ih (compat_or.1 hp).2
  | all _ _ ih => exact ih (compat_all.1 hp)
/-- ✱63·108, f(y ∈ t'x) . ⊃ . y ∈ t'x, in the way it is used: if y ∈ t'x occurs in p and p can be read, then y ∈ t'x can
    be read and is a theorem, whether p is true or not. -/
theorem use63_108 (x y : Sign) {p : Form} (h : Part (.mem y x.t) p) [Reducibility S] (hp : Compat Γ p)
    {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : ∃ r : PReads Γ (.mem y x.t), QThm S (r.den ρ) :=
  (h.compat hp).elim fun r => ⟨r, everywhere_mem y (.unit x) S Γ r ρ hρ⟩
/-- If q occurs in p, then p . ≡ . q . p can be read just when p can, -/
theorem compat_part {q p : Form} (h : Part q p) : Compat Γ (.iff p (.and q p)) ↔ Compat Γ p :=
  ⟨fun h' => (compat_iff.1 h').1, fun h' => compat_iff.2 ⟨h', compat_and.2 ⟨h.compat h', h'⟩⟩⟩
/-- and it is true then, if q is true whenever it is significant. -/
theorem everywhere_part {q p : Form} (hq : Everywhere q) : Everywhere (.iff p (.and q p)) := fun _ S _ Γ r ρ hρ =>
  match compat_iff.1 ⟨r⟩ with
  | ⟨⟨a⟩, hc⟩ => match compat_and.1 hc with
    | ⟨⟨b⟩, _⟩ => by
      cases r.eq_of (a.iff (b.and a))
      exact qiffSymm (qand_true_left (hq S Γ b ρ hρ))

/-- z ∈ α . ≡_z . w ∈ t'y . zRw: the second member of the chain of equivalences that ends in line (2), in the Dem. of
    ✱65·2 (p. 436) -/
def line65_2 (z : Nat) (α w y R : Sign) : Form :=
  .all z (.iff (.mem (.letter z) α) (.and (.mem w y.t) (.holds (.letter z) R w)))
/-- w ∈ t'y occurs in it, -/
theorem part65_2 (z : Nat) (α w y R : Sign) : Part (.mem w y.t) (line65_2 z α w y R) :=
  .all z (.neg (.left (.neg (.right (.neg (.left (.neg .self)))))))
/-- it can be read just when α is a class of things of the kind of z, w is of the kind of y, and R relates the one kind
    to the other, -/
theorem compat_line65_2 (z α w y R : Nat) :
    Compat Γ (line65_2 z (.letter α) (.letter w) (.letter y) (.letter R)) ↔ Γ.letter α = .cls (Γ.letter z) ∧
      Γ.letter w = Γ.letter y ∧ Γ.letter R = .rel (Γ.letter z) (Γ.letter y) := by
  constructor
  · intro h
    have ⟨⟨m⟩, h⟩ := compat_iff.1 (compat_all.1 h)
    have ⟨⟨m'⟩, ⟨h'⟩⟩ := compat_and.1 h
    cases m with | mem a b => cases m' with | mem c d => cases h' with | holds e f g =>
      have hd : Γ.letter w = Γ.letter y := c.kd_eq.trans (congrArg mem1 d.kd_eq).symm
      exact ⟨b.kd_eq.trans (congrArg Arg.cls a.kd_eq).symm, hd, f.kd_eq.trans
        ((congrArg (fun k => Arg.rel k _) e.kd_eq.symm).trans (congrArg (Arg.rel _) (g.kd_eq.symm.trans hd)))⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨.all z ((PReads.mem (.letter z rfl) (.letter α h1)).iff
      ((PReads.mem (.letter w h2) (Reads.letter y rfl).t).and (.holds (.letter z rfl) (.letter R h3) (.letter w h2))))⟩
/-- and the step that PM takes by ✱63·108, from the line to "w ∈ t'y : z ∈ α . ≡_z . w ∈ t'y . zRw", is an equivalence
    that is true whenever it is significant. -/
theorem step65_2 (z : Nat) (α w y R : Sign) :
    Everywhere (.iff (line65_2 z α w y R) (.and (.mem w y.t) (line65_2 z α w y R))) :=
  everywhere_part (everywhere_mem w (.unit y))
/-- The line alone is not true whenever it is significant. In effect it says that α is the class of the things that have
    the relation R to w. With one individual, α being V and R holding between no two things, it is false. (R, α, z, w
    and y are the letters 0 to 4.) -/
theorem not_everywhere_line65_2 :
    ¬ Everywhere (line65_2 2 (.letter 1) (.letter 3) (.letter 4) (.letter 0)) := fun h =>
  let Γ : Kinds := ⟨fun n => match n with
    | 0 => .rel (.ind .ind) (.ind .ind)
    | 1 => .cls (.ind .ind)
    | _ + 2 => .ind .ind, fun _ => .ind .ind⟩
  let ρ : Env oneModel.den Γ := fun n => match n with
    | 0 => Arg.app (.rel (.ind .ind) (.ind .ind)) (show oneModel.den (.pred2 .ind .ind) from false)
    | 1 => Arg.app (.cls (.ind .ind)) (show oneModel.den (.pred1 .ind) from true)
    | _ + 2 => (show oneModel.den .ind from ())
  have hρ : ∀ n, QThm (redOnly oneModel.den) (symGiven (ρ n)) := fun n => match n with
    | 0 | 1 | _ + 2 => (Arg.isKind _).red_p _
  let w : Reads Γ (.letter 3) (.ind .ind) := .letter 3 rfl
  let r : PReads Γ (line65_2 2 (.letter 1) (.letter 3) (.letter 4) (.letter 0)) :=
    .all 2 ((PReads.mem (k := .ind .ind) (.letter 2 rfl) (.letter 1 rfl)).iff
      ((PReads.mem w (Reads.letter 4 rfl).t).and (.holds (.letter 2 rfl) (.letter 0 rfl) w)))
  not_qthm_of_countermodel oneModel rfl (h (redOnly _) Γ r ρ hρ)

/-- ✱65·2: sg'{R₍ₓ,ᵧ₎} = R⃗(xᵧ), written out by ✱32·01·23, ✱65·1·11: the relation R⃗ of t'x ↿ R ↾ t'y is
    t²'x ↿ R⃗ ↾ t'y. -/
def form65_2 (x y R : Sign) : Form := .eq (.ref (.limBoth x.t R y.t)) (.limBoth x.t2 (.ref R) y.t)
/-- **✱65·2 can be read just when R relates things of the kind of x to things of the kind of y.** p. 435: "if R is
    typically defined as going from objects of type x to objects of type y, then R⃗ must go from objects of type t'x to
    objects of type y". -/
theorem compat65_2 (x y R : Nat) :
    Compat Γ (form65_2 (.letter x) (.letter y) (.letter R)) ↔ Γ.letter R = .rel (Γ.letter x) (Γ.letter y) :=
  ⟨fun ⟨r⟩ => match r with
    | .eq (.ref (.limBoth a b c)) _ => b.kd_eq.trans
        ((congrArg (fun k => Arg.rel k _) (congrArg mem1 a.kd_eq).symm).trans
          (congrArg (Arg.rel _) (congrArg mem1 c.kd_eq).symm)),
    fun h => ⟨.eq (.ref (.limBoth (Reads.letter x rfl).t (.letter R h) (Reads.letter y rfl).t))
      (.limBoth (Reads.letter x rfl).t2 (.ref (.letter R h)) (Reads.letter y rfl).t)⟩⟩
/-- And then it is true. -/
theorem everywhere65_2 (x y R : Sign) : Everywhere (form65_2 x y R) := fun _ S _ Γ r ρ hρ => match r with
  | .eq (.ref (.limBoth (.union a (.compl a')) b (.union c (.compl c'))))
      (.limBoth (.union (.unit d) (.compl (.unit d'))) (.ref b') (.union e (.compl e'))) => by
    cases a.eq_of a'; cases c.eq_of c'; cases b.eq_of b'; cases d.eq_of d'; cases c.eq_of e; cases c.eq_of e'
    refine qsymEqRI (qkfunReferents _).given (qgivenLimBoth _ _ _) fun φ θ =>
      qiffTrans ((qrelReferents _).val _ ((Arg.isKind _).red_p θ)) (qiffTrans (QThm.mp ?_ ((Arg.isKind _).congrR _ _ _))
        (qiffTrans (qiffSymm ((qrelReferents (b.den ρ)).val _ ((Arg.isKind _).red_p θ)))
          (qiffSymm (limBoth_type _ _ _ φ θ))))
    exact qsymEqI ((qkfunReferents _).1 _) ((qkfunReferents _).1 _) fun χ => qiffTrans (qmemReferents _ _ _)
      (qiffTrans (limBoth_type _ _ _ χ θ) (qiffSymm (qmemReferents _ _ _)))

/-! ## ✱64·231 -/

/-- D'R ∈ t'D'Q . ᗡ'R ∈ t'ᗡ'Q -/
def form64_231_dom (R Q : Sign) : Form := .and (.mem (.dom R) (Sign.dom Q).t) (.mem (.cdom R) (Sign.cdom Q).t)
/-- C'R ∈ t'C'Q -/
def form64_231_fld (R Q : Sign) : Form := .mem (.fld R) (Sign.fld Q).t
/-- ✱64·231: R ∈ t'Q . ⊃ . D'R ∈ t'D'Q . ᗡ'R ∈ t'ᗡ'Q . C'R ∈ t'C'Q -/
def form64_231 (R Q : Sign) : Form := .imp (.mem R Q.t) (.and (form64_231_dom R Q) (form64_231_fld R Q))
/-- The part about domains can be read just when R and Q are relations of the same two kinds, whatever these are. -/
theorem compat64_231_dom {R Q : Nat} : Compat Γ (form64_231_dom (.letter R) (.letter Q)) ↔
    ∃ k l, Γ.letter R = .rel k l ∧ Γ.letter Q = .rel k l := by
  constructor
  · intro h
    have ⟨⟨a⟩, ⟨b⟩⟩ := compat_and.1 h
    cases a with | mem a a' => cases a with | dom c => cases a' with | union a' _ => cases a' with | unit a' =>
      cases a' with | dom c' => cases b with | mem b b' => cases b with | cdom d => cases b' with
        | union b' _ => cases b' with | unit b' => cases b' with | cdom d' =>
          have h1 := congrArg snd (d.unique c); have h2 := congrArg snd (d'.unique c')
          cases h1; cases h2
          exact ⟨_, _, c.kd_eq, c'.kd_eq⟩
  · intro ⟨k, l, h1, h2⟩
    exact ⟨(PReads.mem (.dom (.letter R h1)) (Reads.dom (.letter Q h2)).t).and
      (.mem (.cdom (.letter R h1)) (Reads.cdom (.letter Q h2)).t)⟩
/-- The part about fields, just when R and Q are relations within one kind: "C'R ∈ t'C'Q" is significant only "if R and
    Q are homogeneous relations, which is not required by the rest of the proposition" (p. 429). -/
theorem compat64_231_fld {R Q : Nat} : Compat Γ (form64_231_fld (.letter R) (.letter Q)) ↔
    ∃ k, Γ.letter R = .rel k k ∧ Γ.letter Q = .rel k k := by
  constructor
  · intro ⟨a⟩
    cases a with | mem a a' => cases a with | fld c => cases a' with | union a' _ => cases a' with | unit a' =>
      cases a' with | fld c' => exact ⟨_, c.kd_eq, c'.kd_eq⟩
  · intro ⟨k, h1, h2⟩
    exact ⟨.mem (.fld (.letter R h1)) (Reads.fld (.letter Q h2)).t⟩
/-- **So the whole of ✱64·231 can be read just when R and Q are relations within one kind.** -/
theorem compat64_231 {R Q : Nat} : Compat Γ (form64_231 (.letter R) (.letter Q)) ↔
    ∃ k, Γ.letter R = .rel k k ∧ Γ.letter Q = .rel k k := by
  refine compat_imp.trans ⟨fun h => compat64_231_fld.1 (compat_and.1 h.2).2, fun ⟨k, h1, h2⟩ =>
    ⟨⟨.mem (.letter R h1) (Reads.letter Q h2).t⟩,
      compat_and.2 ⟨compat64_231_dom.2 ⟨k, k, h1, h2⟩, compat64_231_fld.2 ⟨k, h1, h2⟩⟩⟩⟩
/-- And then it is true, as each part is where it can be read. -/
theorem everywhere64_231 (R Q : Sign) : Everywhere (form64_231_dom R Q) ∧ Everywhere (form64_231_fld R Q) ∧
    Everywhere (form64_231 R Q) :=
  have a := (everywhere_mem (.dom R) (.unit (.dom Q))).and (everywhere_mem (.cdom R) (.unit (.cdom Q)))
  have b := everywhere_mem (.fld R) (.unit (.fld Q))
  ⟨a, b, (a.and b).imp⟩

/-! ## ✱65·13 with 1 for β -/

/-- ✱65·13 as PM reads it with 1 for β: α = 1ₓ . ≡ . α = t'x ∩ 1 . ≡ . α ⊂ t'x . α = 1. The three 1's have their own
    numbers; 1ₓ is 1 ∩ t'x (✱65·01). -/
def form65_13_one (x α : Sign) (i j m : Nat) : Form :=
  .and (.iff (.eq α (.inter (.one i) x.t)) (.eq α (.inter x.t (.one j))))
    (.iff (.eq α (.inter x.t (.one j))) (.and (.sub α x.t) (.eq α (.one m))))
/-- **Significance settles the 1's.** "Since 1 is a class of classes, we shall have to suppose that x is a class", and
    "a symbol such as '1,' if it occurs in such a proposition as α = t'x ∩ 1, must, for significance, be determined as
    meaning that 1 which is of the same type as α" (p. 434). Here: x is a class of things of some kind k, α is a class
    of such classes, and each of the 1's is the class of unit classes of things of the kind k. -/
theorem compat65_13_one (x α i j m : Nat) : Compat Γ (form65_13_one (.letter x) (.letter α) i j m) ↔
    ∃ k, Γ.letter x = .cls k ∧ Γ.letter α = .cls (.cls k) ∧ Γ.sign i = k ∧ Γ.sign j = k ∧ Γ.sign m = k := by
  constructor
  · intro h
    have ⟨⟨a⟩, ⟨b⟩⟩ := compat_iff.1 (compat_and.1 h).1
    have ⟨_, hc⟩ := compat_iff.1 (compat_and.1 h).2
    have ⟨_, ⟨c⟩⟩ := compat_and.1 hc
    cases a with | eq a a' => cases a' with | inter a1 a2 => cases a1 with | one _ hi =>
      cases b with | eq b b' => cases b' with | inter b1 b2 => cases b2 with | one _ hj =>
        cases c with | eq c c' => cases c' with | one _ hm =>
          have e1 := congrArg (fun k => mem1 (mem1 k)) (a.unique b)
          have e2 := congrArg (fun k => mem1 (mem1 k)) (a.unique c)
          exact ⟨_, congrArg mem1 a2.kd_eq, a.kd_eq, hi, hj.trans e1.symm, hm.trans e2.symm⟩
  · intro ⟨k, h1, h2, h3, h4, h5⟩
    have t := (Reads.letter x h1).t; have a : Reads Γ (.letter α) _ := .letter α h2
    exact ⟨((PReads.eq a (.inter (.one i h3) t)).iff (.eq a (.inter t (.one j h4)))).and
      ((PReads.eq a (.inter t (.one j h4))).iff ((PReads.sub a t).and (.eq a (.one m h5))))⟩
/-- And then it is true. -/
theorem everywhere65_13_one (x α : Sign) (i j m : Nat) : Everywhere (form65_13_one x α i j m) :=
  fun V S _ Γ r ρ _ => match compat_iff.1 (compat_and.1 ⟨r⟩).1, compat_iff.1 (compat_and.1 ⟨r⟩).2 with
  | ⟨⟨a⟩, ⟨b⟩⟩, ⟨_, hc⟩ => match compat_and.1 hc with
    | ⟨⟨c⟩, ⟨d⟩⟩ => by
      cases r.eq_of ((a.iff b).and (b.iff (c.and d)))
      cases a with | eq a a' => cases a' with | inter a1 a2 => cases a1 with | one _ _ =>
        cases b with | eq b b' => cases b' with | inter b1 b2 => cases b2 with | one _ _ =>
          cases d with | eq d d' => cases d' with | one _ _ => cases c with | sub c c' =>
            cases congrArg (fun k => mem1 (mem1 k)) (a.unique b); cases congrArg (fun k => mem1 (mem1 k)) (a.unique d)
            cases a.unique c
            cases a.eq_of b; cases a.eq_of d; cases a.eq_of c; cases a2.eq_of b1; cases a2.eq_of c'
            cases a2 with | union u u' => cases u' with | compl u' =>
              cases u.eq_of u'
              let A := a.den ρ
              let T := u.den ρ ∪ₖ −ₖ(u.den ρ)
              have h1 : QThm S (iff (A =ₖ 𝟏ₖ ∩ₖ T) (A =ₖ T ∩ₖ 𝟏ₖ)) :=
                QThm.mp (interComm _ _) ((Arg.isKind _).congrR _ _ _)
              have h2 : QThm S (iff (A =ₖ T ∩ₖ 𝟏ₖ) (QF.and (A ⊂ₖ T) (A =ₖ 𝟏ₖ))) :=
                qiffTrans (QThm.mp (inter_type _ (Arg.given_of_ext qextOne)) ((Arg.isKind _).congrR _ _ _))
                  (qiffSymm (qand_true_left (q10_11 fun φ => qput (mem_type ((Arg.isKind _).red_p φ) _))))
              exact qandI h1 h2
/-- "The proposition 't'x ∩ 1 = 1' is true whenever it is significant" (p. 435). -/
theorem everywhere_one (x : Sign) (i j : Nat) : Everywhere (.eq (.inter x.t (.one i)) (.one j)) :=
  fun _ _ _ _ r _ _ => match r with
  | .eq (.inter (.union u (.compl u')) (.one _ _)) (.one _ _) => by
    cases u.eq_of u'
    exact inter_type _ (Arg.given_of_ext qextOne)
/-- It is significant just when x is a class of things of the kind that belongs to the first 1, and the second 1 is the
    same as the first. "t'x ∩ 1 is typically definite when x is given, whereas 1 is typically ambiguous" (p. 435). -/
theorem compat_one (x i j : Nat) : Compat Γ (.eq (.inter (Sign.letter x).t (.one i)) (.one j)) ↔
    Γ.letter x = .cls (Γ.sign i) ∧ Γ.sign i = Γ.sign j := by
  constructor
  · intro ⟨r⟩
    cases r with | eq a b => cases a with | inter a a' => cases a' with | one _ hi => cases b with | one _ hj =>
      exact ⟨(congrArg mem1 a.kd_eq).trans (congrArg Arg.cls hi.symm), hi.trans hj.symm⟩
  · intro ⟨h, h'⟩
    exact ⟨.eq (.inter (Reads.letter x h).t (.one i rfl)) (.one j h'.symm)⟩

/-! ## One determination or two -/

/-- No kind is that of the classes of things of itself. -/
theorem ne_cls : (k : Arg) → k ≠ .cls k
  | .ind _, h => nomatch h
  | .cls k, h => ne_cls k (congrArg mem1 h)
  | .rel _ _, h => nomatch h
/-- V ∈ V can be read just when the second V is a class of things of the kind of the first. -/
theorem compat_univ_mem (i j : Nat) : Compat Γ (.mem (.univ i) (.univ j)) ↔ Γ.sign j = .cls (Γ.sign i) :=
  ⟨fun ⟨r⟩ => match r with | .mem a b => congrArg mem1 (b.kd_eq.trans (congrArg Arg.cls a.kd_eq.symm)),
    fun h => ⟨.mem (.univ i rfl) (.univ j h)⟩⟩
/-- And then it is true. -/
theorem everywhere_univ_mem (i j : Nat) : Everywhere (.mem (.univ i) (.univ j)) := fun _ _ _ _ r _ hρ => match r with
  | .mem a (.univ _ _) => qsym24_104 (a.given hρ)
/-- **With one determination for both, V ∈ V cannot be read under any assignment.** -/
theorem not_compat_univ_self (i : Nat) : ¬ Compat Γ (.mem (.univ i) (.univ i)) :=
  fun h => ne_cls _ ((compat_univ_mem i i).1 h)
/-- Nor can x ∈ x. -/
theorem not_compat_self (x : Nat) : ¬ Compat Γ (.mem (.letter x) (.letter x)) := fun ⟨r⟩ => match r with
  | .mem a b => ne_cls _ (a.kd_eq.symm.trans b.kd_eq)
/-- "We cannot assert that they denote different classes, since 't'α ≠ t₀'α' is not significant" (Vol. II, p. 35). -/
theorem not_compat_t_ne_t0 (α : Sign) : ¬ Compat Γ (.neg (.eq α.t α.t0)) := fun h => match compat_neg.1 h with
  | ⟨.eq a b⟩ => ne_cls _ (b.kd_eq.trans a.kd_eq.symm)

/-! ## Inference -/

/-- The hypothesis of ✱10·14, (x).φx : (x).ψx, with x ∈ α for φx and x ∈ β for ψx. α and β are the letters 0 and 1, and
    the two apparent letters, each printed x, are 3 and 4: nothing in the hypothesis makes them of one type. -/
def form10_14_hyp : Form := .and (.all 3 (.mem (.letter 3) (.letter 0))) (.all 4 (.mem (.letter 4) (.letter 1)))
/-- ✱10·14: (x).φx : (x).ψx : ⊃ . φy.ψy, the same way, y being the letter 2 -/
def form10_14 : Form := .imp form10_14_hyp (.and (.mem (.letter 2) (.letter 0)) (.mem (.letter 2) (.letter 1)))
/-- The hypothesis can be read where α and β are classes of things of two kinds, -/
theorem compat10_14_hyp : Compat Γ form10_14_hyp ↔
    Γ.letter 0 = .cls (Γ.letter 3) ∧ Γ.letter 1 = .cls (Γ.letter 4) := by
  refine compat_and.trans (and_congr (compat_all.trans ?_) (compat_all.trans ?_))
  · exact ⟨fun ⟨r⟩ => match r with | .mem a b => b.kd_eq.trans (congrArg Arg.cls a.kd_eq.symm),
      fun h => ⟨.mem (.letter 3 rfl) (.letter 0 h)⟩⟩
  · exact ⟨fun ⟨r⟩ => match r with | .mem a b => b.kd_eq.trans (congrArg Arg.cls a.kd_eq.symm),
      fun h => ⟨.mem (.letter 4 rfl) (.letter 1 h)⟩⟩
/-- and the whole only where the two kinds are one, that of y: "the thesis demands that φ and ψ should take arguments of
    the same type, while the hypothesis does not demand this" (p. 146). -/
theorem compat10_14 : Compat Γ form10_14 ↔ Γ.letter 0 = .cls (Γ.letter 2) ∧ Γ.letter 1 = .cls (Γ.letter 2) ∧
    Γ.letter 3 = Γ.letter 2 ∧ Γ.letter 4 = Γ.letter 2 := by
  have hy : ∀ α, Compat Γ (.mem (.letter 2) (.letter α)) ↔ Γ.letter α = .cls (Γ.letter 2) := fun α =>
    ⟨fun ⟨r⟩ => match r with | .mem a b => b.kd_eq.trans (congrArg Arg.cls a.kd_eq.symm),
      fun h => ⟨.mem (.letter 2 rfl) (.letter α h)⟩⟩
  refine compat_imp.trans ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h0, h1, h3, h4⟩ => ?_⟩
  · have a := compat10_14_hyp.1 h; have b := (hy 0).1 (compat_and.1 h').1; have c := (hy 1).1 (compat_and.1 h').2
    exact ⟨b, c, congrArg mem1 (a.1.symm.trans b), congrArg mem1 (a.2.symm.trans c)⟩
  · exact ⟨compat10_14_hyp.2 ⟨h0.trans (congrArg Arg.cls h3.symm), h1.trans (congrArg Arg.cls h4.symm)⟩,
      compat_and.2 ⟨(hy 0).2 h0, (hy 1).2 h1⟩⟩
/-- (x) . x ∈ C . ⊃ . Y ∈ C, C being given at the kind A in two ways -/
theorem all_mem_at [Reducibility S] {A k j : Arg} (C : Sym V A) (h : A = .cls k) (h' : A = .cls j) {Y : Sym V j}
    (hY : QThm S (symGiven Y)) :
    QThm S (imp (symAll fun X : Sym V k => X ∈ₖ (h ▸ C : Sym V (.cls k))) (Y ∈ₖ (h' ▸ C : Sym V (.cls j)))) := by
  cases h; cases h'; exact Kind.all_at (qextMem C) hY
/-- ✱10·14 "is true whenever it is significant, but it is not always significant when its hypothesis is significant"
    (p. 146). -/
theorem everywhere10_14 : Everywhere form10_14 ∧ ∃ Γ, Compat Γ form10_14_hyp ∧ ¬ Compat Γ form10_14 := by
  refine ⟨fun V S _ Γ r ρ hρ => match r with
    | .or (.neg (.neg (.or (.neg (.all _ (.mem (.letter _ ha) (.letter _ hb))))
        (.neg (.all _ (.mem (.letter _ hc) (.letter _ hd)))))))
        (.neg (.or (.neg (.mem (.letter _ he) (.letter _ hf))) (.neg (.mem (.letter _ hg) (.letter _ hi))))) => ?_,
    ⟨⟨fun n => match n with
        | 0 => .cls (.ind .ind)
        | 1 => .cls (.cls (.ind .ind))
        | 2 => .ind .ind
        | 3 => .ind .ind
        | _ => .cls (.ind .ind),
      fun _ => .ind .ind⟩, compat10_14_hyp.2 ⟨rfl, rfl⟩, fun h => nomatch (compat10_14.1 h).2.1⟩⟩
  cases ha; cases hc; cases he; cases hg
  exact QThm.mp (qandI (all_mem_at (ρ 0) hb hf (hρ 2)) (all_mem_at (ρ 1) hd hi (hρ 2))) (QL.t3_47 _ _ _ _)

/-- ι'ι'x ∪ ι'Λ: the class whose members are ι'x and Λ -/
abbrev couple (x : Sign) (i : Nat) : Sign := .union (.unit (.unit x)) (.unit (.null i))
/-- "ι'ι'x ∪ ι'Λ ∈ 2" can be read just when Λ is of the kind of ι'x and 2 is the class of couples of such classes. -/
theorem compat_couple (x i j : Nat) : Compat Γ (.mem (couple (.letter x) i) (.two j)) ↔
    Γ.sign i = Γ.letter x ∧ Γ.sign j = .cls (Γ.letter x) := by
  constructor
  · intro ⟨r⟩
    cases r with | mem a b => cases a with | union a a' => cases a with | unit a => cases a with | unit a =>
      cases a' with | unit a' => cases a' with | null _ hi => cases b with | two _ hj =>
        exact ⟨hi.trans a.kd_eq.symm, hj.trans (congrArg Arg.cls a.kd_eq.symm)⟩
  · intro ⟨h, h'⟩
    exact ⟨.mem (.union (.unit (.unit (.letter x rfl))) (.unit (.null i h))) (.two j h')⟩
/-- And then it is true: ι'x ≠ Λ. -/
theorem everywhere_couple (x : Sign) (i j : Nat) : Everywhere (.mem (couple x i) (.two j)) := fun _ S _ _ r ρ hρ =>
  match r with
  | .mem (.union (.unit (.unit a)) (.unit (.null _ _))) (.two _ _) =>
    have g : QThm S (symGiven (symUnit (a.den ρ))) := qkfunUnit.1 _
    have e : QThm S (∃!ₖ (symUnit (a.den ρ))) := QThm.mp (QThm.mp ((Arg.isKind _).reflX (a.given hρ))
      (qiffMpr (qmemUnit _ _))) (Kind.ex_at (qextMem _) (a.given hρ))
    have n : QThm S (symUnit (a.den ρ) ≠ₖ Λₖ) := QThm.mp e (QThm.mp (qsym24_51 _) (QL.t2_03 _ _))
    QThm.mp n (qiffMpr (QThm.mp (QL.t2_08 (symUnit (a.den ρ) ≠ₖ Λₖ)) (qcoupleTwoUnder (qput g) (qput qgivenNull))))
/-- "If ι'ι'x ∪ ι'Λ is a couple, there are couples" is true whenever it is significant (✱10·24), the two 2's having one
    number. -/
theorem everywhere_couple_imp (x : Sign) (i j : Nat) :
    Everywhere (.imp (.mem (couple x i) (.two j)) (.ex (.two j))) := fun _ _ _ _ r _ hρ => match r with
  | .or (.neg (.mem a (.two _ h))) (.ex (.two _ h')) => by
    cases h; cases h'; exact Kind.ex_at (qextMem _) (a.given hρ)
/-- ∃!2 is not: with one individual there is no couple of individuals (`not_two_individuals`). -/
theorem not_everywhere_two (j : Nat) : ¬ Everywhere (.ex (.two j)) := fun h =>
  not_two_individuals (redOnly _) (h (redOnly oneModel.den) ⟨fun _ => .ind .ind, fun _ => .ind .ind⟩
    (.ex (.two j rfl)) (fun _ => (show oneModel.den .ind from ())) fun _ =>
      (Arg.isKind (S := redOnly oneModel.den) (.ind .ind)).red_p (show oneModel.den .ind from ()))
/-- **The fallacy.** Vol. II, p. 35: "it is a fallacy to infer '⊢ . ∃!Nc'α' from the (true) propositions
    '⊢ : α ∈ Nc'α . ⊃ . ∃!Nc'α' and '⊢ . α ∈ Nc'α.'" Here with 2: p and p ⊃ q are true whenever they are significant,
    and q is not. (With one number for Λ and 2, i = j, p cannot be read at all: `compat_couple`, `ne_cls`.) -/
theorem fallacy (x i j : Nat) : Everywhere (.mem (couple (.letter x) i) (.two j)) ∧
    Everywhere (.imp (.mem (couple (.letter x) i) (.two j)) (.ex (.two j))) ∧ ¬ Everywhere (.ex (.two j)) :=
  ⟨everywhere_couple _ i j, everywhere_couple_imp _ i j, not_everywhere_two j⟩
/-- And the implication needs one determination for its two 2's: "The truth of the first of these two requires that
    'Nc'α' should receive the same typical determination in both its occurrences" (Vol. II, p. 35). With two numbers it
    is not true whenever it is significant, since the second 2 can be that of individuals. -/
theorem two_determinations (x i j m : Nat) (hi : i ≠ j) (hm : m ≠ j) :
    ¬ Everywhere (.imp (.mem (couple (.letter x) i) (.two j)) (.ex (.two m))) := fun h =>
  let Γ : Kinds := ⟨fun _ => .ind .ind, fun n => if n = j then .cls (.ind .ind) else .ind .ind⟩
  let ρ : Env oneModel.den Γ := fun _ => (show oneModel.den .ind from ())
  have hρ : ∀ n, QThm (redOnly oneModel.den) (symGiven (ρ n)) := fun _ =>
    (Arg.isKind (S := redOnly oneModel.den) (.ind .ind)).red_p (show oneModel.den .ind from ())
  let a : PReads Γ (.mem (couple (.letter x) i) (.two j)) :=
    .mem (.union (.unit (.unit (.letter x rfl))) (.unit (.null i (ite_eq_right hi)))) (.two j (ite_eq_left rfl))
  let b : PReads Γ (.ex (.two m)) := .ex (.two m (ite_eq_right hm))
  not_two_individuals (redOnly _) (mp_at a b (everywhere_couple _ i j _ Γ a ρ hρ) (h _ Γ (a.imp b) ρ hρ))
/-- What the two do give: ∃!2 where 2 is a class of couples of classes, that is, under the assignments at which the
    hypothesis can be read. -/
theorem couple_infers (i j x : Nat) [Reducibility S] (h : Γ.sign i = Γ.letter x) (h' : Γ.sign j = .cls (Γ.letter x))
    (b : PReads Γ (.ex (.two j))) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : QThm S (b.den ρ) :=
  mp_where (everywhere_couple (.letter x) i j) (everywhere_couple_imp (.letter x) i j)
    ((compat_couple x i j).2 ⟨h, h'⟩) b hρ

end Signif
end PM
