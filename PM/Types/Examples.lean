import PM.Types.Finite
/-!
  Raising at work (docs/TYPICAL_AMBIGUITY.md): what it does to the signs that PM defines, what it gives from proofs of
  this library, one finite proof before and after, and a proposition that has no way back.

  - The defined signs. Each of the signs checked here goes to the same sign at the raised types, by `rfl`, because it is
    a macro for a formula: ⊃, ., ≡, (∃x), ⊃ₓ, ≡ₓ, =, descriptions of terms, and for classes of terms and relations
    between terms ∈, =, ⊂, ∃!, ∩, V and xRy (`check_raise_connectives` to `check_raise_rel`). A predicate letter in them
    goes to what is put for it.
  - From proofs of this library. ✱13·101 and ✱54·43 are proved here at individuals only, with predicate letters for
    their functions and classes, and raised: `raise_13_101` and `raise_54_43` hold at every type, for any formula ψx and
    any classes α and β of things of the type a. The library proves both propositions at every type directly
    (`q13_101`, `q54_43`), so these are illustrations and not new facts. `raise_24_52`: the real variable of ✱24·52 is
    raised with the rest, so what comes out has the same assumption at the type a, a variable of that type.
  - A finite proof. ✱13·15, x = x, from ✱1·2, ✱1·3, ✱1·6, ✱1·1 and ✱10·11, with the two inferences of ✱2·08's Dem. (the
    premisses stand in another order): its six lines at individuals, the same six lines at any type a
    (`check_finite13_15_lines`), and what it says of a class and of a relation (`check_finite13_15_cls`,
    `check_finite13_15_rel`).
  - Which family. That a formula is a theorem at a family V does not make the raised one a theorem there: at the
    variables of our structure with one individual, (x, y) . x = y is a theorem for individuals and not for their
    predicative functions (`raise_needs_every_family`). `QThm.raise` asks for it at `Raised V a`.
  - No way back. "the converse does not hold. In Vol. I. only two propositions occur which can be proved for higher but
    not for lower types. These are ∃!2 and ∃!2ᵣ" (Vol. II, p. xii). ∃!2 is proved here for predicative functions of
    things of any type, given something of that type (`two_functions`, by PM's argument on pp. xii and xiii), and it is
    not a theorem for individuals at every family of variables (`not_two_individuals`: a structure with one individual).
    So a raised formula may be a theorem where the formula is not (`two_has_no_way_back`), and the equivalence of the
    two is not a theorem at every family (`two_not_equivalent_raised`). ∃!2ᵣ is not treated.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {a : Ty} {A : String → List (V a) → QF V}

/-! ## The defined signs -/
section Signs
variable {b c : Ty}
/-- the raised formula -/
local notation "⟦" p "⟧" => QF.raise a A p
/-- ⊃, ., ≡, (∃x), ⊃ₓ, ≡ₓ -/
theorem check_raise_connectives (p q : QF (Raised V a)) (φ ψ : Raised V a b → QF (Raised V a)) :
    (⟦imp p q⟧) = imp (⟦p⟧) (⟦q⟧) ∧ (⟦QF.and p q⟧) = QF.and (⟦p⟧) (⟦q⟧) ∧ (⟦iff p q⟧) = iff (⟦p⟧) (⟦q⟧) ∧
    (⟦ex φ⟧) = ex (τ := a.raise b) (fun x => ⟦φ x⟧) ∧
    (⟦fimp φ ψ⟧) = fimp (τ := a.raise b) (fun x => ⟦φ x⟧) (fun x => ⟦ψ x⟧) ∧
    (⟦fiff φ ψ⟧) = fiff (τ := a.raise b) (fun x => ⟦φ x⟧) (fun x => ⟦ψ x⟧) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- x = y (✱13·01) -/
theorem check_raise_ident (x y : Raised V a b) : (⟦ident x y⟧) = ident (V := V) x y := rfl
/-- ψ(ιx)(φx) and E!(ιx)(φx) (✱14·01, ✱14·02) -/
theorem check_raise_desc (φ ψ : Raised V a b → QF (Raised V a)) :
    (⟦desc φ ψ⟧) = desc (V := V) (a := a.raise b) (fun x => ⟦φ x⟧) (fun x => ⟦ψ x⟧) ∧
    (⟦exists1 φ⟧) = exists1 (V := V) (a := a.raise b) (fun x => ⟦φ x⟧) := ⟨rfl, rfl⟩
/-- x ∈ α, α = β, α ⊂ β, ∃!α, α ∩ β and V, for classes of terms -/
theorem check_raise_cls (ψ χ : Raised V a b → QF (Raised V a)) (x : Raised V a b) :
    (⟦clsMem x ψ⟧) = clsMem (V := V) x (fun x => ⟦ψ x⟧) ∧
    (⟦clsEq ψ χ⟧) = clsEq (V := V) (a := a.raise b) (fun x => ⟦ψ x⟧) (fun x => ⟦χ x⟧) ∧
    (⟦clsSubset ψ χ⟧) = clsSubset (V := V) (a := a.raise b) (fun x => ⟦ψ x⟧) (fun x => ⟦χ x⟧) ∧
    (⟦clsNonempty ψ⟧) = clsNonempty (V := V) (a := a.raise b) (fun x => ⟦ψ x⟧) ∧
    ((fun x => ⟦clsInter ψ χ x⟧) = clsInter (V := V) (a := a.raise b) (fun x => ⟦ψ x⟧) (fun x => ⟦χ x⟧)) ∧
    ((fun x : Raised V a b => ⟦clsUniv x⟧) = clsUniv (V := V) (a := a.raise b)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- xRy and R = T, for relations between terms -/
theorem check_raise_rel (R T : Raised V a b → Raised V a c → QF (Raised V a)) (x : Raised V a b)
    (y : Raised V a c) :
    (⟦relHolds x R y⟧) = relHolds (V := V) x (fun x y => ⟦R x y⟧) y ∧
    (⟦relEq R T⟧) = relEq (V := V) (a := a.raise b) (b := a.raise c) (fun x y => ⟦R x y⟧) (fun x y => ⟦T x y⟧) :=
  ⟨rfl, rfl⟩
end Signs

/-! ## From proofs of this library at individuals -/

/-- The system of ✱1, ✱10, ✱12·1 and ✱12·11, without comprehension: the style is never consulted. -/
abbrev redOnly (V : Ty → Type) : Sys V := Sys.reducibility ⟨fun _ _ => True, fun _ _ => True⟩
/-- ✱13·101 at every type and for every ψx, from its proof at individuals for a predicate letter ψ. -/
theorem raise_13_101 [Reducibility S] (ψ : V a → QF V) (x y : V a) :
    QThm S (imp (ident x y) (imp (ψ x) (ψ y))) :=
  QThm.raise (A := fun _ xs => match xs with | x :: _ => ψ x | [] => .atom "" []) (S' := redOnly _) rfl
    (fun _ => Reducibility.red) (q13_101 (V := Raised V a) (a := .ind) (fun x => .atom "ψ" [x]) x y)
/-- ✱54·43 for any classes α and β of things of any type, from its proof for classes of individuals given by predicate
    letters α and β. The letter β is written with its argument twice, so that the number of arguments tells the two apart. -/
theorem raise_54_43 [Reducibility S] (α β : Sym V (.cls (.ind a))) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (iff (α ∩ₖ β =ₖ Λₖ) (α ∪ₖ β ∈ₖ 𝟐ₖ))) :=
  QThm.raise (A := fun _ xs => match xs with | [] => .atom "" [] | [x] => α x | x :: _ :: _ => β x)
    (S' := redOnly _) rfl (fun _ => Reducibility.red)
    (q54_43 (V := Raised V a) (k := .ind .ind) (fun x => .atom "α" [x]) (fun x => .atom "β" [x, x]))
/-- ✱24·52, ∃!V, at every type, from its proof at individuals. PM's proof has a real variable y, and "The assumption
    that there is something is involved in the use of the real variable" (p. 239). The variable is raised too: y is now
    a variable of the type a. -/
theorem raise_24_52 [Reducibility S] (y : V a) : QThm S (clsNonempty (clsUniv : V a → QF V)) :=
  QThm.raise (A := fun P _ => .atom P []) (S' := redOnly _) rfl (fun _ => Reducibility.red)
    (q24_52 (V := Raised V a) (a := .ind) y)

/-! ## One finite proof -/

/-- ✱2·08, p ⊃ p, with PM's Dem.: ✱2·07 is ✱1·3 at p, p, and ✱2·05 is ✱1·6 with ∼p for p. -/
def finite2_08 {red : Bool} {Γ : List Ty} (p : QExpr Γ) : QProof red (.imp p p) :=
  .mp (.add p p) (.mp (.taut p) (.sum (.neg p) (.or p p) p))
/-- x = x written out: (φ) : φ!x . ⊃ . φ!x, x a real variable of the type of individuals. -/
def self13_15 : QExpr [.ind] :=
  .all (.pred1 .ind) (.imp (.app1 .last (.prev .last)) (.app1 .last (.prev .last)))
/-- ✱13·15 as finite data: ✱2·08 at φ!x, then ✱10·11. -/
def finite13_15 : QProof false self13_15 := .gen (finite2_08 _)

/-- The six lines at the type a, written out: in each, p is φ!x, with x a variable of the type a and φ one of the type
    of predicative functions of it. The proof has these lines with a the type of individuals, and the raised proof has
    them with a as given. -/
theorem check_finite13_15_lines (a : Ty) :
    let p (a : Ty) : QExpr [.pred1 a, a] := .app1 .last (.prev .last)
    let six (a : Ty) : List ((Γ : List Ty) × QExpr Γ) :=
      [⟨_, .imp (p a) (.or (p a) (p a))⟩,                                                 -- ✱1·3
       ⟨_, .imp (.or (p a) (p a)) (p a)⟩,                                                 -- ✱1·2
       ⟨_, .imp (.imp (.or (p a) (p a)) (p a))
             (.imp (.imp (p a) (.or (p a) (p a))) (.imp (p a) (p a)))⟩,                   -- ✱1·6
       ⟨_, .imp (.imp (p a) (.or (p a) (p a))) (.imp (p a) (p a))⟩,                       -- ✱1·1
       ⟨_, .imp (p a) (p a)⟩,                                                             -- ✱1·1
       ⟨_, .all (.pred1 a) (.imp (p a) (p a))⟩]                                           -- ✱10·11
    finite13_15.lines = six .ind ∧ (finite13_15.raise a).lines = six a := ⟨rfl, rfl⟩
/-- What the finite formula says in the library: x = x. -/
theorem check_finite13_15 (x : V .ind) (N : String → QF V) (ρ : QExpr.Env V []) :
    self13_15.toQF N (ρ.cons x) = ident x x := rfl
/-- What it says of the class of things of the type a that a predicative φ! gives: (f) : f{ẑ(φ!z)} . ⊃ . f{ẑ(φ!z)}. It
    is a theorem by `QProof.at_kind`. -/
theorem check_finite13_15_cls (φ : V (.pred1 a)) (N : String → QF V) (ρ : KEnv V (.cls (.ind a)) []) :
    self13_15.atKind (.cls (.ind a)) N (ρ.cons (σ := .ind) φ) = .all (τ := .pred1 (.pred1 a)) fun f =>
      imp (cls (fun z => .app1 φ z) fun θ => .app1 f θ) (cls (fun z => .app1 φ z) fun θ => .app1 f θ) := rfl
/-- What it says of the relation of things of the type a to things of the type b that a predicative φ! gives. -/
theorem check_finite13_15_rel {b : Ty} (φ : V (.pred2 a b)) (N : String → QF V)
    (ρ : KEnv V (.rel (.ind a) (.ind b)) []) :
    self13_15.atKind (.rel (.ind a) (.ind b)) N (ρ.cons (σ := .ind) φ) = .all (τ := .pred1 (.pred2 a b)) fun f =>
      imp (rel (fun x y => .app2 φ x y) fun θ => .app1 f θ) (rel (fun x y => .app2 φ x y) fun θ => .app1 f θ) := rfl
/-- Both are theorems. -/
theorem finite13_15_at_kind [Reducibility S] (k : Arg) (φ : V k.ty) (N : String → QF V) (ρ : KEnv V k []) :
    QThm S (self13_15.atKind k N (ρ.cons (σ := .ind) φ)) := finite13_15.at_kind k N _

/-! ## No way back -/

/-- ∃!2 for classes of things of the type a: there are two of them (✱54·02). -/
abbrev twoOf (V : Ty → Type) (a : Ty) : QF V := ∃!ₖ (𝟐ₖ : Sym V (.cls (.cls (.ind a))))
/-- ∃!2 raised is ∃!2 at the type a. -/
theorem check_raise_two : QF.raise a A (twoOf (Raised V a) .ind) = twoOf V a := rfl
/-- A structure with one individual. -/
def oneModel : QModel := finModel .unit fun _ _ => true
/-- At its variables ∃!2 for individuals is false, so it is not a theorem of any system there. -/
theorem not_two_individuals (S : Sys oneModel.den) : ¬ QThm S (twoOf oneModel.den .ind) :=
  not_qthm_of_countermodel oneModel rfl
/-- **The same family of variables is not enough.** Take the variables of the structure with one individual. There
    (x, y) . x = y is a theorem for individuals, in every system. With the predicative functions of individuals put for
    them it is a theorem of no system there. What is a theorem at every family is one at `Raised V a`, and that is
    enough (`QThm.raise`). -/
theorem raise_needs_every_family :
    (∀ S : Sys oneModel.den, QThm S (.all fun x : oneModel.den .ind => .all fun y => ident x y)) ∧
    ∀ (S : Sys oneModel.den) (A : String → List (oneModel.den (.pred1 .ind)) → QF oneModel.den),
      ¬ QThm S (QF.raise (.pred1 .ind) A
        (.all fun x : Raised oneModel.den (.pred1 .ind) .ind => .all fun y => ident x y)) :=
  ⟨fun _ => .gen fun x => .gen fun y => match x, y with | (), () => q13_15 _,
    fun _ _ => not_qthm_of_countermodel oneModel rfl⟩
/-- ∃!2 for predicative functions of things of the type b, x being such a thing. "Suppose there is only one individual,
    x. Then ŷ = x, ŷ ≠ x are two different functions, which, by the axiom of reducibility, are equivalent to two
    different predicative functions" (Vol. II, pp. xii and xiii). -/
theorem two_functions [Reducibility S] {b : Ty} (x : V b) : QThm S (twoOf V (.pred1 b)) :=
  have k : ∀ φ θ : V (.pred1 b), QThm S (imp (fiff (fun z => ident z x) fun z => .app1 φ z)
      (imp (fiff (fun z => .neg (ident z x)) fun z => .app1 θ z) (twoOf V (.pred1 b)))) := fun φ θ =>
    -- φ!x, since x = x
    have a1 : QThm S (imp (fiff (fun z => ident z x) fun z => .app1 φ z) (.app1 φ x)) :=
      qsyl (q10_1 (fun z => iff (ident z x) (.app1 φ z)) x)
        (qsyl (QL.t3_26 _ _) (QThm.mp (q13_15 x) (QL.t2_27 _ _)))
    -- ∼θ!x, likewise
    have a2 : QThm S (imp (fiff (fun z => .neg (ident z x)) fun z => .app1 θ z) (.neg (.app1 θ x))) :=
      qsyl (q10_1 (fun z => iff (.neg (ident z x)) (.app1 θ z)) x)
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t2_03 _ _)) (QThm.mp (q13_15 x) (QL.t2_27 _ _)))
    -- so φ ≠ θ (✱13·101)
    have a3 : QThm S (imp (.app1 φ x) (imp (.neg (.app1 θ x)) (.neg (ident φ θ)))) :=
      qsyl (QThm.mp (q13_101 (fun f => .app1 f x) φ θ) (QL.t2_04 _ _ _)) (QL.t2_16 _ _)
    -- and ι'φ ∪ ι'θ is a couple
    have a4 : QThm S (imp (.neg (ident φ θ)) (twoOf V (.pred1 b))) :=
      qsyl (qiffMpr (qcoupleTwo (k := .ind (.pred1 b)) φ θ)) (Kind.ex_at (qextMem 𝟐ₖ) (qgivenUnion _ _))
    qsyl a1 (qsyl a3 (qsyl (QThm.mp a4 (QL.t2_05 _ _ _)) (QThm.mp a2 (QL.t2_06 _ _ _))))
  QThm.mp (q12_1 fun z => ident z x) (QThm.mp (q10_11 fun φ => QThm.mp (q12_1 fun z => .neg (ident z x))
    (QThm.mp (q10_11 fun θ => QThm.mp (k φ θ) (QL.t2_04 _ _ _)) (qiffMp (q10_23 _ _)))) (qiffMp (q10_23 _ _)))
/-- **"the converse does not hold"** (Vol. II, p. xii). ∃!2 raised to the type of the predicative functions of things of
    the type b is a theorem at every family of variables, given something of the type b, in every system with ✱12·1 and
    ✱12·11; ∃!2 itself is not one at every family, given an individual. -/
theorem two_has_no_way_back (b : Ty) :
    (∀ (V : Ty → Type) (S : Sys V) [Reducibility S], V b →
      ∀ A, QThm S (QF.raise (.pred1 b) A (twoOf (Raised V (.pred1 b)) .ind))) ∧
    ¬ ∀ (V : Ty → Type) (S : Sys V) [Reducibility S], V .ind → QThm S (twoOf V .ind) :=
  ⟨fun _ _ _ x _ => two_functions x, fun h =>
    not_two_individuals (redOnly _) (@h oneModel.den (redOnly _) ⟨rfl⟩ ())⟩
/-- So raising is a rule and not an equivalence: that ∃!2 is equivalent to ∃!2 raised to the type of the predicative
    functions of individuals is not a theorem at every family of variables, given an individual. (The axioms of typical
    ambiguity of later type theory assert such equivalences.) -/
theorem two_not_equivalent_raised : ¬ ∀ (V : Ty → Type) (S : Sys V) [Reducibility S], V .ind →
    QThm S (iff (twoOf V .ind) (twoOf V (.pred1 .ind))) := fun h =>
  (two_has_no_way_back .ind).2 fun V S _ x => QThm.mp (two_functions x) (qiffMpr (h V S x))

end PM
