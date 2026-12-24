import PM.Star54
import PM.Types.Raise
/-!
  Typical ambiguity for finite proofs, and for things of any kind in the place of individuals (Vol. I, p. 172; Vol. II,
  pp. xii and xiii; claim B16 of docs/PM_CLAIMS.md; the page is docs/TYPICAL_AMBIGUITY.md).

  PM/Types/Raise.lean proves p. 172's remark for the derivations of the library's system, whose variables are the
  elements of Lean types and whose functions of a variable are Lean functions. A logician will ask for the same about
  proofs as they are written: finite, with signs for variables. This file has them.

  The calculus. A context Γ is a list of types, one for each real variable in use. `QVar Γ τ` is a variable of type τ
  in Γ. `QExpr Γ` is a formula with real variables in Γ: propositional letters, fx and f(x, y) for function variables of
  any type `fn1 a k` or `fn2 a b k` (PM writes f!x where f is predicative, k = 0), ∼, ∨ and (x), an apparent variable
  being the last entry of a longer context. Every formula is finite data. `QProof red p` is a proof of p as finite data,
  from ✱1·1 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12, and, if `red` is true, ✱12·1 and ✱12·11, with substitution written out
  (`QExpr.ren`). It has no axiom of comprehension; PM states none. A formula has no predicate letters with arguments:
  every matrix is built from function variables. These may be of any order above that of their arguments; those of
  p. 172 are matrices, of the lowest order. Classes, relations and descriptions have no sign here; PM defines them by
  formulas without them.

  Results.
  - `QProof.raise`: a finite proof, with the type a put for individuals throughout, is a finite proof of the raised
    formula. `QProof.lines_raise`: its lines are the lines of the old proof with the types changed, in the same order,
    and nothing else changed: "all our proofs can be repeated symbolically unchanged" (Vol. II, p. xiii).
  - `QProof.toQThm`: a finite proof gives a theorem of the library's system at every family of variables and for every
    choice of its real variables, if the system has ✱12·1 and ✱12·11 when the proof may use them. This is the easy half
    of adequacy. The other half, that what is a theorem at every family has a finite proof, is not proved
    (docs/ROADMAP.md, "Finite syntax and adequacy").
  - `QProof.at_kind`: take a kind of thing k: the terms of a type, the classes of things of a kind, the relations of
    things of one kind to things of another, repeated to any height (`Arg`, PM/Star38.lean). If p has a finite proof,
    then p read of things of the kind k in the place of individuals is a theorem of every system with ✱12·1 and ✱12·11.
    In the reading, fx with x a thing of the kind k is f{x} by PM's own definition of the thing (✱20·01, ✱20·08,
    ✱21·01, ✱21·08), and (x) is a quantifier over the predicative functions that give such things (✱20·07, ✱21·07).
    This is the extensional half of "whatever can be proved for lower types, whether functional or extensional, can also
    be proved for higher types" (Vol. II, p. xii), for the propositions with a finite proof. The cases of ✱12·1 and
    ✱12·11 in the proof are what PM proves for classes as ✱20·112, ✱20·7 and ✱20·701 to ✱20·703.
  - `ident_at_kind`: x = y, written out by ✱13·01 and read of things of the kind k, is the identity of those things.

  Every declaration here uses no axiom.
-/
namespace PM
open QF

/-! ## Formulas as finite data -/

-- without the injectivity lemmas of the constructors, which Lean would prove by propext and which nothing here uses
set_option genInjectivity false in
/-- A real variable of type τ in the context Γ: the last one, or one before it. -/
inductive QVar : List Ty → Ty → Type where
  /-- the last variable -/
  | last {Γ : List Ty} {τ : Ty} : QVar (τ :: Γ) τ
  /-- a variable before the last one -/
  | prev {Γ : List Ty} {τ σ : Ty} : QVar Γ τ → QVar (σ :: Γ) τ

set_option genInjectivity false in
/-- A formula with real variables in Γ. -/
inductive QExpr : List Ty → Type where
  /-- a propositional letter -/
  | letter {Γ : List Ty} (P : String) : QExpr Γ
  /-- fx, for a function variable f of any order above that of x -/
  | app1 {Γ : List Ty} {a : Ty} {k : Nat} (f : QVar Γ (.fn1 a k)) (x : QVar Γ a) : QExpr Γ
  /-- f(x, y), likewise -/
  | app2 {Γ : List Ty} {a b : Ty} {k : Nat} (f : QVar Γ (.fn2 a b k)) (x : QVar Γ a) (y : QVar Γ b) : QExpr Γ
  /-- ∼p -/
  | neg {Γ : List Ty} (p : QExpr Γ) : QExpr Γ
  /-- p ∨ q -/
  | or {Γ : List Ty} (p q : QExpr Γ) : QExpr Γ
  /-- (x) . p, x of type τ -/
  | all {Γ : List Ty} (τ : Ty) (p : QExpr (τ :: Γ)) : QExpr Γ

namespace QExpr
variable {Γ Δ : List Ty} {V : Ty → Type}
/-- ✱1·01 -/
@[reducible] def imp (p q : QExpr Γ) : QExpr Γ := .or (.neg p) q
/-- ✱3·01 -/
@[reducible] def and (p q : QExpr Γ) : QExpr Γ := .neg (.or (.neg p) (.neg q))
/-- ✱4·01 -/
@[reducible] def iff (p q : QExpr Γ) : QExpr Γ := .and (.imp p q) (.imp q p)
/-- ✱10·01 -/
@[reducible] def ex (τ : Ty) (p : QExpr (τ :: Γ)) : QExpr Γ := .neg (.all τ (.neg p))

/-- A variable of Δ for each variable of Γ, of the same type. -/
abbrev Ren (Γ Δ : List Ty) : Type := (τ : Ty) → QVar Γ τ → QVar Δ τ
/-- The same with one apparent variable more, which stays. -/
def Ren.under (r : Ren Γ Δ) (σ : Ty) : Ren (σ :: Γ) (σ :: Δ)
  | _, .last => .last
  | _, .prev v => .prev (r _ v)
/-- One variable more, not used. -/
@[reducible] def Ren.weak (σ : Ty) : Ren Γ (σ :: Γ) := fun _ v => .prev v
/-- The variable y for the last variable. -/
def Ren.at {τ : Ty} (y : QVar Γ τ) : Ren (τ :: Γ) Γ
  | _, .last => y
  | _, .prev v => v
/-- Variables put for variables in a formula. -/
def ren : {Γ Δ : List Ty} → QExpr Γ → Ren Γ Δ → QExpr Δ
  | _, _, .letter P, _ => .letter P
  | _, _, .app1 f x, r => .app1 (r _ f) (r _ x)
  | _, _, .app2 f x y, r => .app2 (r _ f) (r _ x) (r _ y)
  | _, _, .neg p, r => .neg (ren p r)
  | _, _, .or p q, r => .or (ren p r) (ren q r)
  | _, _, .all τ p, r => .all τ (ren p (Ren.under r τ))

/-- A value in V for each real variable. -/
abbrev Env (V : Ty → Type) (Γ : List Ty) : Type := (τ : Ty) → QVar Γ τ → V τ
/-- The same with a value for one variable more. -/
def Env.cons (ρ : Env V Γ) {σ : Ty} (x : V σ) : Env V (σ :: Γ)
  | _, .last => x
  | _, .prev v => ρ _ v
end QExpr
open QExpr (Ren Env)

/-! ## Proofs as finite data -/

set_option genInjectivity false in
/-- A proof of p with real variables in Γ, from ✱1·1 to ✱1·6, ✱10·1, ✱10·11, ✱10·12 and, if `red` is true, ✱12·1 and
    ✱12·11. Where a variable is put for another, the result is given with the equation that says what it is. -/
inductive QProof (red : Bool) : {Γ : List Ty} → QExpr Γ → Type where
  /-- ✱1·1 -/
  | mp {Γ : List Ty} {p q : QExpr Γ} : QProof red p → QProof red (.imp p q) → QProof red q
  /-- ✱1·2 -/
  | taut {Γ : List Ty} (p : QExpr Γ) : QProof red (.imp (.or p p) p)
  /-- ✱1·3 -/
  | add {Γ : List Ty} (p q : QExpr Γ) : QProof red (.imp q (.or p q))
  /-- ✱1·4 -/
  | perm {Γ : List Ty} (p q : QExpr Γ) : QProof red (.imp (.or p q) (.or q p))
  /-- ✱1·5 -/
  | assoc {Γ : List Ty} (p q r : QExpr Γ) : QProof red (.imp (.or p (.or q r)) (.or q (.or p r)))
  /-- ✱1·6 -/
  | sum {Γ : List Ty} (p q r : QExpr Γ) : QProof red (.imp (.imp q r) (.imp (.or p q) (.or p r)))
  /-- ✱10·1, y being a real variable -/
  | inst {Γ : List Ty} {τ : Ty} (φ : QExpr (τ :: Γ)) (y : QVar Γ τ) {q : QExpr Γ} (h : q = φ.ren (Ren.at y)) :
      QProof red (.imp (.all τ φ) q)
  /-- ✱10·11, the last real variable becoming apparent -/
  | gen {Γ : List Ty} {τ : Ty} {φ : QExpr (τ :: Γ)} : QProof red φ → QProof red (.all τ φ)
  /-- ✱10·12 -/
  | distrib {Γ : List Ty} {τ : Ty} (p : QExpr Γ) (φ : QExpr (τ :: Γ)) {p' : QExpr (τ :: Γ)}
      (h : p' = p.ren (Ren.weak τ)) : QProof red (.imp (.all τ (.or p' φ)) (.or p (.all τ φ)))
  /-- ✱12·1 -/
  | red1 {Γ : List Ty} {a : Ty} (hr : red = true) (φ : QExpr (a :: Γ)) {φ' : QExpr (a :: .pred1 a :: Γ)}
      (h : φ' = φ.ren (Ren.under (Ren.weak (.pred1 a)) a)) :
      QProof red (.ex (.pred1 a) (.all a (.iff φ' (.app1 (.prev .last) .last))))
  /-- ✱12·11 -/
  | red2 {Γ : List Ty} {a b : Ty} (hr : red = true) (φ : QExpr (b :: a :: Γ))
      {φ' : QExpr (b :: a :: .pred2 a b :: Γ)} (h : φ' = φ.ren (Ren.under (Ren.under (Ren.weak (.pred2 a b)) a) b)) :
      QProof red (.ex (.pred2 a b) (.all a (.all b (.iff φ' (.app2 (.prev (.prev .last)) (.prev .last) .last)))))

/-- The formulas of a proof in order, each with its context; a formula used twice is proved twice. -/
def QProof.lines {red : Bool} : {Γ : List Ty} → {p : QExpr Γ} → QProof red p → List ((Γ : List Ty) × QExpr Γ)
  | Γ, _, .mp (q := q) d e => QProof.lines d ++ (QProof.lines e ++ [⟨Γ, q⟩])
  | Γ, _, .taut p => [⟨Γ, .imp (.or p p) p⟩]
  | Γ, _, .add p q => [⟨Γ, .imp q (.or p q)⟩]
  | Γ, _, .perm p q => [⟨Γ, .imp (.or p q) (.or q p)⟩]
  | Γ, _, .assoc p q r => [⟨Γ, .imp (.or p (.or q r)) (.or q (.or p r))⟩]
  | Γ, _, .sum p q r => [⟨Γ, .imp (.imp q r) (.imp (.or p q) (.or p r))⟩]
  | Γ, _, .inst (τ := τ) φ _ (q := q) _ => [⟨Γ, .imp (.all τ φ) q⟩]
  | Γ, _, .gen (τ := τ) (φ := φ) d => QProof.lines d ++ [⟨Γ, .all τ φ⟩]
  | Γ, _, .distrib (τ := τ) p φ (p' := p') _ => [⟨Γ, .imp (.all τ (.or p' φ)) (.or p (.all τ φ))⟩]
  | Γ, _, .red1 (a := a) _ _ (φ' := φ') _ => [⟨Γ, .ex (.pred1 a) (.all a (.iff φ' (.app1 (.prev .last) .last)))⟩]
  | Γ, _, .red2 (a := a) (b := b) _ _ (φ' := φ') _ =>
      [⟨Γ, .ex (.pred2 a b) (.all a (.all b (.iff φ' (.app2 (.prev (.prev .last)) (.prev .last) .last))))⟩]

/-! ## The type a in the place of individuals -/

/-- The same variable, its type raised. -/
def QVar.raise (a : Ty) : {Γ : List Ty} → {τ : Ty} → QVar Γ τ → QVar (Γ.map a.raise) (a.raise τ)
  | _, _, .last => .last
  | _, _, .prev v => .prev (QVar.raise a v)
/-- The same formula, all types raised. -/
def QExpr.raise (a : Ty) : {Γ : List Ty} → QExpr Γ → QExpr (Γ.map a.raise)
  | _, .letter P => .letter P
  | _, .app1 f x => .app1 (k := _) (a := a.raise _) (f.raise a) (x.raise a)
  | _, .app2 f x y => .app2 (k := _) (a := a.raise _) (b := a.raise _) (f.raise a) (x.raise a) (y.raise a)
  | _, .neg p => .neg (QExpr.raise a p)
  | _, .or p q => .or (QExpr.raise a p) (QExpr.raise a q)
  | _, .all τ p => .all (a.raise τ) (QExpr.raise a p)

/-- Raising after a substitution is the same substitution after raising. -/
theorem QExpr.raise_ren (a : Ty) : {Γ : List Ty} → (p : QExpr Γ) → {Δ : List Ty} → (r : Ren Γ Δ) →
    (r' : Ren (Γ.map a.raise) (Δ.map a.raise)) → (∀ τ (v : QVar Γ τ), r' _ (v.raise a) = (r τ v).raise a) →
    (p.ren r).raise a = (p.raise a).ren r'
  | _, .letter _, _, _, _, _ => rfl
  | _, .app1 f x, _, r, r', h => by
    show QExpr.app1 (a := a.raise _) ((r _ f).raise a) ((r _ x).raise a) = .app1 (r' _ (f.raise a)) (r' _ (x.raise a))
    rw [← h, ← h]; rfl
  | _, .app2 f x y, _, r, r', h => by
    show QExpr.app2 (a := a.raise _) (b := a.raise _) ((r _ f).raise a) ((r _ x).raise a) ((r _ y).raise a) =
      .app2 (r' _ (f.raise a)) (r' _ (x.raise a)) (r' _ (y.raise a))
    rw [← h, ← h, ← h]; rfl
  | _, .neg p, _, r, r', h => congrArg QExpr.neg (QExpr.raise_ren a p r r' h)
  | _, .or p q, _, r, r', h => by
    show QExpr.or _ _ = QExpr.or _ _
    rw [QExpr.raise_ren a p r r' h, QExpr.raise_ren a q r r' h]
  | _, .all τ p, _, r, r', h => congrArg (QExpr.all (a.raise τ))
      (QExpr.raise_ren a p (r.under τ) (r'.under (a.raise τ)) fun _ v => match v with
        | .last => rfl
        | .prev v => congrArg QVar.prev (h _ v))

/-- **Typical ambiguity for finite proofs.** The type a in the place of individuals throughout a finite proof leaves a
    finite proof, of the raised formula. Each step is the same rule. -/
def QProof.raise {red : Bool} (a : Ty) : {Γ : List Ty} → {p : QExpr Γ} → QProof red p → QProof red (p.raise a)
  | _, _, .mp d e => .mp (QProof.raise a d) (QProof.raise a e)
  | _, _, .taut p => .taut (p.raise a)
  | _, _, .add p q => .add (p.raise a) (q.raise a)
  | _, _, .perm p q => .perm (p.raise a) (q.raise a)
  | _, _, .assoc p q r => .assoc (p.raise a) (q.raise a) (r.raise a)
  | _, _, .sum p q r => .sum (p.raise a) (q.raise a) (r.raise a)
  | _, _, .inst φ y h => .inst (φ.raise a) (y.raise a) (by
      rw [h]; exact φ.raise_ren a _ _ fun _ v => match v with | .last => rfl | .prev _ => rfl)
  | _, _, .gen d => .gen (QProof.raise a d)
  | _, _, .distrib p φ h => .distrib (p.raise a) (φ.raise a) (by
      rw [h]; exact p.raise_ren a _ _ fun _ _ => rfl)
  | _, _, .red1 hr φ h => .red1 hr (φ.raise a) (by
      rw [h]; exact φ.raise_ren a _ _ fun _ v => match v with | .last => rfl | .prev _ => rfl)
  | _, _, .red2 hr φ h => .red2 hr (φ.raise a) (by
      rw [h]; exact φ.raise_ren a _ _ fun _ v => match v with
        | .last => rfl | .prev .last => rfl | .prev (.prev _) => rfl)

/-- A line with its types raised. -/
def raiseLine (a : Ty) (l : (Γ : List Ty) × QExpr Γ) : (Γ : List Ty) × QExpr Γ := ⟨l.1.map a.raise, l.2.raise a⟩
/-- List.map_append without propext. -/
theorem map_append' {α β : Type} (f : α → β) : ∀ l m : List α, (l ++ m).map f = l.map f ++ m.map f
  | [], _ => rfl
  | _ :: l, m => congrArg _ (map_append' f l m)
/-- **"All our proofs can be repeated symbolically unchanged"** (Vol. II, p. xiii), for finite proofs: the lines of the
    raised proof are the lines of the proof, in the same order, each with its types raised and otherwise unchanged. -/
theorem QProof.lines_raise {red : Bool} (a : Ty) : {Γ : List Ty} → {p : QExpr Γ} → (d : QProof red p) →
    (d.raise a).lines = d.lines.map (raiseLine a)
  | _, _, .mp d e => by
    show (d.raise a).lines ++ ((e.raise a).lines ++ _) = (d.lines ++ (e.lines ++ _)).map _
    rw [map_append', map_append', QProof.lines_raise a d, QProof.lines_raise a e]; rfl
  | _, _, .gen d => by
    show (d.raise a).lines ++ _ = (d.lines ++ _).map _
    rw [map_append', QProof.lines_raise a d]; rfl
  | _, _, .taut _ | _, _, .add _ _ | _, _, .perm _ _ | _, _, .assoc _ _ _ | _, _, .sum _ _ _ | _, _, .inst _ _ _
  | _, _, .distrib _ _ _ | _, _, .red1 _ _ _ | _, _, .red2 _ _ _ => rfl

/-! ## Finite proofs in the library's system -/
variable {V : Ty → Type} {S : Sys V}

/-- The formula of the library that a finite formula stands for, with a value for each real variable and a proposition
    for each propositional letter. -/
def QExpr.toQF (A : String → QF V) : {Γ : List Ty} → QExpr Γ → Env V Γ → QF V
  | _, .letter P, _ => A P
  | _, .app1 f x, ρ => .app1 (ρ _ f) (ρ _ x)
  | _, .app2 f x y, ρ => .app2 (ρ _ f) (ρ _ x) (ρ _ y)
  | _, .neg p, ρ => .neg (p.toQF A ρ)
  | _, .or p q, ρ => .or (p.toQF A ρ) (q.toQF A ρ)
  | _, .all _ p, ρ => .all fun x => p.toQF A (ρ.cons x)

/-- Two formulas built alike, their quantified parts agreeing at each value. (With equality in its place the proofs
    below would need function extensionality.) -/
inductive QF.Same : QF V → QF V → Prop where
  /-- the same formula -/
  | refl (p : QF V) : Same p p
  /-- ∼ -/
  | neg {p q : QF V} : Same p q → Same (.neg p) (.neg q)
  /-- ∨ -/
  | or {p q p' q' : QF V} : Same p p' → Same q q' → Same (.or p q) (.or p' q')
  /-- (x) -/
  | all {τ : Ty} {φ ψ : V τ → QF V} : (∀ x, Same (φ x) (ψ x)) → Same (.all φ) (.all ψ)
/-- Such formulas are equivalent in every system. -/
theorem QF.Same.iff {p q : QF V} (h : Same p q) : QThm S (QF.iff p q) := by
  induction h with
  | refl p => exact QL.t4_2 p
  | neg _ ih => exact qiffNeg ih
  | or _ _ ih1 ih2 => exact qorIffCongr ih1 ih2
  | all _ ih => exact q10_11_271 ih

/-- Variables put for variables: the same as other values. -/
theorem QExpr.toQF_ren (A : String → QF V) : {Γ : List Ty} → (p : QExpr Γ) → {Δ : List Ty} → (r : Ren Γ Δ) →
    (ρ : Env V Γ) → (ρ' : Env V Δ) → (∀ τ (v : QVar Γ τ), ρ' τ (r τ v) = ρ τ v) →
    QF.Same ((p.ren r).toQF A ρ') (p.toQF A ρ)
  | _, .letter _, _, _, _, _, _ => .refl _
  | _, .app1 f x, _, r, ρ, ρ', h => by
    show QF.Same (.app1 (ρ' _ (r _ f)) (ρ' _ (r _ x))) (.app1 (ρ _ f) (ρ _ x))
    rw [h, h]; exact .refl _
  | _, .app2 f x y, _, r, ρ, ρ', h => by
    show QF.Same (.app2 (ρ' _ (r _ f)) (ρ' _ (r _ x)) (ρ' _ (r _ y))) (.app2 (ρ _ f) (ρ _ x) (ρ _ y))
    rw [h, h, h]; exact .refl _
  | _, .neg p, _, r, ρ, ρ', h => .neg (p.toQF_ren A r ρ ρ' h)
  | _, .or p q, _, r, ρ, ρ', h => .or (p.toQF_ren A r ρ ρ' h) (q.toQF_ren A r ρ ρ' h)
  | _, .all τ p, _, r, ρ, ρ', h => .all fun x => p.toQF_ren A (r.under τ) (ρ.cons x) (ρ'.cons x) fun _ v =>
      match v with
      | .last => rfl
      | .prev v => h _ v

/-- **A finite proof gives a theorem of the library's system**, at every family V, for all values of its real variables
    and for all propositions put for its letters. If the finite calculus is allowed ✱12·1 and ✱12·11 (`red`), the system
    must have them. -/
theorem QProof.toQThm {red : Bool} (hred : red = true → S.red = true) (A : String → QF V) : {Γ : List Ty} →
    {p : QExpr Γ} → QProof red p → (ρ : Env V Γ) → QThm S (p.toQF A ρ)
  | _, _, .mp d e, ρ => .mp (d.toQThm hred A ρ) (e.toQThm hred A ρ)
  | _, _, .taut _, _ => .taut _
  | _, _, .add _ _, _ => .add _ _
  | _, _, .perm _ _, _ => .perm _ _
  | _, _, .assoc _ _ _, _ => .assoc _ _ _
  | _, _, .sum _ _ _, _ => .sum _ _ _
  | _, _, .inst φ y h, ρ => by
    subst h
    exact qsyl (.inst (fun x => φ.toQF A (ρ.cons x)) (ρ _ y)) (qiffMpr (φ.toQF_ren A _ (ρ.cons (ρ _ y)) ρ fun _ v =>
      match v with | .last => rfl | .prev _ => rfl).iff)
  | _, _, .gen d, ρ => .gen fun x => d.toQThm hred A (ρ.cons x)
  | _, _, .distrib p φ h, ρ => by
    subst h
    exact qsyl (qiffMp (q10_11_271 fun x => qorIffCongr (p.toQF_ren A _ ρ (ρ.cons x) fun _ _ => rfl).iff (QL.t4_2 _)))
      (.distrib (p.toQF A ρ) fun x => φ.toQF A (ρ.cons x))
  | _, _, .red1 hr φ h, ρ => by
    subst h
    exact QThm.mp (.red1 (hred hr) fun x => φ.toQF A (ρ.cons x)) (qiffMp (q10_11_281 fun f => q10_11_271 fun x =>
      qiffIffCongr (qiffSymm (φ.toQF_ren A _ (ρ.cons x) ((ρ.cons f).cons x) fun _ v =>
        match v with | .last => rfl | .prev _ => rfl).iff) (QL.t4_2 _)))
  | _, _, .red2 hr φ h, ρ => by
    subst h
    exact QThm.mp (.red2 (hred hr) fun x y => φ.toQF A ((ρ.cons x).cons y)) (qiffMp (q10_11_281 fun f =>
      q10_11_271 fun x => q10_11_271 fun y =>
      qiffIffCongr (qiffSymm (φ.toQF_ren A _ ((ρ.cons x).cons y) (((ρ.cons f).cons x).cons y) fun _ v =>
        match v with | .last => rfl | .prev .last => rfl | .prev (.prev _) => rfl).iff) (QL.t4_2 _)))

/-! ## Things of any kind in the place of individuals -/

/-- f{x} for x of the type τ, where individuals have become things of the kind k: for an individual, the thing of the
    kind k that x gives, eliminated by PM's definition of it; for a function, x itself. -/
@[reducible] def atArg (k : Arg) : (τ : Ty) → V (k.ty.raise τ) → (V (k.ty.raise τ) → QF V) → QF V
  | .ind => fun x f => Arg.el k (Arg.app k x) f
  | .fn1 _ _ => fun x f => f x
  | .fn2 _ _ _ => fun x f => f x

/-- Values for the real variables, an individual being given as a thing of the kind k, by a predicative function if k is
    a kind of classes or relations. -/
abbrev KEnv (V : Ty → Type) (k : Arg) (Γ : List Ty) : Type := Env (Raised V k.ty) Γ
/-- The same with a value for one variable more. -/
@[reducible] def KEnv.cons {k : Arg} {Γ : List Ty} (ρ : KEnv V k Γ) {σ : Ty} (x : V (k.ty.raise σ)) :
    KEnv V k (σ :: Γ) := Env.cons (V := Raised V k.ty) ρ x

/-- The formula read of things of the kind k in the place of individuals. -/
def QExpr.atKind (k : Arg) (A : String → QF V) : {Γ : List Ty} → QExpr Γ → KEnv V k Γ → QF V
  | _, .letter P, _ => A P
  | _, .app1 (a := b) (k := n) f x, ρ => atArg k b (ρ _ x) fun g => .app1 (k := n) (ρ _ f) g
  | _, .app2 (a := b) (b := c) (k := n) f x y, ρ =>
      atArg k b (ρ _ x) fun g => atArg k c (ρ _ y) fun g' => .app2 (k := n) (ρ _ f) g g'
  | _, .neg p, ρ => .neg (p.atKind k A ρ)
  | _, .or p q, ρ => .or (p.atKind k A ρ) (q.atKind k A ρ)
  | _, .all _ p, ρ => .all fun x => p.atKind k A (ρ.cons x)

/-- Variables put for variables: the same as other values. -/
theorem QExpr.atKind_ren {k : Arg} (A : String → QF V) : {Γ : List Ty} → (p : QExpr Γ) → {Δ : List Ty} →
    (r : Ren Γ Δ) → (ρ : KEnv V k Γ) → (ρ' : KEnv V k Δ) → (∀ τ (v : QVar Γ τ), ρ' τ (r τ v) = ρ τ v) →
    QF.Same ((p.ren r).atKind k A ρ') (p.atKind k A ρ)
  | _, .letter _, _, _, _, _, _ => .refl _
  | _, .app1 (a := b) (k := n) f x, _, r, ρ, ρ', h => by
    show QF.Same (atArg k b (ρ' b (r b x)) fun g => .app1 (k := n) (ρ' _ (r _ f)) g)
      (atArg k b (ρ b x) fun g => .app1 (k := n) (ρ _ f) g)
    rw [h, h]; exact .refl _
  | _, .app2 (a := b) (b := c) (k := n) f x y, _, r, ρ, ρ', h => by
    show QF.Same (atArg k b (ρ' b (r b x)) fun g => atArg k c (ρ' c (r c y)) fun g' =>
        .app2 (k := n) (ρ' _ (r _ f)) g g')
      (atArg k b (ρ b x) fun g => atArg k c (ρ c y) fun g' => .app2 (k := n) (ρ _ f) g g')
    rw [h, h, h]; exact .refl _
  | _, .neg p, _, r, ρ, ρ', h => .neg (p.atKind_ren A r ρ ρ' h)
  | _, .or p q, _, r, ρ, ρ', h => .or (p.atKind_ren A r ρ ρ' h) (q.atKind_ren A r ρ ρ' h)
  | _, .all τ p, _, r, ρ, ρ', h => .all fun x => p.atKind_ren A (r.under τ) (ρ.cons x) (ρ'.cons x) fun _ v =>
      match v with
      | .last => rfl
      | .prev v => h _ v

section AtKind
variable [Reducibility S] {k : Arg}

/-- x and y are the same under H: as things of the kind k where they stand for individuals, X = Y being ✱13·01 for such
    things (`symEq`); and the same function at any other type. -/
def SameAt (S : Sys V) (H : QF V) (k : Arg) : (τ : Ty) → V (k.ty.raise τ) → V (k.ty.raise τ) → Prop
  | .ind => fun x y => QThm S (imp H (symEq (k := k) (Arg.app k x) (Arg.app k y)))
  | .fn1 _ _ => fun x y => x = y
  | .fn2 _ _ _ => fun x y => x = y
/-- x is the same as x. -/
theorem SameAt.refl (H : QF V) : (τ : Ty) → (x : V (k.ty.raise τ)) → SameAt S H k τ x x
  | .ind, x => QThm.mp ((Arg.isKind k).refl x) (QL.t2_02 _ _)
  | .fn1 _ _, _ => rfl
  | .fn2 _ _ _, _ => rfl
/-- Values that differ in the last variable only, by things that are the same under H, are the same under H, -/
theorem SameAt.cons1 {H : QF V} {Γ : List Ty} {τ : Ty} (ρ : KEnv V k Γ) {x x' : V (k.ty.raise τ)}
    (h : SameAt S H k τ x x') : ∀ υ (v : QVar (τ :: Γ) υ), SameAt S H k υ (ρ.cons x υ v) (ρ.cons x' υ v)
  | _, .last => h
  | υ, .prev v => SameAt.refl _ υ (ρ υ v)
/-- and so are values that differ in the last but one only. -/
theorem SameAt.cons2 {H : QF V} {Γ : List Ty} {τ σ : Ty} (ρ : KEnv V k Γ) {x x' : V (k.ty.raise τ)}
    (h : SameAt S H k τ x x') (y : V (k.ty.raise σ)) :
    ∀ υ (v : QVar (σ :: τ :: Γ) υ), SameAt S H k υ ((ρ.cons x).cons y υ v) ((ρ.cons x').cons y υ v)
  | _, .last => SameAt.refl _ σ y
  | _, .prev .last => h
  | υ, .prev (.prev v) => SameAt.refl _ υ (ρ υ v)

/-- F{x} and G{y} are equivalent under H if x and y are the same under H and F and G are equivalent under H. -/
theorem atArg_congr {H : QF V} : (τ : Ty) → {x y : V (k.ty.raise τ)} → SameAt S H k τ x y →
    {F G : V (k.ty.raise τ) → QF V} → (∀ g, QThm S (imp H (iff (F g) (G g)))) →
    QThm S (imp H (iff (atArg k τ x F) (atArg k τ y G)))
  | .ind, x, y, h, F, G, hFG => qimpIffTrans
      (qsyl (q10_11_21 hFG) ((Arg.isKind k).el_congrH (Arg.app k x) F G))
      (qsyl h (Kind.ext_el (Arg.isKind k) G (Arg.app k x) (Arg.app k y)))
  | .fn1 _ _, _, _, h, _, _, hFG => by cases h; exact hFG _
  | .fn2 _ _ _, _, _, h, _, _, hFG => by cases h; exact hFG _

/-- A finite formula is extensional: at values that are the same under H, its readings are equivalent under H. -/
theorem QExpr.atKind_congr (A : String → QF V) {H : QF V} : {Γ : List Ty} → (p : QExpr Γ) → (ρ ρ' : KEnv V k Γ) →
    (∀ τ (v : QVar Γ τ), SameAt S H k τ (ρ τ v) (ρ' τ v)) →
    QThm S (QF.imp H (QF.iff (p.atKind k A ρ) (p.atKind k A ρ')))
  | _, .letter _, _, _, _ => Kind.qimpOf (QL.t4_2 _)
  | _, .app1 (a := b) (k := n) f x, ρ, ρ', h => by
    have e : ρ _ f = ρ' _ f := h _ f
    show QThm S (QF.imp H (QF.iff (atArg k b (ρ b x) fun g => .app1 (k := n) (ρ _ f) g)
      (atArg k b (ρ' b x) fun g => .app1 (k := n) (ρ' _ f) g)))
    rw [e]; exact atArg_congr b (h _ x) fun _ => Kind.qimpOf (QL.t4_2 _)
  | _, .app2 (a := b) (b := c) (k := n) f x y, ρ, ρ', h => by
    have e : ρ _ f = ρ' _ f := h _ f
    show QThm S (QF.imp H (QF.iff
      (atArg k b (ρ b x) fun g => atArg k c (ρ c y) fun g' => .app2 (k := n) (ρ _ f) g g')
      (atArg k b (ρ' b x) fun g => atArg k c (ρ' c y) fun g' => .app2 (k := n) (ρ' _ f) g g')))
    rw [e]; exact atArg_congr b (h _ x) fun _ => atArg_congr c (h _ y) fun _ => Kind.qimpOf (QL.t4_2 _)
  | _, .neg p, ρ, ρ', h => qnegUnder (p.atKind_congr A ρ ρ' h)
  | _, .or p q, ρ, ρ', h => qorUnder (p.atKind_congr A ρ ρ' h) (q.atKind_congr A ρ ρ' h)
  | _, .all τ p, ρ, ρ', h => Kind.qimpAll fun x => p.atKind_congr A (ρ.cons x) (ρ'.cons x) fun _ v => match v with
      | .last => SameAt.refl H τ x
      | .prev v => h _ v

/-- F holds alike of identical things, where individuals have become things of the kind k; no condition at any other
    type. -/
def ExtAt (S : Sys V) (k : Arg) : (τ : Ty) → (V (k.ty.raise τ) → QF V) → Prop
  | .ind => fun F => ∀ x y, QThm S (imp (symEq (k := k) (Arg.app k x) (Arg.app k y)) (iff (F x) (F y)))
  | .fn1 _ _ => fun _ => True
  | .fn2 _ _ _ => fun _ => True
/-- For such an F, F{x} is Fx. -/
theorem atArg_at : (τ : Ty) → {F : V (k.ty.raise τ) → QF V} → ExtAt S k τ F → (x : V (k.ty.raise τ)) →
    QThm S (iff (atArg k τ x F) (F x))
  | .ind, F, hF, x => qiffTrans ((Arg.isKind k).elim (Arg.app k x) F) (qiffI
      (QThm.mp (q10_11 fun g => qimpMpH (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_26 _ _) (hF x g)) (QL.t3_27 _ _)))
        (qiffMp (q10_23 _ _)))
      (qsyl (qcomp (QThm.mp ((Arg.isKind k).refl x) (QL.t2_02 _ _)) (QL.t2_08 _))
        (q10_24 (fun g => QF.and (symEq (k := k) (Arg.app k x) (Arg.app k g)) (F g)) x)))
  | .fn1 _ _, _, _, _ => QL.t4_2 _
  | .fn2 _ _ _, _, _, _ => QL.t4_2 _
/-- A finite formula is such an F of its last variable -/
theorem QExpr.extAt (A : String → QF V) {Γ : List Ty} : (τ : Ty) → (φ : QExpr (τ :: Γ)) → (ρ : KEnv V k Γ) →
    ExtAt S k τ fun x => φ.atKind k A (ρ.cons x)
  | .ind, φ, ρ => fun _ _ => φ.atKind_congr A _ _ (SameAt.cons1 (τ := .ind) ρ (QL.t2_08 _))
  | .fn1 _ _, _, _ => trivial
  | .fn2 _ _ _, _, _ => trivial
/-- and of its last but one. -/
theorem QExpr.extAt2 (A : String → QF V) {Γ : List Ty} : (τ : Ty) → {σ : Ty} → (φ : QExpr (σ :: τ :: Γ)) →
    (ρ : KEnv V k Γ) → (y : V (k.ty.raise σ)) → ExtAt S k τ fun x => φ.atKind k A ((ρ.cons x).cons y)
  | .ind, _, φ, ρ, y => fun _ _ => φ.atKind_congr A _ _ (SameAt.cons2 (τ := .ind) ρ (QL.t2_08 _) y)
  | .fn1 _ _, _, _, _, _ => trivial
  | .fn2 _ _ _, _, _, _, _ => trivial

/-- **"whatever can be proved for lower types, whether functional or extensional, can also be proved for higher types"**
    (Vol. II, p. xii), for propositions with a finite proof: what has a finite proof is a theorem when things of any
    kind k are put for individuals, in every system with ✱12·1 and ✱12·11. The rules of ✱1 and ✱10 carry over as they
    stand. For ✱12·1 the function that ✱12·1 gives at the type of the predicative functions serves, because a finite
    formula is extensional (`QExpr.atKind_congr`): the argument of ✱20·112. For ✱12·11 it is the one that ✱12·11 gives,
    as in ✱20·701. -/
theorem QProof.at_kind {red : Bool} (k : Arg) (A : String → QF V) : {Γ : List Ty} → {p : QExpr Γ} → QProof red p →
    (ρ : KEnv V k Γ) → QThm S (p.atKind k A ρ)
  | _, _, .mp d e, ρ => .mp (d.at_kind k A ρ) (e.at_kind k A ρ)
  | _, _, .taut _, _ => .taut _
  | _, _, .add _ _, _ => .add _ _
  | _, _, .perm _ _, _ => .perm _ _
  | _, _, .assoc _ _ _, _ => .assoc _ _ _
  | _, _, .sum _ _ _, _ => .sum _ _ _
  | _, _, .inst φ y h, ρ => by
    subst h
    exact qsyl (.inst (fun x => φ.atKind k A (ρ.cons x)) (ρ _ y))
      (qiffMpr (φ.atKind_ren A _ (ρ.cons (ρ _ y)) ρ fun _ v => match v with | .last => rfl | .prev _ => rfl).iff)
  | _, _, .gen d, ρ => .gen fun x => d.at_kind k A (ρ.cons x)
  | _, _, .distrib p φ h, ρ => by
    subst h
    exact qsyl (qiffMp (q10_11_271 fun x => qorIffCongr (p.atKind_ren A _ ρ (ρ.cons x) fun _ _ => rfl).iff
      (QL.t4_2 _))) (.distrib (p.atKind k A ρ) fun x => φ.atKind k A (ρ.cons x))
  | _, _, .red1 (a := b) _ φ h, ρ => by
    subst h
    let F : V (k.ty.raise b) → QF V := fun x => φ.atKind k A (ρ.cons x)
    refine QThm.mp (.red1 Reducibility.red F) (q10_11_28 fun f => q10_11_21 fun x => ?_)
    have h1 : ∀ g, QThm S (QF.imp (.all fun x => QF.iff (F x) (.app1 f x)) (QF.iff (F g) (.app1 f g))) := fun g =>
      q10_1 (fun x => QF.iff (F x) (.app1 f x)) g
    exact qimpIffTransL (φ.atKind_ren A _ (ρ.cons x) (KEnv.cons (KEnv.cons (σ := .pred1 b) ρ f) x) fun _ v =>
        match v with | .last => rfl | .prev _ => rfl).iff
      (qimpIffTransL (qiffSymm (atArg_at b (QExpr.extAt A b φ ρ) x)) (atArg_congr b (SameAt.refl _ b x) h1))
  | _, _, .red2 (a := b) (b := c) _ φ h, ρ => by
    subst h
    let F : V (k.ty.raise b) → V (k.ty.raise c) → QF V := fun x y => φ.atKind k A ((ρ.cons x).cons y)
    refine QThm.mp (.red2 Reducibility.red F) (q10_11_28 fun f => q10_11_21 fun x => q10_11_21 fun y => ?_)
    have h1 : ∀ g g', QThm S (QF.imp (.all fun x => .all fun y => QF.iff (F x y) (.app2 f x y))
        (QF.iff (F g g') (.app2 f g g'))) := fun g g' =>
      qsyl (q10_1 (fun x => .all fun y => QF.iff (F x y) (.app2 f x y)) g)
        (q10_1 (fun y => QF.iff (F g y) (.app2 f g y)) g')
    have h2 := atArg_congr (k := k) b (SameAt.refl _ b x) fun g => atArg_congr (k := k) c (SameAt.refl _ c y) (h1 g)
    have h3 : QThm S (QF.iff (atArg k b x fun g => atArg k c y (F g)) (F x y)) :=
      qiffTrans (QThm.mp (QL.t2_08 (F x y)) (atArg_congr b (SameAt.refl _ b x) fun g =>
          Kind.qimpOf (atArg_at c (QExpr.extAt A c φ (ρ.cons g)) y)))
        (atArg_at b (QExpr.extAt2 A b φ ρ y) x)
    exact qimpIffTransL (φ.atKind_ren A _ ((ρ.cons x).cons y)
        (KEnv.cons (KEnv.cons (KEnv.cons (σ := .pred2 b c) ρ f) x) y) fun _ v => match v with
          | .last => rfl | .prev .last => rfl | .prev (.prev _) => rfl).iff
      (qimpIffTransL (qiffSymm h3) h2)

/-- x = y written out by ✱13·01, (f) : f!x . ⊃ . f!y, and read of two things of the kind k that predicative functions
    give, is their identity in the library: ✱20·19 for classes, and the same for any kind. So the = of a finite formula
    is read as the = of the things put for the individuals. -/
theorem ident_at_kind (k : Arg) (φ θ : V k.ty) :
    QThm S (iff (.all (τ := .pred1 k.ty) fun f => imp (Arg.el k (Arg.app k φ) fun g => .app1 f g)
      (Arg.el k (Arg.app k θ) fun g => .app1 f g)) (symEq (k := k) (Arg.app k φ) (Arg.app k θ))) :=
  let P : QF V := .all (τ := .pred1 k.ty) fun f => imp (Arg.el k (Arg.app k φ) fun g => .app1 f g)
    (Arg.el k (Arg.app k θ) fun g => .app1 f g)
  let G : V k.ty → QF V := fun g => symEq (k := k) (Arg.app k φ) (Arg.app k g)
  have hG : ExtAt S k .ind G := fun x y => (Arg.isKind k).congrR (Arg.app k x) (Arg.app k y) (Arg.app k φ)
  have h : ∀ f : V (.pred1 k.ty), QThm S (imp (.all fun g => iff (G g) (.app1 f g)) (imp P (G θ))) := fun f =>
    have e : ∀ χ, QThm S (imp (.all fun g => iff (G g) (.app1 f g))
        (iff (Arg.el k (Arg.app k χ) fun g => .app1 f g) (G χ))) := fun χ =>
      qimpIffTransR (qimpIffSymm (atArg_congr .ind (SameAt.refl _ .ind χ) fun g =>
        q10_1 (fun g => iff (G g) (.app1 f g)) g)) (atArg_at .ind hG χ)
    qsyl (qsyl (qimpImpIffCongr (e φ) (e θ)) (QL.t3_26 _ _)) (qsyl
      (QThm.mp (QThm.mp ((Arg.isKind k).refl φ) (QL.t2_27 _ (G θ))) (QL.t2_05 _ _ _))
      (QThm.mp (q10_1 (fun f : V (.pred1 k.ty) => imp (Arg.el k (Arg.app k φ) fun g => .app1 f g)
        (Arg.el k (Arg.app k θ) fun g => .app1 f g)) f) (QL.t2_06 _ _ _)))
  qiffI (QThm.mp (q12_1 G) (QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))))
    (q10_11_21 fun f => qsyl (Kind.ext_el (Arg.isKind k) (fun g => .app1 f g) (Arg.app k φ) (Arg.app k θ))
      (QL.t3_26 _ _))
end AtKind

end PM
