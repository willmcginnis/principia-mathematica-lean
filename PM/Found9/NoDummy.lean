import PM.Found9.RepAll
import PM.Complete
/-!
  ✱9 with the condition that every bound variable occurs, under each reading (docs/STAR9_FOUNDATION.md §12).

  `Thm9` puts no condition on the φ of ✱9·1, ✱9·11 and ✱9·13: φ may be constant, and then the quantifier
  before it binds nothing. The proof of `Rep` (PM/Found9/RepAll.lean) uses both. This file states, for each
  reading R, a restricted system `Thm9NoDummy S R`: ✱9's primitive propositions with the definitions of R
  and the rule of R (✱8·13 in C; Switch in L, our formalization of Landini's ✱9+), in which every line of a
  proof satisfies `PF.NoDummy`, that every quantifier binds a variable that occurs. The result is
  **`noDummy_iff`**: in a system without comprehension, given a function choosing a variable of every type,
  the restricted system of each reading proves exactly the propositions that satisfy `PF.NoDummy` and are
  theorems of ✱9, under whichever reading. So, under the same two conditions, every theorem of ✱1–✱5,
  ✱1·2–✱1·6 among them, as the definitions of R write it, holds in the restricted system of R for letters
  that satisfy `PF.NoDummy` (**`lift_noDummy`**).

  - **As printed** (`upTo_of_thm9`). A proof as printed is taken over line by line. Under each quantifier that
    binds u, each elementary part p becomes p ∨ (f!u . ∼f!u), with f the given variable of the type of
    functions of u (`PF.fill`); an implication that copies each quantifier takes the added parts out again
    (`imp_of_same`). What is shown of each line X is `ThmUpTo S R X`: every proposition with the quantifiers
    of X, equivalent elementary parts and no idle quantifier is a theorem of the restricted system.
  - **From there to the other definitions** (`Thm9NoDummy.of_printed`). The two rules of
    PM/Found9/Orders.lean are proved for an auxiliary assertion D. Under B, D X says that the restricted
    system proves X if X satisfies `PF.NoDummy` (`ThmIf`); in L, that it proves every proposition that
    satisfies `PF.NoDummy` and has the quantifiers of X and equivalent elementary parts (`ThmUpTo`). ✱9·1,
    ✱9·11 and the implication that takes ✱9·12 over are orders of lists every order of which D has. ✱12·1
    and ✱12·11 are taken in the form the reading R gives them, and the printed form is derived from that.
  - **The two rules in L**: the proofs of PM/Found9/RepAll.lean, which hold for `ThmUpTo` in place of
    `Thm9` (`assertedPlus_upTo`). A step of Switch goes over because it is given there as data
    (`SwitchData`): the two parts of A are known, and each added part is put into the one it belongs to.
  - **The two rules under B** (`univRule_thmIf`, `contractRule_thmIf`). There the implication of `imp_of_same`
    is not copied one quantifier at a time. Instead of the dummy (∃u) . W the proof has (∃u) . ∼c(u) ∨ W, with
    c(u) a tautology in which u occurs. If W does not begin with a universal quantifier, that is the
    proposition (u) . c(u) . ⊃ . W under B, and ✱9·12 gives W (`withEx_drop`); if it does, those quantifiers
    are first turned into real variables (`withEx_inst`).

  What it does not say. "Occurs" is said of the values of variables: u is an argument, or the function, of
  an atom in every elementary part, for every u. It is not a condition on a written formula. If a type has
  finitely many values, a quantifier over that type satisfies this, whatever it binds, when every elementary
  part under it contains a constant for each of those values; if the type has one value only, one constant
  is enough (`check_noDummy_constant`). Given a variable of every type, a constant function passes the test
  on no other types (`occurs_constant`). In L the test stands where Landini's formation rules for ✱9+ (2000,
  §2, p. 58) require each quantified variable to occur free in the matrix; it is not that requirement, and
  `Thm9NoDummy S Reading.withSwitch` is not shown to be his calculus. Comprehension is left out: a style of
  predicativity need not admit the formula with the added parts.
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V} {R : Reading}

/-! ## Occurrence -/

/-- u is an argument, or the function, of an atom of an elementary proposition. -/
def EF.Has (u : (τ : Ty) × V τ) : EF V → Prop
  | .atom _ xs  => ∃ x, x ∈ xs ∧ u = ⟨.ind, x⟩
  | .app1 f x   => u = ⟨_, f⟩ ∨ u = ⟨_, x⟩
  | .app2 f x y => u = ⟨_, f⟩ ∨ u = ⟨_, x⟩ ∨ u = ⟨_, y⟩
  | .neg e      => e.Has u
  | .or a b     => a.Has u ∨ b.Has u

/-- u occurs in the elementary part of X, for all values of the variables that X binds. -/
def PF.Has (u : (τ : Ty) × V τ) : PF V → Prop
  | .el e  => e.Has u
  | .all φ => ∀ x, (φ x).Has u
  | .ex φ  => ∀ x, (φ x).Has u

/-- φu contains u, for every u: PM's "something which contains a variable x" (p. 41). -/
def Occurs {τ : Ty} (φ : V τ → PF V) : Prop := ∀ u, (φ u).Has ⟨τ, u⟩

/-- Every quantifier of X binds a variable that occurs. -/
def PF.NoDummy : PF V → Prop
  | .el _  => True
  | .all φ => Occurs φ ∧ ∀ x, (φ x).NoDummy
  | .ex φ  => Occurs φ ∧ ∀ x, (φ x).NoDummy

theorem has_neg {u : (τ : Ty) × V τ} : ∀ {X : PF V}, X.Has u → (PF.neg X).Has u
  | .el _, h  => h
  | .all _, h => fun x => has_neg (h x)
  | .ex _, h  => fun x => has_neg (h x)

theorem has_merge {u : (τ : Ty) × V τ} {X Y Z : PF V} (m : Merge X Y Z) :
    X.Has u ∨ Y.Has u → Z.Has u := by
  induction m with
  | el a b => exact fun h => h
  | allL _ ih => exact fun h x => ih x (h.imp (fun h => h x) id)
  | exL _ ih => exact fun h x => ih x (h.imp (fun h => h x) id)
  | allR _ ih => exact fun h y => ih y (h.imp id fun h => h y)
  | exR _ ih => exact fun h y => ih y (h.imp id fun h => h y)

theorem _root_.PM.F9.AllInst.noDummy {X Y : PF V} (h : AllInst X Y) : X.NoDummy → Y.NoDummy := by
  induction h with
  | refl => exact id
  | step y _ ih => exact fun hX => ih (hX.2 y)

theorem noDummy_neg : ∀ {X : PF V}, X.NoDummy → (PF.neg X).NoDummy
  | .el _, _  => trivial
  | .all _, h => ⟨fun u => has_neg (h.1 u), fun x => noDummy_neg (h.2 x)⟩
  | .ex _, h  => ⟨fun u => has_neg (h.1 u), fun x => noDummy_neg (h.2 x)⟩

theorem noDummy_merge {X Y Z : PF V} (m : Merge X Y Z) : X.NoDummy → Y.NoDummy → Z.NoDummy := by
  induction m with
  | el a b => exact fun _ _ => trivial
  | allL m ih => exact fun hX hY =>
      ⟨fun u => has_merge (m u) (.inl (hX.1 u)), fun x => ih x (hX.2 x) hY⟩
  | exL m ih => exact fun hX hY =>
      ⟨fun u => has_merge (m u) (.inl (hX.1 u)), fun x => ih x (hX.2 x) hY⟩
  | allR m ih => exact fun hX hY =>
      ⟨fun u => has_merge (m u) (.inr (hY.1 u)), fun y => ih y hX (hY.2 y)⟩
  | exR m ih => exact fun hX hY =>
      ⟨fun u => has_merge (m u) (.inr (hY.1 u)), fun y => ih y hX (hY.2 y)⟩

theorem noDummy_or {X Y : PF V} (hX : X.NoDummy) (hY : Y.NoDummy) : (R.or X Y).NoDummy :=
  noDummy_merge (merge_disj R.defs X Y) hX hY

theorem noDummy_imp {X Y : PF V} (hX : X.NoDummy) (hY : Y.NoDummy) : (R.imp X Y).NoDummy :=
  noDummy_or (noDummy_neg hX) hY

theorem has_or {u : (τ : Ty) × V τ} {X Y : PF V} (h : X.Has u ∨ Y.Has u) : (R.or X Y).Has u :=
  has_merge (merge_disj R.defs X Y) h

/-- (x) : (∃y) . R(x, y) has no idle quantifier. -/
theorem check_noDummy_bound (P : String) :
    (PF.all fun x : V .ind => .ex fun y : V .ind => .el (.atom P [x, y])).NoDummy :=
  ⟨fun x _ => ⟨x, .head _, rfl⟩, fun _ => ⟨fun y => ⟨y, .tail _ (.head _), rfl⟩, fun _ => trivial⟩⟩

/-- (∃x) . p, for p a predicate letter without arguments, has one, given an individual. -/
theorem check_noDummy_idle (P : String) (x : V .ind) :
    ¬ (PF.ex fun _ : V .ind => .el (.atom P [])).NoDummy :=
  fun h => (h.1 x).elim fun _ h => nomatch h.1

/-- If c is the only individual, (∃x) . P(c) has none: the constant c is the value of x. -/
theorem check_noDummy_constant (P : String) (c : V .ind) (h : ∀ x : V .ind, x = c) :
    (PF.ex fun _ : V .ind => .el (.atom P [c])).NoDummy :=
  ⟨fun x => ⟨c, .head _, congrArg _ (h x)⟩, fun _ => trivial⟩

/-- The arguments and functions of the atoms of an elementary proposition. -/
def EF.occurring : EF V → List ((τ : Ty) × V τ)
  | .atom _ xs  => xs.map fun x => ⟨.ind, x⟩
  | .app1 f x   => [⟨_, f⟩, ⟨_, x⟩]
  | .app2 f x y => [⟨_, f⟩, ⟨_, x⟩, ⟨_, y⟩]
  | .neg e      => e.occurring
  | .or a b     => a.occurring ++ b.occurring

theorem mem_map' {α β : Type} (f : α → β) {a : α} : ∀ {l : List α}, a ∈ l → f a ∈ l.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map' f h)

theorem EF.Has.mem {u : (τ : Ty) × V τ} : ∀ {e : EF V}, e.Has u → u ∈ e.occurring
  | .atom _ _, ⟨_, hx, h⟩ => h ▸ mem_map' (fun x : V .ind => (⟨.ind, x⟩ : (τ : Ty) × V τ)) hx
  | .app1 _ _, .inl h => h ▸ .head _
  | .app1 _ _, .inr h => h ▸ .tail _ (.head _)
  | .app2 _ _ _, .inl h => h ▸ .head _
  | .app2 _ _ _, .inr (.inl h) => h ▸ .tail _ (.head _)
  | .app2 _ _ _, .inr (.inr h) => h ▸ .tail _ (.tail _ (.head _))
  | .neg e, h => EF.Has.mem (e := e) h
  | .or _ _, .inl h => mem_append_left' _ h.mem
  | .or _ _, .inr h => mem_append_right' _ h.mem

theorem has_finite (hV : ∀ τ, Nonempty (V τ)) : ∀ X : PF V,
    ∃ l : List ((τ : Ty) × V τ), ∀ u, X.Has u → u ∈ l
  | .el e  => ⟨e.occurring, fun _ h => h.mem⟩
  | .all φ => (hV _).elim fun x => (has_finite hV (φ x)).imp fun _ h u hu => h u (hu x)
  | .ex φ  => (hV _).elim fun x => (has_finite hV (φ x)).imp fun _ h u hu => h u (hu x)

/-- **A constant function passes the occurrence test only if the type of its argument is finite**, given a
    variable of every type: a finite list then has every value of that type. -/
theorem occurs_constant (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (X : PF V) (h : Occurs fun _ : V τ => X) :
    ∃ l : List ((τ : Ty) × V τ), ∀ u : V τ, ⟨τ, u⟩ ∈ l :=
  (has_finite hV X).imp fun _ hl u => hl _ (h u)

/-! ## The restricted system -/

/-- ✱9's primitive propositions under the reading R, with its rule if it has one, and with reducibility when
    `S.red`, for propositions every quantifier of which binds a variable that occurs (`PF.NoDummy`): each
    premiss and each conclusion is one. For ✱12·1 and ✱12·11 the test is asked of (x) . φx, or of
    (x, y) . φ(x, y): the arguments must occur in φ too, which is more than the test asks of the line itself.
    It has no comprehension. -/
inductive Thm9NoDummy (S : Sys V) (R : Reading) : PF V → Prop where
  | mp    {p q : PF V} : q.NoDummy → Thm9NoDummy S R p → Thm9NoDummy S R (R.imp p q) →
      Thm9NoDummy S R q                                                                     -- ✱9·12, ✱1·1
  | taut  (p : EF V)     : Thm9NoDummy S R (.el (EF.imp (.or p p) p))                         -- ✱1·2
  | add   (p q : EF V)   : Thm9NoDummy S R (.el (EF.imp q (.or p q)))                         -- ✱1·3
  | perm  (p q : EF V)   : Thm9NoDummy S R (.el (EF.imp (.or p q) (.or q p)))                 -- ✱1·4
  | assoc (p q r : EF V) : Thm9NoDummy S R (.el (EF.imp (.or p (.or q r)) (.or q (.or p r)))) -- ✱1·5
  | sum   (p q r : EF V) :
      Thm9NoDummy S R (.el (EF.imp (EF.imp q r) (EF.imp (.or p q) (.or p r))))                -- ✱1·6
  | ex1   {τ : Ty} (φ : V τ → PF V) (x : V τ) : (PF.ex φ).NoDummy →
      Thm9NoDummy S R (R.imp (φ x) (.ex φ))                                     -- ✱9·1
  | ex2   {τ : Ty} (φ : V τ → PF V) (x y : V τ) : (PF.ex φ).NoDummy →
      Thm9NoDummy S R (R.imp (R.or (φ x) (φ y)) (.ex φ))          -- ✱9·11
  | gen   {τ : Ty} {φ : V τ → PF V} : (PF.all φ).NoDummy → (∀ y, Thm9NoDummy S R (φ y)) →
      Thm9NoDummy S R (.all φ)                                                              -- ✱9·13
  /-- ✱12·1. -/
  | red1  {a : Ty} (_ : S.red = true) (φ : V a → PF V) :
      (PF.all fun x => φ x).NoDummy →
      Thm9NoDummy S R (.ex (τ := Ty.pred1 a) fun f => .all fun x =>
        R.iff (φ x) (.el (.app1 f x)))
  /-- ✱12·11. -/
  | red2  {a b : Ty} (_ : S.red = true) (φ : V a → V b → PF V) :
      (PF.all fun x => .all fun y => φ x y).NoDummy →
      Thm9NoDummy S R (.ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y =>
        R.iff (φ x y) (.el (.app2 f x y)))
  /-- ✱8·13 carried over (reading C). -/
  | exch  (_ : R.rule = .exch) {k₁ k₂ : Bool} {X Y : PF V} : Y.NoDummy → ExchStep k₁ k₂ X Y →
      Thm9NoDummy S R X → Thm9NoDummy S R Y
  /-- Switch, with the definitions of L. -/
  | switch (_ : R.defs = .plus) {X Y : PF V} : Y.NoDummy → SwitchStep X Y →
      Thm9NoDummy S R X → Thm9NoDummy S R Y
  /-- The prenex Switch (R5). -/
  | prenexSwitch (_ : R.rule = .prenex) {t : PE V} {X Y : PF V} : Y.NoDummy → Prenex t X →
      Prenex t Y → Thm9NoDummy S R X → Thm9NoDummy S R Y

/-- A theorem of the restricted system of R is a theorem of ✱9 under R. -/
theorem Thm9NoDummy.thm9 {X : PF V} (h : Thm9NoDummy S R X) : Thm9 S R X := by
  induction h with
  | mp _ _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut p
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | ex1 φ x _ => exact .ex1 φ x
  | ex2 φ x y _ => exact .ex2 φ x y
  | gen _ _ ih => exact .gen ih
  | red1 hr φ _ => exact .red1 hr φ
  | red2 hr φ _ => exact .red2 hr φ
  | exch hr _ hs _ ih => exact .exch hr hs ih
  | «switch» hr _ hs _ ih => exact .switch hr hs ih
  | prenexSwitch hr _ hX hY _ ih => exact .prenexSwitch hr hX hY ih

theorem has_iff_right {u : (τ : Ty) × V τ} {X Y : PF V} (h : Y.Has u) :
    (R.iff X Y).Has u :=
  has_neg (has_or (.inl (has_neg (has_or (.inr h)))))

theorem noDummy_iffs {X Y : PF V} (hX : X.NoDummy) (hY : Y.NoDummy) :
    (R.iff X Y).NoDummy :=
  noDummy_neg (noDummy_or (noDummy_neg (noDummy_imp hX hY)) (noDummy_neg (noDummy_imp hY hX)))

/-- Every quantifier of a theorem of the restricted system binds a variable that occurs. -/
theorem Thm9NoDummy.noDummy {X : PF V} (h : Thm9NoDummy S R X) : X.NoDummy := by
  induction h with
  | mp hq _ _ _ _ => exact hq
  | taut | add | perm | assoc | sum => exact trivial
  | ex1 φ x h => exact noDummy_imp (h.2 x) h
  | ex2 φ x y h => exact noDummy_imp (noDummy_or (h.2 x) (h.2 y)) h
  | gen h _ _ => exact h
  | red1 _ φ h => exact ⟨fun f x => has_iff_right (.inl rfl),
      fun f => ⟨fun x => has_iff_right (.inr rfl), fun x => noDummy_iffs (h.2 x) trivial⟩⟩
  | red2 _ φ h => exact ⟨fun f x y => has_iff_right (.inl rfl),
      fun f => ⟨fun x y => has_iff_right (.inr (.inl rfl)), fun x =>
        ⟨fun y => has_iff_right (.inr (.inr rfl)), fun y => noDummy_iffs ((h.2 x).2 y) trivial⟩⟩⟩
  | exch _ h _ _ _ => exact h
  | «switch» _ h _ _ _ => exact h
  | prenexSwitch _ h _ _ _ _ => exact h

/-! ## Equivalent elementary parts under the same quantifiers -/

/-- Modus ponens for elementary propositions in the restricted system. -/
theorem Thm9NoDummy.emp {a b : EF V} (h1 : Thm9NoDummy S R (.el a))
    (h2 : Thm9NoDummy S R (.el (EF.imp a b))) : Thm9NoDummy S R (.el b) :=
  .mp trivial h1 (by_defs h2)

/-- Every ✱1–✱5 theorem holds in the restricted system for elementary propositions. -/
theorem Thm9NoDummy.elift {t : F} (h : Thm t) (σ : String → EF V) :
    Thm9NoDummy S R (.el (t.toE σ)) := by
  induction h with
  | mp _ _ ih1 ih2 => exact ih1.emp ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _

/-- a ⊃ b and b ⊃ a are theorems. -/
def ElEquiv (S : Sys V) (R : Reading) (a b : EF V) : Prop :=
  Thm9NoDummy S R (.el (EF.imp a b)) ∧ Thm9NoDummy S R (.el (EF.imp b a))

/-- The substitution p, q, r, s ↦ the given elementary propositions. -/
def esub4 (p q r s : EF V) : String → EF V :=
  fun x => if x = "q" then q else if x = "r" then r else if x = "s" then s else p

theorem ElEquiv.refl (a : EF V) : ElEquiv S R a a :=
  have h := Thm9NoDummy.elift (S := S) (R := R) (t2_08 (.var "p")) (esub a a a)
  ⟨h, h⟩

theorem ElEquiv.symm {a b : EF V} (h : ElEquiv S R a b) : ElEquiv S R b a := ⟨h.2, h.1⟩

theorem ElEquiv.trans {a b c : EF V} (h : ElEquiv S R a b) (h' : ElEquiv S R b c) : ElEquiv S R a c :=
  have t : Thm (F.imp (F.imp (.var "p") (.var "q")) (F.imp (F.imp (.var "q") (.var "r"))
      (F.imp (.var "p") (.var "r")))) := complete _ (by decide)
  ⟨h'.1.emp (h.1.emp (Thm9NoDummy.elift t (esub a b c))),
   h.2.emp (h'.2.emp (Thm9NoDummy.elift t (esub c b a)))⟩

theorem ElEquiv.neg {a b : EF V} (h : ElEquiv S R a b) : ElEquiv S R (.neg a) (.neg b) :=
  have t : Thm (F.imp (F.imp (.var "p") (.var "q")) (F.imp (.neg (.var "q")) (.neg (.var "p")))) :=
    complete _ (by decide)
  ⟨h.2.emp (Thm9NoDummy.elift t (esub b a a)), h.1.emp (Thm9NoDummy.elift t (esub a b b))⟩

theorem ElEquiv.or {a a' b b' : EF V} (h : ElEquiv S R a a') (h' : ElEquiv S R b b') :
    ElEquiv S R (.or a b) (.or a' b') :=
  have t : Thm (F.imp (F.imp (.var "p") (.var "q")) (F.imp (F.imp (.var "r") (.var "s"))
      (F.imp (.or (.var "p") (.var "r")) (.or (.var "q") (.var "s"))))) := complete _ (by decide)
  ⟨h'.1.emp (h.1.emp (Thm9NoDummy.elift t (esub4 a a' b b'))),
   h'.2.emp (h.2.emp (Thm9NoDummy.elift t (esub4 a' a b' b)))⟩

/-- p ∨ c for p, where ∼c is a theorem. -/
theorem ElEquiv.fill {a b c : EF V} (hc : Thm9NoDummy S R (.el (.neg c))) (h : ElEquiv S R a b) :
    ElEquiv S R (.or a c) b :=
  have t1 : Thm (F.imp (.neg (.var "r")) (F.imp (F.imp (.var "p") (.var "q"))
      (F.imp (.or (.var "p") (.var "r")) (.var "q")))) := complete _ (by decide)
  have t2 : Thm (F.imp (F.imp (.var "q") (.var "p")) (F.imp (.var "q") (.or (.var "p") (.var "r")))) :=
    complete _ (by decide)
  ⟨h.1.emp (hc.emp (Thm9NoDummy.elift t1 (esub a b c))), h.2.emp (Thm9NoDummy.elift t2 (esub a b c))⟩

/-- X and Y have the same quantifiers in the same order, and equivalent elementary parts. -/
inductive Same (S : Sys V) (R : Reading) : PF V → PF V → Prop where
  | el {a b : EF V} : ElEquiv S R a b → Same S R (.el a) (.el b)
  | all {τ : Ty} {φ ψ : V τ → PF V} : (∀ x, Same S R (φ x) (ψ x)) → Same S R (.all φ) (.all ψ)
  | ex {τ : Ty} {φ ψ : V τ → PF V} : (∀ x, Same S R (φ x) (ψ x)) → Same S R (.ex φ) (.ex ψ)

theorem Same.refl : ∀ X : PF V, Same S R X X
  | .el a  => .el (.refl a)
  | .all φ => .all fun x => Same.refl (φ x)
  | .ex φ  => .ex fun x => Same.refl (φ x)

theorem Same.symm {X Y : PF V} (h : Same S R X Y) : Same S R Y X := by
  induction h with
  | el h => exact .el h.symm
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

theorem Same.trans {X Y : PF V} (h : Same S R X Y) : ∀ {Z : PF V}, Same S R Y Z → Same S R X Z := by
  induction h with
  | el h => intro Z h'; cases h' with | el h' => exact .el (h.trans h')
  | all _ ih => intro Z h'; cases h' with | all h' => exact .all fun x => ih x (h' x)
  | ex _ ih => intro Z h'; cases h' with | ex h' => exact .ex fun x => ih x (h' x)

theorem Same.neg {X Y : PF V} (h : Same S R X Y) : Same S R (PF.neg X) (PF.neg Y) := by
  induction h with
  | el h => exact .el h.neg
  | all _ ih => exact .ex ih
  | ex _ ih => exact .all ih

theorem Same.orPrinted {X X' : PF V} (h : Same S R X X') :
    ∀ {Y Y' : PF V}, Same S R Y Y' → Same S R (PF.orPrinted X Y) (PF.orPrinted X' Y') := by
  induction h with
  | el h =>
      intro Y Y' h'
      induction h' with
      | el h' => exact .el (h.or h')
      | all _ ih => exact .all ih
      | ex _ ih => exact .ex ih
  | all _ ih =>
      intro Y Y' h'
      cases h' with
      | el h' => exact .all fun x => ih x (.el h')
      | all h' => exact .all fun x => ih x (.all h')
      | ex h' => exact .all fun x => .ex fun y => ih x (h' y)
  | ex _ ih =>
      intro Y Y' h'
      cases h' with
      | el h' => exact .ex fun y => ih y (.el h')
      | all h' => exact .all fun x => .ex fun y => ih y (h' x)
      | ex h' => exact .ex fun y => ih y (.ex h')

theorem Same.orPlus {X X' : PF V} (h : Same S R X X') :
    ∀ {Y Y' : PF V}, Same S R Y Y' → Same S R (PF.orPlus X Y) (PF.orPlus X' Y') := by
  induction h with
  | el h =>
      intro Y Y' h'
      induction h' with
      | el h' => exact .el (h.or h')
      | all _ ih => exact .all ih
      | ex _ ih => exact .ex ih
  | all _ ih =>
      intro Y Y' h'
      cases h' with
      | el h' => exact .all fun x => ih x (.el h')
      | all h' => exact .all fun x => .all fun y => ih x (h' y)
      | ex h' => exact .all fun x => .ex fun y => ih x (h' y)
  | ex _ ih =>
      intro Y Y' h'
      cases h' with
      | el h' => exact .ex fun y => ih y (.el h')
      | all h' => exact .all fun x => .ex fun y => ih y (h' x)
      | ex h' => exact .ex fun y => .ex fun z => ih y (h' z)

theorem Same.or (hR : R.defs ≠ .convention) {X X' Y Y' : PF V} (h : Same S R X X')
    (h' : Same S R Y Y') : Same S R (R.or X Y) (R.or X' Y') := by
  rcases R with ⟨_ | _ | _, sw⟩
  · exact h.orPrinted h'
  · exact absurd rfl hR
  · exact h.orPlus h'

theorem Same.imp (hR : R.defs ≠ .convention) {X X' Y Y' : PF V} (h : Same S R X X')
    (h' : Same S R Y Y') : Same S R (R.imp X Y) (R.imp X' Y') :=
  h.neg.or hR h'

theorem Same.iff (hR : R.defs ≠ .convention) {X X' Y Y' : PF V} (h : Same S R X X')
    (h' : Same S R Y Y') : Same S R (R.iff X Y) (R.iff X' Y') :=
  ((h.imp hR h').neg.or hR (h'.imp hR h).neg).neg

/-- ⊢ X ⊃ Y in the restricted system, under the definitions as printed or of L, for X and Y without idle
    quantifiers, with the same quantifiers and equivalent elementary parts: each (x) of Y, or of ∼X, comes
    out first, and the quantifier of the other side takes its variable (✱9·07·08). -/
theorem imp_of_same (hR : R.defs ≠ .convention) {X Y : PF V} (h : Same S R X Y) :
    X.NoDummy → Y.NoDummy → Thm9NoDummy S R (R.imp X Y) := by
  induction h with
  | el h => exact fun _ _ => by_defs h.1
  | @all τ φ ψ _ ih =>
      intro hX hY
      have hI : ∀ x, (PF.ex fun y => R.imp (φ y) (ψ x)).NoDummy := fun x =>
        ⟨fun y => has_or (.inl (has_neg (hX.1 y))), fun y => noDummy_imp (hX.2 y) (hY.2 x)⟩
      have h : Thm9NoDummy S R (.all fun x => .ex fun y => R.imp (φ y) (ψ x)) :=
        .gen ⟨fun x y => has_or (.inr (hY.1 x)), hI⟩ fun x =>
          .mp (hI x) (ih x (hX.2 x) (hY.2 x)) (.ex1 (fun y => R.imp (φ y) (ψ x)) x (hI x))
      rcases R with ⟨_ | _ | _, sw⟩
      · exact h
      · exact absurd rfl hR
      · exact h
  | @ex τ φ ψ _ ih =>
      intro hX hY
      have hI : ∀ x, (PF.ex fun y => R.imp (φ x) (ψ y)).NoDummy := fun x =>
        ⟨fun y => has_or (.inr (hY.1 y)), fun y => noDummy_imp (hX.2 x) (hY.2 y)⟩
      have h : Thm9NoDummy S R (.all fun x => .ex fun y => R.imp (φ x) (ψ y)) :=
        .gen ⟨fun x y => has_or (.inl (has_neg (hX.1 x))), hI⟩ fun x =>
          .mp (hI x) (ih x (hX.2 x) (hY.2 x)) (.ex1 (fun y => R.imp (φ x) (ψ y)) x (hI x))
      rcases R with ⟨_ | _ | _, sw⟩
      · exact h
      · exact absurd rfl hR
      · exact h

theorem Same.to (hR : R.defs ≠ .convention) {X Y : PF V} (h : Same S R X Y) (hY : Y.NoDummy)
    (hX : Thm9NoDummy S R X) : Thm9NoDummy S R Y :=
  .mp hY hX (imp_of_same hR h hX.noDummy hY)

/-! ## An occurrence under every quantifier -/

/-- f!u . ∼f!u, with f the given variable of the type of functions of u. -/
def idleAt (d : ∀ τ, V τ) {τ : Ty} (u : V τ) : EF V :=
  EF.and (.app1 (d (.fn1 τ 0)) u) (.neg (.app1 (d (.fn1 τ 0)) u))

/-- X with c joined to each elementary part. -/
def PF.join (c : EF V) : PF V → PF V
  | .el a  => .el (.or a c)
  | .all φ => .all fun x => (φ x).join c
  | .ex φ  => .ex fun x => (φ x).join c

/-- X with f!u . ∼f!u joined to every elementary part under a quantifier that binds u. -/
def PF.fill (d : ∀ τ, V τ) : PF V → PF V
  | .el a  => .el a
  | .all φ => .all fun u => ((φ u).fill d).join (idleAt d u)
  | .ex φ  => .ex fun u => ((φ u).fill d).join (idleAt d u)

theorem has_join {u : (τ : Ty) × V τ} {c : EF V} (h : c.Has u) : ∀ X : PF V, (X.join c).Has u
  | .el _  => .inr h
  | .all φ => fun x => has_join h (φ x)
  | .ex φ  => fun x => has_join h (φ x)

theorem has_join_left {u : (τ : Ty) × V τ} {c : EF V} : ∀ {X : PF V}, X.Has u → (X.join c).Has u
  | .el _, h  => .inl h
  | .all _, h => fun x => has_join_left (h x)
  | .ex _, h  => fun x => has_join_left (h x)

theorem noDummy_join {c : EF V} : ∀ {X : PF V}, X.NoDummy → (X.join c).NoDummy
  | .el _, _  => trivial
  | .all _, h => ⟨fun u => has_join_left (h.1 u), fun x => noDummy_join (h.2 x)⟩
  | .ex _, h  => ⟨fun u => has_join_left (h.1 u), fun x => noDummy_join (h.2 x)⟩

theorem has_idleAt (d : ∀ τ, V τ) {τ : Ty} (u : V τ) : (idleAt d u).Has ⟨τ, u⟩ := .inl (.inr rfl)

theorem noDummy_fill (d : ∀ τ, V τ) : ∀ X : PF V, (X.fill d).NoDummy
  | .el _  => trivial
  | .all φ => ⟨fun u => has_join (has_idleAt d u) _, fun x => noDummy_join (noDummy_fill d (φ x))⟩
  | .ex φ  => ⟨fun u => has_join (has_idleAt d u) _, fun x => noDummy_join (noDummy_fill d (φ x))⟩

theorem absurd_idleAt (d : ∀ τ, V τ) {τ : Ty} (u : V τ) : Thm9NoDummy S R (.el (.neg (idleAt d u))) :=
  have t : Thm (F.neg (.neg (.or (.neg (.var "p")) (.neg (.neg (.var "p")))))) := complete _ (by decide)
  Thm9NoDummy.elift t fun _ => .app1 (d (.fn1 τ 0)) u

theorem Same.join {c : EF V} (hc : Thm9NoDummy S R (.el (.neg c))) {X Y : PF V} (h : Same S R X Y) :
    Same S R X (Y.join c) := by
  induction h with
  | el h => exact .el (h.symm.fill hc).symm
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

theorem same_fill (d : ∀ τ, V τ) : ∀ X : PF V, Same S R X (X.fill d)
  | .el a  => .el (.refl a)
  | .all φ => .all fun x => (same_fill d (φ x)).join (absurd_idleAt d x)
  | .ex φ  => .ex fun x => (same_fill d (φ x)).join (absurd_idleAt d x)

/-! ## Assertion up to equivalent elementary parts -/

/-- **What is shown of every theorem of ✱9**: every proposition with the quantifiers of X, an equivalent
    elementary part under them, and no idle quantifier, is a theorem of the restricted system. -/
def ThmUpTo (S : Sys V) (R : Reading) (X : PF V) : Prop :=
  ∀ X' : PF V, Same S R X X' → X'.NoDummy → Thm9NoDummy S R X'

namespace ThmUpTo

theorem of (hR : R.defs ≠ .convention) {X : PF V} (h : Thm9NoDummy S R X) : ThmUpTo S R X :=
  fun _ hs h' => hs.to hR h' h

theorem el {a : EF V} (h : Thm9NoDummy S R (.el a)) : ThmUpTo S R (.el a) := fun X' hs _ => by
  cases hs with
  | el hs => exact h.emp hs.1

theorem mp (d : ∀ τ, V τ) (hR : R.defs ≠ .convention) {p q : PF V} (h1 : ThmUpTo S R p)
    (h2 : ThmUpTo S R (R.imp p q)) : ThmUpTo S R q := fun _ hs hq =>
  .mp hq (h1 _ (same_fill d p) (noDummy_fill d p))
    (h2 _ ((same_fill d p).imp hR hs) (noDummy_imp (noDummy_fill d p) hq))

theorem gen {τ : Ty} {φ : V τ → PF V} (h : ∀ y, ThmUpTo S R (φ y)) : ThmUpTo S R (.all φ) :=
  fun X' hs hX => by
    cases hs with
    | all hs => exact .gen hX fun y => h y _ (hs y) (hX.2 y)

theorem ex1 (d : ∀ τ, V τ) (hR : R.defs ≠ .convention) {τ : Ty} (φ : V τ → PF V) (x : V τ) :
    ThmUpTo S R (R.imp (φ x) (.ex φ)) := fun _ hs hX =>
  have hφ : ∀ x, Same S R (φ x) (((φ x).fill d).join (idleAt d x)) := fun x =>
    (same_fill d (φ x)).join (absurd_idleAt d x)
  (((hφ x).imp hR (.ex hφ)).symm.trans hs).to hR hX (.ex1 _ x (noDummy_fill d (.ex φ)))

theorem ex2 (d : ∀ τ, V τ) (hR : R.defs ≠ .convention) {τ : Ty} (φ : V τ → PF V) (x y : V τ) :
    ThmUpTo S R (R.imp (R.or (φ x) (φ y)) (.ex φ)) := fun _ hs hX =>
  have hφ : ∀ x, Same S R (φ x) (((φ x).fill d).join (idleAt d x)) := fun x =>
    (same_fill d (φ x)).join (absurd_idleAt d x)
  ((((hφ x).or hR (hφ y)).imp hR (.ex hφ)).symm.trans hs).to hR hX (.ex2 _ x y (noDummy_fill d (.ex φ)))

theorem red1 (d : ∀ τ, V τ) (hR : R.defs ≠ .convention) {a : Ty} (hr : S.red = true) (φ : V a → PF V) :
    ThmUpTo S R (.ex (τ := Ty.pred1 a) fun f => .all fun x => R.iff (φ x) (.el (.app1 f x))) :=
  fun _ hs hX =>
    (((Same.ex fun f => .all fun x => ((same_fill d (φ x)).join (absurd_idleAt d x)).iff hR
      (.refl (.el (.app1 f x)))).symm).trans hs).to hR hX (.red1 hr _ (noDummy_fill d (.all φ)))

theorem red2 (d : ∀ τ, V τ) (hR : R.defs ≠ .convention) {a b : Ty} (hr : S.red = true)
    (φ : V a → V b → PF V) :
    ThmUpTo S R (.ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y =>
      R.iff (φ x y) (.el (.app2 f x y))) :=
  fun _ hs hX =>
    (((Same.ex fun f => .all fun x => .all fun y =>
      (((same_fill d (φ x y)).join (absurd_idleAt d y)).join (absurd_idleAt d x)).iff hR
      (.refl (.el (.app2 f x y)))).symm).trans hs).to hR hX
        (.red2 hr _ (noDummy_fill d (.all fun x => .all fun y => φ x y)))

end ThmUpTo

/-! ## A step of Switch with its occurrences -/

/-- The step with an occurrence under each of its quantifiers, and with c joined to one of the two parts of
    A. As the step gives the two parts, it is known to which of them each added part belongs. -/
noncomputable def SwitchData.fill (d : ∀ τ, V τ) : EF V → SwitchData V → SwitchData V
  | c, .right n L R => .right n (fun x => (((L x).fill d).join (idleAt d x)).join c)
      fun y => ((R y).fill d).join (idleAt d y)
  | c, .left n L R => .left n (fun x => (((L x).fill d).join (idleAt d x)).join c)
      fun y => ((R y).fill d).join (idleAt d y)
  | c, .all s => .all fun x => (s x).fill d (.or c (idleAt d x))
  | c, .ex s => .ex fun x => (s x).fill d (.or c (idleAt d x))

theorem SwitchData.has_fill (d : ∀ τ, V τ) {u : (τ : Ty) × V τ} : ∀ (s : SwitchData V) {c : EF V},
    c.Has u → (s.fill d c).src.Has u ∧ (s.fill d c).tgt.Has u
  | .right n _ _, _, h => ⟨fun _ _ => has_merge (under_merge _ n _) (.inl (has_join h _)),
      fun _ _ => has_merge (under_merge _ n _) (.inl (has_join h _))⟩
  | .left n _ _, _, h => ⟨fun _ _ => has_merge (under_merge_left _ n _) (.inr (has_join h _)),
      fun _ _ => has_merge (under_merge_left _ n _) (.inr (has_join h _))⟩
  | .all s, c, h =>
    have h := fun x => (s x).has_fill d (c := .or c (idleAt d x)) (.inl h)
    ⟨fun x => (h x).1, fun x => (h x).2⟩
  | .ex s, c, h =>
    have h := fun x => (s x).has_fill d (c := .or c (idleAt d x)) (.inl h)
    ⟨fun x => (h x).1, fun x => (h x).2⟩

theorem SwitchData.noDummy_fill (d : ∀ τ, V τ) : ∀ (s : SwitchData V) (c : EF V),
    (s.fill d c).src.NoDummy ∧ (s.fill d c).tgt.NoDummy
  | .right n L R, c => by
    have hx := fun x => has_join_left (c := c) (has_join (has_idleAt d x) ((L x).fill d))
    have hy := fun y => has_join (has_idleAt d y) ((R y).fill d)
    have h := fun x y => noDummy_merge (under_merge _ n _)
      (noDummy_join (c := c) (noDummy_join (c := idleAt d x) (PM.F9.noDummy_fill d (L x))))
      (noDummy_join (c := idleAt d y) (PM.F9.noDummy_fill d (R y)))
    exact ⟨⟨fun x _ => has_merge (under_merge _ n _) (.inl (hx x)), fun x =>
        ⟨fun y => has_merge (under_merge _ n _) (.inr (hy y)), h x⟩⟩,
      ⟨fun y _ => has_merge (under_merge _ n _) (.inr (hy y)), fun y =>
        ⟨fun x => has_merge (under_merge _ n _) (.inl (hx x)), fun x => h x y⟩⟩⟩
  | .left n L R, c => by
    have hx := fun x => has_join_left (c := c) (has_join (has_idleAt d x) ((L x).fill d))
    have hy := fun y => has_join (has_idleAt d y) ((R y).fill d)
    have h := fun x y => noDummy_merge (under_merge_left _ n _)
      (noDummy_join (c := idleAt d y) (PM.F9.noDummy_fill d (R y)))
      (noDummy_join (c := c) (noDummy_join (c := idleAt d x) (PM.F9.noDummy_fill d (L x))))
    exact ⟨⟨fun x _ => has_merge (under_merge_left _ n _) (.inr (hx x)), fun x =>
        ⟨fun y => has_merge (under_merge_left _ n _) (.inl (hy y)), h x⟩⟩,
      ⟨fun y _ => has_merge (under_merge_left _ n _) (.inl (hy y)), fun y =>
        ⟨fun x => has_merge (under_merge_left _ n _) (.inr (hx x)), fun x => h x y⟩⟩⟩
  | .all s, c =>
    have h := fun x => (s x).has_fill d (c := .or c (idleAt d x)) (.inr (has_idleAt d x))
    ⟨⟨fun x => (h x).1, fun x => ((s x).noDummy_fill d _).1⟩,
      ⟨fun x => (h x).2, fun x => ((s x).noDummy_fill d _).2⟩⟩
  | .ex s, c =>
    have h := fun x => (s x).has_fill d (c := .or c (idleAt d x)) (.inr (has_idleAt d x))
    ⟨⟨fun x => (h x).1, fun x => ((s x).noDummy_fill d _).1⟩,
      ⟨fun x => (h x).2, fun x => ((s x).noDummy_fill d _).2⟩⟩

theorem Same.under {g g' : PF V → PF V} (hg : ∀ {T T' : PF V}, Same S R T T' → Same S R (g T) (g' T')) :
    ∀ (n : Nat) {T T' : PF V}, Same S R T T' → Same S R (under n g T) (under n g' T')
  | 0, _, _, h => hg h
  | _ + 1, _, _, .el h => hg (.el h)
  | n + 1, _, _, .all h => .all fun x => Same.under hg n (h x)
  | n + 1, _, _, .ex h => .ex fun x => Same.under hg n (h x)

theorem SwitchData.same_fill (d : ∀ τ, V τ) : ∀ (s : SwitchData V) {c : EF V},
    Thm9NoDummy S R (.el (.neg c)) → Same S R s.src (s.fill d c).src ∧ Same S R s.tgt (s.fill d c).tgt
  | .right n L R', c, hc =>
    have h := fun x y => Same.under (S := S) (R := R)
      (fun h => (((PM.F9.same_fill d (L x)).join (absurd_idleAt d x)).join hc).orPlus h) n
      ((PM.F9.same_fill d (R' y)).join (absurd_idleAt d y))
    ⟨.all fun x => .ex fun y => h x y, .ex fun y => .all fun x => h x y⟩
  | .left n L R', c, hc =>
    have h := fun x y => Same.under (S := S) (R := R)
      (fun h => h.orPlus (((PM.F9.same_fill d (L x)).join (absurd_idleAt d x)).join hc)) n
      ((PM.F9.same_fill d (R' y)).join (absurd_idleAt d y))
    ⟨.all fun x => .ex fun y => h x y, .ex fun y => .all fun x => h x y⟩
  | .all s, c, hc =>
    have h := fun x => (s x).same_fill d (absurd_or hc (absurd_idleAt d x))
    ⟨.all fun x => (h x).1, .all fun x => (h x).2⟩
  | .ex s, c, hc =>
    have h := fun x => (s x).same_fill d (absurd_or hc (absurd_idleAt d x))
    ⟨.ex fun x => (h x).1, .ex fun x => (h x).2⟩
where
  absurd_or {a b : EF V} (ha : Thm9NoDummy S R (.el (.neg a))) (hb : Thm9NoDummy S R (.el (.neg b))) :
      Thm9NoDummy S R (.el (.neg (.or a b))) :=
    have t : Thm (F.imp (.neg (.var "p")) (F.imp (.neg (.var "q")) (.neg (.or (.var "p") (.var "q"))))) :=
      complete _ (by decide)
    hb.emp (ha.emp (Thm9NoDummy.elift t (esub a b b)))

/-- `ThmUpTo` is kept by the primitive propositions of L and by the steps of Switch given as data, so the
    proof of `Rep` in L holds of it. -/
theorem assertedPlus_upTo (d : ∀ τ, V τ) {sw : Rule} : AssertedPlus (ThmUpTo S ⟨.plus, sw⟩) :=
  have hR : (Reading.mk .plus sw).defs ≠ .convention := fun h => Defs.noConfusion h
  {
  elift h σ := ThmUpTo.el (.elift h σ)
  emp h1 h2 := ThmUpTo.mp d hR h1 h2
  gen := ThmUpTo.gen
  exI {_ φ} y h := ThmUpTo.mp d hR h (ThmUpTo.ex1 d hR φ y)
  mp := ThmUpTo.mp d hR
  ex1 := ThmUpTo.ex1 d hR
  ex2 := ThmUpTo.ex2 d hR
  switchD s h := fun _ hs hX =>
    have hc := absurd_idleAt (S := S) (R := ⟨.plus, sw⟩) d (d .ind)
    have hf := s.noDummy_fill d (idleAt d (d .ind))
    ((s.same_fill d hc).2.symm.trans hs).to hR hX
      (.switch rfl hf.2 (s.fill d _).step (h _ (s.same_fill d hc).1 hf.1)) }

/-! ## B: the two rules without idle quantifiers -/

/-- X is a theorem of the restricted system if it has no idle quantifier. -/
def ThmIf (S : Sys V) (R : Reading) (X : PF V) : Prop := X.NoDummy → Thm9NoDummy S R X

theorem Thm9NoDummy.exI {τ : Ty} {φ : V τ → PF V} (hφ : (PF.ex φ).NoDummy) (y : V τ)
    (h : Thm9NoDummy S R (φ y)) : Thm9NoDummy S R (.ex φ) :=
  .mp hφ h (.ex1 φ y hφ)

instance : Asserted (ThmIf S R) where
  elift h σ := fun _ => .elift h σ
  emp h1 h2 := fun _ => (h1 trivial).emp (h2 trivial)
  gen h := fun hX => .gen hX fun y => h y (hX.2 y)
  exI y h := fun hX => .exI hX y (h (hX.2 y))

theorem noDummy_orEl {a : EF V} {X : PF V} (h : X.NoDummy) : (PF.orEl a X).NoDummy :=
  noDummy_merge (merge_orEl a X) trivial h

theorem has_orEl {u : (τ : Ty) × V τ} {a : EF V} (h : a.Has u) (X : PF V) : (PF.orEl a X).Has u :=
  has_merge (merge_orEl a X) (.inl h)

theorem OrderOf.orEl {D : PF V → Prop} [Asserted D] {X : PF V} {Δ : List (PF V)} (a : EF V)
    (h : OrderOf D X Δ) : OrderOf D (PF.orEl a X) Δ :=
  .merge (Δ₁ := []) (X := .el a) (merge_orEl a X) trivial h

/-- ∼c(u), for the tautology c(u) = ∼(f!u . ∼f!u), in which u occurs. -/
def absurdAt (d : ∀ τ, V τ) (u : V .ind) : EF V := .neg (.neg (idleAt d u))

/-- (∃u) . ∼c(u) ∨ W, in place of (∃u) . W. -/
def withEx (d : ∀ τ, V τ) (W : PF V) : PF V := .ex fun u : V .ind => PF.orEl (absurdAt d u) W

theorem noDummy_withEx (d : ∀ τ, V τ) {W : PF V} (h : W.NoDummy) : (withEx d W).NoDummy :=
  ⟨fun u => has_orEl (a := absurdAt d u) (has_idleAt d u) W, fun _ => noDummy_orEl h⟩

theorem OrderOf.withEx (d : ∀ τ, V τ) {D : PF V → Prop} [Asserted D] {W : PF V} {Δ : List (PF V)}
    (h : OrderOf D W Δ) : OrderOf D (withEx d W) Δ := .inr ⟨d .ind, h.orEl _⟩

/-- **The added quantifier goes, under B**: if W does not begin with a universal quantifier, (∃u) . ∼c(u) ∨ W
    is the proposition (u) . c(u) . ⊃ . W, since the convention takes (∃u), the left one, out first. -/
theorem withEx_drop (d : ∀ τ, V τ) {sw : Rule} : ∀ {W : PF V}, isAll W = false → W.NoDummy →
    Thm9NoDummy S ⟨.convention, sw⟩ (withEx d W) → Thm9NoDummy S ⟨.convention, sw⟩ W := by
  have hc : Thm9NoDummy S ⟨.convention, sw⟩ (.all fun u : V .ind => .el (.neg (idleAt d u))) :=
    .gen ⟨fun u => has_idleAt d u, fun _ => trivial⟩ fun u => absurd_idleAt d u
  intro W hW hN h
  cases W with
  | el _ => exact .mp hN hc h
  | all _ => cases hW
  | ex _ => exact .mp hN hc h

/-- From (∃u) . Xu to (∃u) . Yu, where Yu is Xu with the same leading universal quantifiers turned into
    real variables: under B those of Xu come out, as existential ones, before (∃u) of the consequent, and
    what is left is ✱9·1. -/
theorem withEx_inst (d : ∀ τ, V τ) {sw : Rule} {W G : PF V} (hW : W.NoDummy) (hG : AllInst W G)
    (h : Thm9NoDummy S ⟨.convention, sw⟩ (withEx d W)) : Thm9NoDummy S ⟨.convention, sw⟩ (withEx d G) := by
  have hE := noDummy_withEx d (hG.noDummy hW)
  have key : ∀ (u : V .ind) {X : PF V}, X.NoDummy → AllInst X G →
      Thm9NoDummy S ⟨.convention, sw⟩
        (Reading.imp ⟨.convention, sw⟩ (PF.orEl (absurdAt d u) X) (withEx d G)) := by
    intro u X hX hi
    induction hi with
    | refl => exact .ex1 (fun u => PF.orEl (absurdAt d u) _) u hE
    | step y _ ih =>
      exact .exI (noDummy_imp (R := ⟨.convention, sw⟩) (noDummy_orEl hX) hE) y (ih hG hE (hX.2 y))
  exact .mp hE h (.gen (noDummy_imp (R := ⟨.convention, sw⟩) (noDummy_withEx d hW) hE) fun u => key u hW hG)

/-- A proposition is asserted if what is left of it when all its leading universal quantifiers have been
    turned into real variables always is. -/
theorem of_allInst : ∀ {W : PF V}, W.NoDummy →
    (∀ G, AllInst W G → isAll G = false → Thm9NoDummy S R G) → Thm9NoDummy S R W
  | .el _, _, h => h _ (.refl _) rfl
  | .ex _, _, h => h _ (.refl _) rfl
  | .all _, hW, h => .gen hW fun y => of_allInst (hW.2 y) fun G hG => h G (.step y hG)

/-- **One copy from two, under B, without idle quantifiers.** With T = (∃u) . ∼c(u) ∨ W and
    Fv = ∼c(v) ∨ T: from ⊢ Fv ∨ Fv by ✱9·11 ⊢ (∃v) . Fv, which gives ⊢ T and then ⊢ W. -/
theorem contract_convention (d : ∀ τ, V τ) {sw : Rule} {W : PF V} (hW : W.NoDummy)
    (h : ThmIf S ⟨.convention, sw⟩ (PF.or (PF.orEl (absurdAt d (d .ind)) (withEx d W))
      (PF.orEl (absurdAt d (d .ind)) (withEx d W)))) : Thm9NoDummy S ⟨.convention, sw⟩ W :=
  have hT := noDummy_withEx d hW
  have hE := noDummy_withEx d hT
  have h2 : Thm9NoDummy S ⟨.convention, sw⟩ (withEx d (withEx d W)) :=
    .mp hE (h (noDummy_or (R := ⟨.convention, sw⟩) (noDummy_orEl hT) (noDummy_orEl hT)))
      (.ex2 (fun u => PF.orEl (absurdAt d u) (withEx d W)) _ _ hE)
  have h3 := withEx_drop d rfl hT h2
  of_allInst hW fun _ hG hA => withEx_drop d hA (hG.noDummy hW) (withEx_inst d hW hG h3)

theorem univRule_thmIf (d : ∀ τ, V τ) {sw : Rule} : UnivRule (ThmIf S ⟨.convention, sw⟩) :=
  fun _ Γ H W hW hN =>
    have hV : ∀ τ, Nonempty (V τ) := fun τ => ⟨d τ⟩
    have hT : OrderOf (ThmIf S ⟨.convention, sw⟩) (PF.orEl (absurdAt d (d .ind)) (withEx d W)) Γ :=
      ((hW.drop hV).withEx d).orEl _
    contract_convention d hN (Asserted.exI
      (φ := fun u => PF.or (PF.orEl (absurdAt d (d .ind)) (PF.orEl (absurdAt d u) W))
        (PF.orEl (absurdAt d (d .ind)) (withEx d W))) (d .ind)
      (run_convention hV H hT ((hW.orEl _).orEl _)))

theorem contractRule_thmIf (d : ∀ τ, V τ) {sw : Rule} : ContractRule (ThmIf S ⟨.convention, sw⟩) :=
  fun _ _ H _ hZ hN =>
    have hT := (hZ.withEx d).orEl (absurdAt d (d .ind))
    contract_convention d hN (H _ (.merge (merge_or _ _) (hT.head fun τ => ⟨d τ⟩) hT))

/-! ## From the definitions as printed to those of another reading -/

section Transfer
variable {D : PF V → Prop} [Asserted D]

theorem order_or_el (b : EF V) : ∀ (e : Defs) (X : PF V),
    OrderOf D (PF.neg (PF.disj e X (.el b))) [PF.neg (PF.orPrinted X (.el b))]
  | .printed, _ => .self _
  | .convention, .el _ => .self _
  | .plus, .el _ => .self _
  | .convention, .all φ => .inl ⟨_, .here (k := false) (fun x => PF.neg (PF.orPrinted (φ x) (.el b))) [],
      fun x => order_or_el b .convention (φ x)⟩
  | .convention, .ex φ => .inl ⟨_, .here (k := true) (fun x => PF.neg (PF.orPrinted (φ x) (.el b))) [],
      fun x => order_or_el b .convention (φ x)⟩
  | .plus, .all φ => .inl ⟨_, .here (k := false) (fun x => PF.neg (PF.orPrinted (φ x) (.el b))) [],
      fun x => order_or_el b .plus (φ x)⟩
  | .plus, .ex φ => .inl ⟨_, .here (k := true) (fun x => PF.neg (PF.orPrinted (φ x) (.el b))) [],
      fun x => order_or_el b .plus (φ x)⟩

theorem order_el_or (a : EF V) (e : Defs) (X : PF V) :
    OrderOf D (PF.neg (PF.disj e (.el a) X)) [PF.neg (PF.orPrinted (.el a) X)] := by
  cases e <;> exact .self _

/-- p ≡ b, b elementary, written by the definitions of R implies p ≡ b as printed, in every order. -/
theorem every_iff (hU : UnivRule D) (R : Reading) (p : PF V) (b : EF V) :
    EveryOrder D [PF.neg (R.iff p (.el b)), Reading.printed.iff p (.el b)] := by
  let U := PF.neg (Reading.printed.imp p (.el b))
  let W := PF.neg (Reading.printed.imp (.el b) p)
  have h : EveryOrder D [PF.neg (PF.orPrinted U W), U, W] :=
    ((ExactOrder.self U).merge (merge_orPrinted U W) (ExactOrder.self W)).every hU
  intro Z hZ
  have h1 := hZ.comp (.neg_neg (.merge (merge_disj R.defs _ _) (.self (PF.neg (R.imp p (.el b))))
    (.self (PF.neg (R.imp (.el b) p)))))
  have h2 := h1.comp (order_or_el b R.defs (PF.neg p))
  have h3 := (h2.perm (.swap _ _ _)).comp (order_el_or (.neg b) R.defs p)
  exact h _ (h3.perm ((List.Perm.swap _ _ _).trans ((List.Perm.cons _ (.swap _ _ _)).trans
    (.swap _ _ _))))

/-- **From the restricted system as printed to that of a reading R**, if the two rules of
    PM/Found9/Orders.lean hold of a D that gives theorems of the latter. ✱1·2–✱1·6 for elementary propositions
    and ✱9·13 are the same in both. ✱9·1 and ✱9·11 as printed are orders of lists all of whose orders D has.
    ✱9·12 as printed takes ✱9·12 twice in R, with ⊢ (p ⊃ q as printed) ⊃ (p ⊃ q in R), which D has likewise.
    For ✱12·1 and ✱12·11 the axiom of R is used, with the implication from it to the printed form, which D
    has by the two rules. -/
theorem Thm9NoDummy.of_printed (hU : UnivRule D) (hC : ContractRule D)
    (hD : ∀ {X : PF V}, X.NoDummy → D X → Thm9NoDummy S R X) {X : PF V}
    (h : Thm9NoDummy S Reading.printed X) : Thm9NoDummy S R X := by
  have o : ∀ {X Y : PF V} {Δ : List (PF V)}, OrderOf D Y Δ → OrderOf D (R.imp X Y) (PF.neg X :: Δ) :=
    fun h => .merge (merge_disj R.defs _ _) (.self _) h
  have m : ∀ X Y : PF V, EveryOrder D [PF.neg (PF.orPrinted X Y), X, Y] := fun X Y =>
    ((ExactOrder.self X).merge (merge_orPrinted X Y) (ExactOrder.self Y)).every hU
  induction h with
  | @mp p q hq h1 _ ih1 ih2 =>
    have hI := noDummy_imp (R := R) h1.noDummy hq
    exact .mp hq ih1 (.mp hI ih2 (hD
      (noDummy_imp (noDummy_imp (R := Reading.printed) h1.noDummy hq) hI) (m _ _ _ (o (o (.self q))))))
  | taut p => exact .taut p
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | ex1 φ x hφ =>
    have h : EveryOrder D [PF.neg (φ x), φ x] := (ExactOrder.self _).every hU
    exact hD (noDummy_imp (R := Reading.printed) (hφ.2 x) hφ)
      (EveryOrder.opens (.there _ (.here (k := false) φ [])) x h _
        (.merge (merge_orPrinted _ _) (.self _) (.self _)))
  | ex2 φ x y hφ =>
    have h : EveryOrder D [PF.neg (PF.orPrinted (φ x) (φ y)), .ex φ, .ex φ] :=
      EveryOrder.opens (.there _ (.here (k := false) φ _)) x
        (EveryOrder.opens (.there _ (.there _ (.here (k := false) φ _))) y (m _ _))
    have h : EveryOrder D [.ex φ, PF.neg (PF.orPrinted (φ x) (φ y))] :=
      hC _ _ (h.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
    exact hD (noDummy_imp (R := Reading.printed)
        (noDummy_or (R := Reading.printed) (hφ.2 x) (hφ.2 y)) hφ)
      (h _ ((OrderOf.merge (merge_orPrinted _ _) (.self _) (.self _)).perm (.swap _ _ _)))
  | gen hφ _ ih => exact .gen hφ ih
  | red1 hr φ hφ =>
    have hA := (Thm9NoDummy.red1 (R := Reading.printed) hr φ hφ).noDummy
    have hR := (Thm9NoDummy.red1 (R := R) hr φ hφ)
    refine .mp hA hR (hD (noDummy_imp hR.noDummy hA) ((?_ : EveryOrder D [_, _]) _ (o (.self _))))
    exact hU _ _ fun f => EveryOrder.opens (.there _ (.here (k := false) _ _)) f
      (hU.opens (.there _ (.here (k := true) _ _)) fun x => EveryOrder.exI x (every_iff hU R (φ x) _))
  | red2 hr φ hφ =>
    have hA := (Thm9NoDummy.red2 (R := Reading.printed) hr φ hφ).noDummy
    have hR := (Thm9NoDummy.red2 (R := R) hr φ hφ)
    refine .mp hA hR (hD (noDummy_imp hR.noDummy hA) ((?_ : EveryOrder D [_, _]) _ (o (.self _))))
    exact hU _ _ fun f => EveryOrder.opens (.there _ (.here (k := false) _ _)) f
      (hU.opens (.there _ (.here (k := true) _ _)) fun x => EveryOrder.exI x
        (hU.opens (.there _ (.here (k := true) _ _)) fun y =>
          EveryOrder.exI y (every_iff hU R (φ x y) _)))
  | exch hr => exact Rule.noConfusion hr
  | «switch» hr => exact Defs.noConfusion hr
  | prenexSwitch hr => exact Rule.noConfusion hr

end Transfer

/-! ## The result -/

/-- In a system without comprehension, given a function choosing a variable of every type: every theorem of
    ✱9 as printed is one of the restricted system as printed, up to equivalent elementary parts. -/
theorem upTo_of_thm9 (d : ∀ τ, V τ) (hS : S.compr = false) {sw : Rule} {X : PF V}
    (h : Thm9 S Reading.printed X) : ThmUpTo S ⟨.printed, sw⟩ X := by
  have hR : (Reading.mk .printed sw).defs ≠ .convention := fun h => Defs.noConfusion h
  induction h with
  | mp _ _ ih1 ih2 => exact .mp d hR ih1 ih2
  | taut p => exact .el (.taut p)
  | add p q => exact .el (.add p q)
  | perm p q => exact .el (.perm p q)
  | assoc p q r => exact .el (.assoc p q r)
  | sum p q r => exact .el (.sum p q r)
  | ex1 φ x => exact .ex1 d hR φ x
  | ex2 φ x y => exact .ex2 d hR φ x y
  | gen _ ih => exact .gen ih
  | compr1 hc _ _ => exact Bool.noConfusion (hS.symm.trans hc)
  | compr2 hc _ _ => exact Bool.noConfusion (hS.symm.trans hc)
  | red1 hr φ => exact .red1 d hR hr φ
  | red2 hr φ => exact .red2 d hR hr φ
  | exch hr => exact Rule.noConfusion hr
  | «switch» hr => exact Defs.noConfusion hr
  | prenexSwitch hr => exact Rule.noConfusion hr

/-- **The occurrence test can be asked of every line, under every reading.** In a system without
    comprehension, given a function choosing a variable of every type: the restricted system of the reading R
    proves X exactly when every quantifier of X binds a variable that occurs (`PF.NoDummy`) and X is a theorem
    of ✱9, under any chosen reading R'. Each line of the proof then satisfies `PF.NoDummy`
    (`Thm9NoDummy.noDummy`). Occurrence is tested on values, so on finite types it admits some constant
    functions (see the head of the file). -/
theorem noDummy_iff (d : ∀ τ, V τ) (hS : S.compr = false) (R R' : Reading) (X : PF V) :
    Thm9NoDummy S R X ↔ X.NoDummy ∧ Thm9 S R' X := by
  have hV : ∀ τ, Nonempty (V τ) := fun τ => ⟨d τ⟩
  refine ⟨fun h => ⟨h.noDummy, (readings_agree _ R' hV X).1 h.thm9⟩, fun ⟨hN, h⟩ => ?_⟩
  have hA {sw : Rule} : Thm9NoDummy S ⟨.printed, sw⟩ X :=
    upTo_of_thm9 d hS ((readings_agree R' _ hV X).1 h) X (.refl X) hN
  rcases R with ⟨_ | _ | _, sw⟩
  · exact hA
  · exact hA.of_printed (D := ThmIf S ⟨.convention, sw⟩) (univRule_thmIf d) (contractRule_thmIf d)
      fun hX h => h hX
  · have := assertedPlus_upTo (S := S) d (sw := sw)
    exact hA.of_printed (D := ThmUpTo S ⟨.plus, sw⟩) (AssertedPlus.univRule hV) (AssertedPlus.contractRule hV)
      fun hX h => h _ (.refl _) hX

theorem noDummy_toF9 {σ : String → PF V} (hσ : ∀ s, (σ s).NoDummy) :
    ∀ t : F, (t.toF9 R.defs σ).NoDummy
  | .var s  => hσ s
  | .neg p  => noDummy_neg (noDummy_toF9 hσ p)
  | .or p q => noDummy_or (noDummy_toF9 hσ p) (noDummy_toF9 hσ q)

/-- p. 142's conclusion with the occurrence test on every line, for each reading R. In a system without
    comprehension, given a function choosing a variable of every type: every theorem of ✱1–✱5, ✱1·2–✱1·6 among
    them, as the definitions of R write it, holds in the restricted system of R for letters that satisfy
    `PF.NoDummy`. -/
theorem lift_noDummy (d : ∀ τ, V τ) (hS : S.compr = false) (R : Reading) {t : F} (h : Thm t)
    {σ : String → PF V} (hσ : ∀ s, (σ s).NoDummy) : Thm9NoDummy S R (t.toF9 R.defs σ) :=
  (noDummy_iff d hS R R _).2 ⟨noDummy_toF9 hσ t, lift_all R (fun τ => ⟨d τ⟩) h σ⟩

end PM.F9
