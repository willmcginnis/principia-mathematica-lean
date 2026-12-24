import PM.WithoutRed.Presupposed
import PM.WithoutRed.Entries
/-!
  Statements about the class x̂(xRy), as functions of y (docs/REDUCIBILITY_MAP_RELATIONS.md).

  F!{x̂(xRy)} is by ✱20·01 `(∃θ) : θ!x . ≡ₓ . xRy : F!(θ!ẑ)`. So it has an apparent function θ, and on none of the three readings is it a predicative
  function of y. But F!(R!(x̂, y)), with the function R!(x̂, y) itself for the argument of F!, is a matrix in y if F! and R! are, and p. 172 allows a function of a
  matrix "any argument which is a function of the same order and takes arguments of the same type". The two have the same values if F! does not tell apart
  functions that have the same values, as is so of what is said of classes. An argument is always a variable in this library, so that only the first can be written in it.

  `withContexts S` is the system that grants what S grants, and besides F!{x̂(xRy)} as a function of y and F!{ŷ(xRy)} as a function of x, for all predicative F and
  R between individuals. `withStatements S` grants more: as functions of one and of two individuals all formulas built by ∼ and ∨ from elementary propositions, φ!x,
  R!(x, y) and F!{ẑφz}, where F is a function of one argument and φz again such a formula, with one more place (`St`). `withSubstitutions S`, for the first two
  readings, grants more still: F may have two arguments, and each argument of F may be an individual, a given function, or a class or a relation of individuals that
  such a formula defines (`Put`): F!(x̂(xRy), z) is one, as a function of y and z. On the third reading this would contain F!(φ!ẑ, x) as a function of x, which p. 55
  excludes there. This file says within which bounds these systems are if S is one of those for the readings. A proposition that fails within such a bound
  then fails also if these statements are granted.

  `MatricesOnly` puts no limit on functions of individuals, and `FirstOrderOnly` (PM/WithoutRed/Periodic.lean) counts these statements among the functions that it
  allows, with any F and with a formula in the place of xRy. `MatrixContexts` is for the first reading. It allows as functions of one or of two individuals the formulas
  that ∼ and ∨ build from elementary propositions, predicative functions of the individuals, and F{A} and F{A, B}, F being a matrix, where such a formula with further places
  for individuals defines the class or the relation A or B; and as functions of functions matrices. `IndividualContexts`, for the first two readings, allows in
  these formulas quantifiers over individuals too. `MatrixPairs`, for the first reading and `withContexts`, puts no limit on functions of one individual, nor on
  functions of functions; of two individuals only matrices are allowed.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}

/-! ## The systems with these statements -/
/-- F!{x̂(xRy)} as a function of y, and F!{ŷ(xRy)} as a function of x -/
inductive Context : {a : Ty} → (V a → QF V) → Prop where
  | referents (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))) :
      Context fun y : V .ind => cls (fun x => .app2 R x y) fun θ => .app1 F θ
  | relata (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))) :
      Context fun x : V .ind => cls (fun y => .app2 R x y) fun θ => .app1 F θ
/-- what S grants, and these statements besides -/
def withContexts (S : Sys V) : Sys V := ⟨S.compr, S.red, ⟨fun k ψ => S.style.adm1 k ψ ∨ (k = 0 ∧ Context ψ), S.style.adm2⟩⟩
theorem given_referents (hc : S.compr = true) (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))) :
    Rep1 (withContexts S) fun y => cls (fun x => .app2 R x y) fun θ => .app1 F θ :=
  .compr1 (S := withContexts S) hc _ (Or.inr ⟨rfl, .referents R F⟩)
theorem given_relata (hc : S.compr = true) (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))) :
    Rep1 (withContexts S) fun x => cls (fun y => .app2 R x y) fun θ => .app1 F θ :=
  .compr1 (S := withContexts S) hc _ (Or.inr ⟨rfl, .relata R F⟩)
/-- What is proved in S is proved in the extension. -/
theorem withContexts_of {p : QF V} (h : QThm S p) : QThm (withContexts S) p := QThm.mono (S := S) (S' := withContexts S) id id (fun _ h => Or.inl h) (fun _ h => h) h
/-! What is granted at least -/
theorem Low.withContexts {q : Bool} (h : Low q S) : Low q (withContexts S) := ⟨h.compr, fun ψ k => .inl (h.b1 ψ k), h.b2⟩
theorem Presupposes.withContexts {w : Apparent} (h : Presupposes w S) : Presupposes w (withContexts S) := ⟨h.compr, fun ψ k => .inl (h.b1 ψ k), h.b2⟩

/-! ## The bounds -/
theorem Context.ind : {a : Ty} → {ψ : V a → QF V} → Context ψ → a = .ind
  | _, _, .referents _ _ => rfl
  | _, _, .relata _ _ => rfl
/-- Functions of individuals are not limited here. -/
theorem MatricesOnly.withContexts (h : MatricesOnly S) : MatricesOnly (withContexts S) :=
  ⟨h.red, fun hc _ ha ψ k => k.elim (h.one hc ha ψ) fun k => (ha k.2.ind).elim, h.two⟩
theorem Context.fo {r : Reading} {ψ : V .ind → QF V} : Context ψ → Fo r 1 fun v => ψ v.1
  | .referents R F => .ctx (fun θ => .app1 F θ) (.app2 R .z (.s .z))
  | .relata R F => .ctx (fun θ => .app1 F θ) (.app2 R (.s .z) .z)
theorem FirstOrderOnly.withContexts {r : Reading} (h : FirstOrderOnly r S) : FirstOrderOnly r (withContexts S) :=
  ⟨h.red, fun hc ψ k => k.elim (h.one hc ψ) fun k => k.2.fo, h.two, h.left, h.right⟩

-- No injectivity lemmas are generated: none is used.
set_option genInjectivity false in
/-- What may stand for an argument of a function in a formula with places for k individuals: a place or a fixed individual, the class or the relation that a formula with
    further places defines, or a fixed function -/
inductive Shape (V : Ty → Type) (k : Nat) : Ty → Type where
  | term (X : Vec V k → V .ind) : ViewV V k X → Shape V k .ind
  | cls (φ : Vec V (k + 1) → QF V) : Shape V k (Ty.pred1 .ind)
  | rel (φ : Vec V (k + 2) → QF V) : Shape V k (Ty.pred2 .ind .ind)
  | fixed {a : Ty} (c : V a) : Shape V k a
/-- g{A}: for a class by ✱20·01, and for a relation by ✱21·01 -/
def Shape.put {k : Nat} : {a : Ty} → Shape V k a → (V a → QF V) → Vec V k → QF V
  | _, .term X _, g => fun v => g (X v)
  | _, .cls φ, g => fun v => QF.cls (fun z : V .ind => φ (z, v)) g
  | _, .rel φ, g => fun v => QF.rel (fun z w : V .ind => φ (z, w, v)) g
  | _, .fixed c, g => fun _ => g c
/-- φ defines the class A. -/
def Shape.Cls {k : Nat} : {a : Ty} → Shape V k a → (Vec V (k + 1) → QF V) → Prop
  | _, .term _ _, _ => False
  | _, .cls φ, χ => χ = φ
  | _, .rel _, _ => False
  | _, .fixed _, _ => False
/-- φ defines the relation A. -/
def Shape.Rel {k : Nat} : {a : Ty} → Shape V k a → (Vec V (k + 2) → QF V) → Prop
  | _, .term _ _, _ => False
  | _, .cls _, _ => False
  | _, .rel φ, χ => χ = φ
  | _, .fixed _, _ => False
/-- A formula with places for k individuals, built by ∼ and ∨ from elementary propositions, predicative functions applied to the places, and matrices F{A} and F{A, B}
    in which such a formula with more places defines the class or the relation A or B; and, if q, by quantifiers over individuals. A formula without places is any
    formula. -/
inductive Mc (q : Bool) : (k : Nat) → (Vec V k → QF V) → Prop where
  | const {k : Nat} (p : QF V) : Mc q k fun _ => p
  | atom {k : Nat} (P : String) (xs : Vec V k → List (V .ind)) : Mc q k fun v => .atom P (xs v)
  | app1 {k : Nat} (f : V (Ty.pred1 .ind)) (i : Pos k) : Mc q k fun v => .app1 f (i.get v)
  | app2 {k : Nat} (f : V (Ty.pred2 .ind .ind)) (i j : Pos k) : Mc q k fun v => .app2 f (i.get v) (j.get v)
  | left {k : Nat} {b : Ty} (f : V (Ty.pred2 .ind b)) (i : Pos k) (z : V b) : Mc q k fun v => .app2 f (i.get v) z
  | right {k : Nat} {b : Ty} (f : V (Ty.pred2 b .ind)) (z : V b) (i : Pos k) : Mc q k fun v => .app2 f z (i.get v)
  | neg {k : Nat} {φ : Vec V k → QF V} : Mc q k φ → Mc q k fun v => .neg (φ v)
  | or {k : Nat} {φ χ : Vec V k → QF V} : Mc q k φ → Mc q k χ → Mc q k fun v => .or (φ v) (χ v)
  | all {k : Nat} {φ : Vec V (k + 1) → QF V} : q = true → Mc q (k + 1) φ → Mc q k fun v => .all fun z : V .ind => φ (z, v)
  | cls {k : Nat} {φ : Vec V (k + 1) → QF V} {F : V (Ty.pred1 .ind) → QF V} : Written false F → Mc q (k + 1) φ →
      Mc q k fun v => cls (fun z : V .ind => φ (z, v)) F
  | rel {k : Nat} {φ : Vec V (k + 2) → QF V} {F : V (Ty.pred2 .ind .ind) → QF V} : Written false F → Mc q (k + 2) φ →
      Mc q k fun v => rel (fun z w : V .ind => φ (z, w, v)) F
  | two {k : Nat} {a b : Ty} {G : V a → V b → QF V} (A : Shape V k a) (B : Shape V k b) : Written2 false G → (∀ φ, A.Cls φ → Mc q (k + 1) φ) →
      (∀ φ, A.Rel φ → Mc q (k + 2) φ) → (∀ φ, B.Cls φ → Mc q (k + 1) φ) → (∀ φ, B.Rel φ → Mc q (k + 2) φ) → Mc q k fun v => A.put (fun x => B.put (G x) v) v
theorem Written.mc {q : Bool} {a : Ty} {ψ : V a → QF V} (h : Written false ψ) : (ha : a = .ind) → ∀ {k : Nat} (i : Pos k), Mc q k fun v => ψ (ha ▸ i.get v) := by
  induction h with
  | @const _ p _ => intro _ _ _; exact .const p
  | atom P xs => intro ha _ i; exact .atom P fun v => xs.map fun o => o.getD (i.get v)
  | app1 f => intro ha _ i; subst ha; exact .app1 f i
  | left f z => intro ha _ i; subst ha; exact .left f i z
  | right f z => intro ha _ i; subst ha; exact .right f z i
  | both f => intro ha _ i; subst ha; exact .app2 f i i
  | arg1 _ => intro ha; cases ha
  | arg2 _ _ => intro ha; cases ha
  | neg _ ih => intro ha _ i; exact .neg (ih ha i)
  | or _ _ ih1 ih2 => intro ha _ i; exact .or (ih1 ha i) (ih2 ha i)
  | all hq => cases hq
theorem Written2.mc {q : Bool} {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) : (ha : a = .ind) → (hb : b = .ind) →
    Mc q 2 fun v => ψ (ha ▸ Pos.get .z v) (hb ▸ Pos.get (.s .z) v) := by
  induction h with
  | fst h => intro ha _; exact h.mc ha .z
  | snd h => intro _ hb; exact h.mc hb (.s .z)
  | atom P xs _ _ => intro _ _; exact .atom P fun v => xs (Pos.get .z v) (Pos.get (.s .z) v)
  | app2 f => intro ha hb; subst ha; subst hb; exact .app2 f .z (.s .z)
  | swap f => intro ha hb; subst ha; subst hb; exact .app2 f (.s .z) .z
  | on1 => intro ha; cases ha
  | on1' => intro _ hb; cases hb
  | onL _ => intro ha; cases ha
  | onR _ => intro ha; cases ha
  | onB => intro ha; cases ha
  | onL' _ => intro _ hb; cases hb
  | onR' _ => intro _ hb; cases hb
  | onB' => intro _ hb; cases hb
  | neg _ ih => intro ha hb; exact .neg (ih ha hb)
  | or _ _ ih1 ih2 => intro ha hb; exact .or (ih1 ha hb) (ih2 ha hb)
  | all hq => cases hq
/-- What has apparent variables for individuals only, on the first reading, is among these if q. -/
theorem Fi.mc {k : Nat} {φ : Vec V k → QF V} (h : Fi .first k φ) : Mc true k φ := by
  induction h with
  | const p => exact .const p
  | atom P xs => exact .atom P xs
  | app1 f i => exact .app1 f i
  | app2 f i j => exact .app2 f i j
  | left f i z _ => exact .left f i z
  | right f z i _ => exact .right f z i
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all _ ih => exact .all rfl ih
/-- The system S has neither ✱12·1 nor ✱12·11, and counts as predicative, among the functions of functions, matrices only, and among those of one or of two
    individuals, only formulas of `Mc false`. -/
structure MatrixContexts (S : Sys V) : Prop where
  fns : MatricesOnly S
  one : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Mc false 1 fun v => ψ v.1
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Mc false 2 fun v => ψ v.1 v.2.1
/-- The same, with formulas of `Mc true` -/
structure IndividualContexts (S : Sys V) : Prop where
  fns : MatricesOnly S
  one : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Mc true 1 fun v => ψ v.1
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Mc true 2 fun v => ψ v.1 v.2.1
/-- The system S has neither ✱12·1 nor ✱12·11, and counts as predicative, among the functions of two individuals, matrices only. -/
structure MatrixPairs (S : Sys V) : Prop where
  red : S.red = false
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Written2 false ψ
theorem matrixContexts_built : MatrixContexts (sysBuilt (V := V) false) :=
  ⟨matricesOnly_built, fun _ _ h => h.2.written.mc rfl .z, fun _ _ h => h.2.written.mc rfl rfl⟩
theorem matrixPairs_sysMatrices : MatrixPairs (sysMatrices (V := V)) := ⟨rfl, fun _ _ h => h.2⟩
theorem matrixPairs_built : MatrixPairs (sysBuilt (V := V) false) := ⟨rfl, fun _ _ h => h.2.written⟩
theorem Context.mc {q : Bool} {ψ : V .ind → QF V} : Context ψ → Mc q 1 fun v => ψ v.1
  | .referents R F => .cls (.app1 F) (.app2 R .z (.s .z))
  | .relata R F => .cls (.app1 F) (.app2 R (.s .z) .z)
/-- The system of the first reading, with these statements, is within either bound; -/
theorem matrixContexts_matrices : MatrixContexts (withContexts (sysMatrices (V := V))) :=
  ⟨matricesOnly_matrices.withContexts, fun _ _ h => h.elim (fun h => h.2.mc rfl .z) fun h => h.2.mc, fun _ _ h => h.2.mc rfl rfl⟩
theorem matrixPairs_matrices : MatrixPairs (withContexts (sysMatrices (V := V))) := ⟨rfl, fun _ _ h => h.2⟩
/-- and within that of PM/WithoutRed/Exchange.lean, as is the third. -/
theorem firstOrderOnly_matrixContexts : FirstOrderOnly .first (withContexts (sysMatrices (V := V))) := firstOrderOnly_matrices.withContexts
theorem firstOrderOnly_withinContexts (w : Apparent) : FirstOrderOnly .second (withContexts (sysWithin (V := V) w)) := (firstOrderOnly_within w).withContexts

/-! ## The wider extension -/
/-- a list of terms, each a place or a fixed individual, as a function of k individuals -/
inductive Terms (V : Ty → Type) (k : Nat) : (Vec V k → List (V .ind)) → Prop where
  | nil : Terms V k fun _ => []
  | cons {X : Vec V k → V .ind} {xs : Vec V k → List (V .ind)} : ViewV V k X → Terms V k xs → Terms V k fun v => X v :: xs v
/-- A formula with places for k individuals, built by ∼ and ∨ from elementary propositions, from φ!X and R!(X, Y), and from F!{ẑφ(z)}, where φ is such a formula
    with a further place. X and Y are places or fixed individuals. -/
inductive St : (k : Nat) → (Vec V k → QF V) → Prop where
  | atom {k : Nat} (P : String) {xs : Vec V k → List (V .ind)} : Terms V k xs → St k fun v => .atom P (xs v)
  | app1 {k : Nat} (φ : V (Ty.pred1 .ind)) {X : Vec V k → V .ind} : ViewV V k X → St k fun v => .app1 φ (X v)
  | app2 {k : Nat} (R : V (Ty.pred2 .ind .ind)) {X Y : Vec V k → V .ind} : ViewV V k X → ViewV V k Y → St k fun v => .app2 R (X v) (Y v)
  | neg {k : Nat} {φ : Vec V k → QF V} : St k φ → St k fun v => .neg (φ v)
  | or {k : Nat} {φ χ : Vec V k → QF V} : St k φ → St k χ → St k fun v => .or (φ v) (χ v)
  | cls {k : Nat} {φ : Vec V (k + 1) → QF V} (F : V (Ty.pred1 (Ty.pred1 .ind))) : St (k + 1) φ →
      St k fun v => cls (fun z : V .ind => φ (z, v)) fun θ => .app1 F θ
inductive Statement : {a : Ty} → (V a → QF V) → Prop where
  | mk {φ : Vec V 1 → QF V} : St 1 φ → Statement (a := .ind) fun x => φ (x, ())
inductive Statement2 : {a b : Ty} → (V a → V b → QF V) → Prop where
  | mk {φ : Vec V 2 → QF V} : St 2 φ → Statement2 (a := .ind) (b := .ind) fun x y => φ (x, y, ())
/-- what S grants, and these formulas besides, as functions of one and of two individuals -/
def withStatements (S : Sys V) : Sys V :=
  ⟨S.compr, S.red, ⟨fun k ψ => S.style.adm1 k ψ ∨ (k = 0 ∧ Statement ψ), fun k ψ => S.style.adm2 k ψ ∨ (k = 0 ∧ Statement2 ψ)⟩⟩
theorem Low.withStatements {q : Bool} (h : Low q S) : Low q (withStatements S) := ⟨h.compr, fun ψ k => .inl (h.b1 ψ k), fun ψ k => .inl (h.b2 ψ k)⟩
theorem Presupposes.withStatements {w : Apparent} (h : Presupposes w S) : Presupposes w (withStatements S) :=
  ⟨h.compr, fun ψ k => .inl (h.b1 ψ k), fun ψ k => .inl (h.b2 ψ k)⟩
theorem withStatements_of {p : QF V} (h : QThm S p) : QThm (withStatements S) p := QThm.mono (S := S) (S' := withStatements S) id id (fun _ h => Or.inl h) (fun _ h => Or.inl h) h
/-- The first extension is contained in it. -/
theorem Context.statement : {a : Ty} → {ψ : V a → QF V} → Context ψ → Statement ψ
  | _, _, .referents R F => .mk (φ := fun v => cls (fun x => .app2 R x v.1) fun θ => .app1 F θ) (.cls F (.app2 R (.pos .z) (.pos (.s .z))))
  | _, _, .relata R F => .mk (φ := fun v => cls (fun y => .app2 R v.1 y) fun θ => .app1 F θ) (.cls F (.app2 R (.pos (.s .z)) (.pos .z)))
theorem withContexts_statements {p : QF V} (h : QThm (withContexts S) p) : QThm (withStatements S) p :=
  QThm.mono (S := withContexts S) (S' := withStatements S) id id (fun _ h => Or.imp id (fun h => ⟨h.1, h.2.statement⟩) h) (fun _ h => Or.inl h) h
/-! It is within the same bounds, but for `MatrixPairs`. -/
theorem St.mc {q : Bool} {k : Nat} {φ : Vec V k → QF V} (h : St k φ) : Mc q k φ := by
  induction h with
  | atom P _ => exact .atom P _
  | app1 f h => cases h with
    | const c => exact .const _
    | pos i => exact .app1 f i
  | app2 f h h' => cases h with
    | const c => cases h' with
      | const c' => exact .const _
      | pos i => exact .right f c i
    | pos i => cases h' with
      | const c' => exact .left f i c'
      | pos i' => exact .app2 f i i'
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | cls F _ ih => exact .cls (.app1 F) ih
theorem St.fo {r : Reading} {k : Nat} {φ : Vec V k → QF V} (h : St k φ) : Fo r k φ := by
  induction h with
  | atom P _ => exact .atom P _
  | app1 f h => cases h with
    | const c => exact .const _
    | pos i => exact .app1 f i
  | app2 f h h' => cases h with
    | const c => cases h' with
      | const c' => exact .const _
      | pos i => exact .right f c i fun _ => rfl
    | pos i => cases h' with
      | const c' => exact .left f i c' fun _ => rfl
      | pos i' => exact .app2 f i i'
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | cls F _ ih => exact .ctx _ ih
theorem Statement.ind : {a : Ty} → {ψ : V a → QF V} → Statement ψ → a = .ind
  | _, _, .mk _ => rfl
theorem Statement2.ind : {a b : Ty} → {ψ : V a → V b → QF V} → Statement2 ψ → a = .ind ∧ b = .ind
  | _, _, _, .mk _ => ⟨rfl, rfl⟩
theorem Statement.of {ψ : V .ind → QF V} : Statement ψ → ∃ φ, St 1 φ ∧ ψ = fun x => φ (x, ())
  | .mk h => ⟨_, h, rfl⟩
theorem Statement2.of {ψ : V .ind → V .ind → QF V} : Statement2 ψ → ∃ φ, St 2 φ ∧ ψ = fun x y => φ (x, y, ())
  | .mk h => ⟨_, h, rfl⟩
theorem MatricesOnly.withStatements (h : MatricesOnly S) : MatricesOnly (withStatements S) :=
  ⟨h.red, fun hc _ ha ψ k => k.elim (h.one hc ha ψ) fun k => (ha k.2.ind).elim, fun hc _ _ hab ψ k => k.elim (h.two hc hab ψ) fun k => (hab k.2.ind.1 k.2.ind.2).elim⟩
theorem FirstOrderOnly.withStatements {r : Reading} (h : FirstOrderOnly r S) : FirstOrderOnly r (withStatements S) :=
  ⟨h.red, fun hc ψ k => k.elim (h.one hc ψ) fun k => by obtain ⟨φ, h, e⟩ := k.2.of; subst e; exact h.fo,
    fun hc ψ k => k.elim (h.two hc ψ) fun k => by obtain ⟨φ, h, e⟩ := k.2.of; subst e; exact h.fo,
    fun hc hr _ hb ψ k => k.elim (h.left hc hr hb ψ) fun k => (hb k.2.ind.2).elim, fun hc hr _ ha ψ k => k.elim (h.right hc hr ha ψ) fun k => (ha k.2.ind.1).elim⟩
theorem matrixContexts_statements : MatrixContexts (withStatements (sysMatrices (V := V))) :=
  ⟨matricesOnly_matrices.withStatements, fun _ _ h => h.elim (fun h => h.2.mc rfl .z) fun h => by obtain ⟨φ, k, e⟩ := h.2.of; subst e; exact k.mc,
    fun _ _ h => h.elim (fun h => h.2.mc rfl rfl) fun h => by obtain ⟨φ, k, e⟩ := h.2.of; subst e; exact k.mc⟩
/-! ## Functions of two arguments, and relations -/
/-- A formula with places for k individuals, built by ∼ and ∨ from elementary propositions and from F!{A} and F!(A, B). Each of A and B is an individual, fixed or a place, or
    a fixed function, or a class or a relation of individuals that such a formula with further places defines. -/
inductive Put : (k : Nat) → (Vec V k → QF V) → Prop where
  | atom {k : Nat} (P : String) {xs : Vec V k → List (V .ind)} : Terms V k xs → Put k fun v => .atom P (xs v)
  | one {k : Nat} {a : Ty} (F : V (Ty.pred1 a)) (A : Shape V k a) : (∀ φ, A.Cls φ → Put (k + 1) φ) → (∀ φ, A.Rel φ → Put (k + 2) φ) →
      Put k fun v => A.put (fun x => .app1 F x) v
  | two {k : Nat} {a b : Ty} (F : V (Ty.pred2 a b)) (A : Shape V k a) (B : Shape V k b) : (∀ φ, A.Cls φ → Put (k + 1) φ) → (∀ φ, A.Rel φ → Put (k + 2) φ) →
      (∀ φ, B.Cls φ → Put (k + 1) φ) → (∀ φ, B.Rel φ → Put (k + 2) φ) → Put k fun v => A.put (fun x => B.put (fun y => .app2 F x y) v) v
  | neg {k : Nat} {φ : Vec V k → QF V} : Put k φ → Put k fun v => .neg (φ v)
  | or {k : Nat} {φ χ : Vec V k → QF V} : Put k φ → Put k χ → Put k fun v => .or (φ v) (χ v)
inductive Putting : {a : Ty} → (V a → QF V) → Prop where
  | mk {φ : Vec V 1 → QF V} : Put 1 φ → Putting (a := .ind) fun x => φ (x, ())
inductive Putting2 : {a b : Ty} → (V a → V b → QF V) → Prop where
  | mk {φ : Vec V 2 → QF V} : Put 2 φ → Putting2 (a := .ind) (b := .ind) fun x y => φ (x, y, ())
/-- what S grants, and these formulas besides, as functions of one and of two individuals -/
def withSubstitutions (S : Sys V) : Sys V :=
  ⟨S.compr, S.red, ⟨fun k ψ => S.style.adm1 k ψ ∨ (k = 0 ∧ Putting ψ), fun k ψ => S.style.adm2 k ψ ∨ (k = 0 ∧ Putting2 ψ)⟩⟩
/-- The formulas of `St` are among them. -/
theorem St.put {k : Nat} {φ : Vec V k → QF V} (h : St k φ) : Put k φ := by
  induction h with
  | atom P h => exact .atom P h
  | app1 f h => exact .one f (.term _ h) (fun _ h => h.elim) fun _ h => h.elim
  | app2 f h h' => exact .two f (.term _ h) (.term _ h') (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h.elim
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | @cls _ φ F _ ih => exact .one F (.cls φ) (fun _ (h : _ = φ) => h ▸ ih) fun _ h => h.elim
theorem withStatements_substitutions {p : QF V} (h : QThm (withStatements S) p) : QThm (withSubstitutions S) p :=
  QThm.mono (S := withStatements S) (S' := withSubstitutions S) id id (fun _ h => Or.imp id (fun h => ⟨h.1, match h.2 with | .mk h => .mk h.put⟩) h)
    (fun _ h => Or.imp id (fun h => ⟨h.1, match h.2 with | .mk h => .mk h.put⟩) h) h
theorem withSubstitutions_of {p : QF V} (h : QThm S p) : QThm (withSubstitutions S) p := withStatements_substitutions (withStatements_of h)
theorem Put.mc {q : Bool} {k : Nat} {φ : Vec V k → QF V} (h : Put k φ) : Mc q k φ := by
  induction h with
  | atom P _ => exact .atom P _
  | one F A _ _ ih1 ih2 => cases A with
    | term X h => exact (St.app1 F h).mc
    | cls φ => exact .cls (.app1 F) (ih1 _ rfl)
    | rel φ => exact .rel (.app1 F) (ih2 _ rfl)
    | fixed c => exact .const _
  | two F A B _ _ _ _ ih1 ih2 ih3 ih4 => exact .two A B (.app2 F) ih1 ih2 ih3 ih4
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
theorem Putting.ind : {a : Ty} → {ψ : V a → QF V} → Putting ψ → a = .ind
  | _, _, .mk _ => rfl
theorem Putting2.ind : {a b : Ty} → {ψ : V a → V b → QF V} → Putting2 ψ → a = .ind ∧ b = .ind
  | _, _, _, .mk _ => ⟨rfl, rfl⟩
theorem Putting.of {ψ : V .ind → QF V} : Putting ψ → ∃ φ, Put 1 φ ∧ ψ = fun x => φ (x, ())
  | .mk h => ⟨_, h, rfl⟩
theorem Putting2.of {ψ : V .ind → V .ind → QF V} : Putting2 ψ → ∃ φ, Put 2 φ ∧ ψ = fun x y => φ (x, y, ())
  | .mk h => ⟨_, h, rfl⟩
theorem MatricesOnly.withSubstitutions (h : MatricesOnly S) : MatricesOnly (withSubstitutions S) :=
  ⟨h.red, fun hc _ ha ψ k => k.elim (h.one hc ha ψ) fun k => (ha k.2.ind).elim, fun hc _ _ hab ψ k => k.elim (h.two hc hab ψ) fun k => (hab k.2.ind.1 k.2.ind.2).elim⟩
/-- So the systems of the first two readings with these formulas are within the two bounds. -/
theorem matrixContexts_substitutions : MatrixContexts (withSubstitutions (sysMatrices (V := V))) :=
  ⟨matricesOnly_matrices.withSubstitutions, fun _ _ h => h.elim (fun h => h.2.mc rfl .z) fun h => by obtain ⟨φ, k, e⟩ := h.2.of; subst e; exact k.mc,
    fun _ _ h => h.elim (fun h => h.2.mc rfl rfl) fun h => by obtain ⟨φ, k, e⟩ := h.2.of; subst e; exact k.mc⟩
theorem individualContexts_matrixSubstitutions : IndividualContexts (withSubstitutions (sysMatrices (V := V))) :=
  ⟨matricesOnly_matrices.withSubstitutions, fun _ _ h => h.elim (fun h => h.2.mc rfl .z) fun h => by obtain ⟨φ, k, e⟩ := h.2.of; subst e; exact k.mc,
    fun _ _ h => h.elim (fun h => h.2.mc rfl rfl) fun h => by obtain ⟨φ, k, e⟩ := h.2.of; subst e; exact k.mc⟩
theorem firstOrderOnly_matrixStatements : FirstOrderOnly .first (withStatements (sysMatrices (V := V))) := firstOrderOnly_matrices.withStatements
theorem firstOrderOnly_withinStatements (w : Apparent) : FirstOrderOnly .second (withStatements (sysWithin (V := V) w)) := (firstOrderOnly_within w).withStatements
end
end WithoutRed
end PM
