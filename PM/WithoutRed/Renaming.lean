import PM.WithoutRed.Given
/-!
  ✱38·3, ✱38·22 and ✱38·23 for individuals on the third reading (docs/REDUCIBILITY_MAP_RELATIONS.md).

  ♀ stands for any function of two individuals whose values are individuals and which respects identity: x = x′ . ⊃ . x ♀ y = x′ ♀ y, and
  so for y; each of these is to be a theorem (PM/Star38.lean). By ✱37·01 the three propositions need `γ = α ♀,, y` as a predicative function of γ and y, and
  by ✱38·02 that contains `(∃P) : P!(v, x) . ≡ᵥ,ₓ . v = x ♀ y : P!(u, x)`. The relation P! is there an apparent variable which neither γ nor y
  presupposes, so the third reading does not grant the function as it is written. For every ♀ of the kind it is equivalent to one that it grants:

  1. Letters are of the notation, not of the logic. If p is a theorem, so is p with σx for every letter x for an individual, where σ takes on
     every letter as a value (`Renames`; `renames_within` for the system of the third reading).
  2. Let σ make one letter of two and keep the others apart. Then x = x′ . ⊃ . x ♀ y = x′ ♀ y, put into other letters by such a σ, shows that x ♀ y and
     x′ ♀ y are the same letter, or are x and x′, or else some c = d is a theorem for two letters, and then by 1 for any two (`pair_or_one`).
  3. So x ♀ y is x, or is y, or does not depend on x and y, or every two individuals are proved identical (`shape_thm`). In each case a formula without the
     apparent P! does: where x ♀ y is y, `u = y` is given as a function of u and x if and only if `(∃φ) : φ!v . ≡ᵥ . v = y`, and φ! is of
     the type of γ (`val_snd`).
  4. If there are only finitely many letters, there may be no such σ, and then `γ = α ♀,, y` is the sum of the products `y = c . γ = α ♀,, c`, c being each
     letter in turn (`someOf`).

  The theorems are for every system that grants what the third reading does (`Presupposes`) and in which letters may be replaced, if there are endless
  ones (`Relettered`). For the system of the third reading it is enough that the letters are of the kind of 2 or of 4 (`Letters`), and the numbers will
  do (`letters_nat`). That a type is of the one kind or the other is no theorem here: it is so by classical reasoning with the axiom of choice. A system
  that grants more and in which a letter is a name with axioms of its own is not covered. A letter may be replaced where what a system grants it grants
  with other letters (`Carries`); PM/WithoutRed/RenamingMatrices.lean shows this for further systems.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}

/-! ## Other letters for the individuals -/
/-- σx for a letter x for an individual; any other letter is left. -/
def ren1 (σ : V .ind → V .ind) : {a : Ty} → V a → V a
  | .ind, x => σ x
  | .fn1 _ _, x => x
  | .fn2 _ _ _, x => x
/-- p with σx for each letter x for an individual, apparent letters included: (x) . φx becomes (x) . φ′(σx). -/
def ren (σ : V .ind → V .ind) : QF V → QF V
  | .atom P xs => .atom P (xs.map σ)
  | .app1 f x => .app1 f (ren1 σ x)
  | .app2 f x y => .app2 f (ren1 σ x) (ren1 σ y)
  | .neg p => .neg (ren σ p)
  | .or p q => .or (ren σ p) (ren σ q)
  | .all φ => .all fun x => ren σ (φ x)
/-- Every letter is σx for some x. -/
def Onto {X : Type} (σ : X → X) : Prop := ∀ i, ∃ j, σ j = i
/-- What S proves, it proves with other letters for the individuals. -/
def Renames (S : Sys V) : Prop := ∀ σ : V .ind → V .ind, Onto σ → ∀ p, QThm S p → QThm S (ren σ p)
/-- S has neither ✱12·1 nor ✱12·11, and what it grants it grants with σx for x: for every function ψ that it counts as predicative there is another, ψ′, such that
    ψx, if σx is put for each letter x, comes to ψ′(σx). -/
structure Carries (S : Sys V) (σ : V .ind → V .ind) : Prop where
  red : S.red = false
  one : ∀ {a : Ty} {k : Nat} (ψ : V a → QF V), S.style.adm1 k ψ → k = 0 ∧ ∃ ψ' : V a → QF V, S.style.adm1 0 ψ' ∧ ∀ x, QThm S (iff (ren σ (ψ x)) (ψ' (ren1 σ x)))
  two : ∀ {a b : Ty} {k : Nat} (ψ : V a → V b → QF V), S.style.adm2 k ψ →
    k = 0 ∧ ∃ ψ' : V a → V b → QF V, S.style.adm2 0 ψ' ∧ ∀ x y, QThm S (iff (ren σ (ψ x y)) (ψ' (ren1 σ x) (ren1 σ y)))

theorem ren1_onto {σ : V .ind → V .ind} (h : Onto σ) : {a : Ty} → (z : V a) → ∃ w : V a, ren1 σ w = z
  | .ind, z => h z
  | .fn1 _ _, z => ⟨z, rfl⟩
  | .fn2 _ _ _, z => ⟨z, rfl⟩
/-- (x) . B(σx) comes to (x) . Bx. -/
theorem all_onto {σ : V .ind → V .ind} (h : Onto σ) {a : Ty} (B : V a → QF V) : QThm S (iff (.all fun x => B (ren1 σ x)) (.all B)) :=
  qiffI (q10_11_21 fun z => match ren1_onto h z with | ⟨w, e⟩ => e ▸ q10_1 (fun x => B (ren1 σ x)) w) (q10_11_21 fun z => q10_1 B (ren1 σ z))
def Term.ren (σ : V .ind → V .ind) {Γ : List Ty} {a : Ty} : Term V Γ a → Term V Γ a
  | .place i => .place i
  | .var x => .var (ren1 σ x)
def Frm.ren (σ : V .ind → V .ind) : {Γ : List Ty} → Frm V Γ → Frm V Γ
  | _, .atom P xs => .atom P (xs.map (Term.ren σ))
  | _, .app1 f x => .app1 f (x.ren σ)
  | _, .app2 f x y => .app2 f (x.ren σ) (y.ren σ)
  | _, .neg A => .neg (A.ren σ)
  | _, .or A B => .or (A.ren σ) (B.ren σ)
  | _, .all τ A => .all τ (A.ren σ)
def renEnv (σ : V .ind → V .ind) : {Γ : List Ty} → Env V Γ → Env V Γ
  | [], e => e
  | _ :: _, e => (ren1 σ e.1, renEnv σ e.2)
theorem Place.get_ren (σ : V .ind → V .ind) : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → (e : Env V Γ) → i.get (renEnv σ e) = ren1 σ (i.get e)
  | _, _, .z, _ => rfl
  | _, _, .s i, e => i.get_ren σ e.2
theorem Term.get_ren (σ : V .ind → V .ind) {Γ : List Ty} {a : Ty} : (t : Term V Γ a) → (e : Env V Γ) → (t.ren σ).get (renEnv σ e) = ren1 σ (t.get e)
  | .place i, e => i.get_ren σ e
  | .var _, _ => rfl
theorem Term.fn1_ren (σ : V .ind → V .ind) {Γ : List Ty} {a : Ty} {k : Nat} : (t : Term V Γ (.fn1 a k)) → (e : Env V Γ) → t.get (renEnv σ e) = t.get e
  | .place i, e => i.get_ren σ e
  | .var _, _ => rfl
theorem Term.fn2_ren (σ : V .ind → V .ind) {Γ : List Ty} {a b : Ty} {k : Nat} : (t : Term V Γ (.fn2 a b k)) → (e : Env V Γ) → t.get (renEnv σ e) = t.get e
  | .place i, e => i.get_ren σ e
  | .var _, _ => rfl
theorem Term.list_ren (σ : V .ind → V .ind) {Γ : List Ty} (e : Env V Γ) :
    (xs : List (Term V Γ .ind)) → (xs.map (Term.ren σ)).map (·.get (renEnv σ e)) = (xs.map (·.get e)).map σ
  | [] => rfl
  | x :: xs => congr (congrArg List.cons (x.get_ren σ e)) (Term.list_ren σ e xs)
/-- A formula written out, with other letters: the replacing may be done in what is written. -/
theorem Frm.den_ren {σ : V .ind → V .ind} (h : Onto σ) : {Γ : List Ty} → (A : Frm V Γ) → (e : Env V Γ) →
    QThm S (iff (PM.WithoutRed.ren σ (A.den e)) ((A.ren σ).den (renEnv σ e)))
  | _, .atom P xs, e => by
    show QThm S (iff (.atom P ((xs.map fun t => t.get e).map σ)) (.atom P ((xs.map (Term.ren σ)).map fun t => t.get (renEnv σ e))))
    rw [Term.list_ren]; exact iff_refl' _
  | _, .app1 f x, e => by
    show QThm S (iff (.app1 (f.get e) (ren1 σ (x.get e))) (.app1 (f.get (renEnv σ e)) ((x.ren σ).get (renEnv σ e))))
    rw [f.fn1_ren, x.get_ren]; exact iff_refl' _
  | _, .app2 f x y, e => by
    show QThm S (iff (.app2 (f.get e) (ren1 σ (x.get e)) (ren1 σ (y.get e))) (.app2 (f.get (renEnv σ e)) ((x.ren σ).get (renEnv σ e)) ((y.ren σ).get (renEnv σ e))))
    rw [f.fn2_ren, x.get_ren, y.get_ren]; exact iff_refl' _
  | _, .neg A, e => iff_neg' (A.den_ren h e)
  | _, .or A B, e => iff_or' (A.den_ren h e) (B.den_ren h e)
  | _, .all τ A, e => qiffTrans (iff_all' _ _ fun z => A.den_ren h (z, e)) (all_onto h fun z => (A.ren σ).den (z, renEnv σ e))
theorem Term.isPlace_ren (σ : V .ind → V .ind) {Γ : List Ty} {a : Ty} : (t : Term V Γ a) → (t.ren σ).IsPlace = t.IsPlace
  | .place _ => rfl
  | .var _ => rfl
theorem Frm.Ok.ren {P : Ty → Bool} {n : Nat} (σ : V .ind → V .ind) : {Γ : List Ty} → {A : Frm V Γ} → A.Ok P n → (A.ren σ).Ok P n
  | _, .atom _ _, _ => trivial
  | _, .app1 _ x, h => ⟨h.1, h.2.imp (fun h => x.isPlace_ren σ ▸ h) fun h => h⟩
  | _, .app2 _ x y, h => ⟨h.1, h.2.imp (fun h => ⟨x.isPlace_ren σ ▸ h.1, y.isPlace_ren σ ▸ h.2⟩) fun h => h⟩
  | _, .neg A, h => Frm.Ok.ren (A := A) σ h
  | _, .or _ _, h => ⟨h.1.ren σ, h.2.ren σ⟩
  | _, .all _ _, h => ⟨h.1, h.2.ren σ⟩
/-- If S grants with σx for x what it grants, it proves with σx for x what it proves. -/
theorem Carries.thm {σ : V .ind → V .ind} (h : Carries S σ) : ∀ p, QThm S p → QThm S (ren σ p) := fun p hp => by
  induction hp with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _
  | inst φ y => exact .inst (fun x => ren σ (φ x)) y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib (ren σ p) fun x => ren σ (φ x)
  | @compr1 a k hc ψ hψ =>
    obtain ⟨rfl, ψ', hψ', e⟩ := h.one ψ hψ
    have l (B C : V a → QF V) (f : V (Ty.pred1 a)) (x y : V a) : QThm S (imp (iff (B x) (C y)) (imp (fiff C fun y => .app1 f y) (iff (B x) (.app1 f y)))) := byLogic% 1000
    exact QThm.mp (.compr1 (S := S) hc ψ' hψ' : Rep1 S ψ') (q10_11_28 fun f => q10_11_21 fun x => QThm.mp (e x) (l (fun x => ren σ (ψ x)) ψ' f x (ren1 σ x)))
  | @compr2 a b k hc ψ hψ =>
    obtain ⟨rfl, ψ', hψ', e⟩ := h.two ψ hψ
    have l (p : QF V) (C : V a → V b → QF V) (f : V (Ty.pred2 a b)) (x : V a) (y : V b) : QThm S (imp (iff p (C x y))
        (imp (.all fun x => .all fun y => iff (C x y) (.app2 f x y)) (iff p (.app2 f x y)))) := byLogic% 1000
    exact QThm.mp (.compr2 (S := S) hc ψ' hψ' : Rep2 S ψ') (q10_11_28 fun f => q10_11_21 fun x => q10_11_21 fun y => QThm.mp (e x y) (l _ ψ' f (ren1 σ x) (ren1 σ y)))
  | red1 hr => exact Bool.noConfusion (h.red.symm.trans hr)
  | red2 hr => exact Bool.noConfusion (h.red.symm.trans hr)
/-- So it is for the system that grants the formulas of a reading and no more. -/
theorem carries_within (w : Apparent) {σ : V .ind → V .ind} (h : Onto σ) : Carries (sysWithin (V := V) w) σ :=
  ⟨rfl, fun ψ hψ => by obtain ⟨rfl, A, hA, rfl⟩ := hψ; exact ⟨rfl, _, ⟨rfl, A.ren σ, hA.ren σ, rfl⟩, fun x => A.den_ren h (x, ())⟩,
    fun ψ hψ => by obtain ⟨rfl, A, hA, rfl⟩ := hψ; exact ⟨rfl, _, ⟨rfl, A.ren σ, hA.ren σ, rfl⟩, fun x y => A.den_ren h (x, y, ())⟩⟩
theorem renames_within (w : Apparent) : Renames (sysWithin (V := V) w) := fun _ h => (carries_within w h).thm

/-! ## Which functions of two individuals satisfy the condition of ✱38 -/
section
variable {X : Type} [DecidableEq X]
/-- a and b exchanged -/
def swap (a b x : X) : X := if x = a then b else if x = b then a else x
theorem swap_left (a b : X) : swap a b a = b := ite_eq_left rfl
theorem swap_right (a b : X) : swap a b b = a := by
  unfold swap
  by_cases h : b = a
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h, ite_eq_left rfl]
theorem swap_swap (a b x : X) : swap a b (swap a b x) = x := by
  by_cases h : x = a
  · rw [h, swap_left, swap_right]
  · by_cases k : x = b
    · rw [k, swap_right, swap_left]
    · have e : swap a b x = x := by unfold swap; rw [ite_eq_right h, ite_eq_right k]
      rw [e, e]
theorem exists_perm {a b p q : X} (h : a ≠ b) (k : p ≠ q) : ∃ π ρ : X → X, (∀ x, ρ (π x) = x) ∧ (∀ x, π (ρ x) = x) ∧ π a = p ∧ π b = q := by
  refine ⟨fun x => swap (swap a p b) q (swap a p x), fun x => swap a p (swap (swap a p b) q x), fun x => ?_, fun x => ?_, ?_, ?_⟩
  · show swap a p (swap (swap a p b) q (swap (swap a p b) q (swap a p x))) = x
    rw [swap_swap, swap_swap]
  · show swap (swap a p b) q (swap a p (swap a p (swap (swap a p b) q x))) = x
    rw [swap_swap, swap_swap]
  · show swap (swap a p b) q (swap a p a) = p
    rw [swap_left]
    have e : p ≠ swap a p b := fun e => h (by have := congrArg (swap a p) e; rw [swap_swap, swap_right] at this; exact this)
    unfold swap at *
    rw [ite_eq_right e, ite_eq_right k]
  · show swap (swap a p b) q (swap a p b) = q
    exact swap_left _ _
/-- σ puts one letter for a and b, and different letters for different letters otherwise. -/
structure Merge (σ : X → X) (a b : X) : Prop where
  onto : Onto σ
  same : σ a = σ b
  only : ∀ i j, σ i = σ j → i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)
theorem Merge.any {σ : X → X} {p q : X} (h : Merge σ p q) (k : p ≠ q) {a b : X} (l : a ≠ b) : ∃ τ, Merge τ a b := by
  obtain ⟨π, ρ, h1, h2, ha, hb⟩ := exists_perm l k
  refine ⟨fun x => σ (π x), fun i => ?_, ?_, fun i j e => ?_⟩
  · obtain ⟨j, e⟩ := h.onto i
    exact ⟨ρ j, by rw [h2]; exact e⟩
  · show σ (π a) = σ (π b)
    rw [ha, hb]; exact h.same
  · have inj (x y : X) (e : π x = π y) : x = y := by rw [← h1 x, ← h1 y, e]
    exact (h.only _ _ e).imp (inj i j) (Or.imp (fun e => ⟨inj _ _ (e.1.trans ha.symm), inj _ _ (e.2.trans hb.symm)⟩)
      fun e => ⟨inj _ _ (e.1.trans hb.symm), inj _ _ (e.2.trans ha.symm)⟩)
/-- There is a third letter. -/
theorem Merge.third {σ : X → X} {p q : X} (h : Merge σ p q) (k : p ≠ q) : ∃ r, r ≠ p ∧ r ≠ q := by
  have t (t : X) (e : σ p ≠ t) : ∃ r, r ≠ p ∧ r ≠ q := by
    obtain ⟨r, hr⟩ := h.onto t
    exact ⟨r, fun e' => e (e' ▸ hr), fun e' => e (h.same.trans (e' ▸ hr))⟩
  by_cases e : σ p = p
  · exact t q fun e' => k (e.symm.trans e')
  · exact t p e
/-- What the condition says of f, for two arguments: the two values are one, or are the arguments. -/
def Pair (f : X → X) (x x' : X) : Prop := x = x' ∨ f x = f x' ∨ (f x = x ∧ f x' = x') ∨ (f x = x' ∧ f x' = x)
/-- If it is so for any two of the arguments F, three among them, then f is x or is constant, for these arguments. -/
theorem same_or_const {F : List X} {p q r : X} (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ F) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {f : X → X}
    (h : ∀ x ∈ F, ∀ x' ∈ F, Pair f x x') : (∀ x ∈ F, f x = x) ∨ ∀ x ∈ F, f x = f p := by
  have third (x x' : X) : ∃ z ∈ F, z ≠ x ∧ z ≠ x' := by
    by_cases h1 : p = x ∨ p = x'
    · by_cases h2 : q = x ∨ q = x'
      · refine ⟨r, hr, fun e => ?_, fun e => ?_⟩
        · exact h1.elim (fun k => pr (k.trans e.symm)) fun k => h2.elim (fun k' => qr (k'.trans e.symm)) fun k' => pq (k.trans k'.symm)
        · exact h1.elim (fun k => h2.elim (fun k' => pq (k.trans k'.symm)) fun k' => qr (k'.trans e.symm)) fun k => pr (k.trans e.symm)
      · exact ⟨q, hq, fun e => h2 (.inl e), fun e => h2 (.inr e)⟩
    · exact ⟨p, hp, fun e => h1 (.inl e), fun e => h1 (.inr e)⟩
  -- the arguments are not exchanged
  have two (x : X) (hx : x ∈ F) (x' : X) (hx' : x' ∈ F) (n : f x ≠ f x') : f x = x ∧ f x' = x' := by
    refine (h x hx x' hx').elim (fun e => absurd (congrArg f e) n) fun h' => h'.elim (fun e => absurd e n) fun h' => h'.elim id fun ⟨e, e'⟩ => ?_
    obtain ⟨z, hz, zx, zx'⟩ := third x x'
    have ne : x ≠ x' := fun e => n (congrArg f e)
    have h1 : f z = x' := (h x hx z hz).elim (fun e => absurd e.symm zx) fun h => h.elim (fun k => k.symm.trans e) fun h =>
      h.elim (fun k => absurd (k.1.symm.trans e) ne) fun k => absurd (k.1.symm.trans e) zx'
    have h2 : f z = x := (h x' hx' z hz).elim (fun e => absurd e.symm zx') fun h => h.elim (fun k => k.symm.trans e') fun h =>
      h.elim (fun k => absurd (e'.symm.trans k.1) ne) fun k => absurd (k.1.symm.trans e') zx
    exact absurd (h2.symm.trans h1) ne
  by_cases c : f p = p ∧ f q = q
  · refine .inl fun z hz => ?_
    by_cases e : f z = f p
    · by_cases e' : f z = f q
      · exact absurd (c.1.symm.trans (e.symm.trans (e'.trans c.2))) pq
      · exact (two z hz q hq e').1
    · exact (two z hz p hp e).1
  · refine .inr fun z hz => ?_
    by_cases e : f z = f p
    · exact e
    · refine absurd ?_ c
      have ⟨h1, h2⟩ := two z hz p hp e
      refine ⟨h2, ?_⟩
      by_cases e1 : f q = f p
      · by_cases e2 : f q = f z
        · exact absurd (e2.symm.trans e1) e
        · exact (two q hq z hz e2).1
      · exact (two q hq p hp e1).1
/-- x, y, or p ♀ p, whichever ♀ gives for p and q -/
def shape (op : X → X → X) (p q : X) (x y : X) : X := if op p p = p ∧ op q p = q then x else if op p p = p ∧ op p q = q then y else op p p
theorem shape_eq {F : List X} {p q r : X} (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ F) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {op : X → X → X}
    (h1 : ∀ y ∈ F, ∀ x ∈ F, ∀ x' ∈ F, Pair (fun x => op x y) x x') (h2 : ∀ x ∈ F, ∀ y ∈ F, ∀ y' ∈ F, Pair (op x) y y')
    {x y : X} (hx : x ∈ F) (hy : y ∈ F) : op x y = shape op p q x y := by
  have col (y : X) (hy : y ∈ F) := same_or_const hp hq hr pq pr qr (h1 y hy)
  have row (x : X) (hx : x ∈ F) := same_or_const hp hq hr pq pr qr (h2 x hx)
  unfold shape
  by_cases t1 : op p p = p ∧ op q p = q
  · rw [ite_eq_left t1]
    have c : ∀ x ∈ F, op x p = x := (col p hp).elim id fun k => absurd (t1.1.symm.trans ((k q hq).symm.trans t1.2)) pq
    have n (x : X) (hx : x ∈ F) (e : x ≠ p) (y : X) (hy : y ∈ F) : op x y = x :=
      (row x hx).elim (fun k => absurd ((c x hx).symm.trans (k p hp)) e) fun k => (k y hy).trans (c x hx)
    by_cases e : x = p
    · refine (col y hy).elim (fun k => k x hx) fun k => ?_
      exact absurd ((n q hq (fun e => pq e.symm) y hy).symm.trans ((k q hq).trans ((k r hr).symm.trans (n r hr (fun e => pr e.symm) y hy)))) qr
    · exact n x hx e y hy
  · rw [ite_eq_right t1]
    by_cases t2 : op p p = p ∧ op p q = q
    · rw [ite_eq_left t2]
      have c : ∀ y ∈ F, op p y = y := (row p hp).elim id fun k => absurd (t2.1.symm.trans ((k q hq).symm.trans t2.2)) pq
      have n (y : X) (hy : y ∈ F) (e : y ≠ p) (x : X) (hx : x ∈ F) : op x y = y :=
        (col y hy).elim (fun k => absurd ((c y hy).symm.trans (k p hp)) e) fun k => (k x hx).trans (c y hy)
      by_cases e : y = p
      · refine (row x hx).elim (fun k => k y hy) fun k => ?_
        exact absurd ((n q hq (fun e => pq e.symm) x hx).symm.trans ((k q hq).trans ((k r hr).symm.trans (n r hr (fun e => pr e.symm) x hx)))) qr
      · exact n y hy e x hx
    · rw [ite_eq_right t2]
      have c1 : ∀ x ∈ F, op x p = op p p := (col p hp).elim (fun k => absurd ⟨k p hp, k q hq⟩ t1) id
      have c2 : ∀ y ∈ F, op p y = op p p := (row p hp).elim (fun k => absurd ⟨k p hp, k q hq⟩ t2) id
      refine (col y hy).elim (fun k => ?_) fun k => (k x hx).trans (c2 y hy)
      have e : op p p = p := (c2 y hy).symm.trans (k p hp)
      have n (z : X) (hz : z ∈ F) (zp : z ≠ p) (zy : z ≠ y) : False :=
        (row z hz).elim (fun l => zy ((k z hz).symm.trans (l y hy))) fun l => zp ((k z hz).symm.trans ((l y hy).trans ((c1 z hz).trans e)))
      by_cases qy : q = y
      · exact (n r hr (fun e => pr e.symm) fun e => qr (qy.trans e.symm)).elim
      · exact (n q hq (fun e => pq e.symm) qy).elim
end
theorem mem_cons_or {X : Type} {x y : X} {l : List X} : y ∈ x :: l → y = x ∨ y ∈ l
  | .head _ => .inl rfl
  | .tail _ h => .inr h
theorem all_or {X : Type} {P : X → Prop} {O : Prop} (h : ∀ x, P x ∨ O) : (l : List X) → (∀ x ∈ l, P x) ∨ O
  | [] => .inl fun _ h => nomatch h
  | x :: l => (h x).elim (fun h1 => (all_or h l).elim (fun h2 => .inl fun y hy => (mem_cons_or hy).elim (fun e => e ▸ h1) (h2 y)) .inr) .inr

/-- Any two letters for individuals are proved identical. -/
def One (S : Sys V) : Prop := ∀ i j : V .ind, QThm S (ident i j)
section
variable [DecidableEq (V .ind)] (hR : Renames S)
include hR
/-- If c = d is a theorem for one c and another d, it is one for any. -/
theorem one_of {c d : V .ind} (h : c ≠ d) (t : QThm S (ident c d)) : One S := fun i j => by
  by_cases e : i = j
  · exact e ▸ q13_15 i
  · obtain ⟨π, ρ, _, h2, hc, hd⟩ := exists_perm h e
    have t' : QThm S (ident (π c) (π d)) := hR π (fun x => ⟨ρ x, h2 x⟩) _ t
    rw [hc, hd] at t'; exact t'
/-- If `x = x′ . ⊃ . u = v` is a theorem, for one letter and another x′, then u and v are the same letter, or they are x and x′, or all is one. -/
theorem pair_or_one {σ : V .ind → V .ind} {p q : V .ind} (hσ : Merge σ p q) (pq : p ≠ q) {f : V .ind → V .ind}
    (h : ∀ x x', QThm S (imp (ident x x') (ident (f x) (f x')))) (x x' : V .ind) : Pair f x x' ∨ One S := by
  by_cases e : x = x'
  · exact .inl (.inl e)
  by_cases e1 : f x = f x'
  · exact .inl (.inr (.inl e1))
  by_cases e2 : f x = x ∧ f x' = x'
  · exact .inl (.inr (.inr (.inl e2)))
  by_cases e3 : f x = x' ∧ f x' = x
  · exact .inl (.inr (.inr (.inr e3)))
  obtain ⟨τ, m⟩ := hσ.any pq e
  have t : QThm S (imp (ident (τ x) (τ x')) (ident (τ (f x)) (τ (f x')))) := hR τ m.onto _ (h x x')
  have t' : QThm S (ident (τ x) (τ x')) := by rw [← m.same]; exact q13_15 _
  exact .inr (one_of hR (fun e => (m.only _ _ e).elim e1 (·.elim e2 e3)) (QThm.mp t' t))
/-- x ♀ y is x, or is y, or is one individual for all x and y; or all is one. -/
theorem shape_thm {σ : V .ind → V .ind} {p q : V .ind} (hσ : Merge σ p q) (pq : p ≠ q) {op : V .ind → V .ind → V .ind}
    (h1 : ∀ x x' y, QThm S (imp (ident x x') (ident (op x y) (op x' y)))) (h2 : ∀ x y y', QThm S (imp (ident y y') (ident (op x y) (op x y')))) (x y : V .ind) :
    QThm S (ident (op x y) (shape op p q x y)) := by
  obtain ⟨r, rp, rq⟩ := hσ.third pq
  let F := [p, q, r, x, y]
  have c1 := all_or (fun y => all_or (fun x => all_or (fun x' => pair_or_one hR hσ pq (f := fun x => op x y) (fun x x' => h1 x x' y) x x') F) F) F
  have c2 := all_or (fun x => all_or (fun y => all_or (fun y' => pair_or_one hR hσ pq (f := op x) (h2 x) y y') F) F) F
  refine c1.elim (fun c1 => c2.elim (fun c2 => ?_) fun o => o _ _) fun o => o _ _
  have e : op x y = shape op p q x y := shape_eq (F := F) (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) pq (fun e => rp e.symm)
    (fun e => rq e.symm) c1 c2 (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact e ▸ q13_15 (op x y)
end

/-! ## γ = α ♀,, y as a function of γ and y -/
section
open Arg (Sym)
open Exchange (I K)
variable (op : V .ind → V .ind → V .ind)
/-- u has the relation ♀y to x, by ✱38·02 and ✱21·01: `(∃P) : P!(v, z) . ≡ᵥ,ᵤ . v = z ♀ y : P!(u, x)` -/
abbrev Val (y u x : V .ind) : QF V := relHolds u (fun u x => ident u (op x y)) x
variable {op} {α : V (Ty.pred1 .ind)}
theorem ident_put (hS : Low false S) {c d : V .ind} (h : QThm S (ident c d)) (u : V .ind) : QThm S (iff (ident u c) (ident u d)) :=
  have l : QThm S (imp (ident c d) (imp (Laws fun u v => ident u v) (iff (ident u c) (ident u d)))) :=
    have k (E : V .ind → V .ind → QF V) : QThm S (imp (E c d) (imp (Laws E) (iff (E u c) (E u d)))) := byLogic% 10000
    k fun u v => ident u v
  QThm.mp (ident_laws hS) (QThm.mp h l)
/-- If x ♀ y and x ♀′ y are proved identical, the one may be put for the other. -/
theorem rep_put (hS : Low false S) {op' : V .ind → V .ind → V .ind} (h : ∀ x y, QThm S (ident (op x y) (op' x y)))
    (hr : Rep2 S fun (γ : V (Ty.pred1 .ind)) y => Img (Val op' y) γ α) : Rep2 S fun (γ : V (Ty.pred1 .ind)) y => Img (Val op y) γ α :=
  rep2_congr _ _ (fun _ y => iff_all' _ _ fun _ => iff_right_congr (q10_11_281 fun _ => qandIffCongr (iff_refl' _)
    (rel_congr (fun u x => ident_put hS (h x y) u) fun _ => iff_refl' _))) hr
variable (hS : Presupposes .presupposed S)
include hS
/-- where x ♀ y does not depend on y -/
theorem rep_fixed (k : V .ind → V .ind) : Rep2 S fun (γ : V (Ty.pred1 .ind)) (y : V .ind) => Img (Val (fun x _ => k x) y) γ α :=
  let J (u x : V .ind) : QF V := ident u (k x)
  by_given J _ (fun P => rep2_under (fun γ _ => img_same _ (letter P) γ α) (given% hS)) (rep2_under (fun γ _ => img_none _ γ α) (given% hS))
/-- `u = y` is given as a function of u and x if and only if it is as a function of u. -/
theorem val_snd (y u x : V .ind) :
    QThm S (iff (Val (fun _ y => y) y u x) (QF.and (ex fun φ : V (Ty.pred1 .ind) => .all fun v => iff (.app1 φ v) (ident v y)) (ident u y))) :=
  have h1 : QThm S (.all fun P : V (Ty.pred2 .ind .ind) => ex fun φ : V (Ty.pred1 .ind) => .all fun v => iff (.app2 P v x) (.app1 φ v)) :=
    q10_11 fun P => (given% hS : Rep1 S fun v => .app2 P v x)
  have h2 : QThm S (.all fun φ : V (Ty.pred1 .ind) => ex fun P : V (Ty.pred2 .ind .ind) => .all fun v => .all fun x => iff (.app1 φ v) (.app2 P v x)) :=
    q10_11 fun φ => (given% hS : Rep2 S fun v (_x : V .ind) => .app1 φ v)
  have l (E : V .ind → QF V) : QThm S (imp (.all fun P : V (Ty.pred2 .ind .ind) => ex fun φ : V (Ty.pred1 .ind) => .all fun v => iff (.app2 P v x) (.app1 φ v))
      (imp (.all fun φ : V (Ty.pred1 .ind) => ex fun P : V (Ty.pred2 .ind .ind) => .all fun v => .all fun x => iff (.app1 φ v) (.app2 P v x))
        (iff (relHolds u (fun u _ => E u) x) (QF.and (ex fun φ : V (Ty.pred1 .ind) => .all fun v => iff (.app1 φ v) (E v)) (E u))))) := byLogic% 100000
  QThm.mp h2 (QThm.mp h1 (l fun v => ident v y))
/-- where x ♀ y is y -/
theorem rep_snd : Rep2 S fun (γ : V (Ty.pred1 .ind)) (y : V .ind) => Img (Val (fun _ y => y) y) γ α :=
  rep2_congr _ _ (fun _ y => iff_all' _ _ fun u => iff_right_congr (q10_11_281 fun x => qandIffCongr (iff_refl' _) (val_snd hS y u x)))
    (given% hS : Rep2 S fun (γ : V (Ty.pred1 .ind)) (y : V .ind) => .all fun u => iff (.app1 γ u) (ex fun x => QF.and (.app1 α x)
      (QF.and (ex fun φ : V (Ty.pred1 .ind) => .all fun v => iff (.app1 φ v) (ident v y)) (ident u y))))

/-! where all the individuals are named in a list: γ = α ♀,, y is the sum of `y = c . γ = α ♀,, c` for the c of the list -/
/-- `y = c . F(γ, c)` for some c of the list -/
def someOf (F : V (Ty.pred1 .ind) → V .ind → QF V) : List (V .ind) → V (Ty.pred1 .ind) → V .ind → QF V
  | [], _, _ => .neg T
  | c :: l, γ, y => .or (QF.and (ident y c) (F γ c)) (someOf F l γ y)
omit hS in
theorem rep2_neg (hS : Low false S) {a b : Ty} {A : V a → V b → QF V} (hA : Rep2 S A) : Rep2 S fun x y => .neg (A x y) :=
  have l (F : V (Ty.pred2 a b)) : QThm S (imp (ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.neg (.app2 F x y)) (.app2 P x y))
      (imp (.all fun x => .all fun y => iff (A x y) (.app2 F x y)) (ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.neg (A x y)) (.app2 P x y)))) :=
    byLogic% 10000
  QThm.mp hA (QThm.mp (q10_11 fun F => QThm.mp (rep2_built hS _ (.neg (.app2 F))) (l F)) (qiffMp (q10_23 _ _)))
omit hS in
theorem rep2_or (hS : Low false S) {a b : Ty} {A B : V a → V b → QF V} (hA : Rep2 S A) (hB : Rep2 S B) : Rep2 S fun x y => .or (A x y) (B x y) :=
  have l (F G : V (Ty.pred2 a b)) : QThm S (imp (ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.or (.app2 F x y) (.app2 G x y)) (.app2 P x y))
      (imp (.all fun x => .all fun y => iff (A x y) (.app2 F x y)) (imp (.all fun x => .all fun y => iff (B x y) (.app2 G x y))
        (ex fun P : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.or (A x y) (B x y)) (.app2 P x y))))) := byLogic% 10000
  have k (F G : V (Ty.pred2 a b)) := QThm.mp (rep2_built hS _ (.or (.app2 F) (.app2 G))) (l F G)
  have e (F : V (Ty.pred2 a b)) := QThm.mp hB (QThm.mp (q10_11 fun G => QThm.mp (k F G) (QL.t2_04 _ _ _)) (qiffMp (q10_23 _ _)))
  QThm.mp hA (QThm.mp (q10_11 fun F => QThm.mp (e F) (QL.t2_08 _)) (qiffMp (q10_23 _ _)))
theorem rep_someOf {F : V (Ty.pred1 .ind) → V .ind → QF V} (h : ∀ c, Rep2 S fun γ (_ : V .ind) => F γ c) : (l : List (V .ind)) → Rep2 S (someOf F l)
  | [] => rep2_built hS.low _ (.neg T_built2)
  | c :: l => rep2_or hS.low (rep2_neg hS.low (rep2_or hS.low (rep2_neg hS.low (given% hS : Rep2 S fun (_ : V (Ty.pred1 .ind)) y => ident y c))
      (rep2_neg hS.low (h c)))) (rep_someOf h l)
omit hS in
/-- If y = c, then γ = α ♀,, y comes to γ = α ♀,, c, where x ♀ y = x ♀ c follows from y = c. -/
theorem img_put (hS : Low false S) (h : ∀ x y y', QThm S (imp (ident y y') (ident (op x y) (op x y')))) (γ : V (Ty.pred1 .ind)) (y c : V .ind) :
    QThm S (imp (ident y c) (iff (Img (Val op y) γ α) (Img (Val op c) γ α))) :=
  have a (u x : V .ind) : QThm S (imp (ident y c) (iff (ident u (op x y)) (ident u (op x c)))) :=
    have k (E : V .ind → V .ind → QF V) (s t : V .ind) : QThm S (imp (Laws E) (imp (E s t) (iff (E u s) (E u t)))) := byLogic% 10000
    qsyl (h x y c) (QThm.mp (ident_laws hS) (k (fun u v => ident u v) _ _))
  have l (E : QF V) (A B : V .ind → V .ind → QF V) : QThm S (imp (.all fun u => .all fun x => imp E (iff (A u x) (B u x)))
      (imp E (.all fun u => .all fun x => iff (relHolds u A x) (relHolds u B x)))) := byLogic% 100000
  qsyl (QThm.mp (q11_11 a) (l _ _ _)) (img_same (Val op y) (Val op c) γ α)
omit hS in
theorem someOf_iff {F : V (Ty.pred1 .ind) → V .ind → QF V} {γ : V (Ty.pred1 .ind)} {y : V .ind} (h : ∀ c, QThm S (imp (ident y c) (iff (F γ y) (F γ c)))) :
    (l : List (V .ind)) → QThm S (imp (someOf F l γ y) (F γ y)) ∧ (y ∈ l → QThm S (imp (F γ y) (someOf F l γ y)))
  | [] => ⟨QThm.mp T_thm (byLogic% 100 : QThm S (imp T (imp (.neg T) (F γ y)))), fun h => nomatch h⟩
  | c :: l =>
    have ⟨h1, h2⟩ := someOf_iff h l
    have k (e p q r : QF V) : QThm S (imp (imp e (iff p q)) (imp (imp r p) (imp (.or (QF.and e q) r) p))) := byLogic% 1000
    have k1 (e p r : QF V) : QThm S (imp e (imp p (.or (QF.and e p) r))) := byLogic% 1000
    have k2 (e p r : QF V) : QThm S (imp (imp p r) (imp p (.or e r))) := byLogic% 1000
    ⟨QThm.mp h1 (QThm.mp (h c) (k _ _ _ _)), fun m => (mem_cons_or m).elim (fun e => e ▸ QThm.mp (q13_15 y) (k1 _ _ _)) fun m => QThm.mp (h2 m) (k2 _ _ _)⟩
/-- The letters for individuals are all in a list, or there are endless ones: letters can be put for letters so that every letter is put for
    one, a letter for two given ones, and different letters for different ones otherwise; and of two letters it can be said whether they are
    the same. -/
def Letters (X : Type) : Prop := (∃ l : List X, ∀ x, x ∈ l) ∨ (Nonempty (DecidableEq X) ∧ ∃ (σ : X → X) (p q : X), p ≠ q ∧ Merge σ p q)
omit hS in
/-- The numbers will do as letters: n + 1 is replaced by n, and 0 is left. -/
theorem letters_nat : Letters Nat := .inr ⟨⟨inferInstance⟩, Nat.pred, 0, 1, nofun, fun i => ⟨i + 1, rfl⟩, rfl, fun
  | 0, 0, _ => .inl rfl
  | 0, 1, _ => .inr (.inl ⟨rfl, rfl⟩)
  | 1, 0, _ => .inr (.inr ⟨rfl, rfl⟩)
  | 0, _ + 2, e => nomatch e
  | _ + 2, 0, e => nomatch e
  | _ + 1, _ + 1, e => .inl (congrArg Nat.succ e)⟩
/-- The letters for individuals are all in a list, or they are endless, as `Letters` has it, and S proves with other letters what it proves. -/
def Relettered (S : Sys V) : Prop :=
  (∃ l : List (V .ind), ∀ x, x ∈ l) ∨ (Renames S ∧ Nonempty (DecidableEq (V .ind)) ∧ ∃ (σ : V .ind → V .ind) (p q : V .ind), p ≠ q ∧ Merge σ p q)
/-- `Carries S σ` for every σ that takes on each letter as a value, if there are three letters and it can be said of two whether they are the same -/
def CarriesAll (S : Sys V) : Prop :=
  DecidableEq (V .ind) → ∀ p q r : V .ind, p ≠ q → p ≠ r → q ≠ r → ∀ σ : V .ind → V .ind, Onto σ → Carries S σ
omit hS in
theorem CarriesAll.relettered (h : CarriesAll S) (hV : Letters (V .ind)) : Relettered S := by
  rcases hV with l | ⟨⟨i⟩, σ, p, q, pq, hσ⟩
  · exact .inl l
  · obtain ⟨r, rp, rq⟩ := hσ.third pq
    exact .inr ⟨fun σ' h' => (h i p q r pq (fun e => rp e.symm) (fun e => rq e.symm) σ' h').thm, ⟨i⟩, σ, p, q, pq, hσ⟩
omit hS in
theorem carriesAll_within (w : Apparent) : CarriesAll (sysWithin (V := V) w) := fun _ _ _ _ _ _ _ _ h => carries_within w h
variable (hV : Relettered S) (h1 : ∀ x x' y, QThm S (imp (ident x x') (ident (op x y) (op x' y))))
  (h2 : ∀ x y y', QThm S (imp (ident y y') (ident (op x y) (op x y'))))
include hV h1 h2
/-- `γ = α ♀,, y` is given as a function of γ and y. -/
theorem rep_opImg : Rep2 S fun (γ : V (Ty.pred1 .ind)) y => Img (Val op y) γ α := by
  rcases hV with ⟨l, hl⟩ | ⟨hR, ⟨_⟩, σ, p, q, pq, hσ⟩
  · exact rep2_congr _ _ (fun γ y => have h := someOf_iff (F := fun γ c => Img (Val op c) γ α) (γ := γ) (img_put hS.low h2 γ y) l
      qiffI (h.2 (hl y)) h.1) (rep_someOf hS (fun c => rep_fixed hS fun x => op x c) l)
  · have h (x y : V .ind) : QThm S (ident (op x y) (shape op p q x y)) := shape_thm hR hσ pq h1 h2 x y
    unfold shape at h
    by_cases t1 : op p p = p ∧ op q p = q
    · exact rep_put hS.low (fun x y => (ite_eq_left t1 ▸ h x y :)) (rep_fixed hS fun x => x)
    · have h x y := (ite_eq_right t1 ▸ h x y :)
      by_cases t2 : op p p = p ∧ op p q = q
      · exact rep_put hS.low (fun x y => (ite_eq_left t2 ▸ h x y :)) (rep_snd hS)
      · exact rep_put hS.low (fun x y => (ite_eq_right t2 ▸ h x y :)) (rep_fixed hS fun _ => op p p)
end

/-! ## The propositions -/
section
open Arg (Sym)
open Exchange (I K)
/-- `[(ιγ)(Φγ)] . G(ιγ)(Φγ)` under a hypothesis H, where Φγ says that the members of γ are the u for which p(u), and there is such a class -/
theorem descCls_of (hS : Low false S) {p : V .ind → QF V} (hr : Rep1 S p) {H : QF V} (Φ G : (V .ind → QF V) → QF V)
    (hΦ : ∀ χ : V (Ty.pred1 .ind), QThm S (iff (Φ (pf χ)) (.all fun u => iff (.app1 χ u) (p u))))
    (hG : ∀ θ : V (Ty.pred1 .ind), QThm S (imp (.all fun u => iff (p u) (.app1 θ u)) (imp H (G (pf θ))))) :
    QThm S (imp H (ex fun θ : V (Ty.pred1 .ind) => QF.and (.all fun χ => iff (Φ (pf χ)) (clsEq (pf χ) (pf θ))) (G (pf θ)))) :=
  have k (a e : QF V) (c t : V .ind → QF V) : QThm S (imp (iff a (.all fun u => iff (c u) (p u))) (imp (iff e (.all fun u => iff (c u) (t u)))
      (imp (.all fun u => iff (p u) (t u)) (iff a e)))) := byLogic% 10000
  have l (A B C : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun θ => imp (A θ) (B θ)) (imp (.all fun θ => imp (A θ) (imp H (C θ)))
      (imp (ex A) (imp H (ex fun θ => QF.and (B θ) (C θ)))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q10_11 hG) (QThm.mp (q10_11 fun θ => q10_11_21 fun χ =>
    QThm.mp (clsEq_rep hS (pf χ) (pf θ) (rep1_var χ)) (QThm.mp (hΦ χ) (k _ _ _ _))) (l _ _ _)))
/-- What the three are proved from: S grants what the third reading does, and the letters for individuals are all in a list, or S proves with other letters what it proves. -/
structure Lettered (S : Sys V) : Prop where
  grants : Presupposes .presupposed S
  letters : Relettered S
theorem lettered_within (V : Ty → Type) (hV : Letters (V .ind)) : Lettered (sysWithin (V := V) .presupposed) := ⟨presupposes_within _, (carriesAll_within _).relettered hV⟩
variable (hS : Lettered S) (op : Sym V I → Sym V I → Sym V I) (h : Double S op)
include hS h
/-- ✱38·3 `α♀,,‘‘β = γ̂{(∃y) . y ∈ β . γ = α ♀,, y} = γ̂{(∃y) . y ∈ β . γ = ♀y‘‘α}` for individuals -/
theorem pred_38_3 (α β : V (Ty.pred1 .ind)) : QThm S (QF.and
      (symEq (symImg (opLeft (opImg op) (Arg.app K α)) (Arg.app K β)) fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
      (symEq (k := .cls K) (fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
        fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (symImg (opRight op y) (Arg.app K α))))) :=
  given_38_3 hS.grants op α β (rep2_congr _ _ (fun γ y => eps_iff (N := Val op y) (fun _ _ => iff_refl' _) hS.grants.low γ α) (rep_opImg hS.grants hS.letters h.2.1 h.2.2))
/-- ✱38·22 `α♀,,‘y = ♀,,y‘α = α ♀,, y` for individuals -/
theorem pred_38_22 (α : V (Ty.pred1 .ind)) (y : Sym V I) : QThm S (QF.and
      (symDesc (symFn (opLeft (opImg op) (Arg.app K α)) y) fun β => symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun γ => symEq β γ)
      (symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun β => symEq β (opImg op (Arg.app K α) y))) :=
  let J (u x : V .ind) : QF V := ident u (op x y)
  let W (γ : V .ind → QF V) (y : V .ind) : QF V := clsEq γ (symImg (k := I) (l := I) (opRight op y) (pf α))
  let p (u : V .ind) : QF V := ex fun x => QF.and (.app1 α x) (relHolds u J x)
  have hN (u x : V .ind) : QThm S (iff (relHolds u J x) (relHolds u J x)) := iff_refl' _
  have e (γ : V (Ty.pred1 .ind)) (y : V .ind) : QThm S (iff (W (pf γ) y) (Img (Val op y) γ α)) := eps_iff (fun _ _ => iff_refl' _) hS.grants.low γ α
  have hr : Rep1 S p := by_given J _ (fun P => rep1_under (fun u => ex_under _ _ _ fun x =>
      (byLogic% 1000 : QThm S (imp (.all fun u => .all fun x => iff (relHolds u J x) (.app2 P u x)) (iff (relHolds u J x) (.app2 P u x))))) (given% hS.grants))
    (rep1_under (fun u => ex_under _ _ (fun _ => .neg T) fun x => QThm.mp T_thm (byLogic% 1000 : QThm S (imp T
      (imp (.all fun u => .all fun x => .neg (relHolds u J x)) (iff (relHolds u J x) (.neg T))))))
      (rep1_congr _ (fun _ => .neg T) (fun _ => QThm.mp T_thm (byLogic% 1000)) (rep1_built hS.grants.low _ (.neg T_built))))
  have hL (χ : V (Ty.pred1 .ind)) : QThm S (iff (relCIHolds (pf χ) W y) (.all fun u => iff (.app1 χ u) (p u))) :=
    qiffTrans (holdsCI (fun y θ χ => ext_of (e θ y) (e χ y) (ext_imgL _ α θ χ)) (rep2_congr _ _ e (rep_opImg hS.grants hS.letters h.2.1 h.2.2)) χ y) (e χ y)
  have hR' (χ : V (Ty.pred1 .ind)) : QThm S (iff (relCCHolds (pf χ) J₍∈₎ (pf α)) (.all fun u => iff (.app1 χ u) (p u))) :=
    holds_eps hN hS.grants.low (rep_img_any J hS.grants) χ α
  have eq (θ χ : V (Ty.pred1 .ind)) := clsEq_rep hS.grants.low (pf θ) (pf χ) (rep1_var θ)
  have f1 (a : QF V) (s t : V .ind → QF V) : QThm S (imp (iff a (.all fun u => iff (s u) (t u))) (imp (.all fun u => iff (p u) (t u)) (imp (.all fun u => iff (p u) (s u)) a))) :=
    byLogic% 10000
  have f2 (a : QF V) (s : V .ind → QF V) : QThm S (imp (iff a (.all fun u => iff (s u) (p u))) (imp (.all fun u => iff (p u) (s u)) (imp T a))) := byLogic% 10000
  qandI (QThm.mp T_thm (descCls_of hS.grants.low hr _ (fun β => symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun γ => symEq β γ) hL fun θ =>
      qsyl (descCls_of hS.grants.low hr _ (fun γ => clsEq (pf θ) γ) hR' fun χ => QThm.mp (eq θ χ) (f1 _ _ _)) (QL.t2_02 _ _)))
    (QThm.mp T_thm (descCls_of hS.grants.low hr _ (fun β => W β y) hR' fun θ => QThm.mp (e θ y) (f2 _ _)))
/-- ✱38·23 `E!α♀,,‘y . E!♀,,y‘α` for individuals -/
theorem pred_38_23 (α : V (Ty.pred1 .ind)) (y : Sym V I) :
    QThm S (QF.and (symE (symFn (opLeft (opImg op) (Arg.app K α)) y)) (symE (symFn (opRight (opImg op) y) (Arg.app K α)))) :=
  QThm.mp (pred_38_22 hS op h α y) (QThm.mp (qandI (Kind.descE _) (Kind.descE _)) (QL.t3_47 _ _ _ _))
end
end WithoutRed
end PM
