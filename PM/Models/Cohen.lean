import PM.Pred.Styles
/-!
  A model with more than two truth values that sees orders and validates comprehension without ✱12·1 in
  each of the four styles (claim B11 of docs/PM_CLAIMS.md; acceptance test F4 of docs/TYPES_DESIGN.md).

  `QStruct`s, the two-valued structures evaluated at their own variables, cannot separate, in each of the
  four styles, the system with comprehension from the system with ✱12·1 (PM/Models/OwnVariables.lean): a
  formula with a hole may tell values apart, so soundness of comprehension rules out the omission of any
  Boolean function on a type's values by the predicative functions of that type.
  This model has more than two truth values: they are the regular sets of Cohen's forcing conditions.
  - A condition is a finite list of Booleans; `Ext t s` when t extends s. A truth value (`TV`) is a set of
    conditions closed under extension and regular: a condition is in it if none of its extensions has all
    of its own extensions outside it. Negation, conjunction and the universal quantifier are those of
    forcing; a formula is valid when every condition is in its truth value. The soundness proof uses only
    the laws of these operations that it needs, each proved here without an axiom.
  - The individuals are the natural numbers. A function of order 1 (a predicative function of
    individuals, of one or two arguments) takes crisp values: truth values that do not depend on the
    condition (`CTV`). Every other function takes any truth value (`Val`, `den`).
  - Every formula that passes the order check `Lvl` at order 1 has a crisp truth value
    (`crisp_of_lvl`), whatever Lean function it is built from. So comprehension, which each of the four
    styles of PM/Pred/ grants only for formulas passing `Lvl` at the order of the function type
    (`adm1_lvl`, `adm2_lvl`), has a witness at every type, and the system with comprehension and without
    ✱12·1, ✱12·11 of each of those styles is sound (`sound`).
  - The generic function `generic`, of type `fn1 .ind 1` (a second-order function of individuals), is true
    of n at the conditions whose n-th entry is `true`. No crisp function agrees with it at every n,
    since no condition decides every entry, so ✱12·1 for it is not valid (`not_valid_red1_generic`).
  Hence `not_qthm_12_1_nonpred_without_red`: ✱12·1 for a second-order function variable of individuals is
  not a theorem of a system without ✱12·1, ✱12·11, with or without comprehension, in each of the four
  styles, as a schema uniform in the variable family and the function. The individuals are infinitely
  many because the argument uses, for each condition, an entry that the condition has not decided.
-/
namespace PM
namespace Cohen
open QF

/-! ## Conditions

  `List.append_assoc` and `List.append_nil` of Lean core use `propext`, so their two instances used here
  are proved again, by `rfl` and `congrArg`. -/

private theorem append_nil' : ∀ s : List Bool, s ++ [] = s
  | [] => rfl
  | b :: s => congrArg (b :: ·) (append_nil' s)

private theorem append_assoc' : ∀ s u v : List Bool, s ++ u ++ v = s ++ (u ++ v)
  | [], _, _ => rfl
  | b :: s, u, v => congrArg (b :: ·) (append_assoc' s u v)

/-- `Ext t s`: the condition t extends the condition s (s is an initial segment of t). -/
def Ext (t s : List Bool) : Prop := ∃ u, t = s ++ u

theorem Ext.refl (s : List Bool) : Ext s s := ⟨[], (append_nil' s).symm⟩

theorem Ext.app (s u : List Bool) : Ext (s ++ u) s := ⟨u, rfl⟩

theorem Ext.trans {r t s : List Bool} (h1 : Ext t s) (h2 : Ext r t) : Ext r s :=
  match h1, h2 with
  | ⟨u, hu⟩, ⟨v, hv⟩ => ⟨u ++ v, hv.trans ((congrArg (· ++ v) hu).trans (append_assoc' s u v))⟩

/-! ## Truth values -/

-- No injectivity lemmas are generated for `TV`: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- A truth value: a set of conditions closed under extension and regular. -/
structure TV where
  val : List Bool → Prop
  mono : ∀ {s t : List Bool}, Ext t s → val s → val t
  reg : ∀ {s : List Bool}, (∀ t, Ext t s → ¬ ∀ r, Ext r t → ¬ val r) → val s

namespace TV

/-- Falsehood: no condition. -/
def bot : TV where
  val _ := False
  mono _ h := h
  reg h := h _ (Ext.refl _) fun _ _ h => h

/-- Negation: the conditions no extension of which is in x. -/
def neg (x : TV) : TV where
  val s := ∀ t, Ext t s → ¬ x.val t
  mono hst h r hr := h r (hst.trans hr)
  reg h t ht hx := h t ht fun r hr hn => hn r (Ext.refl r) (x.mono hr hx)

/-- Conjunction: the common conditions. -/
def and (x y : TV) : TV where
  val s := x.val s ∧ y.val s
  mono h hs := ⟨x.mono h hs.1, y.mono h hs.2⟩
  reg h := ⟨x.reg fun t ht hn => h t ht fun r hr hxy => hn r hr hxy.1,
            y.reg fun t ht hn => h t ht fun r hr hxy => hn r hr hxy.2⟩

/-- Disjunction, from negation and conjunction. -/
def or (x y : TV) : TV := (x.neg.and y.neg).neg

/-- The universal quantifier: the conditions in every truth value of the family. -/
def all {α : Type} (f : α → TV) : TV where
  val s := ∀ d, (f d).val s
  mono h hs d := (f d).mono h (hs d)
  reg h d := (f d).reg fun t ht hn => h t ht fun r hr hf => hn r hr (hf d)

/-- Valid: every condition is in it. -/
def Valid (x : TV) : Prop := ∀ s, x.val s

/-- Crisp: it does not depend on the condition. -/
def Crisp (x : TV) : Prop := ∀ s t, x.val s → x.val t

theorem negneg_elim {x : TV} {s : List Bool} (h : x.neg.neg.val s) : x.val s := x.reg h

theorem negneg_intro {x : TV} {s : List Bool} (h : x.val s) : x.neg.neg.val s :=
  fun t ht hn => hn t (Ext.refl t) (x.mono ht h)

/-- Implication (`x.neg.or y`, ✱1·01) holds at s when every extension of s in x is in y. -/
theorem imp_intro {x y : TV} {s : List Bool} (h : ∀ t, Ext t s → x.val t → y.val t) :
    (x.neg.or y).val s :=
  fun t ht hxy => hxy.2 t (Ext.refl t) (h t ht (negneg_elim hxy.1))

theorem imp_elim {x y : TV} {s : List Bool} (h : (x.neg.or y).val s) {t : List Bool} (ht : Ext t s)
    (hx : x.val t) : y.val t :=
  y.reg fun t' ht' hny => h t' (ht.trans ht') ⟨negneg_intro (x.mono ht' hx), hny⟩

theorem valid_imp {x y : TV} (h : ∀ s, x.val s → y.val s) : (x.neg.or y).Valid :=
  fun _ => imp_intro fun t _ hx => h t hx

theorem valid_mp {x y : TV} (hx : x.Valid) (h : (x.neg.or y).Valid) : y.Valid :=
  fun s => imp_elim (h s) (Ext.refl s) (hx s)

theorem valid_all {α : Type} {f : α → TV} (h : ∀ d, (f d).Valid) : (all f).Valid := fun s d => h d s

/-- An existential (✱10·01) with a valid instance is valid. -/
theorem valid_ex {α : Type} {f : α → TV} (d : α) (h : (f d).Valid) : (all fun x => (f x).neg).neg.Valid :=
  fun _ t _ hall => hall d t (Ext.refl t) (h t)

/-- `x ≡ y` (✱4·01 with ✱3·01) is valid when x and y hold at the same conditions. -/
theorem valid_iff {x y : TV} (h : ∀ s, x.val s ↔ y.val s) :
    (((x.neg.or y).neg.neg.and (y.neg.or x).neg.neg).neg).neg.Valid :=
  fun _ => negneg_intro ⟨negneg_intro (imp_intro fun t _ hx => (h t).mp hx),
    negneg_intro (imp_intro fun t _ hy => (h t).mpr hy)⟩

/-- The two halves of `x ≡ y` at a condition. -/
theorem iff_elim {x y : TV} {s : List Bool}
    (h : (((x.neg.or y).neg.neg.and (y.neg.or x).neg.neg).neg).neg.val s) :
    (x.neg.or y).val s ∧ (y.neg.or x).val s :=
  have h' := negneg_elim h
  ⟨negneg_elim h'.1, negneg_elim h'.2⟩

/-! The primitive propositions of ✱1, as inclusions of truth values. -/

theorem ax_taut {p : TV} {s : List Bool} (h : (p.or p).val s) : p.val s :=
  p.reg fun t ht hn => h t ht ⟨hn, hn⟩

theorem ax_add {p q : TV} {s : List Bool} (h : q.val s) : (p.or q).val s :=
  fun t ht hpq => hpq.2 t (Ext.refl t) (q.mono ht h)

theorem ax_perm {p q : TV} {s : List Bool} (h : (p.or q).val s) : (q.or p).val s :=
  fun t ht hqp => h t ht ⟨hqp.2, hqp.1⟩

theorem ax_assoc {p q r : TV} {s : List Bool} (h : (p.or (q.or r)).val s) : (q.or (p.or r)).val s :=
  fun t ht hqpr =>
    have hpr := negneg_elim hqpr.2
    h t ht ⟨hpr.1, negneg_intro ⟨hqpr.1, hpr.2⟩⟩

theorem ax_sum {p q r : TV} {s : List Bool} (h : (q.neg.or r).val s) :
    ((p.or q).neg.or (p.or r)).val s :=
  imp_intro fun _ ht hpq t' ht' hpr =>
    hpq t' ht' ⟨hpr.1, fun r' hr' hq => hpr.2 r' hr' (imp_elim h (ht.trans (ht'.trans hr')) hq)⟩

theorem ax_distrib {α : Type} {p : TV} {f : α → TV} {s : List Bool} (h : (all fun d => p.or (f d)).val s) :
    (p.or (all f)).val s :=
  fun t ht hpa => hpa.2 t (Ext.refl t) fun d =>
    (f d).reg fun t' ht' hn => h d t' (ht.trans ht') ⟨p.neg.mono ht' hpa.1, hn⟩

/-! Crisp truth values are closed under the connectives and the quantifier. -/

theorem crisp_bot : bot.Crisp := fun _ _ h => h

theorem crisp_neg {x : TV} (hx : x.Crisp) : x.neg.Crisp :=
  fun s _ h r _ hr => h s (Ext.refl s) (hx r s hr)

theorem crisp_and {x y : TV} (hx : x.Crisp) (hy : y.Crisp) : (x.and y).Crisp :=
  fun s t h => ⟨hx s t h.1, hy s t h.2⟩

theorem crisp_or {x y : TV} (hx : x.Crisp) (hy : y.Crisp) : (x.or y).Crisp :=
  crisp_neg (crisp_and (crisp_neg hx) (crisp_neg hy))

theorem crisp_all {α : Type} {f : α → TV} (hf : ∀ d, (f d).Crisp) : (all f).Crisp :=
  fun s t h d => hf d s t (h d)

end TV

/-! ## The structure -/

/-- Crisp truth values: the values of functions of order 1. -/
def CTV : Type := {x : TV // x.Crisp}

/-- The values of a function: crisp truth values if its order is at most 1, else any truth value. -/
def Val : Bool → Type
  | true => CTV
  | false => TV

/-- The truth value of a function value. -/
def Val.tv : {b : Bool} → Val b → TV
  | true, v => Subtype.val (p := TV.Crisp) v
  | false, v => v

/-- A function value from a truth value that is crisp if the order is at most 1. -/
def Val.mk : (b : Bool) → (v : TV) → (b = true → v.Crisp) → Val b
  | true, v, h => (⟨v, h rfl⟩ : CTV)
  | false, v, _ => v

theorem Val.tv_mk : ∀ (b : Bool) (v : TV) (h : b = true → v.Crisp) (s : List Bool),
    (Val.mk b v h).tv.val s ↔ v.val s
  | true, _, _, _ => Iff.rfl
  | false, _, _, _ => Iff.rfl

theorem Val.crisp : ∀ {b : Bool} (v : Val b), b = true → v.tv.Crisp
  | true, v, _ => (v : CTV).2
  | false, _, h => nomatch h

/-- `low τ`: the order of τ is at most 1 (individuals and the predicative functions of individuals). -/
@[reducible] def low (τ : Ty) : Bool := Nat.ble τ.ord 1

/-- The values of each type: the natural numbers for individuals; for functions, every map to `Val`. -/
def den : Ty → Type
  | .ind => Nat
  | .fn1 a k => den a → Val (low (.fn1 a k))
  | .fn2 a b k => den a → den b → Val (low (.fn2 a b k))

/-- The truth value of a formula whose real variables are values of the structure. Every letter is
    false. -/
def eval : QF den → TV
  | .atom _ _ => TV.bot
  | @QF.app1 _ a k f x => Val.tv (b := low (.fn1 a k)) (f x)
  | @QF.app2 _ a b k f x y => Val.tv (b := low (.fn2 a b k)) (f x y)
  | .neg p => (eval p).neg
  | .or p q => (eval p).or (eval q)
  | @QF.all _ τ φ => TV.all fun d : den τ => eval (φ d)

/-- A formula that passes the order check at order 1 has a crisp truth value, whatever Lean function it
    is built from: its function variables are of order 1 and its apparent variables individuals. -/
theorem crisp_of_lvl {p : QF den} {n : Nat} (h : Lvl p n) (hn : n ≤ 1) : (eval p).Crisp := by
  induction h with
  | atom _ => exact TV.crisp_bot
  | @app1 a k n f x hle => exact Val.crisp (f x) (Nat.ble_eq_true_of_le (Nat.le_trans hle hn))
  | @app2 a b k n f x y hle => exact Val.crisp (f x y) (Nat.ble_eq_true_of_le (Nat.le_trans hle hn))
  | neg _ ih => exact TV.crisp_neg (ih hn)
  | or _ _ ih1 ih2 => exact TV.crisp_or (ih1 hn) (ih2 hn)
  | all _ _ ih => exact TV.crisp_all fun y => ih y hn

/-- Soundness of every system without ✱12·1, ✱12·11 whose style admits, at a type of functions, only
    formulas that pass the order check at the order of that type (each of the four styles of PM/Pred/:
    `adm1_lvl`, `adm2_lvl`), with or without comprehension, at the structure's own variables. -/
theorem sound {S : Sys den} (hr : S.red = false)
    (h1 : ∀ {a : Ty} {k : Nat} (ψ : den a → QF den), S.style.adm1 k ψ → ∀ x, Lvl (ψ x) (Ty.fn1 a k).ord)
    (h2 : ∀ {a b : Ty} {k : Nat} (ψ : den a → den b → QF den), S.style.adm2 k ψ →
      ∀ x y, Lvl (ψ x y) (Ty.fn2 a b k).ord)
    {p : QF den} (h : QThm S p) : (eval p).Valid := by
  induction h with
  | mp _ _ ih1 ih2 => exact TV.valid_mp ih1 ih2
  | taut p => exact TV.valid_imp fun _ h => TV.ax_taut h
  | add p q => exact TV.valid_imp fun _ h => TV.ax_add h
  | perm p q => exact TV.valid_imp fun _ h => TV.ax_perm h
  | assoc p q r => exact TV.valid_imp fun _ h => TV.ax_assoc h
  | sum p q r => exact TV.valid_imp fun _ h => TV.ax_sum h
  | inst φ y => exact TV.valid_imp fun _ h => h y
  | gen _ ih => exact TV.valid_all ih
  | distrib p φ => exact TV.valid_imp fun _ h => TV.ax_distrib h
  | @compr1 a k _ ψ hψ =>
    exact TV.valid_ex (f := fun f : den (.fn1 a k) => eval (fiff ψ fun x => .app1 f x))
      (fun x => Val.mk _ (eval (ψ x)) fun hb => crisp_of_lvl (h1 ψ hψ x) (Nat.le_of_ble_eq_true hb))
      (TV.valid_all fun x => TV.valid_iff fun s => (Val.tv_mk _ _ _ s).symm)
  | @compr2 a b k _ ψ hψ =>
    exact TV.valid_ex (f := fun f : den (.fn2 a b k) =>
        eval (.all fun x => .all fun y => QF.iff (ψ x y) (.app2 f x y)))
      (fun x y => Val.mk _ (eval (ψ x y)) fun hb => crisp_of_lvl (h2 ψ hψ x y) (Nat.le_of_ble_eq_true hb))
      (TV.valid_all fun x => TV.valid_all fun y => TV.valid_iff fun s => (Val.tv_mk _ _ _ s).symm)
  | red1 hS => rw [hr] at hS; cases hS
  | red2 hS => rw [hr] at hS; cases hS

/-! ## The generic function -/

/-- The n-th entry of a condition, if it has one. -/
def bit : List Bool → Nat → Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: s, n + 1 => bit s n

theorem bit_append : ∀ (s u : List Bool) (n : Nat) (b : Bool), bit s n = some b → bit (s ++ u) n = some b
  | [], _, _, _, h => nomatch h
  | _ :: _, _, 0, _, h => h
  | _ :: s, u, n + 1, b, h => bit_append s u n b h

theorem bit_ext {s t : List Bool} {n : Nat} {b : Bool} (h : Ext t s) (hb : bit s n = some b) :
    bit t n = some b :=
  match h with
  | ⟨u, hu⟩ => hu ▸ bit_append s u n b hb

theorem bit_length : ∀ (s : List Bool) (b : Bool), bit (s ++ [b]) s.length = some b
  | [], _ => rfl
  | _ :: s, b => bit_length s b

/-- n entries `false`, then b. -/
def pad : Nat → Bool → List Bool
  | 0, b => [b]
  | n + 1, b => false :: pad n b

theorem bit_pad : ∀ (n : Nat) (b : Bool), bit (pad n b) n = some b
  | 0, _ => rfl
  | n + 1, b => bit_pad n b

theorem bit_none : ∀ (s : List Bool) (n : Nat) (b : Bool), bit s n = none → ∃ u, bit (s ++ u) n = some b
  | [], n, b, _ => ⟨pad n b, bit_pad n b⟩
  | _ :: _, 0, _, h => nomatch h
  | _ :: s, n + 1, b, h => bit_none s n b h

/-- The truth value "the n-th entry is `true`". -/
def gen (n : Nat) : TV where
  val s := bit s n = some true
  mono h hs := bit_ext h hs
  reg {s} h := match hb : bit s n with
    | some true => rfl
    | some false => (h s (Ext.refl s) fun _ hr hrt => nomatch (bit_ext hr hb).symm.trans hrt).elim
    | none =>
      match bit_none s n false hb with
      | ⟨u, hu⟩ => (h (s ++ u) (Ext.app s u) fun _ hr hrt => nomatch (bit_ext hr hu).symm.trans hrt).elim

/-- The generic second-order function of individuals: n ↦ "the n-th entry is `true`". -/
def generic : den (.fn1 .ind 1) := fun n => gen n

/-- ✱12·1 for `generic` is not valid: a predicative function of individuals has crisp values, so it
    cannot agree with `generic` at the entry a condition has not yet decided. -/
theorem not_valid_red1_generic :
    ¬ (eval (ex (τ := Ty.pred1 .ind) fun f =>
      fiff (fun x => .app1 (V := den) (a := .ind) (k := 1) generic x) fun x => .app1 f x)).Valid := by
  intro hv
  refine hv [] [] (Ext.refl []) fun f r _ hr => ?_
  have ⟨h1, h2⟩ := TV.iff_elim (hr r.length)
  have hq := TV.imp_elim h1 (Ext.app r [true]) (bit_length r true)
  have hq' := Val.crisp (b := true) (f r.length) rfl _ (r ++ [false]) hq
  exact nomatch (bit_length r false).symm.trans (TV.imp_elim h2 (Ext.app r [false]) hq')

end Cohen

/-- The p. 54 order check implies the p. 55 one. -/
theorem LvlArg.toLvl {V : Ty → Type} {p : QF V} {n : Nat} (h : LvlArg p n) : Lvl p n := by
  induction h with
  | atom h => exact .atom h
  | app1 h => exact .app1 (Nat.le_of_lt h)
  | app2 h => exact .app2 (Nat.le_of_lt h)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all h ih

/-- Each of the four styles admits at a type of functions of one argument only formulas that pass the
    order check at the order of that type. -/
theorem adm1_lvl {V : Ty → Type} (P : PredReading) (R : RealReading) {a : Ty} {k : Nat}
    (ψ : V a → QF V) (h : (Style.of P R).adm1 k ψ) (x : V a) : Lvl (ψ x) (Ty.fn1 a k).ord := by
  cases P <;> cases R
  · exact (h x).1
  · exact (h x).1.toLvl
  · exact h x
  · exact (h x).toLvl

/-- The same for functions of two arguments. -/
theorem adm2_lvl {V : Ty → Type} (P : PredReading) (R : RealReading) {a b : Ty} {k : Nat}
    (ψ : V a → V b → QF V) (h : (Style.of P R).adm2 k ψ) (x : V a) (y : V b) :
    Lvl (ψ x y) (Ty.fn2 a b k).ord := by
  cases P <;> cases R
  · exact (h x y).1
  · exact (h x y).1.toLvl
  · exact h x y
  · exact (h x y).toLvl

open QF in
/-- ✱12·1 `⊢ : (∃f) : φx . ≡ₓ . f!x` Pp (p. 174), for φx̂ a second-order function of individuals g (type
    `fn1 .ind 1`): `(∃f) : g x . ≡ₓ . f!x` is not a theorem of a system without ✱12·1, ✱12·11, with
    comprehension (the predicative fragment, `Sys.predicative`: `c = true`) or without it (`Sys.base`:
    `c = false`), in each of the four styles of PM/Pred/, as a schema uniform in the variable family and
    in g. Shown in the Cohen model (PM/Models/Cohen.lean), whose truth values are regular sets of forcing
    conditions and whose individuals are the natural numbers: it is sound for these systems
    (`Cohen.sound`), and the instance at its generic function is not valid there
    (`Cohen.not_valid_red1_generic`). -/
theorem not_qthm_12_1_nonpred_without_red (P : PredReading) (R : RealReading) (c : Bool) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)),
      QThm (V := V) ⟨c, false, Style.of P R⟩
        (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) :=
  fun h => Cohen.not_valid_red1_generic
    (Cohen.sound rfl (adm1_lvl P R) (adm2_lvl P R) (h Cohen.den Cohen.generic))

end PM
