import PM.Models.Cohen
import PM.Models.OwnVariables
/-!
  Three variants of the Cohen model (PM/Models/Cohen.lean) in which the predicative functions of low order
  take restricted truth values. Each is a model, at its own variables, of the systems without ✱12·1,
  ✱12·11 of some styles of PM/Pred/, with or without comprehension, and in each a schema fails that
  another style proves by comprehension (PM/StylesDiffer.lean; docs/TYPES_DESIGN.md, test S2).

  - The truth values, the connectives and the quantifier are the Cohen model's: regular sets of forcing
    conditions (`Cohen.TV`). The individuals are the natural numbers.
  - `lowAt m τ`: τ is a predicative type (`fn1 a 0`, `fn2 a b 0`) whose arguments have order at most m, so
    τ has order at most m + 1. A function of such a type takes its values in a class `K` of truth values;
    every other function takes any truth value (`den m K`). In the Cohen model the restricted functions
    were those of order 1 and `K` the crisp truth values.
  - `sound`: a system without ✱12·1, ✱12·11 is sound at the structure's own variables when, at each
    restricted type, every formula with a hole that its style admits there has its values in `K`.
  - `Clopen`: for some N, every condition of length at least N decides it up to double negation (so that
    no axiom is needed; classically these truth values represent the clopen subsets of Cantor space). It
    contains the crisp truth values.
  The three structures:
  - m = 1, `K` crisp (`den 1 TV.Crisp`). In the reading of p. 54 (a real function variable counts as an
    argument), a formula that either style admits at a restricted type of order n ≤ 2 applies only
    function variables of order below n, so predicative functions of individuals, and quantifies only
    over types of order below n; its values are crisp (`crisp_of_lvlArg`), whatever Lean function it is
    built from. So the systems of the two p. 54 styles are sound (`sound_crisp`). The generic second-order
    function of individuals, with an idle second argument of type `pred1 ind`, has no predicative
    representative of type `pred2 ind (pred1 ind)` (`not_valid_red2Idle_generic`).
  - m = 1, `K` clopen (`den 1 Clopen`). In the p. 54 matrix style a formula admitted at a restricted type
    is a matrix whose applied function variables are predicative functions of individuals, so its values
    are clopen (`clopen_of_matrix`), and that system is sound (`sound_clopen`). For a position L let φ be
    the predicative function of individuals with φ!x "the first true entry from position L on is not at
    the odd distance x from L", each value clopen (`phiL`). Then (x) . φ!x agrees with no clopen truth
    value on the extensions of a condition of length L (`not_iff_clopen`), so p. 171 (1)'s existential
    is not valid (`not_valid_p171`).
  - m = 0, `K` clopen (`den 0 Clopen`): only the functions of order 1 are restricted. A formula that a
    matrix style admits at such a type, in either reading, is a matrix of functions of order 1; one that
    the p. 54 lowest-order style admits there applies no function variable and is crisp. So the systems of
    those three styles are sound (`sound_order1_matrix`, `sound_order1_lowestOrder_asArgument`). With
    R!(x, y) "the first true entry from position x on is not at the odd distance y from x", a predicative
    relation of individuals (`relBad`), ✱12·1 for (y) . R!(x, y) is not valid (`not_valid_p54`).
  Every declaration here uses no axiom; as in PM/Models/Cohen.lean, the few list and Boolean laws needed
  are proved by `rfl`, `congrArg` and structural recursion.
-/
namespace PM
namespace Graded
open QF Cohen

/-! ## The types whose functions take restricted values -/

/-- `lowAt m τ`: τ is a predicative type whose arguments have order at most m (so τ has order at most
    m + 1). `true` at individuals, where it is not used. -/
def lowAt (m : Nat) : Ty → Bool
  | .ind => true
  | .fn1 a 0 => Nat.ble a.ord m
  | .fn1 _ (_ + 1) => false
  | .fn2 a b 0 => Nat.ble (max a.ord b.ord) m
  | .fn2 _ _ (_ + 1) => false

/-- A type of functions of one argument of order at most 1 is restricted, for every m. -/
theorem lowAt_fn1_of_ord (m : Nat) {a : Ty} : {k : Nat} → (Ty.fn1 a k).ord ≤ 1 → lowAt m (.fn1 a k) = true
  | 0, h => Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_succ_le_succ h) (Nat.zero_le m))
  | k + 1, h => absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.succ_pos a.ord)
      (Nat.le_add_right (a.ord + 1) k)) (Nat.le_of_succ_le_succ h)) (Nat.lt_irrefl 0)

/-- A type of functions of two arguments of order at most 1 is restricted, for every m. -/
theorem lowAt_fn2_of_ord (m : Nat) {a b : Ty} :
    {k : Nat} → (Ty.fn2 a b k).ord ≤ 1 → lowAt m (.fn2 a b k) = true
  | 0, h => Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_succ_le_succ h) (Nat.zero_le m))
  | k + 1, h => absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.succ_pos (max a.ord b.ord))
      (Nat.le_add_right (max a.ord b.ord + 1) k)) (Nat.le_of_succ_le_succ h)) (Nat.lt_irrefl 0)

/-- A restricted type of functions of one argument is predicative and of order at most m + 1. -/
theorem fn1_of_lowAt {m : Nat} {a : Ty} :
    {k : Nat} → lowAt m (.fn1 a k) = true → k = 0 ∧ (Ty.fn1 a k).ord ≤ m + 1
  | 0, h => ⟨rfl, Nat.succ_le_succ (Nat.le_of_ble_eq_true h)⟩
  | _ + 1, h => Bool.noConfusion h

/-- A restricted type of functions of two arguments is predicative and of order at most m + 1. -/
theorem fn2_of_lowAt {m : Nat} {a b : Ty} :
    {k : Nat} → lowAt m (.fn2 a b k) = true → k = 0 ∧ (Ty.fn2 a b k).ord ≤ m + 1
  | 0, h => ⟨rfl, Nat.succ_le_succ (Nat.le_of_ble_eq_true h)⟩
  | _ + 1, h => Bool.noConfusion h

/-! ## The structures -/

/-- The values of a function: truth values in `K` if its type is restricted, else any truth value. -/
def KVal (K : TV → Prop) : Bool → Type
  | true => {x : TV // K x}
  | false => TV

/-- The truth value of a function value. -/
def KVal.tv {K : TV → Prop} : {b : Bool} → KVal K b → TV
  | true, v => Subtype.val (p := K) v
  | false, v => v

/-- A function value from a truth value that is in `K` if the type is restricted. -/
def KVal.mk (K : TV → Prop) : (b : Bool) → (v : TV) → (b = true → K v) → KVal K b
  | true, v, h => (⟨v, h rfl⟩ : {x : TV // K x})
  | false, v, _ => v

theorem KVal.tv_mk {K : TV → Prop} : ∀ (b : Bool) (v : TV) (h : b = true → K v) (s : List Bool),
    (KVal.mk K b v h).tv.val s ↔ v.val s
  | true, _, _, _ => Iff.rfl
  | false, _, _, _ => Iff.rfl

theorem KVal.prop {K : TV → Prop} : ∀ {b : Bool} (v : KVal K b), b = true → K v.tv
  | true, v, _ => (v : {x : TV // K x}).2
  | false, _, h => Bool.noConfusion h

/-- The values of each type: the natural numbers for individuals; for functions, every map to `KVal`. -/
def den (m : Nat) (K : TV → Prop) : Ty → Type
  | .ind => Nat
  | .fn1 a k => den m K a → KVal K (lowAt m (.fn1 a k))
  | .fn2 a b k => den m K a → den m K b → KVal K (lowAt m (.fn2 a b k))

/-- The truth value of a formula whose real variables are values of the structure. Every letter is
    false. -/
def eval (m : Nat) (K : TV → Prop) : QF (den m K) → TV
  | .atom _ _ => TV.bot
  | @QF.app1 _ a k f x => KVal.tv (b := lowAt m (.fn1 a k)) (f x)
  | @QF.app2 _ a b k f x y => KVal.tv (b := lowAt m (.fn2 a b k)) (f x y)
  | .neg p => (eval m K p).neg
  | .or p q => (eval m K p).or (eval m K q)
  | @QF.all _ τ φ => TV.all fun d : den m K τ => eval m K (φ d)

/-- Soundness of every system without ✱12·1, ✱12·11 whose style admits, at each restricted type, only
    formulas whose values are in `K`, with or without comprehension, at the structure's own variables.
    The witness of comprehension is the function x ↦ ⟦ψx⟧, as in `Cohen.sound`. -/
theorem sound {m : Nat} {K : TV → Prop} {S : Sys (den m K)} (hr : S.red = false)
    (h1 : ∀ {a : Ty} {k : Nat} (ψ : den m K a → QF (den m K)), S.style.adm1 k ψ →
      lowAt m (.fn1 a k) = true → ∀ x, K (eval m K (ψ x)))
    (h2 : ∀ {a b : Ty} {k : Nat} (ψ : den m K a → den m K b → QF (den m K)), S.style.adm2 k ψ →
      lowAt m (.fn2 a b k) = true → ∀ x y, K (eval m K (ψ x y)))
    {p : QF (den m K)} (h : QThm S p) : (eval m K p).Valid := by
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
    exact TV.valid_ex (f := fun f : den m K (.fn1 a k) => eval m K (fiff ψ fun x => .app1 f x))
      (fun x => KVal.mk K _ (eval m K (ψ x)) fun hb => h1 ψ hψ hb x)
      (TV.valid_all fun x => TV.valid_iff fun s => (KVal.tv_mk _ _ _ s).symm)
  | @compr2 a b k _ ψ hψ =>
    exact TV.valid_ex (f := fun f : den m K (.fn2 a b k) =>
        eval m K (.all fun x => .all fun y => QF.iff (ψ x y) (.app2 f x y)))
      (fun x y => KVal.mk K _ (eval m K (ψ x y)) fun hb => h2 ψ hψ hb x y)
      (TV.valid_all fun x => TV.valid_all fun y => TV.valid_iff fun s => (KVal.tv_mk _ _ _ s).symm)
  | red1 hS => rw [hr] at hS; cases hS
  | red2 hS => rw [hr] at hS; cases hS

/-- The p. 54 styles admit at a type of functions of one argument only formulas that pass the p. 54 order
    check at the order of that type. -/
theorem adm1_lvlArg {V : Ty → Type} (P : PredReading) {a : Ty} {k : Nat} (ψ : V a → QF V)
    (h : (Style.of P .asArgument).adm1 k ψ) (x : V a) : LvlArg (ψ x) (Ty.fn1 a k).ord := by
  cases P
  · exact (h x).1
  · exact h x

/-- The same for functions of two arguments. -/
theorem adm2_lvlArg {V : Ty → Type} (P : PredReading) {a b : Ty} {k : Nat} (ψ : V a → V b → QF V)
    (h : (Style.of P .asArgument).adm2 k ψ) (x : V a) (y : V b) : LvlArg (ψ x y) (Ty.fn2 a b k).ord := by
  cases P
  · exact (h x y).1
  · exact h x y

/-- The matrix styles admit at a predicative type of functions of one argument only matrices that pass
    the p. 55 order check at the order of that type (in the p. 54 reading, through `LvlArg.toLvl`). -/
theorem adm1_matrix {V : Ty → Type} (R : RealReading) {a : Ty} {k : Nat} (ψ : V a → QF V)
    (h : (Style.of .matrix R).adm1 k ψ) (hk : k = 0) (x : V a) :
    Lvl (ψ x) (Ty.fn1 a k).ord ∧ IsMatrix (ψ x) := by
  cases R
  · exact ⟨(h x).1, (h x).2 hk⟩
  · exact ⟨(h x).1.toLvl, (h x).2 hk⟩

/-- The same for functions of two arguments. -/
theorem adm2_matrix {V : Ty → Type} (R : RealReading) {a b : Ty} {k : Nat} (ψ : V a → V b → QF V)
    (h : (Style.of .matrix R).adm2 k ψ) (hk : k = 0) (x : V a) (y : V b) :
    Lvl (ψ x y) (Ty.fn2 a b k).ord ∧ IsMatrix (ψ x y) := by
  cases R
  · exact ⟨(h x y).1, (h x y).2 hk⟩
  · exact ⟨(h x y).1.toLvl, (h x y).2 hk⟩

/-! ## Clopen truth values -/

/-- Clopen: for some N, every condition of length at least N decides it up to double negation (so that
    no axiom is needed; classically, the regular sets decided by every such condition). -/
def Clopen (x : TV) : Prop := ∃ N : Nat, ∀ s : List Bool, N ≤ s.length → ¬ ¬ (x.val s ∨ x.neg.val s)

theorem clopen_bot : Clopen TV.bot := ⟨0, fun _ _ hn => hn (Or.inr fun _ _ h => h)⟩

theorem clopen_neg {x : TV} (hx : Clopen x) : Clopen x.neg :=
  match hx with
  | ⟨N, h⟩ => ⟨N, fun s hs hn => h s hs fun hd => hn (match hd with
    | .inl hv => .inr (TV.negneg_intro hv)
    | .inr hv => .inl hv)⟩

theorem clopen_or {x y : TV} (hx : Clopen x) (hy : Clopen y) : Clopen (x.or y) :=
  match hx, hy with
  | ⟨N, hN⟩, ⟨M, hM⟩ => ⟨max N M, fun s hs hn =>
    hN s (Nat.le_trans (le_max_left' N M) hs) fun hdx =>
    hM s (Nat.le_trans (le_max_right' N M) hs) fun hdy => hn (match hdx, hdy with
      | .inl hv, _ => .inl (TV.ax_perm (TV.ax_add hv))
      | .inr _, .inl hv => .inl (TV.ax_add hv)
      | .inr hxn, .inr hyn => .inr (TV.negneg_intro ⟨hxn, hyn⟩))⟩

/-- A crisp truth value is clopen. -/
theorem clopen_of_crisp {x : TV} (hx : x.Crisp) : Clopen x :=
  ⟨0, fun s _ hn => hn (Or.inr fun t _ hxt => hn (Or.inl (hx t s hxt)))⟩

/-! ## Crisp values at the predicative types of order at most 2: a model of the p. 54 styles -/

/-- A formula that passes the p. 54 order check at an order n ≤ 2 has a crisp truth value when the
    restricted types (m = 1) take crisp values, whatever Lean function it is built from: its applied
    function variables have order below n, so they are predicative functions of individuals, and its
    apparent variables have order below n. -/
theorem crisp_of_lvlArg {p : QF (den 1 TV.Crisp)} {n : Nat} (h : LvlArg p n) (hn : n ≤ 2) :
    (eval 1 TV.Crisp p).Crisp := by
  induction h with
  | atom _ => exact TV.crisp_bot
  | @app1 a k n f x hlt =>
    exact KVal.prop (f x) (lowAt_fn1_of_ord 1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)))
  | @app2 a b k n f x y hlt =>
    exact KVal.prop (f x y) (lowAt_fn2_of_ord 1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)))
  | neg _ ih => exact TV.crisp_neg (ih hn)
  | or _ _ ih1 ih2 => exact TV.crisp_or (ih1 hn) (ih2 hn)
  | all _ _ ih => exact TV.crisp_all fun y => ih y hn

/-- Soundness of the systems without ✱12·1, ✱12·11 of the two p. 54 styles, with or without
    comprehension, in the structure whose predicative types of order at most 2 take crisp values. -/
theorem sound_crisp (P : PredReading) (c : Bool) {p : QF (den 1 TV.Crisp)}
    (h : QThm (V := den 1 TV.Crisp) ⟨c, false, Style.of P .asArgument⟩ p) : (eval 1 TV.Crisp p).Valid :=
  sound rfl (fun ψ hψ hl x => crisp_of_lvlArg (adm1_lvlArg P ψ hψ x) (fn1_of_lowAt hl).2)
    (fun ψ hψ hl x y => crisp_of_lvlArg (adm2_lvlArg P ψ hψ x y) (fn2_of_lowAt hl).2) h

/-- The generic second-order function of individuals (`Cohen.generic`): n ↦ "the n-th entry is
    `true`". -/
def genericC : den 1 TV.Crisp (.fn1 .ind 1) := fun n => gen n

/-- The predicative function of individuals that is everywhere false. -/
def botFn : den 1 TV.Crisp (Ty.pred1 .ind) :=
  fun _ => (⟨TV.bot, TV.crisp_bot⟩ : {x : TV // TV.Crisp x})

/-- ✱12·11 for the relation (x, φ) ↦ g x, with g the generic function and φ an idle argument of type
    `pred1 ind`, is not valid: a predicative function of an individual and a first-order function has
    crisp values, so it cannot agree with `genericC` at the entry a condition has not yet decided. -/
theorem not_valid_red2Idle_generic :
    ¬ (eval 1 TV.Crisp (ex (τ := Ty.pred2 .ind (Ty.pred1 .ind)) fun F =>
      .all fun x => .all fun φ =>
        QF.iff (.app1 (V := den 1 TV.Crisp) (a := .ind) (k := 1) genericC x) (.app2 F x φ))).Valid := by
  intro hv
  refine hv [] [] (Ext.refl []) fun F r _ hr => ?_
  have ⟨h1, h2⟩ := TV.iff_elim (hr r.length botFn)
  have hq := TV.imp_elim h1 (Ext.app r [true]) (bit_length r true)
  have hq' := KVal.prop (F r.length botFn) rfl _ (r ++ [false]) hq
  exact nomatch (bit_length r false).symm.trans (TV.imp_elim h2 (Ext.app r [false]) hq')

/-! ## Clopen values at the predicative types of order at most 2: a model of the p. 54 matrix style -/

/-- A matrix that passes the p. 54 order check at an order n ≤ 2 has a clopen truth value when the
    restricted types (m = 1) take clopen values, whatever Lean function it is built from: its applied
    function variables are predicative functions of individuals. -/
theorem clopen_of_matrix {p : QF (den 1 Clopen)} {n : Nat} (h : LvlArg p n) (hn : n ≤ 2) :
    IsMatrix p → Clopen (eval 1 Clopen p) := by
  induction h with
  | atom _ => exact fun _ => clopen_bot
  | @app1 a k n f x hlt =>
    exact fun _ => KVal.prop (f x) (lowAt_fn1_of_ord 1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)))
  | @app2 a b k n f x y hlt =>
    exact fun _ => KVal.prop (f x y) (lowAt_fn2_of_ord 1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)))
  | neg _ ih =>
    intro hm
    cases hm with
    | neg hm => exact clopen_neg (ih hn hm)
  | or _ _ ih1 ih2 =>
    intro hm
    cases hm with
    | or h1 h2 => exact clopen_or (ih1 hn h1) (ih2 hn h2)
  | all _ _ _ => intro hm; cases hm

/-- Soundness of the system without ✱12·1, ✱12·11 of the p. 54 matrix style, with or without
    comprehension, in the structure whose predicative types of order at most 2 take clopen values. -/
theorem sound_clopen (c : Bool) {p : QF (den 1 Clopen)}
    (h : QThm (V := den 1 Clopen) ⟨c, false, Style.of .matrix .asArgument⟩ p) :
    (eval 1 Clopen p).Valid :=
  sound rfl
    (fun _ hψ hl x => clopen_of_matrix (hψ x).1 (fn1_of_lowAt hl).2 ((hψ x).2 (fn1_of_lowAt hl).1))
    (fun _ hψ hl x y =>
      clopen_of_matrix (hψ x y).1 (fn2_of_lowAt hl).2 ((hψ x y).2 (fn2_of_lowAt hl).1)) h

/-! ## Clopen values at the functions of order 1: a model of three styles -/

/-- A matrix that passes the p. 55 order check at an order n ≤ 1 has a clopen truth value when the
    functions of order 1 (m = 0) take clopen values: its applied function variables are of order 1. -/
theorem clopen_of_matrix1 {p : QF (den 0 Clopen)} {n : Nat} (h : Lvl p n) (hn : n ≤ 1) :
    IsMatrix p → Clopen (eval 0 Clopen p) := by
  induction h with
  | atom _ => exact fun _ => clopen_bot
  | @app1 a k n f x hle =>
    exact fun _ => KVal.prop (f x) (lowAt_fn1_of_ord 0 (Nat.le_trans hle hn))
  | @app2 a b k n f x y hle =>
    exact fun _ => KVal.prop (f x y) (lowAt_fn2_of_ord 0 (Nat.le_trans hle hn))
  | neg _ ih =>
    intro hm
    cases hm with
    | neg hm => exact clopen_neg (ih hn hm)
  | or _ _ ih1 ih2 =>
    intro hm
    cases hm with
    | or h1 h2 => exact clopen_or (ih1 hn h1) (ih2 hn h2)
  | all _ _ _ => intro hm; cases hm

/-- A formula that passes the p. 54 order check at an order n ≤ 1 applies no function variable (each
    has order at least 1) and quantifies only over individuals, so its truth value is crisp. -/
theorem crisp_of_lvlArg1 {p : QF (den 0 Clopen)} {n : Nat} (h : LvlArg p n) (hn : n ≤ 1) :
    (eval 0 Clopen p).Crisp := by
  induction h with
  | atom _ => exact TV.crisp_bot
  | @app1 a k n f x hlt =>
    exact absurd (Nat.lt_of_lt_of_le hlt hn) (Nat.not_lt_of_le (Nat.succ_le_of_lt (Ty.ord_fn1_pos a k)))
  | @app2 a b k n f x y hlt =>
    exact absurd (Nat.lt_of_lt_of_le hlt hn) (Nat.not_lt_of_le (Nat.succ_le_of_lt (Ty.ord_fn2_pos a b k)))
  | neg _ ih => exact TV.crisp_neg (ih hn)
  | or _ _ ih1 ih2 => exact TV.crisp_or (ih1 hn) (ih2 hn)
  | all _ _ ih => exact TV.crisp_all fun y => ih y hn

/-- Soundness of the systems without ✱12·1, ✱12·11 of the two matrix styles, with or without
    comprehension, in the structure whose functions of order 1 take clopen values. -/
theorem sound_order1_matrix (R : RealReading) (c : Bool) {p : QF (den 0 Clopen)}
    (h : QThm (V := den 0 Clopen) ⟨c, false, Style.of .matrix R⟩ p) : (eval 0 Clopen p).Valid :=
  sound rfl
    (fun ψ hψ hl x => clopen_of_matrix1 (adm1_matrix R ψ hψ (fn1_of_lowAt hl).1 x).1 (fn1_of_lowAt hl).2
      (adm1_matrix R ψ hψ (fn1_of_lowAt hl).1 x).2)
    (fun ψ hψ hl x y => clopen_of_matrix1 (adm2_matrix R ψ hψ (fn2_of_lowAt hl).1 x y).1
      (fn2_of_lowAt hl).2 (adm2_matrix R ψ hψ (fn2_of_lowAt hl).1 x y).2) h

/-- Soundness of the system without ✱12·1, ✱12·11 of the p. 54 lowest-order style, with or without
    comprehension, in the structure whose functions of order 1 take clopen values. -/
theorem sound_order1_lowestOrder_asArgument (c : Bool) {p : QF (den 0 Clopen)}
    (h : QThm (V := den 0 Clopen) ⟨c, false, Style.of .lowestOrder .asArgument⟩ p) :
    (eval 0 Clopen p).Valid :=
  sound rfl
    (fun ψ hψ hl x => clopen_of_crisp (crisp_of_lvlArg1 (adm1_lvlArg .lowestOrder ψ hψ x)
      (fn1_of_lowAt hl).2))
    (fun ψ hψ hl x y => clopen_of_crisp (crisp_of_lvlArg1 (adm2_lvlArg .lowestOrder ψ hψ x y)
      (fn2_of_lowAt hl).2)) h

/-! ## A first-order function whose universal quantification is not clopen

  For a position L, `badB L x t` says that the first true entry of t from position L on is at position
  x + L, at the odd distance x. `badT L x`, the conditions none of whose extensions satisfy it, is
  decided by every condition of length x + L + 1 (`clopen_badT`). A condition whose first true entry from
  L on is at an even distance forces every `badT L x` (`all_badT_of_firstOne`); one where it is at an odd
  distance refutes one of them (`badB_of_firstOne`). A condition of length L has extensions of both
  kinds at every length beyond any bound, so (x) . `badT L x` agrees with no clopen truth value on the
  extensions of a condition of length L (`not_iff_clopen`). -/

/-- The entry is `true`. -/
def isT : Option Bool → Bool
  | none => false
  | some b => b

/-- The entry is `false`. -/
def isF : Option Bool → Bool
  | none => false
  | some b => !b

/-- Odd. -/
def oddB : Nat → Bool
  | 0 => false
  | n + 1 => !oddB n

/-- The entries of t at positions L, 1 + L, …, (i - 1) + L are all `false`. -/
def zerosB (t : List Bool) (L : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => zerosB t L i && isF (bit t (i + L))

/-- The first true entry of t from position L on is at position x + L, and x is odd. -/
def badB (L x : Nat) (t : List Bool) : Bool := oddB x && (zerosB t L x && isT (bit t (x + L)))

theorem andB_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem andB_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem andB_intro : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, _, _, h => h
  | false, _, h, _ => Bool.noConfusion h

theorem isT_ext {s t : List Bool} {n : Nat} (h : Ext t s) : isT (bit s n) = true → isT (bit t n) = true :=
  match e : bit s n with
  | some true => fun _ => (congrArg isT (bit_ext h e)).trans rfl
  | some false => fun hb => Bool.noConfusion hb
  | none => fun hb => Bool.noConfusion hb

theorem isF_ext {s t : List Bool} {n : Nat} (h : Ext t s) : isF (bit s n) = true → isF (bit t n) = true :=
  match e : bit s n with
  | some false => fun _ => (congrArg isF (bit_ext h e)).trans rfl
  | some true => fun hb => Bool.noConfusion hb
  | none => fun hb => Bool.noConfusion hb

theorem zerosB_ext {s t : List Bool} (h : Ext t s) (L : Nat) :
    ∀ i, zerosB s L i = true → zerosB t L i = true
  | 0, _ => rfl
  | i + 1, hz => andB_intro (zerosB_ext h L i (andB_left hz)) (isF_ext h (andB_right hz))

theorem badB_ext {L x : Nat} {s t : List Bool} (h : Ext t s) (hb : badB L x s = true) :
    badB L x t = true :=
  andB_intro (andB_left hb) (andB_intro (zerosB_ext h L x (andB_left (andB_right hb)))
    (isT_ext h (andB_right (andB_right hb))))

theorem bit_some_of_lt : ∀ (s : List Bool) (n : Nat), n < s.length → ∃ b, bit s n = some b
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: _, 0, _ => ⟨b, rfl⟩
  | _ :: s, n + 1, h => bit_some_of_lt s n (Nat.lt_of_succ_lt_succ h)

/-- An extension agrees with a condition at every entry the condition has. -/
theorem bit_eq_of_ext {s t : List Bool} {n : Nat} (h : Ext t s) (hn : n < s.length) :
    bit t n = bit s n :=
  match bit_some_of_lt s n hn with
  | ⟨_, hb⟩ => (bit_ext h hb).trans hb.symm

/-- `zerosB t L i` reads only the entries of t before position i + L. -/
theorem zerosB_congr {s t : List Bool} {L M : Nat} (h : ∀ n, n < M → bit t n = bit s n) :
    ∀ i, i + L ≤ M → zerosB t L i = zerosB s L i
  | 0, _ => rfl
  | i + 1, hi =>
    have hi' : i + L < M := Nat.le_trans (Nat.le_of_eq (Nat.succ_add i L).symm) hi
    show (zerosB t L i && isF (bit t (i + L))) = (zerosB s L i && isF (bit s (i + L))) by
      rw [zerosB_congr h i (Nat.le_of_lt hi'), h (i + L) hi']

/-- `badB L x t` reads only the entries of t up to position x + L. -/
theorem badB_congr {s t : List Bool} {L x M : Nat} (h : ∀ n, n < M → bit t n = bit s n)
    (hx : x + L < M) : badB L x t = badB L x s :=
  show (oddB x && (zerosB t L x && isT (bit t (x + L)))) =
      (oddB x && (zerosB s L x && isT (bit s (x + L)))) by
    rw [zerosB_congr h x (Nat.le_of_lt hx), h (x + L) hx]

/-- The conditions none of whose extensions satisfies P, for P closed under extension: a truth value. -/
def negOf (P : List Bool → Prop) (hP : ∀ {s t : List Bool}, Ext t s → P s → P t) : TV where
  val s := ∀ t, Ext t s → ¬ P t
  mono hst h r hr := h r (hst.trans hr)
  reg h t ht hPt := h t ht fun r hr hn => hn r (Ext.refl r) (hP hr hPt)

/-- "The first true entry from position L on is not at the odd distance x from L." -/
def badT (L x : Nat) : TV := negOf (fun t => badB L x t = true) badB_ext

/-- `badT L x` is decided by every condition of length at least x + L + 1. -/
theorem clopen_badT (L x : Nat) : Clopen (badT L x) :=
  ⟨x + L + 1, fun s hs hn => hn (
    match hb : badB L x s with
    | true => .inr fun t ht hv => hv t (Ext.refl t) (badB_ext ht hb)
    | false => .inl fun _ ht hbt =>
      Bool.noConfusion (hb.symm.trans
        ((badB_congr (M := s.length) (fun _ hn => bit_eq_of_ext ht hn) hs).symm.trans hbt)))⟩

/-- The first true entry of t from position L on is at position j + L. -/
def FirstOne (L j : Nat) (t : List Bool) : Prop :=
  (∀ i, i < j → bit t (i + L) = some false) ∧ bit t (j + L) = some true

theorem zerosB_spec {t : List Bool} {L : Nat} :
    ∀ (x : Nat), zerosB t L x = true → ∀ i, i < x → isF (bit t (i + L)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x + 1, hz, i, hi =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | .inl h => zerosB_spec x (andB_left hz) i h
    | .inr h => (congrArg (fun j => isF (bit t (j + L))) h).trans (andB_right hz)

theorem zerosB_of {t : List Bool} {L : Nat} :
    ∀ (x : Nat), (∀ i, i < x → bit t (i + L) = some false) → zerosB t L x = true
  | 0, _ => rfl
  | x + 1, h => andB_intro (zerosB_of x fun i hi => h i (Nat.lt_succ_of_lt hi))
      ((congrArg isF (h x (Nat.lt_succ_self x))).trans rfl)

/-- A condition whose first true entry from position L on is at an even distance forces every
    `badT L x`. -/
theorem all_badT_of_firstOne {L j : Nat} {t : List Bool} (hf : FirstOne L j t) (hj : oddB j = false) :
    ∀ x, (badT L x).val t := fun x _ ht hb =>
  match Nat.lt_or_ge x j with
  | .inl hlt =>
    Bool.noConfusion ((congrArg isT (bit_ext ht (hf.1 x hlt))).symm.trans (andB_right (andB_right hb)))
  | .inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | .inl heq => Bool.noConfusion (hj.symm.trans ((congrArg oddB heq).trans (andB_left hb)))
    | .inr hlt =>
      Bool.noConfusion ((congrArg isF (bit_ext ht hf.2)).symm.trans
        (zerosB_spec x (andB_left (andB_right hb)) j hlt))

/-- A condition whose first true entry from position L on is at an odd distance j satisfies
    `badB L j`. -/
theorem badB_of_firstOne {L j : Nat} {t : List Bool} (hf : FirstOne L j t) (hj : oddB j = true) :
    badB L j t = true :=
  andB_intro hj (andB_intro (zerosB_of j hf.1) ((congrArg isT hf.2).trans rfl))

/-- n entries `false`. -/
def zeros : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeros n

private theorem append_assoc'' : ∀ s u v : List Bool, s ++ u ++ v = s ++ (u ++ v)
  | [], _, _ => rfl
  | b :: s, u, v => congrArg (b :: ·) (append_assoc'' s u v)

theorem length_zeros : ∀ N : Nat, (zeros N).length = N
  | 0 => rfl
  | N + 1 => congrArg (· + 1) (length_zeros N)

theorem length_append_zeros : ∀ (r : List Bool) (N : Nat), (r ++ zeros N).length = N + r.length
  | [], N => length_zeros N
  | _ :: r, N => congrArg (· + 1) (length_append_zeros r N)

theorem bit_append_length : ∀ (s u : List Bool) (i : Nat), bit (s ++ u) (i + s.length) = bit u i
  | [], _, _ => rfl
  | _ :: s, u, i => bit_append_length s u i

theorem bit_zeros_lt : ∀ (N : Nat) (w : List Bool) (i : Nat), i < N → bit (zeros N ++ w) i = some false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | N + 1, w, i + 1, h => bit_zeros_lt N w i (Nat.lt_of_succ_lt_succ h)

theorem bit_zeros_at : ∀ (N : Nat) (w : List Bool), bit (zeros N ++ w) N = bit w 0
  | 0, _ => rfl
  | N + 1, w => bit_zeros_at N w

theorem bit_zeros_at1 : ∀ (N : Nat) (w : List Bool), bit (zeros N ++ w) (N + 1) = bit w 1
  | 0, _ => rfl
  | N + 1, w => bit_zeros_at1 N w

/-- r, then N entries `false`, then `true`: the first true entry from position r.length on is at
    distance N. -/
theorem firstOne_at (r : List Bool) (N : Nat) : FirstOne r.length N (r ++ (zeros N ++ [true])) :=
  ⟨fun i hi => (bit_append_length r _ i).trans (bit_zeros_lt N [true] i hi),
   (bit_append_length r _ N).trans (bit_zeros_at N [true])⟩

/-- r, then N + 1 entries `false`, then `true`: the first true entry from position r.length on is at
    distance N + 1. -/
theorem firstOne_at1 (r : List Bool) (N : Nat) :
    FirstOne r.length (N + 1) (r ++ (zeros N ++ [false, true])) :=
  ⟨fun i hi => (bit_append_length r _ i).trans
      (match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | .inl h => bit_zeros_lt N [false, true] i h
      | .inr h => (congrArg (fun j => bit (zeros N ++ [false, true]) j) h).trans
          (bit_zeros_at N [false, true])),
   (bit_append_length r _ (N + 1)).trans (bit_zeros_at1 N [false, true])⟩

theorem ext_zeros (r : List Bool) (N : Nat) (w : List Bool) : Ext (r ++ (zeros N ++ w)) (r ++ zeros N) :=
  ⟨w, (append_assoc'' r (zeros N) w).symm⟩

/-- (x) . `badT L x`, for L the length of the condition r, agrees with no clopen truth value v on the
    extensions of r. Every condition of length at least N decides v up to double negation, for some N;
    r followed by N entries `false` has an extension whose first true entry from L on is at an even
    distance, where (x) . `badT L x` holds, and one where it is at an odd distance, where it fails;
    together these extensions rule out agreement of (x) . `badT L x` with v on all extensions of r. -/
theorem not_iff_clopen {r : List Bool} {v : TV} (hv : Clopen v)
    (h1 : ((TV.all fun x => badT r.length x).neg.or v).val r)
    (h2 : (v.neg.or (TV.all fun x => badT r.length x)).val r) : False :=
  match hv with
  | ⟨N, hN⟩ =>
  have hE : ∃ t, Ext t (r ++ zeros N) ∧ ∀ x, (badT r.length x).val t :=
    match hp : oddB N with
    | false => ⟨_, ext_zeros r N [true], all_badT_of_firstOne (firstOne_at r N) hp⟩
    | true => ⟨_, ext_zeros r N [false, true], all_badT_of_firstOne (firstOne_at1 r N)
        ((congrArg (!·) hp).trans rfl)⟩
  have hO : ∃ t j, Ext t (r ++ zeros N) ∧ badB r.length j t = true :=
    match hp : oddB N with
    | true => ⟨_, N, ext_zeros r N [true], badB_of_firstOne (firstOne_at r N) hp⟩
    | false => ⟨_, N + 1, ext_zeros r N [false, true], badB_of_firstOne (firstOne_at1 r N)
        ((congrArg (!·) hp).trans rfl)⟩
  match hE, hO with
  | ⟨tE, hEu, hEc⟩, ⟨tO, j, hOu, hOb⟩ =>
    hN (r ++ zeros N)
      (Nat.le_trans (Nat.le_add_right N r.length) (Nat.le_of_eq (length_append_zeros r N).symm))
      fun hd => match hd with
      | .inl hf =>
        TV.imp_elim h2 ((Ext.app r (zeros N)).trans hOu) (v.mono hOu hf) j tO (Ext.refl tO) hOb
      | .inr hnf => hnf tE hEu (TV.imp_elim h1 ((Ext.app r (zeros N)).trans hEu) hEc)

/-- The predicative function of individuals x ↦ `badT L x`, in the structure whose predicative types of
    order at most 2 take clopen values. -/
def phiL (L : Nat) : den 1 Clopen (Ty.pred1 .ind) :=
  fun x => (⟨badT L x, clopen_badT L x⟩ : {v : TV // Clopen v})

/-- p. 171 (1)'s existential, (∃f) : (x) . φ!x . ≡_φ . f!(φ!ẑ) with f predicative, is not valid in the
    structure whose predicative types of order at most 2 take clopen values: given f and a condition r,
    the value of f at `phiL r.length` is clopen (`not_iff_clopen`). -/
theorem not_valid_p171 :
    ¬ (eval 1 Clopen (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun f =>
      fiff (fun φ => .all fun x => .app1 (V := den 1 Clopen) φ x) fun φ => .app1 f φ)).Valid := by
  intro hv
  refine hv [] [] (Ext.refl []) fun f r _ hr => ?_
  have ⟨h1, h2⟩ := TV.iff_elim (hr (phiL r.length))
  exact not_iff_clopen (KVal.prop (f (phiL r.length)) rfl) h1 h2

/-- The predicative relation of individuals (x, y) ↦ `badT x y`, in the structure whose functions of
    order 1 take clopen values. -/
def relBad : den 0 Clopen (Ty.pred2 .ind .ind) :=
  fun x y => (⟨badT x y, clopen_badT x y⟩ : {v : TV // Clopen v})

/-- ✱12·1 for (y) . R!(x, y), R = `relBad`, is not valid in the structure whose functions of order 1 take
    clopen values: given a predicative f and a condition r, the value of f at the individual r.length is
    clopen (`not_iff_clopen`). -/
theorem not_valid_p54 :
    ¬ (eval 0 Clopen (ex (τ := Ty.pred1 .ind) fun f =>
      fiff (fun x => .all fun y => .app2 (V := den 0 Clopen) relBad x y) fun x => .app1 f x)).Valid := by
  intro hv
  refine hv [] [] (Ext.refl []) fun f r _ hr => ?_
  have ⟨h1, h2⟩ := TV.iff_elim (hr r.length)
  exact not_iff_clopen (KVal.prop (f r.length) rfl) h1 h2

end Graded
end PM
