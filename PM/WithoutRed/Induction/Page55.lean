import PM.WithoutRed.Induction.Refuted
/-!
  F!(φ!ẑ, x) counted as a predicative function of x, with PM's condition on F!, for F! of every order: ✱89·29, ✱89·33 and ✱89·34 are
  still not theorems.

  PM, p. 55, of a second-order function of φ!ẑ and x: "As soon as x is assigned, we shall have a predicative function of φ!ẑ. If our
  function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to
  φ!ẑ." If it does contain one, the assignment "gives us a second-order function of x".

  `sys55` grants this. F!(z, x) is predicative in x, and F!(x, z) likewise, for every predicative function F! of two arguments and every
  z, of any type (`grant_55`). In return a formula counts for such an F! only if it is predicative in each argument, a value being
  assigned to the other. The formulas that meet PM's condition do so (`proviso_55`), and so do all matrices, as the map of
  docs/REDUCIBILITY_MAP.md has them (`matrices_55`). A formula of the right order that does not may be a function of the next
  order (`two_55`). Functions of one argument have comprehension by orders (`orders_55`).

  `s55_not_89`: in it PM's three are not theorems, whatever the numbers, also with ✱13·101 for functions of every order and
  extensionality added. `sysMatrices`, the map's system with comprehension for matrices alone, is refuted with it
  (`sysMatrices_not_89`). Without the condition on F! the axiom of reducibility returns (PM/WithoutRed/Induction/Grant.lean).
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type}
/-- Page 55 as a style. At every type, the formulas of `Wide true`: written out in variables of the type's order at most, with F!(z, x)
    for F! of every order besides. A predicative function of two arguments has to be one of the kind in each argument, a
    value being assigned to the other. -/
def style55 : Style V where
  adm1 {a} j ψ := Wide true (Ty.fn1 a j).ord ((Ty.fn1 a j).ord + 1) (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := Wide true (Ty.fn2 a b j).ord ((Ty.fn2 a b j).ord + 1) (Γ := [a, b]) (fun v => ψ v.1 v.2.1) ∧
    (j = 0 → (∀ y, Wide true (Ty.pred1 a).ord ((Ty.pred1 a).ord + 1) (Γ := [a]) fun v => ψ v.1 y) ∧
      ∀ x, Wide true (Ty.pred1 b).ord ((Ty.pred1 b).ord + 1) (Γ := [b]) fun v => ψ x v.1)
abbrev sys55 : Sys V := Sys.predicative style55
theorem below_55 (N : Nat) : Below true N (sys55 (V := V)) where
  red := rfl
  out1 _ _ _ _ h := ⟨_, _, _, h⟩
  out2 _ _ _ _ _ h := ⟨_, _, _, h.1⟩
  one _ _ _ h _ k := k.mono h (Nat.succ_le_succ h)
  two _ _ _ _ h _ k := k.1.mono h (Nat.succ_le_succ h)
  left _ _ _ _ h _ k y := ((k.2 rfl).1 y).mono h (Nat.succ_le_succ h)
  right _ _ _ _ h _ k x := ((k.2 rfl).2 x).mono h (Nat.succ_le_succ h)

/-! ## What the system grants -/
/-- Comprehension by orders for functions of one argument, so that what Ancestral.lean proves without the axiom holds in it. -/
theorem orders_55 : Orders1 (sys55 (V := V)) := ⟨rfl, fun _ h => (h.mono (Nat.le_refl _) (Nat.le_succ _)).wide⟩
/-- Comprehension by orders for the functions of two arguments that are not predicative. -/
theorem two_55 {a b : Ty} {j : Nat} (ψ : V a → V b → QF V)
    (h : Wr (Ty.fn2 a b (j + 1)).ord (Ty.fn2 a b (j + 1)).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1) :
    (sys55 (V := V)).style.adm2 (j + 1) ψ := ⟨(h.mono (Nat.le_refl _) (Nat.le_succ _)).wide, nofun⟩
/-- F!(z, x) is predicative in x, for F! and z of every order: `Grant`, for every type of z. -/
theorem grant_55 {a b : Ty} (F : V (Ty.pred2 b a)) (z : V b) : Rep1 (sys55 (V := V)) fun x => .app2 F z x :=
  .compr1 rfl _ (.right F z (.plc .z) rfl (Nat.le_refl _))

/-! Every formula in predicative function variables that meets PM's condition is admitted as F!(φ!ẑ, x). -/
/-- φ is written out in predicative function variables, of any orders, with every apparent variable of order less than M. -/
inductive PredVars (M : Nat) : {Γ : List Ty} → (Env V Γ → QF V) → Prop where
  | atom {Γ : List Ty} (P : String) (xs : List (Arg V Γ .ind)) : PredVars M fun v => .atom P (xs.map fun x => x.get v)
  | app1 {Γ : List Ty} {a : Ty} (f : Arg V Γ (Ty.pred1 a)) (x : Arg V Γ a) : PredVars M fun v => .app1 (f.get v) (x.get v)
  | app2 {Γ : List Ty} {a b : Ty} (f : Arg V Γ (Ty.pred2 a b)) (x : Arg V Γ a) (y : Arg V Γ b) :
      PredVars M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : PredVars M φ → PredVars M fun v => .neg (φ v)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : PredVars M φ → PredVars M χ → PredVars M fun v => .or (φ v) (χ v)
  | all {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} : τ.ord < M → PredVars M φ → PredVars M fun v => .all fun z => φ (z, v)
/-- Something put for each place: another place, or a given variable. -/
abbrev Put (V : Ty → Type) (Γ Δ : List Ty) : Type := ∀ τ, Plc Γ τ → Arg V Δ τ
def putEnv {Δ : List Ty} : {Γ : List Ty} → Put V Γ Δ → Env V Δ → Env V Γ
  | [], _, _ => ()
  | _ :: _, σ, v => ((σ _ .z).get v, putEnv (fun τ i => σ τ (.s i)) v)
theorem putEnv_get {Δ : List Ty} : {Γ : List Ty} → (σ : Put V Γ Δ) → (v : Env V Δ) → {τ : Ty} → (i : Plc Γ τ) →
    i.get (putEnv σ v) = (σ τ i).get v
  | _ :: _, _, _, _, .z => rfl
  | _ :: _, σ, v, _, .s i => putEnv_get (fun τ i => σ τ (.s i)) v i
def putArg {Γ Δ : List Ty} (σ : Put V Γ Δ) {τ : Ty} : Arg V Γ τ → Arg V Δ τ
  | .plc i => σ τ i
  | .con c => .con c
theorem putArg_get {Γ Δ : List Ty} (σ : Put V Γ Δ) (v : Env V Δ) {τ : Ty} : (x : Arg V Γ τ) → x.get (putEnv σ v) = (putArg σ x).get v
  | .plc i => putEnv_get σ v i
  | .con _ => rfl
def shift {Δ : List Ty} {τ ρ : Ty} : Arg V Δ τ → Arg V (ρ :: Δ) τ
  | .plc i => .plc (.s i)
  | .con c => .con c
def under {Γ Δ : List Ty} (ρ : Ty) (σ : Put V Γ Δ) : Put V (ρ :: Γ) (ρ :: Δ)
  | _, .z => .plc .z
  | τ, .s i => shift (σ τ i)
theorem shift_get {Δ : List Ty} {τ ρ : Ty} (z : V ρ) (v : Env V Δ) : (x : Arg V Δ τ) → (shift x).get (z, v) = x.get v
  | .plc _ => rfl
  | .con _ => rfl
theorem putEnv_shift {Δ : List Ty} {ρ : Ty} (z : V ρ) (v : Env V Δ) : {Γ : List Ty} → (σ : Put V Γ Δ) →
    putEnv (fun τ i => shift (σ τ i)) (z, v) = putEnv σ v
  | [], _ => rfl
  | _ :: _, σ => congr (congrArg Prod.mk (shift_get z v (σ _ .z))) (putEnv_shift z v fun τ i => σ τ (.s i))
theorem pred2_low {a b : Ty} : {N : Nat} → a.ord < N → b.ord < N → (Ty.pred2 a b).ord ≤ N
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, h, k => Nat.succ_le_succ (max_le' (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ k))
/-- Where every place is of order less than N, an application of a predicative function, of whatever order, is of the kind `Wide true N`:
    if the function is of order above N, at most one argument is a place. -/
theorem wide_app1 {N M : Nat} {Γ : List Ty} (hΓ : ∀ τ, Plc Γ τ → τ.ord < N) {a : Ty} : (f : Arg V Γ (Ty.pred1 a)) → (x : Arg V Γ a) →
    Wide true N M fun v => .app1 (f.get v) (x.get v)
  | .plc i, x => .app1 (.plc i) x (Nat.le_of_lt (hΓ _ i))
  | .con f, .plc i => .app1 (.con f) (.plc i) (hΓ _ i)
  | .con f, .con x => .const (.app1 f x)
theorem wide_app2 {N M : Nat} {Γ : List Ty} (hΓ : ∀ τ, Plc Γ τ → τ.ord < N) {a b : Ty} : (f : Arg V Γ (Ty.pred2 a b)) →
    (x : Arg V Γ a) → (y : Arg V Γ b) →
    Wide true N M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | .plc i, x, y => .app2 (.plc i) x y (Nat.le_of_lt (hΓ _ i))
  | .con f, .plc i, .plc k => .app2 (.con f) (.plc i) (.plc k) (pred2_low (hΓ _ i) (hΓ _ k))
  | .con f, .plc i, .con y => .left f (.plc i) y rfl (hΓ _ i)
  | .con f, .con x, .plc k => .right f x (.plc k) rfl (hΓ _ k)
  | .con f, .con x, .con y => .const (.app2 f x y)
theorem PredVars.put {M N : Nat} (hM : M ≤ N) {Γ : List Ty} {φ : Env V Γ → QF V} (h : PredVars M φ) :
    ∀ {Δ : List Ty} (σ : Put V Γ Δ), (∀ τ, Plc Δ τ → τ.ord < N) → Wide true N (N + 1) fun v => φ (putEnv σ v) := by
  induction h with
  | atom P xs => exact fun _ _ => .atom P _
  | app1 f x =>
    exact fun σ hΔ => .congr (fun v => congr (congrArg QF.app1 (putArg_get σ v f)) (putArg_get σ v x)) (wide_app1 hΔ (putArg σ f)
        (putArg σ x))
  | app2 f x y =>
    intro Δ σ hΔ
    exact .congr (fun v => congr (congr (congrArg QF.app2 (putArg_get σ v f)) (putArg_get σ v x)) (putArg_get σ v y))
      (wide_app2 hΔ (putArg σ f) (putArg σ x) (putArg σ y))
  | neg _ ih => exact fun σ hΔ => .neg (ih σ hΔ)
  | or _ _ ih1 ih2 => exact fun σ hΔ => .or (ih1 σ hΔ) (ih2 σ hΔ)
  | @all Γ τ φ hτ _ ih =>
    intro Δ σ hΔ
    exact .all (φ := fun v => φ (v.1, putEnv σ v.2)) (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hτ hM))
      (.congr (fun v => congrArg (fun w => φ (v.1, w)) (putEnv_shift v.1 v.2 σ).symm)
        (ih (under τ σ) fun | _, .z => Nat.lt_of_lt_of_le hτ hM | _, .s i => hΔ _ i))
/-- PM's condition on p. 55. Let ψ be written out in predicative function variables, as a function of φ!ẑ and x, and contain no
    function of the order of φ!, or of higher order, as apparent variable. Then `sys55` has a predicative function F!(φ!ẑ, x) for it. For
    x an individual the condition is: no apparent variable but individuals. -/
theorem proviso_55 {a : Ty} (ψ : V (Ty.pred1 a) → V a → QF V) (h : PredVars (Ty.pred1 a).ord (Γ := [Ty.pred1 a, a]) fun v => ψ v.1 v.2.1) :
    Rep2 (sys55 (V := V)) ψ :=
  have l : (Ty.pred1 a).ord < (Ty.pred2 (Ty.pred1 a) a).ord := Nat.succ_le_succ (le_max_left' _ _)
  .compr2 rfl _ ⟨h.put (Nat.le_of_lt l) (fun _ i => .plc i) fun
      | _, .z => l
      | _, .s .z => Nat.lt_trans (Nat.lt_succ_self _) l,
    fun _ => ⟨fun x => h.put (N := (Ty.pred1 (Ty.pred1 a)).ord) (Nat.le_succ _) (Δ := [Ty.pred1 a]) (fun
        | _, .z => .plc .z
        | _, .s .z => .con x) fun | _, .z => Nat.lt_succ_self _,
      fun φ => h.put (N := (Ty.pred1 a).ord) (Nat.le_refl _) (Δ := [a]) (fun
        | _, .z => .con φ
        | _, .s .z => .plc .z) fun | _, .z => Nat.lt_succ_self _⟩⟩

/-! All matrices are admitted. -/
theorem written_wide' {N M : Nat} {q : Bool} {a : Ty} {ψ : V a → QF V} (h : Written q ψ) {Γ : List Ty} (i : Plc Γ a) :
    (Ty.pred1 a).ord ≤ N → q = false → Wide true N M fun v => ψ (i.get v) := by
  intro hN
  induction h with
  | const _ => exact fun _ => .const _
  | atom P xs => exact fun _ => .atom P _
  | app1 f => exact fun _ => .app1 (.con f) (.plc i) hN
  | left f z => exact fun _ => .left f (.plc i) z rfl hN
  | right f z => exact fun _ => .right f z (.plc i) rfl hN
  | both f => exact fun _ => .app2 (.con f) (.plc i) (.plc i) (Nat.le_trans (Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_refl _))) hN)
  | arg1 z => exact fun _ => .app1 (.plc i) (.con z) (Nat.le_trans (Nat.le_succ _) hN)
  | arg2 z w => exact fun _ => .app2 (.plc i) (.con z) (.con w) (Nat.le_trans (Nat.le_succ _) hN)
  | neg _ ih => exact fun e => .neg (ih i hN e)
  | or _ _ ih1 ih2 => exact fun e => .or (ih1 i hN e) (ih2 i hN e)
  | all hq => exact fun e => nomatch hq.symm.trans e
theorem written_wide {N M : Nat} {a : Ty} {ψ : V a → QF V} (h : Written false ψ) (hN : (Ty.pred1 a).ord ≤ N) {Γ : List Ty} (i : Plc Γ a) :
    Wide true N M fun v => ψ (i.get v) := written_wide' h i hN rfl
theorem written2_wide' {q : Bool} {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 q ψ) :
    q = false → Wide true (Ty.pred2 a b).ord ((Ty.pred2 a b).ord + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1 := by
    have la {a b : Ty} : (Ty.pred1 a).ord ≤ (Ty.pred2 a b).ord := Nat.succ_le_succ (le_max_left' _ _)
    have lb {a b : Ty} : (Ty.pred1 b).ord ≤ (Ty.pred2 a b).ord := Nat.succ_le_succ (le_max_right' _ _)
    induction h with
    | fst h => intro e; subst e; exact written_wide h la .z
    | snd h => intro e; subst e; exact written_wide h lb (.s .z)
    | atom P xs _ _ => exact fun _ => .atom P _
    | app2 f => exact fun _ => .app2 (.con f) (.plc .z) (.plc (.s .z)) (Nat.le_refl _)
    | swap f => exact fun _ => .app2 (.con f) (.plc (.s .z)) (.plc .z) (Nat.succ_le_succ (max_le' (le_max_right' _ _) (le_max_left' _ _)))
    | on1 => exact fun _ => .app1 (.plc .z) (.plc (.s .z)) (Nat.le_trans (Nat.le_succ _) la)
    | on1' => exact fun _ => .app1 (.plc (.s .z)) (.plc .z) (Nat.le_trans (Nat.le_succ _) lb)
    | onL w => exact fun _ => .app2 (.plc .z) (.plc (.s .z)) (.con w) (Nat.le_trans (Nat.le_succ _) la)
    | onR w => exact fun _ => .app2 (.plc .z) (.con w) (.plc (.s .z)) (Nat.le_trans (Nat.le_succ _) la)
    | onB => exact fun _ => .app2 (.plc .z) (.plc (.s .z)) (.plc (.s .z)) (Nat.le_trans (Nat.le_succ _) la)
    | onL' w => exact fun _ => .app2 (.plc (.s .z)) (.plc .z) (.con w) (Nat.le_trans (Nat.le_succ _) lb)
    | onR' w => exact fun _ => .app2 (.plc (.s .z)) (.con w) (.plc .z) (Nat.le_trans (Nat.le_succ _) lb)
    | onB' => exact fun _ => .app2 (.plc (.s .z)) (.plc .z) (.plc .z) (Nat.le_trans (Nat.le_succ _) lb)
    | neg _ ih => exact fun e => .neg (ih e)
    | or _ _ ih1 ih2 => exact fun e => .or (ih1 e) (ih2 e)
    | all hq => exact fun e => nomatch hq.symm.trans e
theorem written2_wide {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) :
    Wide true (Ty.pred2 a b).ord ((Ty.pred2 a b).ord + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1 := written2_wide' h rfl
theorem adm2_55 {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) : style55.adm2 0 ψ :=
  ⟨written2_wide h, fun _ => ⟨fun y => written_wide (h.sections.1 y) (Nat.le_refl _) .z, fun x => written_wide (h.sections.2 x)
      (Nat.le_refl _) .z⟩⟩
theorem matrices_55 : Matrices (sys55 (V := V)) :=
  ⟨rfl, fun _ h => written_wide h (Nat.le_refl _) .z, fun _ h => adm2_55 h⟩
theorem below_sysMatrices (N : Nat) : Below true N (sysMatrices (V := V)) :=
  have h1 {a : Ty} {j : Nat} (ψ : V a → QF V) (h : styleMatrices.adm1 j ψ) : style55.adm1 j ψ := h.1 ▸ written_wide h.2 (Nat.le_refl _) .z
  have h2 {a b : Ty} {j : Nat} (ψ : V a → V b → QF V) (h : styleMatrices.adm2 j ψ) : style55.adm2 j ψ := h.1 ▸ adm2_55 h.2
  { red := rfl
    out1 := fun hc _ _ ψ h => (below_55 N).out1 hc ψ (h1 ψ h)
    out2 := fun hc _ _ _ ψ h => (below_55 N).out2 hc ψ (h2 ψ h)
    one := fun hc _ _ l ψ h => (below_55 N).one hc l ψ (h1 ψ h)
    two := fun hc _ _ _ l ψ h => (below_55 N).two hc l ψ (h2 ψ h)
    left := fun hg hc _ _ l ψ h => (below_55 N).left hg hc l ψ (h2 ψ h)
    right := fun hg hc _ _ l ψ h => (below_55 N).right hg hc l ψ (h2 ψ h) }
end

/-! ## The refutation -/
/-- In `sys55`, with ✱13·101 for functions of every order and extensionality added, PM's ✱89·29, ✱89·33 and ✱89·34 are not
    theorems, for relations between individuals, whatever number stands for 3 and for 5, and whatever m > 0 is. -/
theorem s55_not_89 (j m : Nat) (hm : 0 < m) :
    (¬ ∀ V, From (sys55 (V := V)) Ext (p89_29 j m)) ∧ (¬ ∀ V, From (sys55 (V := V)) Ext (p89_33 j m)) ∧
      ¬ ∀ V, From (sys55 (V := V)) Ext (p89_34 j (j + m)) := no_order_enough _ (fun N _ => below_55 N) j m hm
/-- The same for the map's system with comprehension for matrices alone. -/
theorem sysMatrices_not_89 (j m : Nat) (hm : 0 < m) :
    (¬ ∀ V, From (sysMatrices (V := V)) Ext (p89_29 j m)) ∧ (¬ ∀ V, From (sysMatrices (V := V)) Ext (p89_33 j m)) ∧
      ¬ ∀ V, From (sysMatrices (V := V)) Ext (p89_34 j (j + m)) := no_order_enough _ (fun N _ => below_sysMatrices N) j m hm
end WithoutRed
end PM
