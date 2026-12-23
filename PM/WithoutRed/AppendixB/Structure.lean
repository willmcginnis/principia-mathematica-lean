import PM.WithoutRed.Induction.Forcing
import PM.WithoutRed.AppendixB.Grammar
/-!
  Structures for the grammar of PM/WithoutRed/AppendixB/Grammar.lean, and what is true in them.

  The truth values are those of PM/WithoutRed/Induction/Forcing.lean, over any set of conditions.
  - `D a`: the values of a type a, of whatever order. The individuals are given with an equality (`Inds`). A function is any function on all
    the values of its arguments that respects their equality, and two functions are equal if they have the same values for all arguments.
    So extensionality is true, as the systems have it: it asks for agreement at the arguments of every order.
  - `Frame`: a number N, and for each type a part `Lo` of its values. A variable of order N at most takes the values in `Lo`, one of higher
    order takes all values.
  - A sign `x̂(Bx)` has for its value the function whose value at every argument is that of Bx (`eval`).

  So a function has a value for every argument, whatever the orders, and that is the grammar. What has to be shown of a frame is that a
  sign in low variables has a value in `Lo` (`Frame.Closed`); then comprehension is true (`compr_true`). ✱13·101 is true for a type if
  "equal to d" is in `Lo` whenever d is (`leib_true`).

  PM/WithoutRed/AppendixB/Refuted.lean and PM/WithoutRed/AppendixB/Support.lean have the frames that are used.
-/
namespace PM
namespace AppendixB
open WithoutRed
variable {P : Conds}

/-- "Some value of the family", with a double negation. -/
abbrev some' {I : Type} (f : I → FV P) : FV P := (FV.all fun i => (f i).neg).neg
theorem some_intro {I : Type} {f : I → FV P} (i : I) {c : P.C} (h : (f i).val c) : (some' f).val c := fun _ hr k =>
  k i _ (P.refl _) ((f i).mono hr h)
theorem some_elim {I : Type} {f : I → FV P} {q : FV P} {c : P.C} (h : (some' f).val c)
    (k : ∀ i r, P.Ext r c → (f i).val r → q.val r) : q.val c := q.reg fun t ht hn => h t ht fun i r hr hi =>
  hn r hr (k i r (P.trans ht hr) hi)

theorem or_left {p q : FV P} {c : P.C} (h : p.val c) : (p.or q).val c := fun t ht k => k.1 t (P.refl t) (p.mono ht h)

/-! ## The values, and their equality -/
set_option genInjectivity false in
/-- Individuals, and the truth value of their equality. -/
structure Inds (P : Conds) where
  I : Type
  pt : I
  eq : I → I → FV P
  refl : ∀ (x : I) (c : P.C), (eq x x).val c
  symm : ∀ {x y : I} {c : P.C}, (eq x y).val c → (eq y x).val c
  trans : ∀ {x y z : I} {c : P.C}, (eq x y).val c → (eq y z).val c → (eq x z).val c
set_option genInjectivity false in
structure Dom (P : Conds) where
  D : Type
  eq : D → D → FV P
def dom (J : Inds P) : STy → Dom P
  | .ind => ⟨J.I, J.eq⟩
  | .fn1 a => ⟨{ f : (dom J a).D → FV P // ∀ x x' c, ((dom J a).eq x x').val c → FV.EqAt c (f x) (f x') },
      fun f h => FV.all fun x => (f.1 x).same (h.1 x)⟩
  | .fn2 a b => ⟨{ f : (dom J a).D → (dom J b).D → FV P // ∀ x x' y y' c, ((dom J a).eq x x').val c → ((dom J b).eq y y').val c →
        FV.EqAt c (f x y) (f x' y') },
      fun f h => FV.all fun x => FV.all fun y => (f.1 x y).same (h.1 x y)⟩
variable {J : Inds P}
abbrev D (J : Inds P) (a : STy) : Type := (dom J a).D
/-- x and y are equal at the condition c. -/
def EqD {a : STy} (x y : D J a) (c : P.C) : Prop := ((dom J a).eq x y).val c
def fun1 {a : STy} (f : D J (.fn1 a)) (x : D J a) : FV P := f.1 x
def fun2 {a b : STy} (f : D J (.fn2 a b)) (x : D J a) (y : D J b) : FV P := f.1 x y
theorem eqD1 {a : STy} {f h : D J (.fn1 a)} {c : P.C} : EqD f h c ↔ ∀ x, FV.EqAt c (fun1 f x) (fun1 h x) :=
  ⟨fun k x => FV.same_iff.mp (k x), fun k x => FV.same_iff.mpr (k x)⟩
theorem eqD2 {a b : STy} {f h : D J (.fn2 a b)} {c : P.C} : EqD f h c ↔ ∀ x y, FV.EqAt c (fun2 f x y) (fun2 h x y) :=
  ⟨fun k x y => FV.same_iff.mp (k x y), fun k x y => FV.same_iff.mpr (k x y)⟩
theorem EqD.mono {a : STy} {x y : D J a} {c c' : P.C} (h : EqD x y c) (hc : P.Ext c' c) : EqD x y c' := ((dom J a).eq x y).mono hc h
theorem EqD.refl : {a : STy} → (x : D J a) → (c : P.C) → EqD x x c
  | .ind, x, c => J.refl x c
  | .fn1 _, _, _ => eqD1.mpr fun _ => .refl _
  | .fn2 _ _, _, _ => eqD2.mpr fun _ _ => .refl _
theorem EqD.symm : {a : STy} → {x y : D J a} → {c : P.C} → EqD x y c → EqD y x c
  | .ind, _, _, _, h => J.symm h
  | .fn1 _, _, _, _, h => eqD1.mpr fun x => (eqD1.mp h x).symm
  | .fn2 _ _, _, _, _, h => eqD2.mpr fun x y => (eqD2.mp h x y).symm
theorem EqD.trans : {a : STy} → {x y z : D J a} → {c : P.C} → EqD x y c → EqD y z c → EqD x z c
  | .ind, _, _, _, _, h, k => J.trans h k
  | .fn1 _, _, _, _, _, h, k => eqD1.mpr fun x => (eqD1.mp h x).trans (eqD1.mp k x)
  | .fn2 _ _, _, _, _, _, h, k => eqD2.mpr fun x y => (eqD2.mp h x y).trans (eqD2.mp k x y)
theorem EqD.app1 {a : STy} {f g : D J (.fn1 a)} {x y : D J a} {c : P.C} (h : EqD f g c) (k : EqD x y c) : FV.EqAt c (fun1 f x) (fun1 g y) :=
  (eqD1.mp h x).trans (g.2 _ _ c k)
theorem EqD.app2 {a b : STy} {f g : D J (.fn2 a b)} {x y : D J a} {z w : D J b} {c : P.C} (h : EqD f g c) (k : EqD x y c) (l : EqD z w c) :
    FV.EqAt c (fun2 f x z) (fun2 g y w) := (eqD2.mp h x z).trans (g.2 _ _ _ _ c k l)
/-- "Equal to d". -/
def eqTo {a : STy} (d : D J a) : D J (.fn1 a) := ⟨(dom J a).eq d, fun _ _ _ (h : EqD _ _ _) _ hc =>
  ⟨fun k => EqD.trans k (h.mono hc), fun k => EqD.trans k (h.mono hc).symm⟩⟩

/-! ## The function that a sign stands for -/
@[reducible] def Resp1 {a : STy} (g : D J a → FV P) : Prop := ∀ {x x' : D J a} {c : P.C}, EqD x x' c → FV.EqAt c (g x) (g x')
@[reducible] def Resp2 {a b : STy} (g : D J a → D J b → FV P) : Prop := ∀ {x x' : D J a} {y y' : D J b} {c : P.C}, EqD x x' c → EqD y y' c →
  FV.EqAt c (g x y) (g x' y')
/-- "g holds of something equal to x". If g respects equality, this function has the values of g. -/
def hull1 {a : STy} (g : D J a → FV P) : D J (.fn1 a) := ⟨fun x => some' fun x' => ((dom J a).eq x x').and (g x'),
  fun _ _ _ (h : EqD _ _ _) _ hc =>
    ⟨fun k => some_elim k fun x' _ hr hp => some_intro x' ⟨((h.mono hc).mono hr).symm.trans hp.1, hp.2⟩,
     fun k => some_elim k fun x' _ hr hp => some_intro x' ⟨((h.mono hc).mono hr).trans hp.1, hp.2⟩⟩⟩
def hull2 {a b : STy} (g : D J a → D J b → FV P) : D J (.fn2 a b) :=
  ⟨fun x y => some' fun z : D J a × D J b => (((dom J a).eq x z.1).and ((dom J b).eq y z.2)).and (g z.1 z.2),
   fun _ _ _ _ _ (h : EqD _ _ _) (h' : EqD _ _ _) _ hc =>
    ⟨fun k => some_elim k fun z _ hr hp => some_intro z
      ⟨⟨((h.mono hc).mono hr).symm.trans hp.1.1, ((h'.mono hc).mono hr).symm.trans hp.1.2⟩, hp.2⟩,
     fun k => some_elim k fun z _ hr hp => some_intro z ⟨⟨((h.mono hc).mono hr).trans hp.1.1, ((h'.mono hc).mono hr).trans hp.1.2⟩, hp.2⟩⟩⟩
theorem hull1_eqv {a : STy} {g : D J a → FV P} (hg : Resp1 g) (x : D J a) : FV.Eqv (fun1 (hull1 g) x) (g x) := fun c =>
  ⟨fun k => some_elim k fun _ r _ hp => (hg (c := r) hp.1 r (P.refl r)).mpr hp.2, fun k => some_intro x ⟨EqD.refl x c, k⟩⟩
theorem hull2_eqv {a b : STy} {g : D J a → D J b → FV P} (hg : Resp2 g) (x : D J a) (y : D J b) :
    FV.Eqv (fun2 (hull2 g) x y) (g x y) := fun c =>
  ⟨fun k => some_elim k fun _ r _ hp => (hg (c := r) hp.1.1 hp.1.2 r (P.refl r)).mpr hp.2,
   fun k => some_intro (f := fun z : D J a × D J b => (((dom J a).eq x z.1).and ((dom J b).eq y z.2)).and (g z.1 z.2)) (x, y)
     ⟨⟨EqD.refl x c, EqD.refl y c⟩, k⟩⟩
theorem hull1_congr {a : STy} {g h : D J a → FV P} {c : P.C} (e : ∀ x, FV.EqAt c (g x) (h x)) : EqD (hull1 g) (hull1 h) c :=
  eqD1.mpr fun _ => (FV.EqAt.all fun x' => ((FV.EqAt.refl _).and (e x')).neg).neg
theorem hull2_congr {a b : STy} {g h : D J a → D J b → FV P} {c : P.C} (e : ∀ x y, FV.EqAt c (g x y) (h x y)) : EqD (hull2 g) (hull2 h) c :=
  eqD2.mpr fun _ _ => (FV.EqAt.all fun z : D J a × D J b => ((FV.EqAt.refl _).and (e z.1 z.2)).neg).neg

/-! ## The structure -/
set_option genInjectivity false in
/-- What the variables take: those of order N at most the values in `Lo`, the others all values. Every individual is in `Lo`. -/
structure Frame (J : Inds P) where
  N : Nat
  Lo : (a : STy) → D J a → Prop
  ind : ∀ d : D J .ind, Lo .ind d
/-- The values of a variable of the type a and the order o. -/
abbrev Val (F : Frame J) : Vars := fun a o => { d : D J a // lev o ≤ F.N → F.Lo a d }
/-- What an expression stands for: a truth value, or a value of its type. -/
@[reducible] def Sem (J : Inds P) : Kd → Type
  | .fm => FV P
  | .tm a => D J a
variable {F : Frame J}
/-- Any value, for a variable of an order above N, or of the one order of individuals. -/
def anyV (F : Frame J) : {a : STy} → D J a → Any (Val F) a
  | .ind, d => ⟨(), d, fun _ => F.ind d⟩
  | .fn1 _, d => ⟨F.N, d, fun k => (Nat.not_succ_le_self _ k).elim⟩
  | .fn2 _ _, d => ⟨F.N, d, fun k => (Nat.not_succ_le_self _ k).elim⟩
theorem anyV_d : {a : STy} → (d : D J a) → (anyV F d).v.1 = d
  | .ind, _ => rfl
  | .fn1 _, _ => rfl
  | .fn2 _ _, _ => rfl
def eval : {κ : Kd} → Ex (Val F) κ → Sem J κ
  | _, .var _ x => x.1
  | _, .abs1 B => hull1 fun d => eval (B _ (anyV F d).v)
  | _, .abs2 B => hull2 fun d e => eval (B _ (anyV F d).v _ (anyV F e).v)
  | _, .app1 f x => fun1 (eval f) (eval x)
  | _, .app2 f x y => fun2 (eval f) (eval x) (eval y)
  | _, .neg p => (eval p).neg
  | _, .or p q => (eval p).or (eval q)
  | _, .all _ φ => FV.all fun x => eval (φ x)

/-! ## Every expression written out respects equality -/
/-- The terms v and w have equal values at c. -/
@[reducible] def TEq (c : P.C) : {Γ : List STy} → TEnv (Val F) Γ → TEnv (Val F) Γ → Prop
  | [], _, _ => True
  | _ :: _, v, w => EqD (eval v.1) (eval w.1) c ∧ TEq c v.2 w.2
@[reducible] def SEq (c : P.C) : {κ : Kd} → Sem J κ → Sem J κ → Prop
  | .fm, p, q => FV.EqAt c p q
  | .tm _, x, y => EqD x y c
theorem TEq.refl (c : P.C) : {Γ : List STy} → (v : TEnv (Val F) Γ) → TEq c v v
  | [], _ => trivial
  | _ :: _, v => ⟨EqD.refl _ c, TEq.refl c v.2⟩
theorem plc_eq {c : P.C} : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v w : TEnv (Val F) Γ} → TEq c v w → EqD (eval (i.get v))
    (eval (i.get w)) c
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_eq i h.2
theorem resp {M : Nat} {Γ : List STy} {κ : Kd} {φ : TEnv (Val F) Γ → Ex (Val F) κ} (h : Wr M φ) {c : P.C} :
    ∀ {v w}, TEq c v w → SEq c (eval (φ v)) (eval (φ w)) := by
  induction h with
  | plc i => exact fun e => plc_eq i e
  | abs1 _ ih => exact fun e => hull1_congr fun _ => ih ⟨EqD.refl _ c, e⟩
  | abs2 _ ih => exact fun e => hull2_congr fun _ _ => ih ⟨EqD.refl _ c, EqD.refl _ c, e⟩
  | app1 _ _ ih1 ih2 => exact fun e => (ih1 e).app1 (ih2 e)
  | app2 _ _ _ ih1 ih2 ih3 => exact fun e => (ih1 e).app2 (ih2 e) (ih3 e)
  | neg _ ih => exact fun e => (ih e).neg
  | or _ _ ih1 ih2 => exact fun e => (ih1 e).or (ih2 e)
  | all _ _ _ ih => exact fun e => .all fun _ => ih ⟨EqD.refl _ c, e⟩
/-- Bx respects equality as a function of the value of x, and so x̂(Bx) has the values of Bx. -/
theorem resp1 {M : Nat} {Γ : List STy} {a : STy} {φ : TEnv (Val F) (a :: Γ) → BF (Val F)} (h : Wr M φ) (v : TEnv (Val F) Γ) :
    Resp1 fun d : D J a => eval (φ (.var _ (anyV F d).v, v)) := fun {x x' c} e =>
  resp h ⟨(show EqD (anyV F x).v.1 (anyV F x').v.1 c from (anyV_d (F := F) x).symm ▸ (anyV_d (F := F) x').symm ▸ e), TEq.refl c v⟩
theorem resp2 {M : Nat} {Γ : List STy} {a b : STy} {φ : TEnv (Val F) (a :: b :: Γ) → BF (Val F)} (h : Wr M φ) (v : TEnv (Val F) Γ) :
    Resp2 fun (d : D J a) (e : D J b) => eval (φ (.var _ (anyV F d).v, .var _ (anyV F e).v, v)) := fun {x x' y y' c} e e' =>
  resp h ⟨(show EqD (anyV F x).v.1 (anyV F x').v.1 c from (anyV_d (F := F) x).symm ▸ (anyV_d (F := F) x').symm ▸ e),
    (show EqD (anyV F y).v.1 (anyV F y').v.1 c from (anyV_d (F := F) y).symm ▸ (anyV_d (F := F) y').symm ▸ e'), TEq.refl c v⟩
theorem sign1 {M : Nat} {Γ : List STy} {a : STy} {φ : TEnv (Val F) (a :: Γ) → BF (Val F)} (h : Wr M φ) (v : TEnv (Val F) Γ)
    (t : Tm (Val F) a) :
    FV.Eqv (fun1 (eval (.abs1 fun o x => φ (.var o x, v))) (eval t)) (eval (φ (t, v))) :=
  (hull1_eqv (resp1 h v) (eval t)).trans fun c => resp h (c := c) (v := (.var _ (anyV F (eval t)).v, v)) (w := (t, v))
    ⟨(show EqD (anyV F (eval t)).v.1 (eval t) c from (anyV_d (F := F) (eval t)).symm ▸ EqD.refl _ c), TEq.refl c v⟩ c (P.refl c)
theorem sign2 {M : Nat} {Γ : List STy} {a b : STy} {φ : TEnv (Val F) (a :: b :: Γ) → BF (Val F)} (h : Wr M φ) (v : TEnv (Val F) Γ)
    (t : Tm (Val F) a) (s : Tm (Val F) b) :
    FV.Eqv (fun2 (eval (.abs2 fun o x u y => φ (.var o x, .var u y, v))) (eval t) (eval s)) (eval (φ (t, s, v))) :=
  (hull2_eqv (resp2 h v) (eval t) (eval s)).trans fun c => resp h (c := c)
    (v := (.var _ (anyV F (eval t)).v, .var _ (anyV F (eval s)).v, v)) (w := (t, s, v))
    ⟨(show EqD (anyV F (eval t)).v.1 (eval t) c from (anyV_d (F := F) (eval t)).symm ▸ EqD.refl _ c),
      (show EqD (anyV F (eval s)).v.1 (eval s) c from (anyV_d (F := F) (eval s)).symm ▸ EqD.refl _ c), TEq.refl c v⟩ c (P.refl c)

/-! ## Soundness -/
theorem and_val {p q : BF (Val F)} {c : P.C} : (eval (and p q)).val c ↔ (eval p).val c ∧ (eval q).val c :=
  ⟨fun h => have h := FV.negneg_elim h; ⟨FV.negneg_elim h.1, FV.negneg_elim h.2⟩,
   fun h => FV.negneg_intro ⟨FV.negneg_intro h.1, FV.negneg_intro h.2⟩⟩
theorem iff_val {p q : BF (Val F)} {c : P.C} : (eval (iff p q)).val c ↔ FV.EqAt c (eval p) (eval q) :=
  and_val.trans (FV.same_iff (x := eval p) (y := eval q))
/-- What follows from formulas true in the structure is true in it, extensionality being used or not. -/
theorem sound_of {E : Prop} {A : BF (Val F) → Prop} (hA : ∀ {p}, A p → (eval p).Valid) {p : BF (Val F)} (h : BThm E A p) :
    (eval p).Valid := by
  induction h with
  | ax h => exact hA h
  | mp _ _ ih1 ih2 => exact FV.valid_mp ih1 ih2
  | taut p => exact FV.valid_imp fun _ h => FV.ax_taut h
  | add p q => exact FV.valid_imp fun _ h => FV.ax_add h
  | perm p q => exact FV.valid_imp fun _ h => FV.ax_perm h
  | assoc p q r => exact FV.valid_imp fun _ h => FV.ax_assoc h
  | sum p q r => exact FV.valid_imp fun _ h => FV.ax_sum h
  | inst φ y => exact FV.valid_imp fun _ h => h y
  | gen _ ih => exact FV.valid_all ih
  | distrib p φ => exact FV.valid_imp fun _ h => FV.ax_distrib h
  | conv1 h v t => exact fun _ => iff_val.mpr (sign1 h v t).at
  | conv2 h v t s => exact fun _ => iff_val.mpr (sign2 h v t s).at
  | ext1 _ p P Q hψ v _ ih =>
    -- each value is taken by a variable of some order
    exact FV.valid_imp fun c hp => FV.imp_intro fun t ht => (resp hψ (v := (P, v)) (w := (Q, v)) ⟨eqD1.mpr fun d =>
      (anyV_d (F := F) d) ▸ iff_val.mp (FV.imp_elim (ih (anyV F d).o c) (Conds.refl _ c) hp (anyV F d).v), TEq.refl c v⟩ t ht).mp
  | ext2 _ p P Q hψ v _ ih =>
    exact FV.valid_imp fun c hp => FV.imp_intro fun t ht => (resp hψ (v := (P, v)) (w := (Q, v)) ⟨eqD2.mpr fun d e =>
      (anyV_d (F := F) d) ▸ (anyV_d (F := F) e) ▸ iff_val.mp
        (FV.imp_elim (ih (anyV F d).o (anyV F e).o c) (Conds.refl _ c) hp (anyV F d).v (anyV F e).v),
      TEq.refl c v⟩ t ht).mp

/-- The value of a term in variables of order N at most is in `Lo`, if its apparent variables are of lower order than N + s. -/
def Frame.Closed (F : Frame J) (s : Nat) : Prop := ∀ {M : Nat} {Γ : List STy} {a : STy} {t : TEnv (Val F) Γ → Tm (Val F) a}, Wr M t →
  M ≤ F.N + s → ∀ v : Env (Val F) Γ, v.le F.N → F.Lo a (eval (t v.tm))
theorem compr_true {s : Nat} (hF : F.Closed s) {p : BF (Val F)} : Compr s p → (eval p).Valid
  | .one (a := a) (φ := φ) k v w h hv hψ => FV.valid_imp fun c l =>
      let f : Val F (.fn1 a) k := ⟨_, fun hk => hF h.abs1 (Nat.add_le_add_right hk s) v (Env.le_mono hk hv)⟩
      (resp hψ (v := (.var k f, w)) (w := (.abs1 fun o x => φ (.var o x, v.tm), w)) ⟨EqD.refl f.1 c, TEq.refl c w⟩ c (P.refl c)).mp (l f)
  | .two (a := a) (b := b) (φ := φ) k v w h hv hψ => FV.valid_imp fun c l =>
      let f : Val F (.fn2 a b) k := ⟨_, fun hk => hF h.abs2 (Nat.add_le_add_right hk s) v (Env.le_mono hk hv)⟩
      (resp hψ (v := (.var k f, w)) (w := (.abs2 fun o x u y => φ (.var o x, .var u y, v.tm), w))
        ⟨EqD.refl f.1 c, TEq.refl c w⟩ c (P.refl c)).mp (l f)
theorem leib_true {s : Nat} (hF : F.Closed s) {a : STy} (ha : ∀ d, F.Lo a d → F.Lo (.fn1 a) (eqTo d)) {k : Nat} {p : BF (Val F)} :
    LeibAt a k p → (eval p).Valid
  | .mk (s := x) (t := y) v w hx _ hv hψ => FV.valid_imp fun c l => FV.imp_intro fun t ht =>
      (resp hψ (v := (x v.tm, w)) (w := (y v.tm, w)) ⟨FV.imp_elim
        (l ⟨eqTo (eval (x v.tm)), fun hk => ha _ (hF hx (Nat.le_trans hk (Nat.le_add_right _ _)) v (Env.le_mono hk hv))⟩) (P.refl c)
        (EqD.refl (eval (x v.tm)) c), TEq.refl c w⟩ t ht).mp
/-- The values of the variables are not wanting. -/
theorem val_some (hF : F.Closed 1) : (a : STy) → (o : Ord a) → Nonempty (Val F a o)
  | .ind, _ => ⟨J.pt, fun _ => F.ind _⟩
  | .fn1 a, _ => ⟨_, fun hk => hF (Γ := []) (t := fun _ => .abs1 fun o x => idn 0 (.var o x) (.var o x))
      (.abs1 (φ := fun v => idn (a := a) 0 v.1 v.1) (.all (a := .fn1 a) 0 (Nat.lt_succ_self 1) ((Wr.app1 .v0 .v1).imp (.app1 .v0 .v1))))
      (Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk)) () trivial⟩
  | .fn2 a b, _ => ⟨_, fun hk => hF (Γ := []) (t := fun _ => .abs2 fun o x _ _ => idn 0 (.var o x) (.var o x))
      (.abs2 (a := a) (b := b) (φ := fun v => idn (a := a) 0 v.1 v.1)
        (.all (a := .fn1 a) 0 (Nat.lt_succ_self 1) ((Wr.app1 .v0 .v1).imp (.app1 .v0 .v1))))
      (Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk)) () trivial⟩
/-- What is false in a structure in which a system is true is not a theorem of the system. -/
theorem not_provable (hF : F.Closed 1) {S : {V : Vars} → BF V → Prop} (hS : ∀ {p : BF (Val F)}, S p → (eval p).Valid)
    {p : (V : Vars) → BF V}
    (h : ¬ (eval (p (Val F))).Valid) : ¬ Provable S p := fun H => h (sound_of hS (H _ (val_some hF)))

/-! ## `ExtAt` -/
/-- Any value, for an order that is not below N' > N. -/
theorem topV {N' : Nat} (h : F.N < N') : {a : STy} → (o : Ord a) → Top N' o → (d : D J a) → ∃ x : Val F a o, x.1 = d
  | .ind, _, _, d => ⟨⟨d, fun _ => F.ind d⟩, rfl⟩
  | .fn1 _, _, l, d => ⟨⟨d, fun k => (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h l) k).elim⟩, rfl⟩
  | .fn2 _ _, _, l, d => ⟨⟨d, fun k => (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h l) k).elim⟩, rfl⟩
/-- A formula in variables of order N at most does not tell apart two functions in `Lo` that have the same values for the
    arguments in `Lo`. -/
structure Frame.Blind (F : Frame J) : Prop where
  one : ∀ {M : Nat} {Δ : List STy} {a : STy} {ψ : TEnv (Val F) (.fn1 a :: Δ) → BF (Val F)}, Wr M ψ → M ≤ F.N + 1 →
    ∀ {f g : Tm (Val F) (.fn1 a)},
    F.Lo _ (eval f) → F.Lo _ (eval g) → ∀ w : Env (Val F) Δ, w.le F.N → ∀ {c : P.C},
    (∀ x, F.Lo a x → FV.EqAt c (fun1 (eval f) x) (fun1 (eval g) x)) → FV.EqAt c (eval (ψ (f, w.tm))) (eval (ψ (g, w.tm)))
  two : ∀ {M : Nat} {Δ : List STy} {a b : STy} {ψ : TEnv (Val F) (.fn2 a b :: Δ) → BF (Val F)}, Wr M ψ → M ≤ F.N + 1 →
    ∀ {f g : Tm (Val F) (.fn2 a b)}, F.Lo _ (eval f) → F.Lo _ (eval g) → ∀ w : Env (Val F) Δ, w.le F.N → ∀ {c : P.C},
    (∀ x y, F.Lo a x → F.Lo b y → FV.EqAt c (fun2 (eval f) x y) (fun2 (eval g) x y)) → FV.EqAt c (eval (ψ (f, w.tm))) (eval (ψ (g, w.tm)))
/-- `ExtAt d` is true if N is d at most, and if d is 0 and the frame is blind in this sense. -/
theorem extAt_true (hF : F.Closed 1) {d : Nat} (h : F.N ≤ d ∨ F.Blind) {p : BF (Val F)} : ExtAt d p → (eval p).Valid
  | .one (P := f) (Q := g) (ψ := ψ) N' o v w h1 ho hf hg hv hψ hw => FV.valid_imp fun c l => FV.imp_intro fun t ht => by
    have l (x : Val F _ o) : FV.EqAt c (fun1 (eval (f v.tm)) x.1) (fun1 (eval (g v.tm)) x.1) := iff_val.mp (l x)
    refine ((?_ : FV.EqAt c (eval (ψ (f v.tm, w.tm))) (eval (ψ (g v.tm, w.tm)))) t ht).mp
    have high (hN : F.N < N' + d) : FV.EqAt c (eval (ψ (f v.tm, w.tm))) (eval (ψ (g v.tm, w.tm))) :=
      resp hψ ⟨eqD1.mpr fun d' => by
        have ⟨x, hx⟩ := topV hN o ho d'
        exact hx ▸ l x, TEq.refl c w.tm⟩
    cases h with
    | inl h => exact high (Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_left h1))
    | inr h =>
      cases Nat.lt_or_ge F.N (N' + d) with
      | inl hN => exact high hN
      | inr hN =>
        have hN := Nat.le_trans (Nat.le_add_right _ _) hN
        have hN1 := Nat.succ_le_succ hN
        exact h.one hψ hN1 (hF hf hN1 v (Env.le_mono hN hv)) (hF hg hN1 v (Env.le_mono hN hv)) w (Env.le_mono hN hw)
          (fun x hx => l ⟨x, fun _ => hx⟩)
  | .two (P := f) (Q := g) (ψ := ψ) N' o u v w h1 ho hu hf hg hv hψ hw => FV.valid_imp fun c l => FV.imp_intro fun t ht => by
    have l (x : Val F _ o) (y : Val F _ u) : FV.EqAt c (fun2 (eval (f v.tm)) x.1 y.1) (fun2 (eval (g v.tm)) x.1 y.1) := iff_val.mp (l x y)
    refine ((?_ : FV.EqAt c (eval (ψ (f v.tm, w.tm))) (eval (ψ (g v.tm, w.tm)))) t ht).mp
    have high (hN : F.N < N' + d) : FV.EqAt c (eval (ψ (f v.tm, w.tm))) (eval (ψ (g v.tm, w.tm))) :=
      resp hψ ⟨eqD2.mpr fun d' e' => by
        have ⟨x, hx⟩ := topV hN o ho d'
        have ⟨y, hy⟩ := topV hN u hu e'
        exact hx ▸ hy ▸ l x y, TEq.refl c w.tm⟩
    cases h with
    | inl h => exact high (Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_left h1))
    | inr h =>
      cases Nat.lt_or_ge F.N (N' + d) with
      | inl hN => exact high hN
      | inr hN =>
        have hN := Nat.le_trans (Nat.le_add_right _ _) hN
        have hN1 := Nat.succ_le_succ hN
        exact h.two hψ hN1 (hF hf hN1 v (Env.le_mono hN hv)) (hF hg hN1 v (Env.le_mono hN hv)) w (Env.le_mono hN hw)
          (fun x y hx hy => l ⟨x, fun _ => hx⟩ ⟨y, fun _ => hy⟩)
/-- When the two wider systems are true. -/
theorem wideInd_true (hF : F.Closed 1) (hI : ∀ d, F.Lo (.fn1 .ind) (eqTo d)) (hB : F.Blind) {p : BF (Val F)} : wideInd p → (eval p).Valid
  | .sys (.compr h) => compr_true hF h
  | .sys (.leib ha h) => leib_true hF (fun d _ => by subst ha; exact hI d) h
  | .ext h => extAt_true hF (.inr hB) h
theorem wideAll_true (hF : F.Closed 1) (hT : ∀ (a : STy) (d : D J a), F.Lo a d → F.Lo (.fn1 a) (eqTo d)) (hN : F.N ≤ 1) {p : BF (Val F)} :
    wideAll p → (eval p).Valid
  | .sys (.compr h) => compr_true hF h
  | .sys (.leib _ h) => leib_true hF (hT _) h
  | .ext h => extAt_true hF (.inl hN) h
end AppendixB
end PM
