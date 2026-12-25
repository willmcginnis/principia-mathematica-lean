import PM.WithoutRed.OneStep.Product
/-!
  Every function of one or two members of a type a that is written as below is given, if `LAt a` is supposed
  (PM/WithoutRed/OneStep/Product.lean says how).

  `Fml V a Γ` is a formula written out. Its apparent variables are for members of a, classes of them and relations between them. An assigned
  function may be of any type, of an order that exceeds that of a by 2 at most: 2, if a is the type of individuals. What it is applied to is
  a member of a, a relation, or itself assigned; if it is not assigned, the function is predicative.

  A bound class stands only in "x is a member of it". So `(μ) . F!μ`, with F! an assigned function of classes, is not a formula of `Fml`.
  The reason is the reading: the third reading grants no function of x and S with a class as apparent variable, so in the products a class is
  written as the x with xDx, D a relation (`Fml.tr`), and F! cannot be applied to that.
-/
namespace PM
namespace WithoutRed
open QF

/-! ## The formulas -/
/-- The kinds of variable: members of a, classes of them, relations between them -/
inductive Kd where
  | el | cls | rel
def Kd.ty (a : Ty) : Kd → Ty
  | .el => a
  | .cls => Ty.pred1 a
  | .rel => Rl a
/-- The type of what stands for it in the products: for a class a relation -/
def Kd.as (a : Ty) : Kd → Ty
  | .el => a
  | .cls => Rl a
  | .rel => Rl a
set_option genInjectivity false in
/-- a place of a kind among those of Γ -/
inductive KPl : List Kd → Kd → Type where
  | z {κ : Kd} {Γ : List Kd} : KPl (κ :: Γ) κ
  | s {κ ρ : Kd} {Γ : List Kd} : KPl Γ κ → KPl (ρ :: Γ) κ
def KEnv (V : Ty → Type) (a : Ty) : List Kd → Type
  | [] => Unit
  | κ :: Γ => V (κ.ty a) × KEnv V a Γ
def KPl.get {V : Ty → Type} {a : Ty} : {Γ : List Kd} → {κ : Kd} → KPl Γ κ → KEnv V a Γ → V (κ.ty a)
  | _, _, .z, e => e.1
  | _, _, .s i, e => i.get e.2
set_option genInjectivity false in
/-- What an assigned function may be applied to: a member of a or a relation, that is a place, or anything assigned -/
inductive KArg (V : Ty → Type) (a : Ty) (Γ : List Kd) : Ty → Type where
  | el : KPl Γ .el → KArg V a Γ a
  | rel : KPl Γ .rel → KArg V a Γ (Rl a)
  | con {τ : Ty} : V τ → KArg V a Γ τ
def KArg.IsCon {V : Ty → Type} {a : Ty} {Γ : List Kd} {τ : Ty} : KArg V a Γ τ → Prop
  | .el _ => False
  | .rel _ => False
  | .con _ => True
def KArg.get {V : Ty → Type} {a : Ty} {Γ : List Kd} {τ : Ty} : KArg V a Γ τ → KEnv V a Γ → V τ
  | .el i, e => i.get e
  | .rel i, e => i.get e
  | .con c, _ => c
set_option genInjectivity false in
inductive Fml (V : Ty → Type) (a : Ty) : List Kd → Type where
  | atom {Γ : List Kd} (p : String) (xs : List (KArg V a Γ .ind)) : Fml V a Γ
  /-- x is a member of the class μ -/
  | mem {Γ : List Kd} (μ : KPl Γ .cls) (x : KArg V a Γ a) : Fml V a Γ
  /-- xRy -/
  | rl {Γ : List Kd} (R : KPl Γ .rel) (x y : KArg V a Γ a) : Fml V a Γ
  /-- an assigned function -/
  | app1 {Γ : List Kd} {τ : Ty} {k : Nat} (f : V (.fn1 τ k)) (x : KArg V a Γ τ) : (Ty.fn1 τ k).ord ≤ a.ord + 2 → (x.IsCon ∨ k = 0) → Fml V a Γ
  | app2 {Γ : List Kd} {τ σ : Ty} {k : Nat} (f : V (.fn2 τ σ k)) (x : KArg V a Γ τ) (y : KArg V a Γ σ) : (Ty.fn2 τ σ k).ord ≤ a.ord + 2 →
      ((x.IsCon ∧ y.IsCon) ∨ k = 0) → Fml V a Γ
  | neg {Γ : List Kd} : Fml V a Γ → Fml V a Γ
  | or {Γ : List Kd} : Fml V a Γ → Fml V a Γ → Fml V a Γ
  | all {Γ : List Kd} (κ : Kd) : Fml V a (κ :: Γ) → Fml V a Γ
section
variable {V : Ty → Type} {S : Sys V} {a : Ty}
/-- the formula at these values for its places -/
def Fml.den : {Γ : List Kd} → Fml V a Γ → KEnv V a Γ → QF V
  | _, .atom p xs, e => .atom p (xs.map (·.get e))
  | _, .mem μ x, e => .app1 (k := 0) (show V (Ty.pred1 a) from μ.get e) (x.get e)
  | _, .rl R x y, e => .app2 (k := 0) (show V (Rl a) from R.get e) (x.get e) (y.get e)
  | _, .app1 f x _ _, e => .app1 f (x.get e)
  | _, .app2 f x y _ _, e => .app2 f (x.get e) (y.get e)
  | _, .neg A, e => .neg (A.den e)
  | _, .or A B, e => .or (A.den e) (B.den e)
  | _, .all κ A, e => .all fun z : V (κ.ty a) => A.den (z, e)

/-! ## The same with relations for the classes -/
/-- What is put for each place -/
abbrev KPut (V : Ty → Type) (a : Ty) (Γ : List Kd) (Δ : List Ty) : Type := ∀ κ, KPl Γ κ → Term V Δ (κ.as a)
def Term.shift {Δ : List Ty} {τ σ : Ty} : Term V Δ τ → Term V (σ :: Δ) τ
  | .place i => .place (.s i)
  | .var c => .var c
theorem Term.shift_get {Δ : List Ty} {τ σ : Ty} (z : V σ) (e : Env V Δ) : (t : Term V Δ τ) → (t.shift (σ := σ)).get (z, e) = t.get e
  | .place _ => rfl
  | .var _ => rfl
def KPut.up {Γ : List Kd} {Δ : List Ty} (ρ : Kd) (σ : KPut V a Γ Δ) : KPut V a (ρ :: Γ) (ρ.as a :: Δ)
  | _, .z => .place .z
  | κ, .s i => (σ κ i).shift
def KArg.tr {Γ : List Kd} {Δ : List Ty} (σ : KPut V a Γ Δ) {τ : Ty} : KArg V a Γ τ → Term V Δ τ
  | .el i => σ .el i
  | .rel i => σ .rel i
  | .con c => .var c
def Fml.tr : {Γ : List Kd} → Fml V a Γ → {Δ : List Ty} → KPut V a Γ Δ → Frm V Δ
  | _, .atom p xs, _, σ => .atom p (xs.map (·.tr σ))
  | _, .mem μ x, _, σ => .app2 (k := 0) (show Term V _ (Rl a) from σ .cls μ) (x.tr σ) (x.tr σ)
  | _, .rl R x y, _, σ => .app2 (k := 0) (show Term V _ (Rl a) from σ .rel R) (x.tr σ) (y.tr σ)
  | _, .app1 f x _ _, _, σ => .app1 (.var f) (x.tr σ)
  | _, .app2 f x y _ _, _, σ => .app2 (.var f) (x.tr σ) (y.tr σ)
  | _, .neg A, _, σ => .neg (A.tr σ)
  | _, .or A B, _, σ => .or (A.tr σ) (B.tr σ)
  | _, .all κ A, _, σ => .all (κ.as a) (A.tr (σ.up κ))
theorem KArg.tr_con {Γ : List Kd} {Δ : List Ty} {σ : KPut V a Γ Δ} {τ : Ty} : {x : KArg V a Γ τ} → x.IsCon → ¬ (x.tr σ).IsPlace
  | .con _, _ => id
theorem mixP_as : (κ : Kd) → mixP a (κ.as a) = true
  | .el => mixP_a
  | .cls => mixP_rl
  | .rel => mixP_rl
/-- It is a formula that is granted as a function of a member of a and a relation. -/
theorem Fml.tr_ok : {Γ : List Kd} → (A : Fml V a Γ) → {Δ : List Ty} → (σ : KPut V a Γ Δ) → (A.tr σ).Ok (mixP a) (a.ord + 1)
  | _, .atom _ _, _, _ => trivial
  | _, .mem _ _, _, _ => ⟨Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a)), .inr rfl⟩
  | _, .rl _ _ _, _, _ => ⟨Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a)), .inr rfl⟩
  | _, .app1 _ _ h k, _, _ => ⟨h, k.imp KArg.tr_con id⟩
  | _, .app2 _ _ _ h k, _, _ => ⟨h, k.imp (fun k => ⟨KArg.tr_con k.1, KArg.tr_con k.2⟩) id⟩
  | _, .neg A, _, σ => A.tr_ok σ
  | _, .or A B, _, σ => ⟨A.tr_ok σ, B.tr_ok σ⟩
  | _, .all κ A, _, σ => ⟨mixP_as κ, A.tr_ok (σ.up κ)⟩

/-- What is put for a member or a relation is the same, and for a class a D with `tDt . ≡ₜ . t ∈ μ`, under the suppositions Θ. -/
def Stands (S : Sys V) (Θ : List (QF V)) : (κ : Kd) → V (κ.ty a) → V (κ.as a) → Prop
  | .el, x, y => y = x
  | .cls, μ, D => Under S Θ (.all fun t => iff (.app1 (k := 0) (show V (Ty.pred1 a) from μ) t) (.app2 (k := 0) (show V (Rl a) from D) t t))
  | .rel, x, y => y = x
theorem Stands.up {Θ Λ : List (QF V)} [Under.More Θ Λ] : {κ : Kd} → {x : V (κ.ty a)} → {y : V (κ.as a)} → Stands S Θ κ x y → Stands S Λ κ x y
  | .el, _, _, h => h
  | .cls, _, _, h => Under.up h
  | .rel, _, _, h => h
/-- It holds of what is put for all the places. -/
def StandsAll (S : Sys V) (Θ : List (QF V)) {Γ : List Kd} {Δ : List Ty} (σ : KPut V a Γ Δ) (e : KEnv V a Γ) (d : Env V Δ) : Prop :=
  ∀ κ i, Stands S Θ κ (i.get e) ((σ κ i).get d)
theorem StandsAll.up {Θ Λ : List (QF V)} [Under.More Θ Λ] {Γ : List Kd} {Δ : List Ty} {σ : KPut V a Γ Δ} {e : KEnv V a Γ} {d : Env V Δ}
    (h : StandsAll S Θ σ e d) : StandsAll S Λ σ e d := fun κ i => (h κ i).up
theorem StandsAll.put {Θ : List (QF V)} {Γ : List Kd} {Δ : List Ty} {σ : KPut V a Γ Δ} {e : KEnv V a Γ} {d : Env V Δ}
    (h : StandsAll S Θ σ e d) {ρ : Kd} {x : V (ρ.ty a)} {y : V (ρ.as a)} (k : Stands S Θ ρ x y) :
    StandsAll (Γ := ρ :: Γ) S Θ (σ.up ρ) (x, e) (y, d)
  | _, .z => k
  | κ, .s i => (Term.shift_get y d (σ κ i)).symm ▸ h κ i
theorem StandsAll.arg {Θ : List (QF V)} {Γ : List Kd} {Δ : List Ty} {σ : KPut V a Γ Δ} {e : KEnv V a Γ} {d : Env V Δ}
    (h : StandsAll S Θ σ e d) {τ : Ty} : (x : KArg V a Γ τ) → (x.tr σ).get d = x.get e
  | .el i => h .el i
  | .rel i => h .rel i
  | .con _ => rfl
theorem StandsAll.args {Θ : List (QF V)} {Γ : List Kd} {Δ : List Ty} {σ : KPut V a Γ Δ} {e : KEnv V a Γ} {d : Env V Δ}
    (h : StandsAll S Θ σ e d) {τ : Ty} (xs : List (KArg V a Γ τ)) : (xs.map (·.tr σ)).map (·.get d) = xs.map (·.get e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congr (congrArg List.cons (h.arg x)) ih
theorem Under.rfl_ {Θ : List (QF V)} (p : QF V) : Under S Θ (QF.iff p p) := .lift (QL.t4_2 p)
/-- The formula is equivalent to the one with relations for classes. -/
theorem Fml.tr_iff (hS : Low false S) : {Γ : List Kd} → (A : Fml V a Γ) → {Δ : List Ty} → {Θ : List (QF V)} → (σ : KPut V a Γ Δ) →
    (e : KEnv V a Γ) → (d : Env V Δ) → StandsAll S Θ σ e d → Under S Θ (iff (A.den e) ((A.tr σ).den d))
  | _, .atom p xs, _, Θ, _, _, _, h => (congrArg (fun ys => Under S Θ (iff _ (.atom p ys))) (h.args xs)).mpr (.rfl_ _)
  | _, .mem μ x, _, Θ, σ, e, d, h => (congrArg (fun y => Under S Θ (iff (Fml.den (.mem μ x) e)
      (.app2 (k := 0) (show V (Rl a) from (σ .cls μ).get d) y y))) (h.arg x)).mpr (Under.at_ (h .cls μ) (x.get e))
  | _, .rl R x y, _, Θ, σ, e, d, h => by
      show Under S Θ (iff (.app2 (k := 0) (show V (Rl a) from R.get e) (x.get e) (y.get e))
          (.app2 (k := 0) (show V (Rl a) from (σ .rel R).get d) ((x.tr σ).get d) ((y.tr σ).get d)))
      rw [show (σ .rel R).get d = R.get e from h .rel R, h.arg x, h.arg y]; exact .rfl_ _
  | _, .app1 f x _ _, _, Θ, σ, e, d, h => by
      show Under S Θ (iff (.app1 f (x.get e)) (.app1 f ((x.tr σ).get d))); rw [h.arg x]; exact .rfl_ _
  | _, .app2 f x y _ _, _, Θ, σ, e, d, h => by
      show Under S Θ (iff (.app2 f (x.get e) (y.get e)) (.app2 f ((x.tr σ).get d) ((y.tr σ).get d))); rw [h.arg x, h.arg y]; exact .rfl_ _
  | _, .neg A, _, _, σ, e, d, h => .negC (A.tr_iff hS σ e d h)
  | _, .or A B, _, _, σ, e, d, h => .orC (A.tr_iff hS σ e d h) (B.tr_iff hS σ e d h)
  | _, .all .el A, _, _, σ, e, d, h => .allC fun z : V a => A.tr_iff hS (σ.up .el) (z, e) (z, d) (h.put (ρ := .el) (x := z) (y := z) rfl)
  | _, .all .rel A, _, _, σ, e, d, h => .allC fun z : V (Rl a) => A.tr_iff hS (σ.up .rel) (z, e) (z, d) (h.put (ρ := .rel) (x := z) (y := z) rfl)
  | _, .all .cls A, _, _, σ, e, d, h => .iff
    (fun k => .all fun D : V (Rl a) => (Under.lift (rep1_built hS _ (.both D))).take fun μ m =>
      (A.tr_iff hS (σ.up .cls) (μ, e) (D, d) (h.up.put (ρ := .cls) (x := μ) (y := D) (.all fun t => (m.at_ t).symm))).to (k.up.at_ μ))
    fun k => .all fun μ : V (Ty.pred1 a) => (Under.lift (square_low hS μ)).take fun D m =>
      (A.tr_iff hS (σ.up .cls) (μ, e) (D, d) (h.up.put (ρ := .cls) (x := μ) (y := D) (.all fun t => m.at_ t))).back (k.up.at_ D)

/-! ## The theorems -/
variable (hS : Presupposes .presupposed S)
include hS
/-- Every function of one member of a that is written so is given: `⊢ : LAt a . ⊃ : (∃f) : ψx . ≡ₓ . f!x`. -/
theorem fm_one (A : Fml V a [.el]) : QThm S (imp (LAt a) (ex fun f : V (Ty.pred1 a) => fiff (fun x => A.den (x, ())) fun x => .app1 f x)) :=
  let σ : KPut V a [.el] [a, Rl a] := fun | _, .z => .place .z
  have o : (Ty.fn2 a a 0).ord ≤ a.ord + 1 + 1 := Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a))
  one_given hS _ (rep2_congr _ _ (fun x D => iff_right_congr (A.tr_iff (Θ := []) hS.low σ (x, ()) (x, D, ()) fun | _, .z => rfl))
    (rep_mix hS (.iff (.app2 (.place (.s .z)) (.place .z) (.place .z)) (A.tr σ)) ⟨⟨⟨o, .inr rfl⟩, A.tr_ok σ⟩, A.tr_ok σ, ⟨o, .inr rfl⟩⟩))
/-- And of two: `⊢ : LAt a . ⊃ : (∃r) : ψ(x, y) . ≡ₓ,ᵧ . r!(x, y)`. -/
theorem fm_two (A : Fml V a [.el, .el]) : QThm S (imp (LAt a) (red2At fun x y => A.den (x, y, ()))) :=
  let σ : KPut V a [.el, .el] [a, a, Rl a] := fun | _, .z => .place (.s .z) | _, .s .z => .place .z
  let ρ (x : V a) : KPut V a [.el, .el] [a, Rl a] := fun | _, .z => .var x | _, .s .z => .place .z
  have o : (Ty.fn2 a a 0).ord ≤ a.ord + 1 + 1 := Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a))
  two_given hS _
    (rep2_congr _ _ (fun x D => iff_all' _ _ fun t => iff_or' (iff_refl' _)
        (A.tr_iff (Θ := []) hS.low σ (x, t, ()) (t, x, D, ()) fun | _, .z => rfl | _, .s .z => rfl))
      (rep_mix hS (.all a (.or (.neg (.app2 (.place (.s (.s .z))) (.place .z) (.place .z))) (A.tr σ))) ⟨mixP_a, ⟨o, .inr rfl⟩, A.tr_ok σ⟩))
    fun x => one_given hS _ (rep2_congr _ _
        (fun y D => iff_right_congr (A.tr_iff (Θ := []) hS.low (ρ x) (x, y, ()) (y, D, ()) fun | _, .z => rfl | _, .s .z => rfl))
      (rep_mix hS (.iff (.app2 (.place (.s .z)) (.place .z) (.place .z)) (A.tr (ρ x)))
        ⟨⟨⟨o, .inr rfl⟩, A.tr_ok (ρ x)⟩, A.tr_ok (ρ x), ⟨o, .inr rfl⟩⟩))
end
end WithoutRed
end PM
