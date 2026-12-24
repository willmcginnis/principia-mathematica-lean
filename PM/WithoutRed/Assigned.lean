import PM.WithoutRed.Given
/-!
  F!(φ!ẑ, x) as a function of x, F and φ being assigned (docs/REDUCIBILITY_MAP_RELATIONS.md).

  "If our function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to
  φ!ẑ" (Introduction, p. 55); if it contains one, "the assignment of a value to φ!ẑ gives us a second-order function of x". The systems
  `sysOnIndividuals` (the second reading) and `sysWithin` (the third) do not grant F!(φ!ẑ, x) for every F (`not_assigned`). Here are two systems
  that do (`assigned`), one to compare with each. As functions of individuals both grant formulas with apparent variables for individuals only,
  F!(φ!ẑ, x) among them. Besides, by comprehension,

  `sysAssigned false`, for the second reading, grants matrices, as functions of φ!ẑ and x and as functions of functions;
  `sysAssigned true`, for the third, grants as functions of φ!ẑ and x formulas with apparent variables for individuals only, and as functions of
  functions those whose apparent variables the arguments presuppose (p. 57). So of functions of φ!ẑ and x it grants fewer than `sysWithin`.

  What fails within the bound `IndividualsOnly .first` (PM/WithoutRed/EveryReading.lean) fails in both (`individualsOnly_assigned`), what fails
  within `MatricesOnly` fails in the first (`matricesOnly_assigned`), and what is proved from matrices holds in both (`low_assigned`). What is
  proved with apparent variables for individuals holds in the second (`presupposes_assigned`).
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type}

/-! ## A formula without apparent functions, as a function of individuals, whatever is assigned -/
theorem first_app1 {k : Nat} {b : Ty} {l : Nat} {F : Vec V k → V (.fn1 b l)} {X : Vec V k → V b} (hF : ViewV V k F) (hX : ViewV V k X)
    (h : (∃ c, X = fun _ => c) ∨ l = 0) : Fi .first k fun v => .app1 (F v) (X v) := by
  cases hF with
  | const f => cases h with
    | inl h => obtain ⟨c, e⟩ := h; subst e; exact .const _
    | inr h => subst h; cases hX with
      | const c => exact .const _
      | pos i => exact .app1 f i
theorem first_app2 {k : Nat} {b c : Ty} {l : Nat} {F : Vec V k → V (.fn2 b c l)} {X : Vec V k → V b} {Y : Vec V k → V c} (hF : ViewV V k F)
    (hX : ViewV V k X) (hY : ViewV V k Y) (h : ((∃ z, X = fun _ => z) ∧ ∃ z, Y = fun _ => z) ∨ l = 0) : Fi .first k fun v => .app2 (F v) (X v) (Y v) := by
  cases hF with
  | const f => cases h with
    | inl h => obtain ⟨⟨_, e⟩, _, e'⟩ := h; subst e; subst e'; exact .const _
    | inr h => subst h; cases hX with
      | const z => cases hY with
        | const _ => exact .const _
        | pos j => exact .right f z j nofun
      | pos i => cases hY with
        | const w => exact .left f i w nofun
        | pos j => exact .app2 f i j
theorem Frm.first {P : Ty → Bool} (hP : ∀ τ, P τ = true → τ = .ind) {n : Nat} : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n → {k : Nat} →
    (e : Vec V k → Env V Γ) → (∀ {b : Ty} (i : Place Γ b), ViewV V k fun v => i.get (e v)) → Fi .first k fun v => A.den (e v)
  | _, .atom P xs, _, _, e, _ => .atom P fun v => xs.map fun t => t.get (e v)
  | _, .app1 f x, h, _, e, he => first_app1 (viewV_term he f) (viewV_term he x) (h.2.imp (Term.const_of e) id)
  | _, .app2 f x y, h, _, e, he => first_app2 (viewV_term he f) (viewV_term he x) (viewV_term he y)
      (h.2.imp (fun h => ⟨Term.const_of e h.1, Term.const_of e h.2⟩) id)
  | _, .neg A, h, _, e, he => .neg (first hP A h e he)
  | _, .or A B, h, _, e, he => .or (first hP A h.1 e he) (first hP B h.2 e he)
  | _, .all .ind A, h, k, e, he => .all (first hP A h.2 (fun v : Vec V (k + 1) => (v.1, e v.2)) fun
      | .z => .pos .z
      | .s i => viewV_snd (he i))
  | _, .all (.fn1 _ _) _, h, _, _, _ => nomatch hP _ h.1
  | _, .all (.fn2 _ _ _) _, h, _, _, _ => nomatch hP _ h.1
theorem only_ind {a τ : Ty} (h : Apparent.individuals.at_ a τ = true) : τ = .ind := match τ, h with
  | .ind, _ => rfl
theorem only_ind2 {a b τ : Ty} (h : (Apparent.individuals.at_ a τ || Apparent.individuals.at_ b τ) = true) : τ = .ind := match τ, h with
  | .ind, _ => rfl
/-- Such a function of an individual and something else, as a function of the individual -/
theorem Within2.first {b : Ty} {ψ : V .ind → V b → QF V} (h : Within2 .individuals ψ) (y : V b) : Fi .first 1 fun v => ψ v.1 y :=
  have ⟨A, h, e⟩ := h
  e ▸ A.first (fun _ => only_ind2) h (fun v : Vec V 1 => (v.1, y, ())) fun
    | .z => .pos .z
    | .s .z => .const y
theorem Within2.first' {a : Ty} {ψ : V a → V .ind → QF V} (h : Within2 .individuals ψ) (x : V a) : Fi .first 1 fun v => ψ x v.1 :=
  have ⟨A, h, e⟩ := h
  e ▸ A.first (fun _ => only_ind2) h (fun v : Vec V 1 => (x, v.1, ())) fun
    | .z => .const x
    | .s .z => .pos .z

/-! ## The two systems -/
/-- what is granted as a function of one function, -/
def OfFn (third : Bool) {a : Ty} (ψ : V a → QF V) : Prop := match third with
  | false => Written false ψ
  | true => Within .presupposed ψ
/-- of two, -/
def OfFn2 (third : Bool) {a b : Ty} (ψ : V a → V b → QF V) : Prop := match third with
  | false => Written2 false ψ
  | true => Within2 .presupposed ψ
/-- and of an individual and a function -/
def Mixed (third : Bool) {a b : Ty} (ψ : V a → V b → QF V) : Prop := match third with
  | false => Written2 false ψ
  | true => Within2 .individuals ψ
def adm1A (third : Bool) : (a : Ty) → (V a → QF V) → Prop
  | .ind, ψ => Fi .first 1 fun v => ψ v.1
  | .fn1 _ _, ψ => OfFn third ψ
  | .fn2 _ _ _, ψ => OfFn third ψ
def adm2A (third : Bool) : (a b : Ty) → (V a → V b → QF V) → Prop
  | .ind, .ind, ψ => Fi .first 2 fun v => ψ v.1 v.2.1
  | .ind, .fn1 _ _, ψ => Mixed third ψ
  | .ind, .fn2 _ _ _, ψ => Mixed third ψ
  | .fn1 _ _, .ind, ψ => Mixed third ψ
  | .fn2 _ _ _, .ind, ψ => Mixed third ψ
  | .fn1 _ _, .fn1 _ _, ψ => OfFn2 third ψ
  | .fn1 _ _, .fn2 _ _ _, ψ => OfFn2 third ψ
  | .fn2 _ _ _, .fn1 _ _, ψ => OfFn2 third ψ
  | .fn2 _ _ _, .fn2 _ _ _, ψ => OfFn2 third ψ
/-- F!(φ!ẑ, x) is granted as a function of x: the system to compare with that of the second reading, and with that of the third -/
abbrev sysAssigned (third : Bool) : Sys V := Sys.predicative ⟨fun {a} k ψ => k = 0 ∧ adm1A third a ψ, fun {a b} k ψ => k = 0 ∧ adm2A third a b ψ⟩
/-- F!(φ!ẑ, x) is given as a function of x. -/
theorem assigned (third : Bool) (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (φ : V (Ty.pred1 .ind)) : Rep1 (sysAssigned (V := V) third) fun x => .app2 F φ x :=
  .compr1 rfl _ ⟨rfl, .right F φ .z nofun⟩
/-- In `sysOnIndividuals` and in `sysWithin` it need not be: F!(φ!ẑ, x) may be `x = c`. -/
theorem not_assigned (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly .second (Sf V)) :
    ¬ ∀ (V : Ty → Type) (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (φ : V (Ty.pred1 .ind)), Rep1 (Sf V) fun x => .app2 F φ x := fun h =>
  let F : Exchange.den true .second (Ty.pred2 (Ty.pred1 .ind) .ind) := ⟨fun _ x => (x : Limit.Pt) = .c, fun _ h => nomatch h⟩
  Exchange.holds_ex.mp (Exchange.sound (hS _) (h _ F (Exchange.univ true .second .ind))) fun ⟨ψ, k⟩ =>
    Exchange.no_c (X := fun x => .app2 F (Exchange.univ true .second .ind) x) ψ (fun _ => ⟨Exchange.pt_stable, fun h c => c h⟩) fun x => Exchange.holds_iff.mp (k x)

/-! ## Their bounds -/
theorem Mixed.first {third : Bool} {b : Ty} {ψ : V .ind → V b → QF V} (h : Mixed third ψ) (y : V b) : Fi .first 1 fun v => ψ v.1 y := match third, h with
  | false, h => fi_written ((Written2.sections h).1 y) rfl .z
  | true, h => Within2.first h y
theorem Mixed.first' {third : Bool} {a : Ty} {ψ : V a → V .ind → QF V} (h : Mixed third ψ) (x : V a) : Fi .first 1 fun v => ψ x v.1 := match third, h with
  | false, h => fi_written ((Written2.sections h).2 x) rfl .z
  | true, h => Within2.first' h x
theorem individualsOnly_assigned (third : Bool) : IndividualsOnly .first (sysAssigned (V := V) third) :=
  ⟨rfl, fun _ _ h => h.2, fun _ _ h => h.2,
   fun _ _ {b} hb ψ h y => match b, hb, ψ, h.2, y with
     | .ind, hb, _, _, _ => (hb rfl).elim
     | .fn1 _ _, _, _, h, y => Mixed.first h y
     | .fn2 _ _ _, _, _, h, y => Mixed.first h y,
   fun _ _ {a} ha ψ h x => match a, ha, ψ, h.2, x with
     | .ind, ha, _, _, _ => (ha rfl).elim
     | .fn1 _ _, _, _, h, x => Mixed.first' h x
     | .fn2 _ _ _, _, _, h, x => Mixed.first' h x⟩
theorem matricesOnly_assigned : MatricesOnly (sysAssigned (V := V) false) :=
  ⟨rfl, fun _ {a} ha ψ h => match a, ha, ψ, h.2 with
     | .ind, ha, _, _ => (ha rfl).elim
     | .fn1 _ _, _, _, h => h
     | .fn2 _ _ _, _, _, h => h,
   fun _ {a b} hab ψ h => match a, b, hab, ψ, h.2 with
     | .ind, .ind, h, _, _ => (h rfl rfl).elim
     | .ind, .fn1 _ _, _, _, h => h
     | .ind, .fn2 _ _ _, _, _, h => h
     | .fn1 _ _, .ind, _, _, h => h
     | .fn2 _ _ _, .ind, _, _, h => h
     | .fn1 _ _, .fn1 _ _, _, _, h => h
     | .fn1 _ _, .fn2 _ _ _, _, _, h => h
     | .fn2 _ _ _, .fn1 _ _, _, _, h => h
     | .fn2 _ _ _, .fn2 _ _ _, _, _, h => h⟩
theorem Within.fi {ψ : V .ind → QF V} (h : Within .individuals ψ) : Fi .first 1 fun v => ψ v.1 :=
  (((individualsOnly_within .individuals).one rfl ψ ⟨rfl, h⟩ : Fi .second 1 _)).first
theorem Within2.fi {ψ : V .ind → V .ind → QF V} (h : Within2 .individuals ψ) : Fi .first 2 fun v => ψ v.1 v.2.1 :=
  (((individualsOnly_within .individuals).two rfl ψ ⟨rfl, h⟩ : Fi .second 2 _)).first
/-- What is proved with apparent variables for individuals holds in the second of them. -/
theorem presupposes_assigned : Presupposes .individuals (sysAssigned (V := V) true) :=
  have fn {a : Ty} {ψ : V a → QF V} : Within .individuals ψ → Within .presupposed ψ := fun ⟨A, h, e⟩ => ⟨A, h.mono fun _ => Apparent.presupposed.narrow, e⟩
  have fn2 {a b : Ty} {ψ : V a → V b → QF V} : Within2 .individuals ψ → Within2 .presupposed ψ := fun ⟨A, h, e⟩ =>
    ⟨A, h.mono fun _ => or_imp Apparent.presupposed.narrow Apparent.presupposed.narrow, e⟩
  ⟨rfl, fun {a} ψ h => ⟨rfl, match a, ψ, h with
      | .ind, _, h => h.fi
      | .fn1 _ _, _, h => fn h
      | .fn2 _ _ _, _, h => fn h⟩,
    fun {a b} ψ h => ⟨rfl, match a, b, ψ, h with
      | .ind, .ind, _, h => h.fi
      | .ind, .fn1 _ _, _, h => h
      | .ind, .fn2 _ _ _, _, h => h
      | .fn1 _ _, .ind, _, h => h
      | .fn2 _ _ _, .ind, _, h => h
      | .fn1 _ _, .fn1 _ _, _, h => fn2 h
      | .fn1 _ _, .fn2 _ _ _, _, h => fn2 h
      | .fn2 _ _ _, .fn1 _ _, _, h => fn2 h
      | .fn2 _ _ _, .fn2 _ _ _, _, h => fn2 h⟩⟩
theorem low_assigned : (third : Bool) → Low false (sysAssigned (V := V) third)
  | true => presupposes_assigned.low
  | false => ⟨rfl, fun {a} ψ h => ⟨rfl, match a, ψ, h with
      | .ind, _, h => fi_written h.written rfl .z
      | .fn1 _ _, _, h => h.written
      | .fn2 _ _ _, _, h => h.written⟩,
    fun {a b} ψ h => ⟨rfl, match a, b, ψ, h with
      | .ind, .ind, _, h => fi_written2 h.written rfl rfl
      | .ind, .fn1 _ _, _, h => h.written
      | .ind, .fn2 _ _ _, _, h => h.written
      | .fn1 _ _, .ind, _, h => h.written
      | .fn2 _ _ _, .ind, _, h => h.written
      | .fn1 _ _, .fn1 _ _, _, h => h.written
      | .fn1 _ _, .fn2 _ _ _, _, h => h.written
      | .fn2 _ _ _, .fn1 _ _, _, h => h.written
      | .fn2 _ _ _, .fn2 _ _ _, _, h => h.written⟩⟩

/-- What is proved with apparent variables for individuals in functions of individuals only holds on the second reading with the step, and on the
    third. -/
theorem forIndividuals_assigned (third : Bool) : ForIndividuals (sysAssigned (V := V) third) :=
  ⟨low_assigned third, fun _ h => ⟨rfl, h.fi⟩, fun _ h => ⟨rfl, h.fi⟩⟩

/-! ## ✱38·2 -/
open Arg (Sym)
open Exchange (I K)
/-- ✱38·2 is a theorem of both for individuals: P‘‘α is given. -/
theorem assigned_38_2 (third : Bool) (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I) :
    QThm (sysAssigned (V := V) third) (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) :=
  star38_2 (low_assigned third) (fun P α => .compr1 rfl _ ⟨rfl, .neg (.all (.neg (.neg (.or (.neg (.app1 α .z)) (.neg (.app2 P (.s .z) .z))))))⟩) op α y
end WithoutRed
end PM
