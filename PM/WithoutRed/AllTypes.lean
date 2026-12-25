import PM.WithoutRed.FormulaSigns
import PM.Kinds
/-!
  The domain and the relative product, granted at all types, give back ✱12·1 and ✱12·11 even where much less than p. 56 grants is granted.

  PM/WithoutRed/AllTypesByOrder.lean has the theorem for all that p. 56 calls predicative, says what of it is PM's own, and what is not shown
  (nothing, for "matrix" in the sense of ✱12, p. 172, which the Preface, p. viii, makes the rule for the body of the work). Read it first. Here is a second
  statement: ✱12·1 and ✱12·11 for the functions of one or of two variables that are written out with predicative letters, where a system grants
  only such formulas as predicative, as p. 57 has them. "A predicative function of a variable argument is one which involves no totality except that of
  the possible values of the argument, and those that are presupposed by any one of the possible arguments." That is p. 57 as we read it, and taken for two arguments:
  the apparent variables are of the type of an argument, of the types of that one's arguments, and so on down (`Presupposes .presupposed`,
  PM/WithoutRed/Presupposed.lean); and a function that is applied to an argument or to an apparent variable is predicative.

  Suppose that for predicative R and S of all types the relative product is given:
    (∃T) : (∃y) . R!(x, y) . S!(y, z) . ≡ₓ,𝓏 . T!(x, z)     (`Products`)
  Then ✱12·1 and ✱12·11 hold of these functions (`rep1_of_products`, `rep2_of_products`). If the domain of every such R is given (`Domains`),
  ✱12·1 holds of them (`rep1_of_domains`). PM/WithoutRed/AllTypesPrinted.lean has the propositions of PM that assert these operations.

  The formulas (`Frm`, with `Frm.PredLetters`) are built by ∼, ∨ and quantifiers over any type, from elementary propositions with any number of
  individuals and from fx and f(x, y), f being predicative wherever it is applied to an argument or to an apparent variable. So gx is
  not among them for a letter g for a second-order function, nor (g) . gc ⊃ gx. Functions of three arguments have no type in this library, and
  no term is a function given by a formula, such as χ!(x, ẑ).

  The proof is that of PM/WithoutRed/AllTypesByOrder.lean. Let U be a type that presupposes every type in P, and z a variable for relations of
  y's to U's. Then these are granted, since z brings what is in them:
    x F z  if  z(y, w) . ≡ . P(x, y)  for all y, w          z G y  if  (∃w) . z(y, w)
  and P is their relative product F | G, because there is such a z for each x: z(y, w) is P(x, y) as a function of y and w. For ✱12·1 the relation that x
  has to every w if φx is granted, and φ is its domain.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-! ## Formulas written out with predicative letters -/
/-- Whatever is applied to a place, a letter or an apparent variable, is predicative. Nothing is asked of the types of the apparent variables, nor of a
    function applied to letters only. -/
def Frm.PredLetters : {Γ : List Ty} → Frm V Γ → Prop
  | _, .atom _ _ => True
  | _, @Frm.app1 _ _ _ k _ x => ¬ x.IsPlace ∨ k = 0
  | _, @Frm.app2 _ _ _ _ k _ x y => (¬ x.IsPlace ∧ ¬ y.IsPlace) ∨ k = 0
  | _, .neg A => A.PredLetters
  | _, .or A B => A.PredLetters ∧ B.PredLetters
  | _, .all _ A => A.PredLetters

private theorem orT : {p q : Bool} → (p || q) = true → p = true ∨ q = true
  | true, _, _ => .inl rfl
  | false, true, _ => .inr rfl
private theorem inlT : {p q : Bool} → p = true → (p || q) = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h
private theorem inrT : {p q : Bool} → q = true → (p || q) = true
  | true, _, _ => rfl
  | false, _, h => h
theorem brings_arg {τ : Ty} (h : brings a τ = true) : brings (Ty.pred1 a) τ = true := inrT h
theorem brings_left {τ : Ty} (h : brings a τ = true) : brings (Ty.pred2 a b) τ = true := inrT (inlT h)
theorem brings_right {τ : Ty} (h : brings b τ = true) : brings (Ty.pred2 a b) τ = true := inrT (inrT h)
/-- a type that presupposes the types of all apparent variables of the formula, and of what is applied in it -/
def Frm.cover : {Γ : List Ty} → Frm V Γ → Ty
  | _, .atom _ _ => .ind
  | _, @Frm.app1 _ _ a k _ _ => .fn1 a k
  | _, @Frm.app2 _ _ a b k _ _ _ => .fn2 a b k
  | _, .neg A => A.cover
  | _, .or A B => Ty.pred2 A.cover B.cover
  | _, .all τ A => Ty.pred2 τ A.cover
/-- With an argument of a type U that presupposes these, the formula is one that `Presupposes .presupposed` grants. -/
theorem Frm.ok_cover {U : Ty} : {Γ : List Ty} → {A : Frm V Γ} → A.PredLetters → (∀ τ, brings A.cover τ = true → brings U τ = true) →
    A.cover.ord ≤ U.ord + 1 → A.Ok (brings U) U.ord
  | _, .atom _ _, _, _, _ => trivial
  | _, .app1 _ _, h, _, k => ⟨k, h⟩
  | _, .app2 _ _ _, h, _, k => ⟨k, h⟩
  | _, .neg A, h, hU, k => ok_cover (A := A) h hU k
  | _, .or _ _, h, hU, k => ⟨ok_cover h.1 (fun τ e => hU τ (brings_left e)) (Nat.le_trans (Nat.le_trans (le_max_left' _ _) (Nat.le_succ _)) k),
      ok_cover h.2 (fun τ e => hU τ (brings_right e)) (Nat.le_trans (Nat.le_trans (le_max_right' _ _) (Nat.le_succ _)) k)⟩
  | _, .all τ _, h, hU, k => ⟨hU τ (brings_left (brings_self τ)),
      ok_cover h (fun τ e => hU τ (brings_right e)) (Nat.le_trans (Nat.le_trans (le_max_right' _ _) (Nat.le_succ _)) k)⟩
theorem Frm.Ok.wide {P Q : Ty → Bool} (hPQ : ∀ τ, P τ = true → Q τ = true) {n m : Nat} (hn : n ≤ m) :
    {Γ : List Ty} → {A : Frm V Γ} → A.Ok P n → A.Ok Q m
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, h => ⟨Nat.le_trans h.1 (Nat.succ_le_succ hn), h.2⟩
  | _, .app2 _ _ _, h => ⟨Nat.le_trans h.1 (Nat.succ_le_succ hn), h.2⟩
  | _, .neg A, h => wide hPQ hn (A := A) h
  | _, .or _ _, h => ⟨wide hPQ hn h.1, wide hPQ hn h.2⟩
  | _, .all _ _, h => ⟨hPQ _ h.1, wide hPQ hn h.2⟩
theorem Frm.Ok.predLetters {P : Ty → Bool} {n : Nat} : {Γ : List Ty} → {A : Frm V Γ} → A.Ok P n → A.PredLetters
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, h => h.2
  | _, .app2 _ _ _, h => h.2
  | _, .neg A, h => predLetters (A := A) h
  | _, .or _ _, h => ⟨h.1.predLetters, h.2.predLetters⟩
  | _, .all _ _, h => h.2.predLetters

/-! ## Other terms in the places -/
/-- a term of Δ for each place of Γ -/
abbrev TermsIn (V : Ty → Type) (Γ Δ : List Ty) : Type := ∀ c : Ty, Place Γ c → Term V Δ c
def Term.put {Γ Δ : List Ty} (ρ : TermsIn V Γ Δ) : Term V Γ c → Term V Δ c
  | .place i => ρ c i
  | .var x => .var x
def Term.up {Γ : List Ty} {τ : Ty} : Term V Γ c → Term V (τ :: Γ) c
  | .place i => .place (.s i)
  | .var x => .var x
def TermsIn.under {Γ Δ : List Ty} (τ : Ty) (ρ : TermsIn V Γ Δ) : TermsIn V (τ :: Γ) (τ :: Δ)
  | _, .z => .place .z
  | _, .s i => (ρ _ i).up
def Frm.put : {Γ Δ : List Ty} → TermsIn V Γ Δ → Frm V Γ → Frm V Δ
  | _, _, ρ, .atom P xs => .atom P (xs.map (·.put ρ))
  | _, _, ρ, .app1 f x => .app1 (f.put ρ) (x.put ρ)
  | _, _, ρ, .app2 f x y => .app2 (f.put ρ) (x.put ρ) (y.put ρ)
  | _, _, ρ, .neg A => .neg (A.put ρ)
  | _, _, ρ, .or A B => .or (A.put ρ) (B.put ρ)
  | _, _, ρ, .all τ A => .all τ (A.put (ρ.under τ))
/-- e' gives the terms the values that e gives the places. -/
def Agrees {Γ Δ : List Ty} (ρ : TermsIn V Γ Δ) (e : Env V Γ) (e' : Env V Δ) : Prop := ∀ (c : Ty) (i : Place Γ c), (ρ c i).get e' = i.get e
theorem Term.get_put {Γ Δ : List Ty} {ρ : TermsIn V Γ Δ} {e : Env V Γ} {e' : Env V Δ} (h : Agrees ρ e e') : (t : Term V Γ c) → (t.put ρ).get e' = t.get e
  | .place i => h _ i
  | .var _ => rfl
theorem Term.get_up {Γ : List Ty} {τ : Ty} {e : Env V Γ} {z : V τ} : (t : Term V Γ c) → t.up.get (show Env V (τ :: Γ) from (z, e)) = t.get e
  | .place _ => rfl
  | .var _ => rfl
theorem Agrees.under {Γ Δ : List Ty} {ρ : TermsIn V Γ Δ} {e : Env V Γ} {e' : Env V Δ} (h : Agrees ρ e e') {τ : Ty} (z : V τ) :
    Agrees (ρ.under τ) (show Env V (τ :: Γ) from (z, e)) (show Env V (τ :: Δ) from (z, e'))
  | _, .z => rfl
  | _, .s i => (Term.get_up _).trans (h _ i)
theorem iff_of_eq {p q : QF V} (h : p = q) : QThm S (iff p q) := h ▸ iff_refl' p
theorem Frm.den_put : {Γ Δ : List Ty} → {ρ : TermsIn V Γ Δ} → {e : Env V Γ} → {e' : Env V Δ} → Agrees ρ e e' → (A : Frm V Γ) →
    QThm S (QF.iff ((A.put ρ).den e') (A.den e))
  | _, _, ρ, e, e', h, .atom P xs =>
    have : (xs.map (·.put ρ)).map (·.get e') = xs.map (·.get e) := by
      induction xs with
      | nil => rfl
      | cons t xs ih => exact (congrArg (· :: _) (t.get_put h)).trans (congrArg (_ :: ·) ih)
    iff_of_eq (congrArg (QF.atom P) this)
  | _, _, _, _, _, h, .app1 f x => iff_of_eq ((congrArg (fun f => QF.app1 f _) (f.get_put h)).trans (congrArg (QF.app1 _) (x.get_put h)))
  | _, _, _, _, _, h, .app2 f x y => iff_of_eq ((congrArg (fun f => QF.app2 f _ _) (f.get_put h)).trans
      ((congrArg (fun x => QF.app2 _ x _) (x.get_put h)).trans (congrArg (QF.app2 _ _) (y.get_put h))))
  | _, _, _, _, _, h, .neg A => iff_neg' (den_put h A)
  | _, _, _, _, _, h, .or A B => iff_or' (den_put h A) (den_put h B)
  | _, _, _, _, _, h, .all _ A => iff_all' _ _ fun z => den_put (h.under z) A
theorem Term.put_var {Γ Δ : List Ty} {ρ : TermsIn V Γ Δ} : {t : Term V Γ c} → ¬ t.IsPlace → ¬ (t.put ρ).IsPlace
  | .place _, h => (h trivial).elim
  | .var _, _ => fun h => h
theorem Frm.Ok.put {P : Ty → Bool} {n : Nat} : {Γ Δ : List Ty} → {A : Frm V Γ} → A.Ok P n → (ρ : TermsIn V Γ Δ) → (A.put ρ).Ok P n
  | _, _, .atom _ _, _, _ => trivial
  | _, _, .app1 _ _, h, _ => ⟨h.1, h.2.imp Term.put_var id⟩
  | _, _, .app2 _ _ _, h, _ => ⟨h.1, h.2.imp (fun h => ⟨Term.put_var h.1, Term.put_var h.2⟩) id⟩
  | _, _, .neg A, h, ρ => put (A := A) h ρ
  | _, _, .or _ _, h, ρ => ⟨h.1.put ρ, h.2.put ρ⟩
  | _, _, .all τ _, h, ρ => ⟨h.1, h.2.put (ρ.under τ)⟩
/-- the terms t, u for two places, and t for one -/
def term2 {Δ : List Ty} (t : Term V Δ a) (u : Term V Δ b) : TermsIn V [a, b] Δ
  | _, .z => t
  | _, .s .z => u
def term1 {Δ : List Ty} (t : Term V Δ a) : TermsIn V [a] Δ
  | _, .z => t
theorem den_put2 {Δ : List Ty} (A : Frm V [a, b]) (t : Term V Δ a) (u : Term V Δ b) (e : Env V Δ) :
    QThm S (iff ((A.put (term2 t u)).den e) (A.den (t.get e, u.get e, ()))) :=
  Frm.den_put (Γ := [a, b]) (e := (t.get e, u.get e, ())) (A := A) fun
    | _, .z => rfl
    | _, .s .z => rfl
theorem den_put1 {Δ : List Ty} (A : Frm V [a]) (t : Term V Δ a) (e : Env V Δ) :
    QThm S (iff ((A.put (term1 t)).den e) (A.den (t.get e, ()))) :=
  Frm.den_put (Γ := [a]) (e := (t.get e, ())) (A := A) fun
    | _, .z => rfl
theorem Frm.Ok.iff {Γ : List Ty} {A B : Frm V Γ} {P : Ty → Bool} {n : Nat} (h : A.Ok P n) (k : B.Ok P n) : (A.iff B).Ok P n := ⟨⟨h, k⟩, k, h⟩

/-! ## By an idle argument -/
/-- from (∃y) . φy and φy ⊃ q for every y -/
theorem ex_use {τ : Ty} {φ : V τ → QF V} {q : QF V} (h : QThm S (ex φ)) (k : ∀ y, QThm S (imp (φ y) q)) : QThm S q :=
  QThm.mp h (QThm.mp (q10_11 k) (qiffMp (q10_23 φ q)))
/-- There is a function of each predicative type, by a matrix, so a variable of such a type can be idle under a quantifier. -/
theorem ex_fn (hS : Low false S) (a : Ty) : QThm S (ex fun _ : V (Ty.pred1 a) => T) :=
  QThm.mp (rep1_built hS (fun _ : V a => T) (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))))
    (q10_11_28 fun _ => QThm.mp T_thm (QL.t2_02 _ _))
theorem ex_idle_fn (hS : Low false S) (a : Ty) (p : QF V) : QThm S (iff (ex fun _ : V (Ty.pred1 a) => p) p) :=
  qiffI (QThm.mp (q10_11 fun _ => QL.t2_08 p) (qiffMp (q10_23 _ _)))
    (ex_use (ex_fn hS a) fun y => QThm.mp (q10_24 (fun _ => p) y) (QL.t2_02 _ _))
/-- the type of the idle argument -/
abbrev Frm.idle {Γ : List Ty} (A : Frm V Γ) : Ty := Ty.pred1 A.cover
theorem Frm.ok_idle {Γ : List Ty} {A : Frm V Γ} (hA : A.PredLetters) : A.Ok (brings A.idle) A.idle.ord :=
  ok_cover hA (fun _ => brings_arg) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
theorem Frm.ok_presupposed {Γ : List Ty} {A : Frm V Γ} (hA : A.PredLetters) : A.Ok (Apparent.presupposed.at_ A.idle) A.idle.ord :=
  (ok_idle hA).mono fun _ => inrT
/-- An argument of type U with which A is predicative makes any function of it and one more argument predicative that is A at some terms. -/
theorem rep2_idle {w : Apparent} (hS : Presupposes w S) {U : Ty} {Γ : List Ty} (A : Frm V Γ) (hU : A.Ok (w.at_ U) U.ord) (ρ : TermsIn V Γ [a, U]) :
    Rep2 S fun (x : V a) (z : V U) => (A.put ρ).den (x, z, ()) :=
  rep2_within hS _ ⟨A.put ρ, (hU.wide (fun _ => inrT) (le_max_right' _ _)).put ρ, rfl⟩

/-! ## The domain of a relation gives ✱12·1 -/
/-- The domain of a predicative relation, whatever the types of its terms, is given by a predicative function: x̂{(∃y) . R!(x, y)}. -/
def Domains (S : Sys V) : Prop := ∀ (a b : Ty) (R : V (Ty.pred2 a b)), Rep1 S fun x => ex fun y => .app2 R x y
theorem ex_congr {τ : Ty} {e : QF V} {φ ψ : V τ → QF V} (h : ∀ z, QThm S (imp e (iff (φ z) (ψ z)))) : QThm S (imp e (iff (ex φ) (ex ψ))) :=
  impIff_neg (impIff_all fun z => impIff_neg (h z))
theorem and_congr' {e p q r s : QF V} (h : QThm S (imp e (iff p q))) (k : QThm S (imp e (iff r s))) :
    QThm S (imp e (iff (QF.and p r) (QF.and q s))) := impIff_neg (impIff_or (impIff_neg h) (impIff_neg k))
theorem Domains.of_rep {F : V a → V b → QF V} (h : Domains S) (hF : Rep2 S F) : Rep1 S fun x => ex fun y => F x y :=
  ex_use hF fun R => ex_use (h a b R) fun f =>
    have k : QThm S (imp (fiff2 F fun x y => .app2 R x y) (fiff (fun x => ex fun y => F x y) fun x => ex fun y => .app2 R x y)) :=
      q10_11_21 fun x => ex_congr fun y => q11_1 (fun x y => iff (F x y) (.app2 R x y)) x y
    have k' := qsyl k (QThm.mp (q10_301 (fun x => ex fun y => F x y) (fun x => ex fun y => .app2 R x y) fun x => .app1 f x) (QL.t3_3 _ _ _))
    QThm.mp (qimpImpTransR k' (q10_24 (fun f => fiff (fun x => ex fun y => F x y) fun x => .app1 f x) f)) (QL.t2_04 _ _ _)
/-- **✱12·1 from domains.** If the domain of every predicative relation is given, at all types, then `(∃f) : φx . ≡ₓ . f!x` for every φ that is written
    out with predicative letters. φ is the domain of the relation, granted as predicative, that x has to every w if φx. -/
theorem rep1_of_domains (hS : Presupposes .presupposed S) (h : Domains S) (A : Frm V [a]) (hA : A.PredLetters) : Rep1 S fun x => A.den (x, ()) :=
  rep1_congr _ _ (fun _ => qiffTrans (qiffSymm (ex_idle_fn hS.low A.cover _)) (q10_11_281 fun _ => qiffSymm (den_put1 A _ _)))
    (h.of_rep (rep2_idle hS A (Frm.ok_presupposed hA) (term1 (.place .z))))

/-! ## The relative product gives ✱12·1 and ✱12·11 -/
/-- The relative product of two predicative relations, whatever the types of their terms, is given by a predicative function:
    x̂ẑ{(∃y) . R!(x, y) . S!(y, z)}. -/
def Products (S : Sys V) : Prop :=
  ∀ (a b c : Ty) (R : V (Ty.pred2 a b)) (R' : V (Ty.pred2 b c)), Rep2 S fun x z => ex fun y => QF.and (.app2 R x y) (.app2 R' y z)
/-- If P and Q agree under e, and a predicative function has the values of Q, then under e one has the values of P. -/
theorem rep2_of_agree {e : QF V} {P Q : V a → V b → QF V} (k : ∀ x y, QThm S (imp e (iff (P x y) (Q x y)))) (hQ : Rep2 S Q) :
    QThm S (imp e (ex (τ := Ty.pred2 a b) fun f => fiff2 P fun x y => .app2 f x y)) :=
  ex_use hQ fun f =>
    have k1 : QThm S (imp e (fiff2 P Q)) := q10_11_21 fun x => q10_11_21 fun y => k x y
    QThm.mp (qimpImpTransR (qsyl k1 (QThm.mp (q11_371 P Q fun x y => .app2 f x y) (QL.t3_3 _ _ _)))
      (q10_24 (fun f => fiff2 P fun x y => .app2 f x y) f)) (QL.t2_04 _ _ _)
/-- from two predicative functions R and R' that have the values of F and G -/
theorem ex_use2 {σ τ : Ty} {φ : V σ → QF V} {ψ : V τ → QF V} {q : QF V} (h : QThm S (ex φ)) (h' : QThm S (ex ψ))
    (k : ∀ x y, QThm S (imp (QF.and (φ x) (ψ y)) q)) : QThm S q :=
  ex_use h fun x => ex_use h' fun y => QThm.mp (QThm.mp (k x y) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)
theorem Products.of_rep {F : V a → V b → QF V} {G : V b → V c → QF V} (h : Products S) (hF : Rep2 S F) (hG : Rep2 S G) :
    Rep2 S fun x z => ex fun y => QF.and (F x y) (G y z) :=
  ex_use2 hF hG fun R R' => rep2_of_agree (fun x z => ex_congr fun y =>
    and_congr' (qsyl (QL.t3_26 _ _) (q11_1 (fun x y => iff (F x y) (.app2 R x y)) x y))
      (qsyl (QL.t3_27 _ _) (q11_1 (fun y z => iff (G y z) (.app2 R' y z)) y z))) (h a b c R R')

/-- On both readings an argument of type b, or U, may be an apparent variable where there is a relation of b's to U's as argument, and what U brings
    is brought by the relation. -/
theorem Apparent.pair {w : Apparent} (hw : w ≠ .individuals) {b U : Ty} :
    w.at_ (Ty.pred2 b U) b = true ∧ w.at_ (Ty.pred2 b U) U = true ∧ ∀ τ, w.at_ U τ = true → w.at_ (Ty.pred2 b U) τ = true := match w, hw with
  | .individuals, hw => (hw rfl).elim
  | .presupposed, _ => ⟨inrT (brings_left (brings_self b)), inrT (brings_right (brings_self U)),
      fun _ h => (orT h).elim inlT fun h => inrT (brings_right h)⟩
  | .orders, _ => ⟨inrT (Nat.ble_eq_true_of_le (Nat.le_trans (le_max_left' _ _) (Nat.le_succ _))),
      inrT (Nat.ble_eq_true_of_le (Nat.le_trans (le_max_right' _ _) (Nat.le_succ _))),
      fun _ h => inrT (Nat.ble_eq_true_of_le (Nat.le_trans (Apparent.ord .orders h) (Nat.le_trans (le_max_right' _ _) (Nat.le_succ _))))⟩
/-- x F z: z is the relation that y has to every w if P(x, y). -/
def Frm.rowIs (A : Frm V [a, b]) (U : Ty) : Frm V [a, Ty.pred2 b U] :=
  .all b (.all U (.iff (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)) (A.put (term2 (.place (.s (.s .z))) (.place (.s .z))))))
/-- z G y: y has the relation z to something. -/
def inDom (b U : Ty) : Frm V [Ty.pred2 b U, b] := .ex U (.app2 (.place (.s .z)) (.place (.s (.s .z))) (.place .z))
/-- x F z, as a function of x and z -/
abbrev RowOf (A : Frm V [a, b]) (U : Ty) (x : V a) (z : V (Ty.pred2 b U)) : QF V := .all fun y => .all fun w => iff (.app2 z y w) (A.den (x, y, ()))
theorem rep_rowIs {w : Apparent} (hw : w ≠ .individuals) (hS : Presupposes w S) {U : Ty} (A : Frm V [a, b]) (hU : A.Ok (w.at_ U) U.ord) :
    Rep2 S (RowOf A U) :=
  rep2_congr _ _ (fun _ _ => iff_all' _ _ fun _ => iff_all' _ _ fun _ => iff_right_congr (qiffSymm (den_put2 A _ _ _)))
    (rep2_within hS _ ⟨A.rowIs U, ⟨inrT (Apparent.pair hw).1, inrT (Apparent.pair hw).2.1,
      .iff ⟨Nat.le_trans (le_max_right' a.ord _) (Nat.le_succ _), .inr rfl⟩
        ((hU.wide (fun _ h => inrT ((Apparent.pair hw).2.2 _ h)) (Nat.le_trans (Nat.le_trans (le_max_right' b.ord _) (Nat.le_succ _)) (le_max_right' a.ord _))).put _)⟩, rfl⟩)
theorem rep_inDom {w : Apparent} (hw : w ≠ .individuals) (hS : Presupposes w S) (b U : Ty) :
    Rep2 S fun (z : V (Ty.pred2 b U)) (y : V b) => ex fun w => .app2 z y w :=
  rep2_within hS _ ⟨inDom b U, ⟨inlT (Apparent.pair hw).2.1, Nat.le_trans (le_max_left' _ b.ord) (Nat.le_succ _), .inr rfl⟩, rfl⟩
/-- For each x there is such a z. -/
theorem ex_row {w : Apparent} (hS : Presupposes w S) {U : Ty} (A : Frm V [a, b]) (hU : A.Ok (w.at_ U) U.ord) (x : V a) : QThm S (ex (RowOf A U x)) :=
  QThm.mp (rep2_congr (fun y (_ : V U) => A.den (x, y, ())) _ (fun _ _ => qiffSymm (den_put2 A _ _ _)) (rep2_idle hS A hU (term2 (.var x) (.place .z))))
    (q10_11_28 fun _ => qiffMp (qfiff2Symm _ _))
/-- P is F | G: for one x, if there is a z that y has to every w if Py, then Py . ≡ . (∃z) : z is so . (∃w) . z(y, w). The type of w has to have something in it. -/
theorem product_logic {U : Ty} (hU : QThm S (ex fun _ : V U => T)) (P : V b → QF V) (y : V b)
    (hz : QThm S (ex fun z : V (Ty.pred2 b U) => .all fun y => .all fun w => iff (.app2 z y w) (P y))) :
    QThm S (iff (P y) (ex fun z : V (Ty.pred2 b U) => QF.and (.all fun y => .all fun w => iff (.app2 z y w) (P y)) (ex fun w => .app2 z y w))) :=
  let F : V (Ty.pred2 b U) → QF V := fun z => .all fun y => .all fun w => iff (.app2 z y w) (P y)
  let G : V (Ty.pred2 b U) → QF V := fun z => ex fun w => .app2 z y w
  have there (z) : QThm S (imp (F z) (imp (P y) (QF.and (F z) (G z)))) :=
    have k : QThm S (imp (F z) (imp (P y) (G z))) := ex_use hU fun w =>
      QThm.mp (qimpImpTransR (qsyl (q11_1 (fun y w => iff (.app2 z y w) (P y)) y w) (QL.t3_27 _ _)) (q10_24 (fun w => .app2 z y w) w)) (QL.t2_02 _ _)
    QThm.mp (qcomp (QL.t3_26 _ _) (QThm.mp k (QL.t3_31 _ _ _))) (QL.t3_3 _ _ _)
  have back (z) : QThm S (imp (QF.and (F z) (G z)) (P y)) :=
    QThm.mp (qsyl (q10_11_21 fun w => qsyl (q11_1 (fun y w => iff (.app2 z y w) (P y)) y w) (QL.t3_26 _ _)) (qiffMp (q10_23 _ _))) (QL.t3_31 _ _ _)
  qiffI (ex_use hz fun z => qimpImpTransR (there z) (q10_24 (fun z => QF.and (F z) (G z)) z)) (QThm.mp (q10_11 back) (qiffMp (q10_23 _ _)))
/-- **✱12·11 from the relative product.** If the relative product of every two predicative relations is given, at all types, then
    `(∃f) : φ(x, y) . ≡ₓ,ᵧ . f!(x, y)` for every φ that is written out with predicative letters. -/
theorem rep2_of_products (hS : Presupposes .presupposed S) (h : Products S) (A : Frm V [a, b]) (hA : A.PredLetters) :
    Rep2 S fun x y => A.den (x, y, ()) :=
  have hU := Frm.ok_presupposed hA
  rep2_congr _ _ (fun x y => product_logic (ex_fn hS.low A.cover) (fun y => A.den (x, y, ())) y (ex_row hS A hU x))
    (h.of_rep (rep_rowIs (w := .presupposed) nofun hS A hU) (rep_inDom (w := .presupposed) nofun hS b A.idle))
theorem Frm.PredLetters.put : {Γ Δ : List Ty} → {A : Frm V Γ} → A.PredLetters → (ρ : TermsIn V Γ Δ) → (A.put ρ).PredLetters
  | _, _, .atom _ _, _, _ => trivial
  | _, _, .app1 _ _, h, _ => h.imp Term.put_var id
  | _, _, .app2 _ _ _, h, _ => h.imp (fun h => ⟨Term.put_var h.1, Term.put_var h.2⟩) id
  | _, _, .neg A, h, ρ => put (A := A) h ρ
  | _, _, .or _ _, h, ρ => ⟨h.1.put ρ, h.2.put ρ⟩
  | _, _, .all τ _, h, ρ => Frm.PredLetters.put (Γ := τ :: _) h (ρ.under τ)
/-- ✱12·1 for φ from ✱12·11 for φx as a function of x and an x', x' being then taken to be x -/
theorem rep1_of_diag (hS : Low false S) (φ : V a → QF V) (h : Rep2 S fun (x _ : V a) => φ x) : Rep1 S φ :=
  ex_use h fun R => ex_use (rep1_built hS (fun x => .app2 R x x) (.both R)) fun f =>
    have k : QThm S (imp (fiff2 (fun (x _ : V a) => φ x) fun x y => .app2 R x y) (fiff φ fun x => .app2 R x x)) :=
      q10_11_21 fun x => q11_1 (fun x (x' : V a) => iff (φ x) (.app2 R x x')) x x
    QThm.mp (qimpImpTransR (qsyl k (QThm.mp (q10_301 φ _ fun x => .app1 f x) (QL.t3_3 _ _ _)))
      (q10_24 (fun f => fiff φ fun x => .app1 f x) f)) (QL.t2_04 _ _ _)
/-- φx written as a function of x and an idle x' -/
abbrev Frm.twice (A : Frm V [a]) : Frm V [a, a] := A.put (term1 (.place .z))
theorem rep1_of_rep2 (hS : Low false S) (A : Frm V [a]) (h : Rep2 S fun x x' => A.twice.den (x, x', ())) : Rep1 S fun x => A.den (x, ()) :=
  rep1_of_diag hS _ (rep2_congr _ _ (fun _ _ => qiffSymm (den_put1 A _ _)) h)
/-- **✱12·1 from the relative product.** -/
theorem rep1_of_products (hS : Presupposes .presupposed S) (h : Products S) (A : Frm V [a]) (hA : A.PredLetters) : Rep1 S fun x => A.den (x, ()) :=
  rep1_of_rep2 hS.low A (rep2_of_products hS h A.twice (hA.put _))

/-! ## By order -/
/-- What an argument presupposes is of no higher order than it. So the theorems above hold where apparent variables go by order. -/
theorem Presupposes.presupposed (hS : Presupposes .orders S) : Presupposes .presupposed S :=
  ⟨hS.compr, fun ψ h => hS.b1 ψ h.wide, fun ψ h => hS.b2 ψ h.wide⟩
/-- ✱12·1 and ✱12·11 hold of every formula in one or in two places that is written out with predicative letters. -/
structure WrittenReducible (S : Sys V) : Prop where
  one : ∀ (a : Ty) (A : Frm V [a]), A.PredLetters → Rep1 S fun x => A.den (x, ())
  two : ∀ (a b : Ty) (A : Frm V [a, b]), A.PredLetters → Rep2 S fun x y => A.den (x, y, ())
/-- The relative product of two letters is itself written out so. -/
theorem WrittenReducible.products (h : WrittenReducible S) : Products S := fun a b c R R' =>
  h.two a c (.ex b (.neg (.or (.neg (.app2 (.var R) (.place (.s .z)) (.place .z))) (.neg (.app2 (.var R') (.place .z) (.place (.s (.s .z))))))))
    ⟨.inr rfl, .inr rfl⟩
/-- ✱12·1 and ✱12·11 hold of these formulas if and only if the relative product is given at all types; this needs neither ✱12·1 nor ✱12·11. -/
theorem writtenReducible_iff_products (hS : Presupposes .orders S) : WrittenReducible S ↔ Products S :=
  ⟨WrittenReducible.products, fun h => ⟨fun _ => rep1_of_products hS.presupposed h, fun _ _ => rep2_of_products hS.presupposed h⟩⟩
/-- The axiom of reducibility gives as much. -/
theorem writtenReducible_of_red [Reducibility S] : WrittenReducible S := ⟨fun _ _ _ => q12_1 _, fun _ _ _ _ => q12_11 _⟩
end WithoutRed
end PM
