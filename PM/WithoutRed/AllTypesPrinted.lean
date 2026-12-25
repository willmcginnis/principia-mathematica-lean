import PM.WithoutRed.AllTypesClasses
import PM.WithoutRed.Selected
import PM.WithoutRed.Exchange
import PM.Star40
/-!
  PM's propositions ✱33·11, ✱34·1 and ✱40·11, asserted for all types: that they say what PM/WithoutRed/AllTypes.lean and
  PM/WithoutRed/AllTypesClasses.lean start from, and what they give where only the formulas of `Frm.Ok` are granted. PM/WithoutRed/AllTypesByOrder.lean, to be
  read first, has what they give where all is granted that p. 56 calls predicative.

  The propositions, as they stand in the library, for letters that stand for predicative functions (✱20·07, ✱21·07), without ✱12·1 and ✱12·11:
    ✱34·1   x(R | S)z . ≡ . (∃y) . xRy . ySz          `Printed34_1`:  R | S is given (`products_of_34_1`)
    ✱33·11  D'R = x̂{(∃y) . xRy}                       `Printed33_11`: x̂{(∃y) . xRy} is given (`domains_of_33_11`)
    ✱40·11  x ∈ s'κ . ≡ . (∃α) . α ∈ κ . x ∈ α        `Printed40_11`: s'κ is given (`sums_of_40_11`)
  "Given" is said of a class or a relation whose defining function has a formally equivalent predicative function. The reason: if x ∈ ẑ(ψz) holds of one x, then by ✱20·01 some
  predicative φ is equivalent to ψ, and likewise for a relation by ✱21·01; and if the right side of ✱34·1 or ✱40·11 holds of nothing, a contradictory matrix is
  equivalent to it. ✱33·11 is an equation with a description, the whole of it the scope, and what it says of D'R is that it is x̂{(∃y) . xRy}: that says
  that this class is given, even if it is empty (✱13·01, ✱20·01; compare ✱14·21). Where two hats or letters are eliminated from one
  proposition, as in α ∈ κ, the order is that of the library's definitions (PM/MixedRelations.lean); the eliminations are independent, and either order comes to the same.

  "All types" means: every type of this library for each of the terms, chosen independently as far as the proposition is significant. The terms may be functions, as in ✱20·01
  for a class of functions; PM allows this and says that it "shall never have occasion explicitly to consider classes of functions" (p. 199). R and S in
  ✱34·1 may join terms of different orders; what PM requires of R | S is that ᗡ'R and D'S belong to the same type (p. 269), and ✱55·291 and ✱62·24 are instances
  with terms of different orders. PM/WithoutRed/AllTypesKinds.lean has a relation in the place of the function as a term.

  Where only the formulas of `Frm.Ok` are granted (p. 57 as we read it: PM/WithoutRed/AllTypes.lean), ✱34·1 gives ✱12·1 and ✱12·11 for all that is written out with
  predicative letters, and follows from them (`written_iff_34_1`); ✱33·11 gives ✱12·1 (`written_of_33_11`); and ✱40·11 gives ✱12·1 for formulas in which no
  function of two arguments is applied (`written_of_40_11`), which is in substance a theorem of Marcel Crabbé's (1976; see PM/WithoutRed/AllTypesClasses.lean). `written_iff_34_1` is about what
  can be derived for given letters in one system S; it needs no rule of reducibility, and so holds where S has none. With ✱12·1 and ✱12·11 PM's proofs give all three
  (`printed_of_red`): the library's `q33_11`, `q34_1` and `q40_11`.

  Checks, about these smaller systems. In the system that grants only the formulas of `Frm.Ok` whose apparent variables go by order, ✱34·1 is not a theorem for all types
  (`not_34_1_within`). In the one that grants besides these only the relative product of two predicative relations, ✱34·1 is one (`printed34_1_products`), and ✱12·1 still fails for a letter for
  a second-order function (`not_12_1_products`). So for that system "with predicative letters" cannot be left out; where all is granted that p. 56 calls
  predicative, ✱34·1 for all types gives ✱12·1 for such a letter too (`reducible1_of_34_1`, PM/WithoutRed/AllTypesByOrder.lean).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-! ## What a hat asserts -/
/-- If x ∈ ẑ(ψz) whenever ψx, then ẑ(ψz) is given by a predicative function: if ψx holds of some x, by that x, and if of none, by a contradictory
    matrix. -/
theorem rep1_of_mem (hS : Low false S) (ψ : V a → QF V) (h : ∀ x, QThm S (imp (ψ x) (x ∈ ψ))) : Rep1 S ψ :=
  let E : QF V := ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x
  have some_ : QThm S (imp (ex ψ) E) := QThm.mp (q10_11 fun x => qsyl (h x) (q10_11_28 fun _ => qsyl (QL.t3_26 _ _) (qiffMp (q10_32 _ _)))) (qiffMp (q10_23 _ _))
  have none_ : QThm S (imp (.neg (ex ψ)) E) := ex_use (rep1_built hS (fun _ : V a => Fm) no) fun f =>
    qimpImpTransR (byLogic% 2000 : QThm S (imp (fiff (fun _ : V a => Fm) fun x => .app1 f x) (imp (.neg (ex ψ)) (fiff ψ fun x => .app1 f x))))
      (q10_24 (fun f => fiff ψ fun x => .app1 f x) f)
  QThm.mp some_ (QThm.mp none_ (QL.t2_6 _ _))
where
  no {a : Ty} : Built false fun _ : V a => Fm :=
    .neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
/-- The same for a relation: if x{x̂ŷψ(x, y)}y whenever ψ(x, y). -/
theorem rep2_of_holds (hS : Low false S) (ψ : V a → V b → QF V) (h : ∀ x y, QThm S (imp (ψ x y) (relHolds x ψ y))) : Rep2 S ψ :=
  let E : QF V := ex (τ := Ty.pred2 a b) fun f => fiff2 ψ fun x y => .app2 f x y
  let N : QF V := ex fun x => ex fun y => ψ x y
  have some_ : QThm S (imp N E) := QThm.mp (q10_11 fun x => QThm.mp (q10_11 fun y =>
      qsyl (h x y) (q10_11_28 fun _ => qsyl (QL.t3_26 _ _) (qiffMp (qfiff2Symm _ _)))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))
  have none_ : QThm S (imp (.neg N) E) := ex_use (rep2_built hS (fun (_ : V a) (_ : V b) => Fm) no) fun f =>
    qimpImpTransR (byLogic% 2000 : QThm S (imp (fiff2 (fun (_ : V a) (_ : V b) => Fm) fun x y => .app2 f x y) (imp (.neg N) (fiff2 ψ fun x y => .app2 f x y))))
      (q10_24 (fun f => fiff2 ψ fun x y => .app2 f x y) f)
  QThm.mp some_ (QThm.mp none_ (QL.t2_6 _ _))
where
  no {a b : Ty} : Built2 false fun (_ : V a) (_ : V b) => Fm :=
    .neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
/-- xRy for a letter R is R!(x, y), by ✱21·01 and ✱21·02. -/
theorem letter_holds (R : V (Ty.pred2 a b)) (x : V a) (y : V b) : QThm S (iff (relHolds x (pf2 R) y) (.app2 R x y)) := (spared% q21_3 pred bare) R x y

/-! ## ✱34·1 -/
/-- ✱34·1 `x(R | S)z . ≡ . (∃y) . xRy . ySz`, asserted for all types and all predicative R and S -/
def Printed34_1 (S : Sys V) : Prop := ∀ (a b c : Ty) (R : V (Ty.pred2 a b)) (R' : V (Ty.pred2 b c)) (x : V a) (z : V c),
  QThm S (iff (relHolds x (pf2 R ❘ pf2 R') z) (ex fun y => QF.and (relHolds x (pf2 R) y) (relHolds y (pf2 R') z)))
theorem product_letters (R : V (Ty.pred2 a b)) (R' : V (Ty.pred2 b c)) (x : V a) (z : V c) :
    QThm S (iff ((pf2 R ❘ pf2 R') x z) (ex fun y => QF.and (.app2 R x y) (.app2 R' y z))) :=
  q10_11_281 fun y => qandIffCongr (letter_holds R x y) (letter_holds R' y z)
/-- ✱34·1 asserts that the relative product is given. -/
theorem products_of_34_1 (hS : Low false S) (h : Printed34_1 S) : Products S := fun a b c R R' =>
  rep2_congr _ _ (fun x z => qiffSymm (product_letters R R' x z)) (rep2_of_holds hS (pf2 R ❘ pf2 R') fun x z => qiffMpr (h a b c R R' x z))
theorem printed34_1_of_products (h : Products S) : Printed34_1 S := fun a b c R R' x z =>
  rel_elim (pf2 R ❘ pf2 R') (fun φ => .app2 φ x z) _ (fun φ => ext_atom2 φ (pf2 R ❘ pf2 R') x z)
    (rep2_congr _ _ (product_letters R R') (h a b c R R'))
/-- **✱34·1 for all types gives ✱12·1 and ✱12·11**, for all that is written out with predicative letters. What p. 57 grants, as we read it, is enough. -/
theorem written_of_34_1 (hS : Presupposes .presupposed S) (h : Printed34_1 S) : WrittenReducible S :=
  have h := products_of_34_1 hS.low h
  ⟨fun _ => rep1_of_products hS h, fun _ _ => rep2_of_products hS h⟩
/-- **The equivalence** for these formulas, in one system S that grants at least those of them with apparent variables by order, or those presupposed. No rule of
    reducibility is used. -/
theorem written_iff_34_1 {w : Apparent} (hw : w ≠ .individuals) (hS : Presupposes w S) : WrittenReducible S ↔ Printed34_1 S :=
  ⟨fun h => printed34_1_of_products h.products, written_of_34_1 (match w, hw, hS with
    | .presupposed, _, hS => hS
    | .orders, _, hS => hS.presupposed
    | .individuals, hw, _ => (hw rfl).elim)⟩

/-! ## ✱33·11 -/
/-- ✱33·11 `D'R = x̂{(∃y) . xRy}`, asserted for all types and all predicative R -/
def Printed33_11 (S : Sys V) : Prop := ∀ (a b : Ty) (R : V (Ty.pred2 a b)),
  QThm S (descCls (𝐃 ʻ pf2 R) fun γ => clsEq γ fun x => ex fun y => relHolds x (pf2 R) y)
/-- `α = ẑ(ψz)` asserts that ẑ(ψz) is given. -/
theorem rep1_of_clsEq (φ ψ : V a → QF V) : QThm S (imp (clsEq φ ψ) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) :=
  QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (q10_11_28 fun _ => qsyl (QL.t3_26 _ _) (qiffMp (q10_32 _ _))))
    (qiffMp (q10_23 (fun f : V (Ty.pred1 a) => QF.and (fiff (fun x => .app1 f x) φ) (cls ψ fun θ => ident f θ)) _))
/-- ✱33·11 asserts that the domain is given. No comprehension is used. -/
theorem domains_of_33_11 (h : Printed33_11 S) : Domains S := fun a b R =>
  rep1_congr _ _ (fun x => q10_11_281 fun y => qiffSymm (letter_holds R x y))
    (ex_use (h a b R) fun θ => qsyl (QL.t3_27 _ _) (rep1_of_clsEq (pf θ) _))
/-- **✱33·11 for all types gives ✱12·1**, for all that is written out with predicative letters. -/
theorem written_of_33_11 (hS : Presupposes .presupposed S) (h : Printed33_11 S) (A : Frm V [a]) (hA : A.PredLetters) : Rep1 S fun x => A.den (x, ()) :=
  rep1_of_domains hS (domains_of_33_11 h) A hA

/-! ## ✱40·11 -/
/-- ✱40·11 `x ∈ s'κ . ≡ . (∃α) . α ∈ κ . x ∈ α`, asserted for all types of x and all predicative κ -/
def Printed40_11 (S : Sys V) : Prop := ∀ (a : Ty) (K : V (Ty.pred1 (Ty.pred1 a))) (x : V a),
  let κ : Sym V (.cls (.cls (.ind a))) := Arg.app (.cls (.cls (.ind a))) K
  QThm S (iff (symMem (k := .ind a) x (sʻκ)) (symEx (k := .cls (.ind a)) fun α => QF.and (symMem α κ) (symMem (k := .ind a) x α)))
/-- s'κ, for a letter κ: what κ! is true of, with ✱20·08 for α ∈ κ -/
theorem sum_letter (K : V (Ty.pred1 (Ty.pred1 a))) (x : V a) :
    QThm S (iff ((sʻ(Arg.app (.cls (.cls (.ind a))) K : Sym V (.cls (.cls (.ind a))))) x) (ex fun α : V (Ty.pred1 a) => QF.and (.app1 K α) (.app1 α x))) :=
  byLogic% 20000
theorem sums_of_40_11 (hS : Low false S) (h : Printed40_11 S) : Sums S := fun a K =>
  rep1_congr _ _ (fun x => qiffSymm (sum_letter K x)) (rep1_of_mem hS _ fun x => qiffMpr (h a K x))
/-- **✱40·11 for all types gives ✱12·1** for all that is written out with predicative letters, no function of two arguments being applied in it. In substance Crabbé's
    theorem 3a (PM/WithoutRed/AllTypesClasses.lean). -/
theorem written_of_40_11 (hS : Presupposes .orders S) (h : Printed40_11 S) (A : Frm V [a]) (hA : A.PredLetters) (hu : A.NoApp2) :
    Rep1 S fun x => A.den (x, ()) := rep1_of_sums hS (sums_of_40_11 hS.low h) A hA hu

/-! ## The converse with the axiom -/
/-- PM's proofs, with ✱12·1 and ✱12·11 -/
theorem printed_of_red [Reducibility S] : Printed34_1 S ∧ Printed33_11 S ∧ Printed40_11 S :=
  ⟨fun _ _ _ R R' x z => q34_1 (pf2 R) (pf2 R') x z, fun _ _ R => q33_11 (pf2 R), fun a _ x => q40_11 (k := .ind a) _ x⟩

/-! ## Checks -/
/-- c = x, written out: `(φ) : φ!c . ⊃ . φ!x` -/
def isFrm (c : V a) : Frm V [a] := .all (Ty.pred1 a) (.or (.neg (.app1 (.place .z) (.var c))) (.app1 (.place .z) (.place (.s .z))))
/-- Where only the formulas of `Frm.Ok` that go by order are granted, ✱34·1 is not a theorem for all types. In the structure of PM/WithoutRed/Exchange.lean the class of
    the individual c alone is not given, and "c = x" can be written out. For all that p. 56 calls predicative see `not_34_1_by_order`. -/
theorem not_34_1_within : ¬ ∀ V : Ty → Type, Printed34_1 (sysWithin (V := V) .orders) := fun h =>
  let o : Exchange.den true .second .ind := (.c : Limit.Pt)
  have k := Exchange.sound (individualsOnly_within .orders)
    ((written_of_34_1 (presupposes_within .orders).presupposed (h (Exchange.den true .second))).one .ind (isFrm o) ⟨.inr rfl, .inr rfl⟩)
  Exchange.holds_ex.mp k fun ⟨f, k⟩ => Exchange.prop1 f fun ⟨n, i⟩ =>
    have at_ (x : Exchange.den true .second .ind) : Exchange.holds (ident o x) ↔ Exchange.holds (.app1 f x) := Exchange.holds_iff.mp (k x)
    have ho : Exchange.holds (.app1 f o) := (at_ o).mp (Exchange.holds_ident.mpr fun h => h rfl)
    have ha : Exchange.holds (.app1 f (.a n : Limit.Pt)) := (i (Exchange.Corr.id n) (Nat.le_refl n) o (.a n : Limit.Pt) (Nat.le_refl n)).mp ho
    Exchange.holds_ident.mp ((at_ (.a n : Limit.Pt)).mpr ha) fun e : (.c : Limit.Pt) = .a n => nomatch e
/-- the relative product of two letters -/
def IsProduct (ψ : V a → V c → QF V) : Prop :=
  ∃ (b : Ty) (R : V (Ty.pred2 a b)) (R' : V (Ty.pred2 b c)), ψ = fun x z => ex fun y => QF.and (.app2 R x y) (.app2 R' y z)
/-- The system that grants the formulas of `Frm.Ok` that go by order and the relative product of two predicative relations, and nothing else. -/
abbrev sysProducts : Sys V :=
  Sys.predicative ⟨fun k ψ => k = 0 ∧ Within .orders ψ, fun k ψ => k = 0 ∧ (Within2 .orders ψ ∨ IsProduct ψ)⟩
theorem presupposes_products : Presupposes .orders (sysProducts (V := V)) := ⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, .inl h⟩⟩
theorem printed34_1_products : Printed34_1 (sysProducts (V := V)) :=
  printed34_1_of_products fun _ b _ R R' => .compr2 rfl _ ⟨rfl, .inr ⟨b, R, R', rfl⟩⟩
/-- So there ✱12·1 and ✱12·11 hold of all that is written out with predicative letters. -/
theorem written_products : WrittenReducible (sysProducts (V := V)) := written_of_34_1 presupposes_products.presupposed printed34_1_products
theorem writtenOnly_products : WrittenOnly (sysProducts (V := V)) :=
  ⟨rfl, fun _ _ h => h.2.written, fun _ _ _ h y => match h.2 with
    | .inl h => h.sections.1 y
    | .inr ⟨_, R, _, e⟩ => e ▸ .neg (.all rfl fun z => .neg (.neg (.or (.neg (.left R z)) (.neg (.const nofun))))),
  fun _ _ _ h x => match h.2 with
    | .inl h => h.sections.2 x
    | .inr ⟨_, _, R', e⟩ => e ▸ .neg (.all rfl fun z => .neg (.neg (.or (.neg (.const nofun)) (.neg (.right R' z)))))⟩
/-- But ✱12·1 fails in that system for a letter that stands for a second-order function g. It does not grant gx as a function of x and a w of higher order, which p. 56
    calls predicative; where all that p. 56 calls predicative is granted, and ✱34·1 or
    ✱33·11 for all types besides, ✱12·1 holds of g (`reducible1_of_34_1`, `letter_of_33_11`). -/
theorem not_12_1_products : ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)),
    QThm (sysProducts (V := V)) (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) :=
  not_12_1_letter (fun _ => sysProducts) fun _ => writtenOnly_products
end WithoutRed
end PM
