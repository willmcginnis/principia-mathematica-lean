import PM.WithoutRed.FoProofs
import PM.WithoutRed.InShuffle
import PM.Star62
/-!
  The sum of a class of relations is given: two single instances of ✱12·11, in PM's own signs.

  `SumsAt k`: for every class λ of relations between things of the kind k, λ being a letter for a predicative function, ṡ‘λ (✱41·02) is given. `HU` is this
  for relations between individuals, `HB` for relations between such relations. The signs are PM's, so λ is applied to a relation by ✱20·01 and ✱21·01, and
  not to one of the functions that give the relation.

  What they come to in a structure of letters is `sumU` and `sumB`. A function of one or two individuals is given by `sumU` if it respects identity and if its unit
  classes, or couples, make up a class of relations (`big1`, `big2`); no more is claimed. From `sumU` follow identity between individuals (`idt_of_sums`), and the sums and
  products of classes of classes and of relations (`sum_cls`, `prod_cls`, `prod_rel`); from `sumB` those of classes of classes of relations.
-/
namespace PM
namespace WithoutRed
namespace Sem
open QF
/-- Comprehension, the functions themselves being arguments and not what they give -/
theorem raw1 {M : PStruct} (g : Good M) {a : Ty} (A : Frm M.den [a]) (ok : A.ok (Apparent.presupposed.at_ a) a.ord = true) {P : M.den a → Prop}
    (h : ∀ x, M.holds (A.den (x, ())) ↔ P x) : ∃ f : M.den (Ty.pred1 a), ∀ x, M.ap1 f x ↔ P x :=
  have ⟨f, k⟩ := Read.ex.mp (g.c1 A ok)
  ⟨f, fun x => Read.app1.symm.trans ((Read.iff.mp (k x)).symm.trans (h x))⟩
theorem raw2 {M : PStruct} (g : Good M) {a b : Ty} (A : Frm M.den [a, b])
    (ok : A.ok (fun τ => Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) (max a.ord b.ord) = true) {P : M.den a → M.den b → Prop}
    (h : ∀ x y, M.holds (A.den (x, y, ())) ↔ P x y) : ∃ f : M.den (Ty.pred2 a b), ∀ x y, M.ap2 f x y ↔ P x y :=
  have ⟨f, k⟩ := Read.ex.mp (g.c2 A ok)
  ⟨f, fun x y => Read.app2.symm.trans ((Read.iff.mp (k x y)).symm.trans (h x y))⟩
end Sem
end WithoutRed
end PM
namespace FoSearch
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem SymbolReader
/-- the formula for the table t, with the proof of what it comes to, and from them the function -/
def rawIn (ctx : Ctx) (k P : Expr) : MetaM Expr := do
  let args ← subKinds k
  let go : R Expr := do
    let c ← read
    let M := c.M; let V := mkApp (mkConst ``PStruct.den) M
    let ds ← args.mapM fun j => do den (← tyOf j)
    let τs ← args.mapM fun j => (tyOf j : MetaM Expr)
    let decl := (ds.toList.zipIdx.map fun (d, i) => (Name.mkSimple s!"u{i}", fun _ => pure d)).toArray
    withLocalDeclsD decl fun us => do
      let P0 := (mkAppN P us).headBeta
      let r ← match c.idt with
        | some (i, hi) => putId i hi P0
        | none => pure (refl P0)
      let (q, h) ← formula r.P
      let orders ← τs.mapM fun τ => (SpareRed.ordOf τ : MetaM Nat)
      let n := orders.foldl max 0
      let places := (us.zip τs).toList
      let cx : SpareRed.Ctx := { V, S := V, low := none, q := mkConst ``Bool.false }
      let (A, _) ← ((SpareRed.frm true n τs.toList places q).run cx).run {}
      let h ← mkLambdaFVars us (← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.symm #[r.pf]])
      match args with
      | #[_] => mkAppOptM ``Sem.raw1 #[M, c.g, none, A, SpareRed.reflT, P, h]
      | _ => mkAppOptM ``Sem.raw2 #[M, c.g, none, none, A, SpareRed.reflT, P, h]
  return (← (go.run ctx).run {}).1
def rawOf (k P : Expr) : MetaM Expr := do rawIn (← surroundings) k P
def rawTerm (k : Expr) (t : Term) : Term.TermElabM Expr := do
  let ctx ← surroundings
  let ty ← (← subKinds k).foldrM (init := mkSort .zero) fun j ty => do
    mkArrow (mkApp2 (mkConst ``PStruct.den) ctx.M (← tyOf j)) ty
  let t ← Term.elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  rawOf k (← instantiateMVars t)
/-! the function f itself, `f!(R, c)`: of a relation and a class, `f!R` of a relation; and the like one type up -/
def kM : Expr := mkApp2 (mkConst ``PM.Arg.rel) kL kL
def trueRfl : Expr := mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
elab "rawRelCls% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) kL kC) t
elab "rawFam% " t:term : term => rawTerm (mkApp (mkConst ``PM.Arg.cls) kC) t
elab "rawRels% " t:term : term => rawTerm (mkApp (mkConst ``PM.Arg.cls) kL) t
elab "rawRelsRels% " t:term : term => rawTerm (mkApp (mkConst ``PM.Arg.cls) (mkApp2 (mkConst ``PM.Arg.rel) kL kL)) t
elab "rawRelRel% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) kL kL) t
/-- relations of a relation of individuals to a relation of such relations, and back; relations of relations; classes of classes of relations; classes of relations of relations -/
elab "relPair% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) kL (mkApp2 (mkConst ``PM.Arg.rel) kL kL)) t
elab "pairRel% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) (mkApp2 (mkConst ``PM.Arg.rel) kL kL) kL) t
elab "indCls% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) ind0 kC) t
elab "relRel% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) kL kL) t
elab "famRels% " t:term : term => tableTerm (mkApp (mkConst ``PM.Arg.cls) (mkApp (mkConst ``PM.Arg.cls) kL)) t
elab "relRelM% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) (mkApp2 (mkConst ``PM.Arg.rel) kL kL) (mkApp2 (mkConst ``PM.Arg.rel) kL kL)) t
elab "relsRels% " t:term : term => tableTerm (mkApp (mkConst ``PM.Arg.cls) (mkApp2 (mkConst ``PM.Arg.rel) kL kL)) t
end FoSearch
namespace PM
namespace WithoutRed
open QF
open PM.Arg (Sym)
open scoped PM.QF
/-- For every letter λ for a class of relations between things of the kind k, ṡ‘λ is given. -/
@[reducible] def SumsAt (k : Arg) (V : Ty → Type) : QF V := .all fun lam : V (Ty.pred1 (Ty.pred2 k.ty k.ty)) =>
  QF.symGiven (k := .rel k k) (QF.symRSum (Arg.app (.cls (.rel k k)) lam))
/-- for relations between individuals, -/
@[reducible] def HU (V : Ty → Type) : QF V := SumsAt (.ind .ind) V
/-- and for relations between relations of individuals -/
@[reducible] def HB (V : Ty → Type) : QF V := SumsAt (.rel (.ind .ind) (.ind .ind)) V
namespace Sem
abbrev kI : Arg := .ind .ind
abbrev kC : Arg := .cls kI
abbrev kL : Arg := .rel kI kI
abbrev kM : Arg := .rel kL kL
/-- what `HU` comes to in a structure, -/
@[reducible] def sumU (M : PStruct) : Prop := ∀ lam : M.den (Ty.pred1 (Ty.pred2 .ind .ind)), ∃ z : M.den (Ty.pred2 .ind .ind), ∀ u v : M.den .ind,
  Ho kI kI z u v ↔ ∃ c : M.den (Ty.pred2 .ind .ind), In kL lam c ∧ Ho kI kI c u v
/-- and `HB` -/
@[reducible] def sumB (M : PStruct) : Prop := ∀ lam : M.den (Ty.pred1 (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind))),
  ∃ z : M.den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind)), ∀ u v : M.den (Ty.pred2 .ind .ind),
    Ho kL kL z u v ↔ ∃ c : M.den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind)), In kM lam c ∧ Ho kL kL c u v
variable {M : PStruct} (g : Good M)
theorem same_of {x y : M.den .ind} (h : ∀ φ : M.den (Ty.pred1 .ind), x ε φ → y ε φ) : x ≈ y := fun φ =>
  Read.imp.mpr fun k => Read.app1.mpr (h φ (Read.app1.mp k))
include g
/-- x differs from y just when some relation of the form A × ∼A holds of them, A a class. The class is written as the t with tDt. -/
theorem idt_of_sums (h : sumU M) : Idt M := by
  obtain ⟨lam, hl⟩ := rels% fun R => ∃ D : M.den (Ty.pred2 .ind .ind), ∀ u v : M.den .ind, R⟪u, v⟫ ↔ (D⟪u, u⟫ ∧ ¬ D⟪v, v⟫)
  obtain ⟨z, hz⟩ := h lam
  obtain ⟨i, hi⟩ := rel% fun u v => ¬ z⟪u, v⟫
  refine ⟨i, fun x y => (hi x y).trans ⟨fun n => same_of fun φ hx => Classical.byContradiction fun hy => n ((hz x y).mpr ?_), fun e k => ?_⟩⟩
  · obtain ⟨D, hD⟩ := rel% fun u v => u ε φ ∧ v ε φ
    obtain ⟨R, hR⟩ := rel% fun u v => u ε φ ∧ ¬ v ε φ
    exact ⟨R, (hl R).mpr ⟨D, fun u v => (hR u v).trans (and_congr ⟨fun k => (hD u u).mpr ⟨k, k⟩, fun k => ((hD u u).mp k).1⟩
      (not_congr ⟨fun k => (hD v v).mpr ⟨k, k⟩, fun k => ((hD v v).mp k).1⟩))⟩, (hR x y).mpr ⟨hx, hy⟩⟩
  · obtain ⟨R, hR, k⟩ := (hz x y).mp k
    obtain ⟨D, hD⟩ := (hl R).mp hR
    have ⟨a, b⟩ := (hD x y).mp k
    obtain ⟨φ, hφ⟩ := class% fun u => D⟪u, u⟫
    exact b ((hφ y).mp (in_sub g φ e ((hφ x).mpr a)))
/-- s‘κ. A class c is written as the t with tRt; the class w is there only so that classes may be apparent variables (p. 57), and is put null. -/
theorem sum_cls (h : sumU M) (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) :
    ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), c ε₁ κ ∧ u ε c := by
  let P (R : M.den (Ty.pred2 .ind .ind)) (w : M.den (Ty.pred1 .ind)) : Prop := ∃ c : M.den (Ty.pred1 .ind), c ε₁ κ ∧ ∀ u v : M.den .ind, R⟪u, v⟫ ↔ ((u ε c ∨ u ε w) ∧ (v ε c ∨ v ε w))
  obtain ⟨f, hf⟩ : ∃ f : M.den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred1 .ind)), ∀ R w, M.ap2 f R w ↔ P R w := rawRelCls% fun R w =>
    ∃ c : M.den (Ty.pred1 .ind), c ε₁ κ ∧ ∀ u v : M.den .ind, R⟪u, v⟫ ↔ ((u ε c ∨ u ε w) ∧ (v ε c ∨ v ε w))
  obtain ⟨w, hw⟩ := class% fun _ => False
  obtain ⟨lam, hr⟩ := rawRels% fun R => M.ap2 f R w
  have hl (R : M.den (Ty.pred2 .ind .ind)) : R ε₂ lam ↔ P R w := in_of_table kL (fun R => (hr R).trans (hf R w)) (fun R T s =>
    exists_congr fun c => and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => iff_congr (s u v) Iff.rfl)) R
  obtain ⟨z, hz⟩ := h lam
  obtain ⟨s, hs⟩ := class% fun u => z⟪u, u⟫
  refine ⟨s, fun u => ((hs u).trans (hz u u)).trans ⟨fun ⟨R, a, b⟩ => ?_, fun ⟨c, a, b⟩ => ?_⟩⟩
  · obtain ⟨c, k, l⟩ := (hl R).mp a
    exact ⟨c, k, ((l u u).mp b).1.elim id fun n => ((hw u).mp n).elim⟩
  · obtain ⟨R, hR⟩ := rel% fun u v => (u ε c ∨ u ε w) ∧ (v ε c ∨ v ε w)
    exact ⟨R, (hl R).mpr ⟨c, a, hR⟩, (hR u u).mpr ⟨.inl b, .inl b⟩⟩
/-- p‘κ, by the complements of the members -/
theorem prod_cls (h : sumU M) (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) :
    ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∀ c : M.den (Ty.pred1 .ind), c ε₁ κ → u ε c := by
  obtain ⟨μ, hμ⟩ := fam% fun c => ∃ d : M.den (Ty.pred1 .ind), d ε₁ κ ∧ ∀ u : M.den .ind, u ε c ↔ ¬ u ε d
  obtain ⟨z, hz⟩ := sum_cls g h μ
  obtain ⟨s, hs⟩ := class% fun u => ¬ u ε z
  refine ⟨s, fun u => (hs u).trans ⟨fun n d hd => Classical.byContradiction fun k => n ?_, fun k n => ?_⟩⟩
  · obtain ⟨c, hc⟩ := class% fun u => ¬ u ε d
    exact (hz u).mpr ⟨c, (hμ c).mpr ⟨d, hd, hc⟩, (hc u).mpr k⟩
  · obtain ⟨c, a, b⟩ := (hz u).mp n
    obtain ⟨d, hd, l⟩ := (hμ c).mp a
    exact (l u).mp b (k d hd)
/-- ṗ‘λ -/
theorem prod_rel (h : sumU M) (lam : M.den (Ty.pred1 (Ty.pred2 .ind .ind))) :
    ∃ z : M.den (Ty.pred2 .ind .ind), ∀ u v : M.den .ind, z⟪u, v⟫ ↔ ∀ c : M.den (Ty.pred2 .ind .ind), c ε₂ lam → c⟪u, v⟫ := by
  obtain ⟨μ, hμ⟩ := rels% fun c => ∃ d : M.den (Ty.pred2 .ind .ind), d ε₂ lam ∧ ∀ u v : M.den .ind, c⟪u, v⟫ ↔ ¬ d⟪u, v⟫
  obtain ⟨z, hz⟩ := h μ
  obtain ⟨s, hs⟩ := rel% fun u v => ¬ z⟪u, v⟫
  refine ⟨s, fun u v => (hs u v).trans ⟨fun n d hd => Classical.byContradiction fun k => n ?_, fun k n => ?_⟩⟩
  · obtain ⟨c, hc⟩ := rel% fun u v => ¬ d⟪u, v⟫
    exact (hz u v).mpr ⟨c, (hμ c).mpr ⟨d, hd, hc⟩, (hc u v).mpr k⟩
  · obtain ⟨c, a, b⟩ := (hz u v).mp n
    obtain ⟨d, hd, l⟩ := (hμ c).mp a
    exact (l u v).mp b (k d hd)
/-- A function of one or of two individuals that respects identity is given, if its unit classes, or couples, make up a class of relations. The class w is put null, as above. -/
theorem big1 (h : sumU M) {P : M.den .ind → Prop} (hP : ∀ x y : M.den .ind, x ≈ y → (P x ↔ P y))
    (hf : ∃ f : M.den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred1 .ind)), ∀ R w, M.ap2 f R w ↔ ∃ x : M.den .ind, P x ∧ ∀ u v : M.den .ind,
      R⟪u, v⟫ ↔ ((u ≈ x ∨ u ε w) ∧ (v ≈ x ∨ v ε w))) : ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ P u := by
  obtain ⟨i, hi⟩ := idt_of_sums g h
  obtain ⟨f, hf⟩ := hf
  obtain ⟨w, hw⟩ := class% fun _ => False
  obtain ⟨lam, hr⟩ := rawRels% fun R => M.ap2 f R w
  have hl (R : M.den (Ty.pred2 .ind .ind)) := in_of_table kL (fun R => (hr R).trans (hf R w)) (fun R T s =>
    exists_congr fun c => and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => iff_congr (s u v) Iff.rfl)) R
  obtain ⟨z, hz⟩ := h lam
  obtain ⟨s, hs⟩ := class% fun u => z⟪u, u⟫
  refine ⟨s, fun u => ((hs u).trans (hz u u)).trans ⟨fun ⟨R, a, b⟩ => ?_, fun p => ?_⟩⟩
  · obtain ⟨x, k, l⟩ := (hl R).mp a
    exact ((l u u).mp b).1.elim (fun e => (hP u x e).mpr k) fun n => ((hw u).mp n).elim
  · obtain ⟨R, hR⟩ := rel% fun a b => (a ≈ u ∨ a ε w) ∧ (b ≈ u ∨ b ε w)
    exact ⟨R, (hl R).mpr ⟨u, p, hR⟩, (hR u u).mpr ⟨.inl (id_refl u), .inl (id_refl u)⟩⟩
theorem big2 (h : sumU M) {P : M.den .ind → M.den .ind → Prop} (hP : ∀ x y : M.den .ind, x ≈ y → ∀ z, P x z ↔ P y z) (hQ : ∀ x y : M.den .ind, x ≈ y → ∀ z, P z x ↔ P z y)
    (hf : ∃ f : M.den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred1 .ind)), ∀ R w, M.ap2 f R w ↔ ∃ x y : M.den .ind, P x y ∧ ∀ u v : M.den .ind,
      R⟪u, v⟫ ↔ ((u ≈ x ∨ u ε w) ∧ (v ≈ y ∨ v ε w))) : ∃ z : M.den (Ty.pred2 .ind .ind), ∀ u v : M.den .ind, z⟪u, v⟫ ↔ P u v := by
  obtain ⟨i, hi⟩ := idt_of_sums g h
  obtain ⟨f, hf⟩ := hf
  obtain ⟨w, hw⟩ := class% fun _ => False
  obtain ⟨lam, hr⟩ := rawRels% fun R => M.ap2 f R w
  have hl (R : M.den (Ty.pred2 .ind .ind)) := in_of_table kL (fun R => (hr R).trans (hf R w)) (fun R T s =>
    exists_congr fun c => exists_congr fun d => and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => iff_congr (s u v) Iff.rfl)) R
  obtain ⟨z, hz⟩ := h lam
  refine ⟨z, fun u v => (hz u v).trans ⟨fun ⟨R, a, b⟩ => ?_, fun p => ?_⟩⟩
  · obtain ⟨x, y, k, l⟩ := (hl R).mp a
    have ⟨m, n⟩ := (l u v).mp b
    exact m.elim (fun e => n.elim (fun e' => (hP u x e v).mpr ((hQ v y e' x).mpr k)) fun n => ((hw v).mp n).elim) fun n => ((hw u).mp n).elim
  · obtain ⟨R, hR⟩ := rel% fun a b => (a ≈ u ∨ a ε w) ∧ (b ≈ v ∨ b ε w)
    exact ⟨R, (hl R).mpr ⟨u, v, p, hR⟩, (hR u v).mpr ⟨.inl (id_refl u), .inl (id_refl v)⟩⟩
/-- The relative product of P! and Q!, taken as they stand, where no column of theirs tells identical individuals apart -/
theorem product_raw (h : sumU M) (P : M.den (Ty.pred2 .ind (Ty.pred2 .ind .ind))) (Q : M.den (Ty.pred2 (Ty.pred2 .ind .ind) .ind))
    (hP : ∀ S, ∀ x y : M.den .ind, x ≈ y → (M.ap2 P x S ↔ M.ap2 P y S)) (hQ : ∀ S, ∀ x y : M.den .ind, x ≈ y → (M.ap2 Q S x ↔ M.ap2 Q S y)) :
    ∃ r : M.den (Ty.pred2 .ind .ind), ∀ x y : M.den .ind, r⟪x, y⟫ ↔ ∃ S, M.ap2 P x S ∧ M.ap2 Q S y := by
  obtain ⟨i, hi⟩ := idt_of_sums g h
  exact big2 g h (fun x y e z => exists_congr fun S => and_congr (hP S x y e) Iff.rfl) (fun x y e z => exists_congr fun S => and_congr Iff.rfl (hQ S x y e))
    (rawRelCls% fun R w => ∃ x y : M.den .ind, (∃ S : M.den (Ty.pred2 .ind .ind), M.ap2 P x S ∧ M.ap2 Q S y) ∧ ∀ u v : M.den .ind, R⟪u, v⟫ ↔ ((u ≈ x ∨ u ε w) ∧ (v ≈ y ∨ v ε w)))
end Sem
end WithoutRed
end PM
