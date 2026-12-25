import PM.WithoutRed.SimilarNotGiven
import PM.WithoutRed.Deduce
/-!
  Two ways in which "sm" is given between classes of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md), against PM/WithoutRed/SimilarNotGiven.lean, where it need not be.

  `given_by_third`: page 57 of the Introduction allows the apparent variables "that are presupposed by any one of the possible arguments". If this is said of functions of three arguments too, and a function of three arguments, one
  of them constant, is a function of the other two (`ThirdPlace`), then "sm" is given: "α is correlated with β" is allowed as a function of α, β and a relation S on which nothing depends. The calculus of this library has predicative
  functions of one and of two arguments. So that "sm" need not be given is a result about such a calculus.

  The constant argument must be of no higher order than one of the other two (`ThirdPlace.b2`). Without this bound the rule would grant more than page 56 does: with a function φ for the third argument beside two individuals, identity
  between individuals (`identity_by_higher_third`). With it nothing more is granted of functions of individuals (`individualsOnly_third`), and so every refutation for the bound `IndividualsOnly .second` or `FirstOrderOnly .second` holds of
  the system with the third argument too.

  `given_by_orders`: by the count of orders on page 56 "sm" is given, with functions of two arguments.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V}
/-- ψ is a formula whose apparent variables are among those that one of its three arguments presupposes. -/
def Within3 {a b c : Ty} (ψ : V a → V b → V c → QF V) : Prop :=
  ∃ A : Frm V [a, b, c], A.Ok (fun τ => (Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) || Apparent.presupposed.at_ c τ) (max (max a.ord b.ord) c.ord) ∧ ψ = fun x y z => A.den (x, y, z, ())
/-- Such a function, its third argument being constant, is granted as a predicative function of the other two, if the third is of no higher order than one of them. -/
structure ThirdPlace (S : Sys V) : Prop where
  compr : S.compr = true
  b2 : ∀ {a b c : Ty} (ψ : V a → V b → V c → QF V) (z : V c), c.ord ≤ max a.ord b.ord → Within3 ψ → S.style.adm2 0 fun x y => ψ x y z
/-- the system that grants these besides those of page 57 for one and two arguments; it has neither ✱12·1 nor ✱12·11 -/
abbrev sysThird : Sys V := Sys.predicative ⟨fun k ψ => k = 0 ∧ Within .presupposed ψ, fun {a b} k ψ => k = 0 ∧ (Within2 .presupposed ψ ∨ ∃ (c : Ty) (χ : V a → V b → V c → QF V) (z : V c), (c.ord ≤ max a.ord b.ord ∧ Within3 χ) ∧ ψ = fun x y => χ x y z)⟩
theorem sysThird_has : Presupposes .presupposed (sysThird (V := V)) ∧ ThirdPlace (sysThird (V := V)) :=
  ⟨⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, .inl h⟩⟩, ⟨rfl, fun {_ _ c} χ z o h => ⟨rfl, .inr ⟨c, χ, z, ⟨o, h⟩, rfl⟩⟩⟩⟩
/-- It keeps within the bound of the third reading: of functions of one and of two individuals nothing more is granted. -/
theorem individualsOnly_third : IndividualsOnly .second (sysThird (V := V)) where
  red := rfl
  one := fun hc ψ h => (individualsOnly_within .presupposed).one hc ψ h
  two := fun hc ψ h => match h with
    | ⟨_, .inl h⟩ => (individualsOnly_within .presupposed).two hc ψ ⟨rfl, h⟩
    | ⟨_, .inr ⟨.ind, _, z, ⟨_, A, k, e⟩, e'⟩⟩ => e' ▸ e ▸ A.fi (fun τ h => match τ, h with
        | .ind, _ => Nat.le_refl 0) k (fun v : Vec V 2 => (v.1, v.2.1, z, ())) fun
      | .z => .pos .z
      | .s .z => .pos (.s .z)
      | .s (.s .z) => .const z
    | ⟨_, .inr ⟨.fn1 _ _, _, _, ⟨o, _⟩, _⟩⟩ => nomatch ind_of_ord o
    | ⟨_, .inr ⟨.fn2 _ _ _, _, _, ⟨o, _⟩, _⟩⟩ => nomatch ind_of_ord o
  left := fun _ h => nomatch h
  right := fun _ h => nomatch h
open Lean Meta Elab Term in
/-- a formula with places as a `Frm`: `formula% fun x y => φ` -/
elab "formula% " f:term : term => do
  let f ← elabTerm f none
  synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars f
  lambdaTelescope f fun xs p => do
    let .app V _ ← inferType xs[0]! | throwError "no places"
    let Γ ← xs.toList.mapM fun x => do return (x, ← SpareRed.Tableau.tyForm (← inferType x).appArg!)
    let p ← Meta.transform p (pre := fun e => do
      let e' := e.headBeta
      if let .const n _ := e'.getAppFn then
        if [``AnyKind.EqI, ``AnyKind.IdG, ``AnyKind.Idn, ``Pairing, ``ident].contains n then if let some e ← unfoldDefinition? e' then return .visit e.headBeta
      return .continue e')
    SpareRed.ByForms.reify V Γ p
abbrev kCl : Arg := .cls (.ind .ind)
theorem pairing_same {e : QF V} {z : V (Ty.pred2 .ind .ind)} {α β χ η : V (Ty.pred1 .ind)} (h : FollowsFrom S e (Pairing z χ η)) (a : FollowsFrom S e (.all fun x => iff (.app1 χ x) (.app1 α x))) (b : FollowsFrom S e (.all fun x => iff (.app1 η x) (.app1 β x))) :
    FollowsFrom S e (Pairing z α β) := by
  refine .and_i (.and_i h.l.l ?_) ?_
  · take x
    refine .iff_i ?_ ?_
    · take u
      exact (h.l.r.at_ x).to ((a.at_ x).back u)
    · take u
      exact (a.at_ x).to ((h.l.r.at_ x).back u)
  · take x
    refine .iff_i ?_ ?_
    · take u
      exact (h.r.at_ x).to ((b.at_ x).back u)
    · take u
      exact (b.at_ x).to ((h.r.at_ x).back u)
/-- "sm" is given if some predicative function has the values of what it says of letters. -/
theorem given_of_rep (hS : Presupposes .presupposed S) (h : Rep2 S fun α β : V (Ty.pred1 .ind) => ex fun z => Pairing z α β) : QThm S (SimGiven V) := by
  have f : QThm S (SimForm V) := by
    refine FollowsFrom.done ?_
    name M m := FollowsFrom.of h
    refine .ex_i M ?_
    take α β
    refine .iff_i ?_ ?_
    · take u
      exact .ex_i α (.and_i (.of (q10_11 fun _ => iff_refl' _)) (.ex_i β (.and_i (.of (q10_11 fun _ => iff_refl' _)) (((m.at_ α).at_ β).to u))))
    · take u
      name χ u := u
      name η v := u.r
      name z w := ((m.at_ χ).at_ η).back v.r
      exact .ex_i z (pairing_same w u.l v.l)
  exact QThm.mp f (qiffMpr (spelled% hS (SimGiven V)))
theorem given_by_third (hS : Presupposes .presupposed S) (h : ThirdPlace S) : QThm S (SimGiven V) :=
  have all (s : V (Ty.pred2 .ind .ind)) : QThm S (SimGiven V) := given_of_rep hS (.compr2 h.compr _ (h.b2 (fun α β _ => ex fun z => Pairing z α β) s (Nat.le_refl 1)
    ⟨formula% fun (α β : V (Ty.pred1 .ind)) (_ : V (Ty.pred2 .ind .ind)) => ex fun z => Pairing z α β, Frm.ok_iff rfl, rfl⟩))
  have some_ : QThm S (ex fun s : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.neg T) (.app2 s x y)) := given% hS (.rel (.ind .ind) (.ind .ind)) fun _ _ => .neg T
  QThm.mp some_ (qiffMp (q10_23 _ _) |> QThm.mp (q10_11 fun s => QThm.mp (all s) (QL.t2_02 _ _)))
/-- The bound on the order is needed: if a function φ of individuals may be the third argument of a function of two of them, identity between individuals is given. -/
theorem identity_by_higher_third (hS : Presupposes .presupposed S)
    (h : ∀ (ψ : V .ind → V .ind → V (Ty.pred1 .ind) → QF V) (z : V (Ty.pred1 .ind)), Within3 ψ → S.style.adm2 0 fun x y => ψ x y z) : QThm S (IdentGiven V) :=
  have all (s : V (Ty.pred1 .ind)) : QThm S (IdentGiven V) := .compr2 hS.compr _ (h (fun x y _ => QF.all fun φ : V (Ty.pred1 .ind) => imp (.app1 φ x) (.app1 φ y)) s
    ⟨formula% fun (x y : V .ind) (_ : V (Ty.pred1 .ind)) => QF.all fun φ : V (Ty.pred1 .ind) => imp (.app1 φ x) (.app1 φ y), Frm.ok_iff rfl, rfl⟩)
  have some_ : QThm S (ex fun s : V (Ty.pred1 .ind) => .all fun x => iff (.neg T) (.app1 s x)) := given% hS (.cls (.ind .ind)) fun _ => .neg T
  QThm.mp some_ (qiffMp (q10_23 _ _) |> QThm.mp (q10_11 fun s => QThm.mp (all s) (QL.t2_02 _ _)))
theorem Presupposes.fewer (hS : Presupposes .orders S) : Presupposes .presupposed S := ⟨hS.compr, fun ψ h => hS.b1 ψ h.wide, fun ψ h => hS.b2 ψ h.wide⟩
theorem given_by_orders (hS : Presupposes .orders S) : QThm S (SimGiven V) :=
  given_of_rep hS.fewer (rep2_frm hS (formula% fun α β : V (Ty.pred1 .ind) => ex fun z => Pairing z α β) rfl)
end PM.WithoutRed
