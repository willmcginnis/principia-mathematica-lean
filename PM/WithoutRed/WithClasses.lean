import PM.WithoutRed.Classes
/-!
  What becomes a theorem where classes and relations of individuals may stand for arguments (`ForClasses`, PM/WithoutRed/Classes.lean; docs/REDUCIBILITY_MAP_RELATIONS.md).

  Either `α = Λ` is given as a function of α, or it is not. If it is, every proposition follows that is a theorem where apparent variables for individuals are granted
  (`ForClasses.under`). If it is not, then neither D, ᗡ, C and F nor R⃗, R⃖ and R_∈ for any R are given: no description of D‘R, R⃗‘y and the like is true, and from that some
  propositions follow too (`withoutEmpty`). `classes% q` looks for a proof of the proposition of q in both cases and puts the two together. The map's program
  (scripts/reducibility_map/) does so for every proposition concerned. Here are the four for which it finds no proof, ✱37·24, ✱37·355, ✱37·712 and ✱37·713: in the first case they need
  apparent variables for individuals and these classes in one formula (`ForClasses.under_both`).

  Last, what a wider rule would give. Let x̂{(∃y) . xRy} too, a class defined with an apparent variable, be allowed for the argument of F!, and let F!{x̂((∃y) . xRy)} be given as a
  function of R for every F!. If this class is given for every R, as it is on the second reading, then `α = Λ` is given (`empty_of_domains`), and ✱33·13 is a theorem (`back_33_13`),
  and with it all that is proved with apparent variables for individuals. Nothing is said here of F!{D‘R}: where D is not given there is no D‘R, and F!{D‘R} is false for every R.
-/
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- the types of functions over which p has quantifiers -/
def functionTypes (p : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  discard <| Meta.transform p (pre := fun e => do
    if e.isAppOfArity ``QF.all 3 then
      let τ ← Tableau.tyForm (e.getArg! 1)
      unless τ.isConstOf ``Ty.ind || (← r.get).contains τ do r.modify (·.push τ)
    return .continue)
  r.get
/-- the propositions GivenD and so on in p, without bound variables, and that each makes `α = Λ` given -/
def givens (hS p : Expr) (free : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let r ← IO.mkRef (#[] : Array (Expr × Expr))
  let ok (e : Expr) : Bool := !e.hasLooseBVars && (collectFVars {} e).fvarIds.all fun f => free.any fun x => x.fvarId! == f
  let low ← mkAppM ``ForClasses.low #[hS]
  let letter (e : Expr) : MetaM (Option Expr) := do
    let .lam _ _ (.lam _ _ b _) _ := e | return none
    let b := b.headBeta
    unless b.isAppOf ``QF.app2 do return none
    let f := b.getArg! 4
    return if f.hasLooseBVars then none else some f
  discard <| Meta.transform p (pre := fun e => do
    let n := e.getAppFn.constName?
    if n matches some ``GivenD | some ``GivenConvD | some ``GivenC | some ``GivenF | some ``GivenTo | some ``GivenFrom | some ``GivenEps then
      if ok e && !(← r.get).any (·.1 == e) then
        let h : Option Expr ← match n with
          | some ``GivenD => try some <$> mkAppM ``EmptyGiven.of_D #[low] catch _ => pure none
          | some ``GivenConvD => try some <$> mkAppM ``EmptyGiven.of_convD #[low] catch _ => pure none
          | some ``GivenC => try some <$> mkAppM ``EmptyGiven.of_C #[low] catch _ => pure none
          | some ``GivenF => try some <$> mkAppM ``EmptyGiven.of_F #[hS] catch _ => pure none
          | some ``GivenTo => match ← letter e.appArg! with | some R => some <$> mkAppM ``EmptyGiven.of_to #[hS, R] | none => pure none
          | some ``GivenFrom => match ← letter e.appArg! with | some R => some <$> mkAppM ``EmptyGiven.of_from #[hS, R] | none => pure none
          | some ``GivenEps => match ← letter e.appArg! with | some R => some <$> mkAppM ``EmptyGiven.of_eps #[low, R] | none => pure none
          | _ => pure none
        if let some h := h then r.modify (·.push (e, h))
      return .done e
    return .continue)
  r.get
/-- a proof that p holds where `α = Λ` is not given, for the classes and relations of the wider system -/
def withoutEmpty (c : Name) (fuel : Nat := 8000) (million : Nat := 30) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo c
  withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
  withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
  withLocalDeclD `hS (← mkAppM ``ForClasses #[S]) fun hS => do
    let stmt ← withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
      withLetters V .pred true (← instantiateForall ci.type #[V, S]) (fun _ => return inst) fun xs vals => do
        mkForallFVars xs (← inferType (mkAppN (mkConst c) (#[V, S] ++ vals))).headBeta
    forallTelescope stmt fun ys st => do
      unless st.isAppOf ``QThm do throwError "a premiss: {st}"
      let p := st.appArg!
      let ctx : Ctx := { V := V, S := S, low := some (← mkAppM ``ForClasses.low #[hS]), q := mkConst ``Bool.false, supplied := true }
      let ((q, h), _) ← ((norm p).run ctx).run {}
      let E := mkApp (mkConst ``EmptyGiven) V
      let gs ← givens hS q (#[V, S] ++ ys)
      let mut premisses : Array Expr ← gs.mapM fun (g, h) => do mkExpectedTypeHint h (← mkAppM ``QThm #[S, ← mkAppM ``QF.imp #[g, E]])
      for τ in ← functionTypes q do
        match τ.getAppFnArgs with
        | (``Ty.fn1, #[a, k]) => if ← isDefEq k (mkNatLit 0) then premisses := premisses.push (← mkAppM ``nothing1 #[hS, a])
        | (``Ty.fn2, #[a, b, k]) => if ← isDefEq k (mkNatLit 0) then premisses := premisses.push (← mkAppM ``nothing2 #[hS, a, b])
        | _ => pure ()
      let mut goal ← mkAppM ``QF.imp #[← mkAppM ``QF.neg #[E], q]
      for e in premisses do
        goal ← mkAppM ``QF.imp #[(← instantiateMVars (← inferType e)).appArg!, goal]
      let mut pf ← try tableau V S goal fuel million catch e => throwError "{e.toMessageData}\n gs {gs.map (·.1)}\n goal {goal}"
      for e in premisses.reverse do pf ← mkAppM ``QThm.mp #[e, pf]
      if let some h := h then pf ← mkAppM ``qsyl #[pf, ← mkAppM ``qiffMpr #[h]]
      let outer := #[V, S, hS] ++ ys
      let stmt ← mkAppM ``QThm #[S, ← mkAppM ``QF.imp #[← mkAppM ``QF.neg #[E], p]]
      return (← mkForallFVars outer stmt, ← mkLambdaFVars outer pf)
/-- a proof where apparent variables for individuals are granted, in functions of functions too, as the map's program finds it -/
def withIndividuals (c : Name) : MetaM Expr := do
  let hand := `PM.WithoutRed ++ .mkSimple s!"pred_{c.getString!.drop 1}"
  if (← getEnv).contains hand then return mkConst hand
  try return (← normBare c .pred (some false) 8000).2 catch _ => return (← spare c .pred (some false) true (some false)).2
/-- a proof for every system with `ForClasses`, from these two -/
def classesProof (c : Name) : MetaM (Expr × Expr) := do
  let (_, no) ← withoutEmpty c
  let yes ← withIndividuals c
  lambdaTelescope no fun xs b => do
    let V := xs[0]!
    let sys := mkApp2 (mkConst ``sysWithin) V (mkConst ``Apparent.individuals)
    let hI ← mkAppOptM ``presupposes_within #[some V, some (mkConst ``Apparent.individuals)]
    let y ← mkAppOptM' yes (#[some V, some sys, some hI] ++ (xs[3:].toArray.map some))
    let pf ← mkAppM ``by_cases #[← mkAppM ``ForClasses.under #[xs[2]!, y], b]
    let pf ← mkLambdaFVars xs pf
    return (← inferType pf, pf)
elab "classes% " c:ident : term => do return (← withOptions (fun o => maxRecDepth.set o 100000) <| classesProof (← realizeGlobalConstNoOverloadWithInfo c)).2
/-- the proof of `withoutEmpty`: that p holds where `α = Λ` is not given -/
elab "noEmpty% " c:ident : term => do return (← withOptions (fun o => maxRecDepth.set o 100000) <| withoutEmpty (← realizeGlobalConstNoOverloadWithInfo c)).2
end SpareRed


namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
/-- the system that grants apparent variables for individuals in functions of any arguments, and the formulas of `ClassForm` -/
abbrev Both (V : Ty → Type) : Sys V := withClasses (sysWithin .individuals)
theorem both_within : Presupposes .individuals (Both V) := ⟨rfl, fun _ h => .inl ⟨rfl, h⟩, fun _ h => .inl ⟨rfl, h⟩⟩
theorem both_classes : ForClasses (Both V) := forClasses (presupposes_within .individuals).low
/-- Where the formulas of `ClassForm` are granted, what is proved with them and with apparent variables for individuals follows from `EmptyGiven`. -/
theorem ForClasses.under_both (hS : ForClasses S) {p : QF V} (h : QThm (Both V) p) : QThm S (imp (EmptyGiven V) p) :=
  have one_ {a : Ty} (A : Frm V [a]) (h : A.Ok (Apparent.individuals.at_ a) a.ord) :
      QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred1 a) fun f => fiff (fun x => A.den (x, ())) fun x => .app1 f x)) := EmptyGiven.elim fun F =>
    have ⟨φ, hφ, i⟩ := A.classForm hS (fun _ => individuals_ind) F h
    have l (f g : V a → QF V) : QThm S (imp (ex (τ := Ty.pred1 a) fun h => fiff g fun x => .app1 h x) (imp (.all fun x => iff (f x) (g x))
        (ex (τ := Ty.pred1 a) fun h => fiff f fun x => .app1 h x))) := byLogic% 10000
    qsyl (q10_11_21 fun x => i (x, ())) (QThm.mp (hS.one hφ) (l _ _))
  have two_ {a b : Ty} (A : Frm V [a, b]) (h : A.Ok (fun τ => Apparent.individuals.at_ a τ || Apparent.individuals.at_ b τ) (max a.ord b.ord)) :
      QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (A.den (x, y, ())) (.app2 f x y))) := EmptyGiven.elim fun F =>
    have ⟨φ, hφ, i⟩ := A.classForm hS (fun τ h => by
      cases τ with
      | ind => rfl
      | fn1 => cases h
      | fn2 => cases h) F h
    have l (f g : V a → V b → QF V) : QThm S (imp (ex (τ := Ty.pred2 a b) fun h => fiff2 g fun x y => .app2 h x y) (imp (.all fun x => .all fun y => iff (f x y) (g x y))
        (ex (τ := Ty.pred2 a b) fun h => fiff2 f fun x y => .app2 h x y))) := byLogic% 10000
    qsyl (q10_11_21 fun x => q10_11_21 fun y => i (x, y, ())) (QThm.mp (hS.two hφ) (l _ _))
  have w (q : QF V) : QThm S (imp q (imp (EmptyGiven V) q)) := QL.t2_02 _ _
  provable_under (S' := Both V) rfl
    (fun ψ h => by
      cases h with
      | inl h => obtain ⟨rfl, A, hA, rfl⟩ := h; exact one_ A hA
      | inr h => obtain ⟨rfl, φ, k, rfl⟩ := h; exact QThm.mp (hS.one k) (w _))
    (fun ψ h => by
      cases h with
      | inl h => obtain ⟨rfl, A, hA, rfl⟩ := h; exact two_ A hA
      | inr h => obtain ⟨rfl, φ, k, rfl⟩ := h; exact QThm.mp (hS.two k) (w _)) h
/-- κ!{ẑ(z ∈ θ)}, as a function of θ -/
theorem ForClasses.clsApp (hS : ForClasses S) (κ : V (Ty.pred1 (Ty.pred1 .ind))) : Rep1 S fun θ => QF.clsApp κ (pf θ) :=
  hS.one (φ := fun e : Env V [Ty.pred1 .ind] => cls (pf e.1) fun χ => .app1 κ χ) (.cls κ (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))
end
section
variable {V : Ty → Type} {S : Sys V} {G N : V .ind → V .ind → QF V}
/-- `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ`, as `arrow_sub` (PM/WithoutRed/Given.lean), from what its proof uses -/
theorem arrow_sub_of (hG : ∀ x z, QThm S (iff (G x z) (N x z))) (hS : Low false S) (hr : Rep2 S fun θ z => Sec N θ z)
    (hr1 : ∀ γ : V (Ty.pred1 .ind), Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun z => QF.and (.app1 γ z) (Sec N θ z))
    (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (hκ : Rep1 S fun θ => clsApp κ (pf θ)) (hs : Rep1 S (AtSec N κ)) :
    QThm S (iff (clsApp κ ⊂ relImgCI (fun α z => clsEq α fun x => G x z) (pf β))
      (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) (relImgCI (fun α z => clsEq α fun x => G x z) γ)))) :=
  have l (s : V (Ty.pred1 .ind) → V .ind → QF V) (K : V (Ty.pred1 .ind) → QF V) (C : V .ind → QF V) :
      QThm S (imp (.all fun θ => .all fun y => imp (s θ y) (iff (K θ) (C y)))
        (imp (ex fun γ : V (Ty.pred1 .ind) => .all fun y => iff (QF.and (.app1 β y) (C y)) (.app1 γ y))
          (iff (.all fun θ => imp (K θ) (ex fun z => QF.and (.app1 β z) (s θ z)))
            (ex fun γ : V (Ty.pred1 .ind) => QF.and (.all fun y => imp (.app1 γ y) (.app1 β y))
              (.all fun θ => iff (K θ) (ex fun z => QF.and (.app1 γ z) (s θ z))))))) := byLogic% 100000
  qiffTrans (iff_all' _ _ fun θ => qimpIffCongr (memApp κ θ) (mem_sec hG hS hr β (hr1 β) θ))
    (qiffTrans (QThm.mp (rep_and hS β hs) (QThm.mp (q10_11 fun θ => q10_11 fun y => mem_atSec κ θ y)
        (l (Sec N) (fun θ => clsApp κ (pf θ)) (AtSec N κ))))
      (qiffSymm (q10_11_281 fun γ => qandIffCongr (iff_all' _ _ fun y => qimpIffCongr (spared_20_3 γ y) (spared_20_3 β y))
        (qiffTrans (eqCC hS (ext_clsApp κ) hκ) (iff_all' _ _ fun θ => iff_right_congr (img_sec hG hS hr γ θ))))))
/-- where apparent variables for individuals are granted too -/
theorem both_37_712 (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm (Both V) (iff (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ γ)))) :=
  arrow_sub_of (holds_letter R) both_classes.low (given% (both_within (V := V))) (fun _ => given% (both_within (V := V))) β κ (both_classes.clsApp κ)
    (both_classes.one (φ := fun e : Env V [.ind] => cls (fun x => .app2 R x e.1) fun θ => .app1 κ θ) (.cls κ (.app2 (.const R) (.place .z) (.place (.s .z)) (.inr rfl))))
theorem both_37_713 (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm (Both V) (iff (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ γ)))) :=
  arrow_sub_of (G := fun y x => relHolds x (pf2 R) y) (N := fun y x => .app2 R x y) (fun y x => holds_letter R x y) both_classes.low
    (given% (both_within (V := V))) (fun _ => given% (both_within (V := V))) β κ (both_classes.clsApp κ)
    (both_classes.one (φ := fun e : Env V [.ind] => cls (fun y => .app2 R e.1 y) fun θ => .app1 κ θ) (.cls κ (.app2 (.const R) (.place (.s .z)) (.place .z) (.inr rfl))))
end
section
variable {V : Ty → Type} {S : Sys V}
/-- κ = λ gives them the same members. -/
theorem clsClsEq_sub (hS : Low false S) (X Y : (V .ind → QF V) → QF V) : QThm S (imp (clsClsEq X Y) (.all fun α : V (Ty.pred1 .ind) => imp (X (pf α)) (Y (pf α)))) :=
  have l : QThm S (imp (.all fun φ : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun θ => .all fun χ : V (Ty.pred1 .ind) => imp (ident φ θ) (imp (.app1 φ χ) (.app1 θ χ)))
      (imp (clsClsEq X Y) (.all fun α : V (Ty.pred1 .ind) => imp (X (pf α)) (Y (pf α))))) := byLogic% 8000
  QThm.mp (q10_11 fun φ => q10_11 fun θ => q10_11 fun χ => mono_rep (fun f => .app1 f χ) (rep1_built hS _ (.arg1 χ)) φ θ) l
/-- What answers a description of a class of classes, answers it. -/
theorem descClsCls_some (Φ G : ((V .ind → QF V) → QF V) → QF V) : QThm S (imp (descClsCls Φ G) (ex fun θ : V (Ty.pred1 (Ty.pred1 .ind)) => QF.and (Φ (clsApp θ)) (G (clsApp θ)))) :=
  have r (θ : V (Ty.pred1 (Ty.pred1 .ind))) : QThm S (clsClsEq (clsApp θ) (clsApp θ)) := byLogic% 4000
  have l (a g : V (Ty.pred1 (Ty.pred1 .ind)) → QF V) (E : V (Ty.pred1 (Ty.pred1 .ind)) → V (Ty.pred1 (Ty.pred1 .ind)) → QF V) : QThm S (imp (.all fun θ => E θ θ)
      (imp (ex fun θ => QF.and (.all fun χ => iff (a χ) (E χ θ)) (g θ)) (ex fun θ => QF.and (a θ) (g θ)))) := byLogic% 4000
  QThm.mp (q10_11 r) (l (fun θ => Φ (clsApp θ)) (fun θ => G (clsApp θ)) fun χ θ => clsClsEq (clsApp χ) (clsApp θ))
theorem descCC_some (Ψ : ((V .ind → QF V) → QF V) → ((V .ind → QF V) → (V .ind → QF V) → QF V) → QF V) (Q : (V .ind → QF V) → (V .ind → QF V) → QF V) (θ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (imp (clsClsDescFunCC Ψ Q (clsApp θ)) (ex fun χ : V (Ty.pred1 (Ty.pred1 .ind)) => ex fun Φ : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) =>
      QF.and (QF.and (.all fun α : V (Ty.pred1 .ind) => iff (clsApp θ (pf α)) (clsApp χ (pf α)))
        (.all fun α : V (Ty.pred1 .ind) => .all fun β : V (Ty.pred1 .ind) => iff (Q (pf α) (pf β)) (relCCApp Φ (pf α) (pf β)))) (Ψ (clsApp χ) (relCCApp Φ)))) := byLogic% 8000
/-- If α ∈ D‘R_∈, then α is R‘‘β for some β. -/
theorem dom_eps (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) :
    QThm S (imp (descClsCls (clsClsDescFunCC DomCC (pf2 R)₍∈₎) fun κ => pf α ∈ κ) (ex fun β => Img (letter R) α β)) :=
  have l (H : QF V) (a m : V (Ty.pred1 (Ty.pred1 .ind)) → QF V) (k : V (Ty.pred1 (Ty.pred1 .ind)) → V (Ty.pred1 .ind) → QF V)
      (o r : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) → V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (e i : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V)
      (d : V (Ty.pred1 (Ty.pred1 .ind)) → V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) → QF V) :
      QThm S (imp (imp H (ex fun θ => QF.and (a θ) (m θ)))
        (imp (.all fun θ => imp (a θ) (ex fun χ => ex fun Φ => QF.and (QF.and (.all fun α => iff (k θ α) (k χ α)) (.all fun α => .all fun β => iff (e α β) (r Φ α β))) (d χ Φ)))
          (imp (.all fun χ => .all fun Φ => imp (d χ Φ) (.all fun α => imp (k χ α) (ex fun β => o Φ α β)))
            (imp (.all fun Φ => .all fun α => .all fun β => iff (o Φ α β) (r Φ α β)) (imp (.all fun θ => iff (m θ) (k θ α)) (imp (.all fun β => iff (e α β) (i α β))
              (imp H (ex fun β => i α β)))))))) := byLogic% 8000
  QThm.mp (q10_11 fun β => eps_iff (holds_letter R) hS α β) (QThm.mp (q10_11 fun θ => memApp θ α) (QThm.mp (q10_11 fun Φ => q10_11 fun α => q10_11 fun β => holdsCCApp Φ α β)
    (QThm.mp (q10_11 fun χ => q10_11 fun Φ => clsClsEq_sub hS (clsApp χ) fun α => clsEx fun β => relCCHolds α (relCCApp Φ) β)
      (QThm.mp (q10_11 fun θ => descCC_some DomCC (pf2 R)₍∈₎ θ) (QThm.mp (descClsCls_some _ _) (l _ _ _ (fun θ α => clsApp θ (pf α)) _ (fun Φ α β => relCCApp Φ (pf α) (pf β))
        (fun α β => (pf2 R)₍∈₎ (pf α) (pf β)) _ fun χ Φ => DomCC (clsApp χ) (relCCApp Φ)))))))
end
section
variable {V : Ty → Type} {S : Sys V}
/-! ✱37·24: that D‘R_∈ has a member takes R_∈ for given, and so `α = Λ`. -/
theorem descCC_gives (Ψ : ((V .ind → QF V) → QF V) → ((V .ind → QF V) → (V .ind → QF V) → QF V) → QF V) (Q : (V .ind → QF V) → (V .ind → QF V) → QF V) (κ : (V .ind → QF V) → QF V) :
    QThm S (imp (clsClsDescFunCC Ψ Q κ) (relCC Q fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (clsClsDescFunCC Ψ Q κ) (relCC Q fun _ => t))) := byLogic% 10000
  QThm.mp T_thm (l T)
theorem dom_eps_empty (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (G : ((V .ind → QF V) → QF V) → QF V) : QThm S (imp (descClsCls (clsClsDescFunCC DomCC (pf2 R)₍∈₎) G) (EmptyGiven V)) :=
  have l (a g : V (Ty.pred1 (Ty.pred1 .ind)) → QF V) (e : QF V) : QThm S (imp (.all fun θ => imp (a θ) e) (imp (ex fun θ => QF.and (a θ) (g θ)) e)) := byLogic% 4000
  qsyl (descClsCls_some _ G) (QThm.mp (q10_11 fun θ => qsyl (descCC_gives DomCC (pf2 R)₍∈₎ (clsApp θ)) (EmptyGiven.of_eps hS R)) (l _ _ _))
/-- where apparent variables for individuals are granted too -/
theorem both_37_24 (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) :
    QThm (Both V) (imp (descClsCls (clsClsDescFunCC DomCC (pf2 R)₍∈₎) fun κ => pf α ∈ κ) (descCls (𝐃 ʻ pf2 R) fun γ => pf α ⊂ γ)) :=
  have hS : Low false (Both V) := both_classes.low
  -- D‘R is x̂(∃y) . xRy
  have h2 : QThm (Both V) (descCls (𝐃 ʻ pf2 R) fun γ => clsEq γ fun x => ex fun y => relHolds x (pf2 R) y) := (sparedMore% q33_11 pred) both_within R
  have h3 (γ : V (Ty.pred1 .ind)) : QThm (Both V) (iff (clsEq (pf γ) fun x => ex fun y => relHolds x (pf2 R) y) (.all fun x => iff (.app1 γ x) (ex fun y => .app2 R x y))) :=
    qiffTrans (clsEq_rep hS (pf γ) _ (rep1_var γ)) (iff_all' _ _ fun x => iff_right_congr (q10_11_281 fun y => holds_letter R x y))
  have h4 (γ : V (Ty.pred1 .ind)) : QThm (Both V) (iff (pf α ⊂ pf γ) (.all fun x => imp (.app1 α x) (.app1 γ x))) :=
    iff_all' _ _ fun x => qimpIffCongr (spared_20_3 α x) (spared_20_3 γ x)
  have k (γ : V (Ty.pred1 .ind)) (A c d : QF V) : QThm (Both V) (imp (iff c (.all fun x => iff (.app1 γ x) (ex fun y => .app2 R x y)))
      (imp (iff d (.all fun x => imp (.app1 α x) (.app1 γ x))) (imp (ex fun β => Img (letter R) α β) (imp (QF.and A c) (QF.and A d))))) := byLogic% 10000
  have h5 (H : QF V) (A c d : V (Ty.pred1 .ind) → QF V) : QThm (Both V) (imp (.all fun γ => imp H (imp (QF.and (A γ) (c γ)) (QF.and (A γ) (d γ))))
      (imp (ex fun γ => QF.and (A γ) (c γ)) (imp H (ex fun γ => QF.and (A γ) (d γ))))) := byLogic% 10000
  qsyl (dom_eps hS R α) (QThm.mp h2 (QThm.mp (q10_11 fun γ => QThm.mp (h4 γ) (QThm.mp (h3 γ) (k γ (.all fun χ => iff ((𝐃 ʻ pf2 R) (pf χ)) (clsEq (pf χ) (pf γ))) _ _)))
    (h5 _ _ _ _)))
/-- ✱37·24 `α ∈ D‘R_∈ . ⊃ . α ⊂ D‘R` -/
theorem classes_37_24 : isTheorem% q37_24 ForClasses := fun _ _ hS R α =>
  have l (h e p : QF _) : QThm _ (imp (imp h e) (imp (imp e (imp h p)) (imp h p))) := byLogic% 1000
  QThm.mp (hS.under_both (both_37_24 R α)) (QThm.mp (dom_eps_empty hS.low R _) (l _ _ _))
end
section
variable {V : Ty → Type} {S : Sys V}
/-! ✱37·355: that R‘S‘z is a class takes `α = c` for given, for some class c, and so `α = Λ`. -/
/-- If `χ = γ` is R!(χ, w) as a function of χ, then `α = Λ` is given: it is `ẑ(z ∈ γ . ≡ . z ∼∈ α) = γ`. -/
theorem EmptyGiven.of_unit (hS : ForClasses S) (R : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (w : V .ind) (γ : V (Ty.pred1 .ind)) :
    QThm S (imp (.all fun χ => iff (relCIApp R (pf χ) w) (clsEq (pf χ) (pf γ))) (EmptyGiven V)) :=
  have l (t : QF V) (e : V (Ty.pred1 .ind) → QF V) : QThm S (imp t (imp (ex fun φ : V (Ty.pred2 (Ty.pred1 .ind) .ind) => .all fun χ => .all fun y => iff (.app2 R χ w) (.app2 φ χ y))
      (imp (.all fun χ => iff (relCIApp R (pf χ) w) (e χ))
        (ex fun φ : V (Ty.pred2 (Ty.pred1 .ind) .ind) => QF.and (.all fun α => .all fun y => iff (e α) (relCIApp φ (pf α) y)) t)))) := byLogic% 10000
  qsyl (QThm.mp (hS.two (φ := fun e : Env V [Ty.pred1 .ind, .ind] => .app2 R e.1 w) (.app2 (.const R) (.place .z) (.const w) (.inr rfl))) (QThm.mp T_thm (l T fun χ => clsEq (pf χ) (pf γ))))
    (of_sections hS (fun x _ => .app1 γ x)
      (fun _ => .neg (.or (.neg (.or (.neg (.app1 (.const γ) (.place .z) (.inr rfl))) (.neg (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))))
        (.neg (.or (.neg (.neg (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))) (.app1 (.const γ) (.place .z) (.inr rfl))))))
      (fun α _ => clsEq α (pf γ)) fun α _ => clsEq_rep hS.low (pf α) (pf γ) (rep1_var α))
theorem empty_37_355 (hS : ForClasses S) (R : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (T' : V (Ty.pred2 .ind .ind)) (G : V .ind → (V .ind → QF V) → QF V) :
    QThm S (imp (.all fun z => descCls (relCIApp R ʻ (pf2 T' ʻ z)) (G z)) (EmptyGiven V)) :=
  have l (d : V .ind → QF V) (m r : V (Ty.pred1 .ind) → V .ind → QF V) (E : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (I : V .ind → V .ind → QF V) (g : V (Ty.pred1 .ind) → QF V) (e : QF V) :
      QThm S (imp (.all fun γ => E γ γ) (imp (.all fun χ => .all fun w => iff (m χ w) (r χ w)) (imp (.all fun w => .all fun w' => imp (d w) (imp (d w') (I w w')))
        (imp (.all fun χ => .all fun w => .all fun w' => imp (I w w') (imp (r χ w) (r χ w'))) (imp (.all fun w => .all fun γ => imp (.all fun χ => iff (r χ w) (E χ γ)) e)
          (imp (ex fun γ => QF.and (.all fun χ => iff (ex fun w => QF.and (d w) (m χ w)) (E χ γ)) (g γ)) e)))))) := byLogic% 20000
  have p1 (γ : V (Ty.pred1 .ind)) : QThm S (clsEq (pf γ) (pf γ)) := QThm.mp (q10_11 fun x => iff_refl' (.app1 γ x)) (qiffMpr (clsEq_rep hS.low (pf γ) (pf γ) (rep1_var γ)))
  have p3 (z w w' : V .ind) : QThm S (imp (.all fun u => iff (relHolds u (pf2 T') z) (ident u w)) (imp (.all fun u => iff (relHolds u (pf2 T') z) (ident u w')) (ident w w'))) :=
    have l (a : V .ind → QF V) (I : V .ind → V .ind → QF V) : QThm S (imp (I w w) (imp (.all fun u => iff (a u) (I u w)) (imp (.all fun u => iff (a u) (I u w')) (I w w')))) := byLogic% 4000
    QThm.mp (q13_15 w) (l _ _)
  have p4 (χ : V (Ty.pred1 .ind)) (w w' : V .ind) : QThm S (imp (ident w w') (imp (relCIApp R (pf χ) w) (relCIApp R (pf χ) w'))) :=
    mono_rep (fun w => relCIApp R (pf χ) w) (hS.one (φ := fun e : Env V [.ind] => relCIApp R (pf χ) e.1)
      (.two (.cls fun e : Env V [.ind, .ind] => .app1 χ e.1) (.spot (fun e : Env V [.ind] => e.1) (.place .z)) (.const R) (fun _ e => e ▸ .app1 (.const χ) (.place .z) (.inr rfl)) (fun _ => False.elim) (fun _ => False.elim) fun _ => False.elim)) w w'
  EmptyGiven.of_each hS fun z => qsyl (q10_1 (fun z => descCls (relCIApp R ʻ (pf2 T' ʻ z)) (G z)) z)
    (QThm.mp (q10_11 fun w => q10_11 fun γ => EmptyGiven.of_unit hS R w γ) (QThm.mp (q10_11 fun χ => q10_11 fun w => q10_11 fun w' => p4 χ w w') (QThm.mp (q10_11 fun w => q10_11 fun w' => p3 z w w')
      (QThm.mp (q10_11 fun χ => q10_11 fun w => holdsCIApp R χ w) (QThm.mp (q10_11 p1) (l _ _ (fun χ w => relCIApp R (pf χ) w) (fun χ γ => clsEq (pf χ) (pf γ)) (fun w w' => ident w w') _ _))))))
/-- a class of the θ for which `(∃y) . Cy . W!(θ, y)`, W having a class for its argument -/
theorem rep_sect (hS : ForClasses S) (W : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (C : V .ind → QF V)
    (h : ∀ W' : V (Ty.pred2 (Ty.pred1 .ind) .ind), Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun y => QF.and (C y) (.app2 W' θ y)) :
    Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun y => QF.and (C y) (relCIApp W (pf θ) y) :=
  have l (n : V (Ty.pred1 .ind) → V .ind → QF V) : QThm S (imp (.all fun W' : V (Ty.pred2 (Ty.pred1 .ind) .ind) => ex fun f : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun θ => iff (ex fun y => QF.and (C y) (.app2 W' θ y)) (.app1 f θ))
      (imp (ex fun W' : V (Ty.pred2 (Ty.pred1 .ind) .ind) => .all fun θ => .all fun y => iff (n θ y) (.app2 W' θ y))
        (ex fun f : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun θ => iff (ex fun y => QF.and (C y) (n θ y)) (.app1 f θ)))) := byLogic% 10000
  QThm.mp (hS.two (φ := fun e : Env V [Ty.pred1 .ind, .ind] => relCIApp W (pf e.1) e.2.1)
    (.two (.cls fun e : Env V [.ind, Ty.pred1 .ind, .ind] => .app1 e.2.1 e.1) (.spot (fun e : Env V [Ty.pred1 .ind, .ind] => e.2.1) (.place (.s .z))) (.const W)
      (fun _ e => e ▸ .app1 (.place (.s .z)) (.place .z) (.inr rfl)) (fun _ => False.elim) (fun _ => False.elim) fun _ => False.elim)) (QThm.mp (q10_11 h) (l _))
/-- where apparent variables for individuals are granted too: as `pred_37_355` (PM/WithoutRed/Given.lean) -/
theorem both_37_355 (R : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (T P : V (Ty.pred2 .ind .ind)) (Q : V (Ty.pred2 (Ty.pred1 .ind) .ind)) :
    QThm (Both V) (imp (.all fun z => descCls (relCIApp R ʻ (pf2 T ʻ z)) fun γ => descCls (relCIApp Q ʻ z) fun δ => clsEq γ (pf2 P ʻʻ δ))
      (clsAll fun γ => clsClsEq (relCIApp R ʻʻ (pf2 T ʻʻ γ)) (pf2 P ʻʻʻ (relCIApp Q ʻʻ γ)))) :=
  have hC : ForClasses (Both V) := both_classes
  have hS : Presupposes .individuals (Both V) := both_within
  let r (χ : V (Ty.pred1 .ind)) (w : V .ind) : QF V := relCIApp R (pf χ) w
  let q (ζ : V (Ty.pred1 .ind)) (z : V .ind) : QF V := relCIApp Q (pf ζ) z
  let D (z : V .ind) (χ : V (Ty.pred1 .ind)) : QF V := ex fun w => QF.and (.all fun u => iff (.app2 T u z) (ident u w)) (r χ w)
  let H (z : V .ind) : QF V := ex fun g => QF.and (.all fun χ => iff (D z χ) (fiff (pf χ) (pf g)))
    (ex fun d => QF.and (.all fun ζ => iff (q ζ z) (fiff (pf ζ) (pf d))) (Img (letter P) g d))
  have hH : QThm (Both V) (iff (.all fun z => descCls (relCIApp R ʻ (pf2 T ʻ z)) fun γ => descCls (relCIApp Q ʻ z) fun δ => clsEq γ (pf2 P ʻʻ δ)) (.all H)) :=
    iff_all' _ _ fun z => q10_11_281 fun g => qandIffCongr (iff_all' _ _ fun χ => qiffIffCongr (q10_11_281 fun w => qandIffCongr
        (iff_all' _ _ fun u => qiffIffCongr (holds_letter T u z) (iff_refl' _)) (holdsCIApp R χ w)) (clsEq_rep hS.low (pf χ) (pf g) (rep1_var χ)))
      (q10_11_281 fun d => qandIffCongr (iff_all' _ _ fun ζ => qiffIffCongr (holdsCIApp Q ζ z) (clsEq_rep hS.low (pf ζ) (pf d) (rep1_var ζ)))
        (eps_iff (holds_letter P) hS.low g d))
  have eT (γ : V (Ty.pred1 .ind)) (y : V .ind) : QThm (Both V) (iff ((pf2 T ʻʻ pf γ) y) (ex fun z => QF.and (.app1 γ z) (.app2 T y z))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holds_letter T y z)
  have hA (γ θ : V (Ty.pred1 .ind)) :
      QThm (Both V) (iff ((relCIApp R ʻʻ (pf2 T ʻʻ pf γ)) (pf θ)) (ex fun y => QF.and (ex fun z => QF.and (.app1 γ z) (.app2 T y z)) (r θ y))) :=
    q10_11_281 fun y => qandIffCongr (qiffTrans (mem_rep (rep1_congr _ _ (eT γ) (given% hS)) y) (eT γ y)) (holdsCIApp R θ y)
  have hQ (γ θ : V (Ty.pred1 .ind)) : QThm (Both V) (iff ((relCIApp Q ʻʻ pf γ) (pf θ)) (ex fun z => QF.and (.app1 γ z) (q θ z))) :=
    q10_11_281 fun z => qandIffCongr (spared_20_3 γ z) (holdsCIApp Q θ z)
  have x (W : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (m : V .ind → QF V) (θ χ : V (Ty.pred1 .ind)) :
      QThm (Both V) (imp (fiff (pf θ) (pf χ)) (iff (ex fun y => QF.and (m y) (relCIApp W (pf θ) y)) (ex fun y => QF.and (m y) (relCIApp W (pf χ) y)))) :=
    qsyl (q10_11_21 fun y => qsyl (ext_relCIApp W y θ χ) (qandCongrRImp _ _ (m y))) (q10_281 _ _)
  have mQ (γ θ : V (Ty.pred1 .ind)) : QThm (Both V) (iff (pf θ ∈ relCIApp Q ʻʻ pf γ) (ex fun z => QF.and (.app1 γ z) (q θ z))) :=
    qiffTrans (memCC (fun θ χ => ext_of (hQ γ θ) (hQ γ χ) (x Q _ θ χ)) (rep1_congr _ _ (hQ γ) (rep_sect hC Q _ fun W' => (given% hS : Rep1 (Both V) fun θ : V (Ty.pred1 .ind) => ex fun z => QF.and (.app1 γ z) (.app2 W' θ z)))) θ) (hQ γ θ)
  have hD (γ : V (Ty.pred1 .ind)) := qiffTrans
    (eqCC (Χ := pf2 P ʻʻʻ (relCIApp Q ʻʻ pf γ)) hS.low (fun θ χ => ext_of (hA γ θ) (hA γ χ) (x R _ θ χ)) (rep1_congr _ _ (hA γ) (rep_sect hC R _ fun W' => (given% hS : Rep1 (Both V) fun θ : V (Ty.pred1 .ind) => ex fun y => QF.and (ex fun z => QF.and (.app1 γ z) (.app2 T y z)) (.app2 W' θ y)))))
    (iff_all' _ _ fun θ => qiffIffCongr (hA γ θ) (imgEps_iff (holds_letter P) hS.low (rep_img hS P) (mQ γ) θ))
  have k (z : V .ind) (θ : V (Ty.pred1 .ind)) :
      QThm (Both V) (imp (H z) (iff (ex fun y => QF.and (.app2 T y z) (r θ y)) (ex fun β => QF.and (q β z) (Img (letter P) θ β)))) :=
    QThm.mp (q10_11 fun g => q10_11 fun d => desc_img (letter P) (fun ζ => q ζ z) g d θ) (QThm.mp (q10_11 fun g =>
      QThm.mp (q10_11 fun χ => QThm.mp (ident_laws hS.low) (desc_split (fun u v => ident u v) (fun u => .app2 T u z) (r χ)))
        (desc_at (D z) (fun χ => ex fun y => QF.and (.app2 T y z) (r χ y)) _ g θ)) (desc_both _ _ _ _ _))
  qsyl (qiffMp hH) (q10_11_21 fun γ => qsyl (q10_11_21 fun θ =>
    qsyl (q10_11_27 fun z => k z θ) (img_both (fun z => .app1 γ z) (r θ) (fun y z => .app2 T y z) q (Img (letter P) θ))) (qiffMpr (hD γ)))
/-- ✱37·355 `(z) . R‘S‘z = P‘‘Q‘z . ⊃ . (γ) . R‘‘S‘‘γ = P‘‘‘Q‘‘γ` -/
theorem classes_37_355 : isTheorem% q37_355 ForClasses := fun _ _ hS R T' P Q =>
  have l (h e p : QF _) : QThm _ (imp (imp h e) (imp (imp e (imp h p)) (imp h p))) := byLogic% 1000
  QThm.mp (hS.under_both (both_37_355 R T' P Q)) (QThm.mp (empty_37_355 hS R T' _) (l _ _ _))
end
set_option maxHeartbeats 4000000 in
/-- ✱37·712 `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ` -/
theorem classes_37_712 : isTheorem% q37_712 ForClasses := fun _ _ hS R β κ => by_cases (hS.under_both (both_37_712 R β κ)) ((noEmpty% q37_712) hS R β κ (clsExt_cls _))
set_option maxHeartbeats 4000000 in
/-- ✱37·713 `κ ⊂ R⃖‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃖‘‘γ` -/
theorem classes_37_713 : isTheorem% q37_713 ForClasses := fun _ _ hS R β κ => by_cases (hS.under_both (both_37_713 R β κ)) ((noEmpty% q37_713) hS R β κ (clsExt_cls _))
section
variable {V : Ty → Type} {S : Sys V}
/-! ## If a class defined with an apparent variable may stand for the argument too -/
/-- `α = Λ` is given if the class x̂{(∃y) . xRy} is, for every R, and if F!{x̂((∃y) . xRy)} is given as a function of R, for every F!. For let R be the relation of every individual to
    the members of α, and x some individual: then `(∃y) . xRy` is `∃!α`. -/
theorem empty_of_domains (hS : ForClasses S) (hd : ∀ R : V (Ty.pred2 .ind .ind), Rep1 S (domOf R))
    (h : ∀ F : V (Ty.pred1 (Ty.pred1 .ind)), Rep1 S fun R : V (Ty.pred2 .ind .ind) => cls (domOf R) fun θ => .app1 F θ) : QThm S (EmptyGiven V) :=
  QThm.mp T_thm (EmptyGiven.of_each hS fun x =>
    let K (G : V (Ty.pred1 (Ty.pred2 .ind .ind))) (α : V (Ty.pred1 .ind)) : QF V := rel (fun _ z => .app1 α z) fun θ => .app1 G θ
    let A (F : V (Ty.pred1 (Ty.pred1 .ind))) : QF V := .all fun θ => iff (.app1 θ x) (.app1 F θ)
    let B (F : V (Ty.pred1 (Ty.pred1 .ind))) (G : V (Ty.pred1 (Ty.pred2 .ind .ind))) : QF V := .all fun R => iff (cls (domOf R) fun θ => .app1 F θ) (.app1 G R)
    have k (F G α) : QThm S (imp (A F) (imp (B F G) (iff (.neg (K G α)) (.all fun y => .neg (.app1 α y))))) :=
      have l : QThm S (imp (.all fun R : V (Ty.pred2 .ind .ind) => ex fun f : V (Ty.pred1 .ind) => fiff (domOf R) fun x => .app1 f x)
        (imp (ex fun R : V (Ty.pred2 .ind .ind) => .all fun u => .all fun v => iff (.app1 α v) (.app2 R u v))
        (imp (A F) (imp (B F G) (iff (.neg (K G α)) (.all fun y => .neg (.app1 α y))))))) := byLogic% 1000000
      QThm.mp (rep2_built hS.low (fun _ v => .app1 α v) (.snd α)) (QThm.mp (q10_11 hd) l)
    have g (G) : Rep1 S fun α : V (Ty.pred1 .ind) => .neg (K G α) :=
      hS.one (φ := fun e : Env V [Ty.pred1 .ind] => .neg (K G e.1)) (.neg (.one (.rel fun e : Env V [.ind, .ind, Ty.pred1 .ind] => .app1 e.2.2.1 e.2.1) (.const G)
        (fun _ => False.elim) fun _ e => e ▸ .app1 (.place (.s (.s .z))) (.place (.s .z)) (.inr rfl)))
    have l (G) : QThm S (imp (.all fun α => iff (.neg (K G α)) (.all fun y => .neg (.app1 α y))) (EmptyGiven V)) :=
      have l (N : V (Ty.pred1 .ind) → QF V) : QThm S (imp (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun F => .all fun α => iff (N α) (.app1 F α))
        (imp (.all fun α => iff (N α) (.all fun y => .neg (.app1 α y))) (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F))) := byLogic% 1000000
      QThm.mp (g G) (l fun α => .neg (K G α))
    have b (F G) : QThm S (imp (A F) (imp (B F G) (EmptyGiven V))) :=
      have m (p q r : QF V) : QThm S (imp (imp p (imp q r)) (imp (imp r (EmptyGiven V)) (imp p (imp q (EmptyGiven V))))) := by
        generalize EmptyGiven V = E; exact byLogic% 1000
      have c : QThm S (imp (A F) (imp (B F G) (.all fun α => iff (.neg (K G α)) (.all fun y => .neg (.app1 α y))))) :=
        have d (N : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun α => imp (A F) (imp (B F G) (N α))) (imp (A F) (imp (B F G) (.all N)))) := byLogic% 10000
        QThm.mp (q10_11 fun α => k F G α) (d _)
      QThm.mp (l G) (QThm.mp c (m _ _ _))
    have b' (F) : QThm S (imp (A F) (EmptyGiven V)) :=
      have n (p : QF V) : QThm S (imp (.all fun G => imp p (imp (B F G) (EmptyGiven V))) (imp (ex (B F)) (imp p (EmptyGiven V)))) := by
        generalize EmptyGiven V = E; exact byLogic% 10000
      QThm.mp (h F) (QThm.mp (q10_11 fun G => b F G) (n _))
    weak _ (QThm.mp (rep1_built hS.low (fun θ : V (Ty.pred1 .ind) => .app1 θ x) (.arg1 x)) (QThm.mp (q10_11 b') (qiffMp (q10_23 _ _)))))
/-- ✱33·13 `x ∈ D‘R . ≡ . (∃y) . xRy`, under the same two conditions on x̂{(∃y) . xRy} -/
theorem back_33_13 (hS : ForClasses S) (hd : ∀ R : V (Ty.pred2 .ind .ind), Rep1 S (domOf R))
    (h : ∀ F : V (Ty.pred1 (Ty.pred1 .ind)), Rep1 S fun R : V (Ty.pred2 .ind .ind) => cls (domOf R) fun θ => .app1 F θ) (R : V (Ty.pred2 .ind .ind)) (x : V .ind) :
    QThm S (iff (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ) (ex fun y => relHolds x (pf2 R) y)) :=
  QThm.mp (empty_of_domains hS hd h) (hS.under (more_33_13 (presupposes_within .individuals) (pf2 R) x))
end
end WithoutRed
end PM
