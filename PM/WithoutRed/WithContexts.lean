import PM.WithoutRed.EmptyGiven
/-!
  What becomes a theorem where statements about classes are granted as functions of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md).

  Eighteen propositions of ✱34 to ✱37 are no theorems when predicative functions of individuals are matrices (PM/WithoutRed/NoProduct.lean, NoImage.lean and
  Domain.lean), but are if such statements are granted besides. Each has D‘R, ᗡ‘R or C‘R in a premiss, or R_∈ on one side (✱37·12), and so can be used only where
  D, ᗡ, C or R_∈ is given; and then `α = Λ` is given (PM/WithoutRed/EmptyGiven.lean).

  For seven of them it is enough to grant F!{x̂(xRy)} as a function of y and F!{ŷ(xRy)} as one of x (`ForContexts`). They are theorems of every system that
  grants matrices, and in which the classes x̂{(∃y) . xRy} and ŷ{(∃x) . xRy} are given for each given relation R (`ForDomains`). The other eleven speak of products, whose defining function
  `(∃y) . xRy . ySz` is a function of two individuals. They are theorems where statements are granted also as functions of two, and about classes that are defined
  by a formula and not by a relation that is given (`ForStatements`). That less is not enough for them, PM/WithoutRed/NoProduct.lean shows (`MatrixPairs`).

  On the third reading ✱37·71, ✱37·711, ✱37·712 and ✱37·713 become theorems (`given_37_71` and the rest, PM/WithoutRed/Given.lean).

  `isTheorem% c P` states the library's proposition c for predicative letters and individuals: that it is a theorem of every system S with P S.
  `forIndividuals% c` and `forDomains% c` are proofs of it that the programs of this directory find; the kernel checks them.
-/
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- the statement for predicative letters and at individuals, and a proof wherever matrices are granted, and apparent variables for individuals in functions of
    individuals (`ForIndividuals`), as the programs of PM/WithoutRed/Spare.lean and PM/WithoutRed/Tableau.lean find it -/
def individualsProof (c : Name) : MetaM (Expr × Expr) := withOptions (fun o => maxRecDepth.set o 100000) do
  try spare c .pred (some false) true none true catch _ => normBare c .pred none 8000 true true
elab "forIndividuals% " c:ident : term => do return (← individualsProof (← realizeGlobalConstNoOverloadWithInfo c)).2
/-- of a formula with places for the individuals y and x, written out: that it is a matrix as a function of x and y -/
partial def matrix2 (A : Expr) : MetaM Expr := do
  let A ← whnfR A
  let no := some (Lean.mkConst ``Bool.false); let ind := some (Lean.mkConst ``PM.Ty.ind)
  let first (t : Expr) : Option Bool := match t.getAppFnArgs with
    | (``PM.WithoutRed.Term.place, #[_, _, _, i]) => some (i.isAppOf ``Place.z)
    | _ => none
  let letter (t : Expr) : MetaM Expr := match t.getAppFnArgs with
    | (``PM.WithoutRed.Term.var, #[_, _, _, f]) => return f
    | _ => throwError "no letter: {t}"
  match A.getAppFnArgs with
  | (``Frm.neg, #[_, _, B]) => mkAppM ``Built2.neg #[← matrix2 B]
  | (``Frm.or, #[_, _, B, C]) => mkAppM ``Built2.or #[← matrix2 B, ← matrix2 C]
  | (``Frm.app1, #[_, _, _, _, f, x]) => match first x with
    | some true => mkAppOptM ``Built2.snd #[none, no, ind, none, some (← letter f)]
    | some false => mkAppOptM ``Built2.fst #[none, no, none, ind, some (← letter f)]
    | none => throwError "a constant: {A}"
  | (``Frm.app2, #[_, _, _, _, _, f, x, y]) => match first x, first y with
    | some false, some true => mkAppOptM ``Built2.app2 #[none, no, none, none, some (← letter f)]
    | some true, some false => mkAppOptM ``Built2.swap #[none, no, none, none, some (← letter f)]
    | _, _ => throwError "not treated: {A}"
  | _ => throwError "not treated: {A}"
/-- of a formula with one place, written out: that it is given if the domains are -/
partial def fromDomains (hS A : Expr) : MetaM Expr := do
  let A ← whnfR A
  let low ← mkAppM ``ForDomains.low #[hS]
  match A.getAppFnArgs with
  | (``Frm.neg, #[_, _, B]) => mkAppM ``rep1_neg #[low, ← fromDomains hS B]
  | (``Frm.or, #[_, _, B, C]) => mkAppM ``rep1_or #[low, ← fromDomains hS B, ← fromDomains hS C]
  | (``Frm.all, #[_, _, _, B]) => mkAppM ``rep1_all #[hS, ← matrix2 B]
  | _ => throwError "not treated: {A}"
/-- the same proof, where the domains only are given -/
elab "forDomains% " c:ident : term => do
  let (_, pf) ← individualsProof (← realizeGlobalConstNoOverloadWithInfo c)
  lambdaTelescope pf fun xs b => do
    let #[V, S, hS] := xs[0:3].toArray | throwError "no system"
    withLocalDeclD `hS (← mkAppM ``ForDomains #[S]) fun hD => do
      let b ← Meta.transform b (pre := fun e => do
        if e.isAppOfArity ``ForIndividuals.low 3 then return .done (← mkAppM ``ForDomains.low #[hD])
        if e.isAppOfArity ``rep1_ind 5 then
          let A := e.getArg! 3
          return .done (← mkExpectedTypeHint (← fromDomains hD A) (← inferType e))
        return .continue)
      if b.containsFVar hS.fvarId! then throwError "more is used than the domains"
      mkLambdaFVars (#[V, S, hD] ++ xs[3:].toArray) b
/-- the statement of the library's proposition c for individuals and predicative letters: that it is a theorem of every system that meets the condition. A premiss that a letter is
    extensional is left out: a predicative one is. -/
elab "isTheorem% " c:ident cond:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let cond ← realizeGlobalConstNoOverloadWithInfo cond
  withLocalDecl `V .default (mkForall `x .default (Lean.mkConst ``PM.Ty) (mkSort 1)) fun V =>
    withLocalDecl `S .default (mkApp (Lean.mkConst ``Sys) V) fun S => do
      withLocalDeclD `hS (← mkAppM cond #[S]) fun hS => do
        mkForallFVars #[V, S, hS] (← forallTelescope (← statement c .pred V S) fun xs p => do mkForallFVars (← xs.filterM fun x => return !(← isProof x)) p)
end SpareRed
namespace PM
namespace WithoutRed
open QF
section
/-! ## Where the domains are given -/
/-- ✱37·262 `α ∩ ᗡ‘R = β ∩ ᗡ‘R . ⊃ . R‘‘α = R‘‘β` -/
theorem domains_37_262 : isTheorem% q37_262 ForDomains := forDomains% q37_262
/-- ✱37·263 `α ∩ D‘R = β ∩ D‘R . ⊃ . R̆‘‘α = R̆‘‘β` -/
theorem domains_37_263 : isTheorem% q37_263 ForDomains := forDomains% q37_263
/-- ✱37·43 `β ⊂ ᗡ‘R . ⊃ : ∃!R‘‘β . ≡ . ∃!β` -/
theorem domains_37_43 : isTheorem% q37_43 ForDomains := forDomains% q37_43
/-- ✱37·431 `α ⊂ D‘R . ⊃ : ∃!R̆‘‘α . ≡ . ∃!α` -/
theorem domains_37_431 : isTheorem% q37_431 ForDomains := forDomains% q37_431
/-- ✱37·44 `ᗡ‘R = V . ⊃ : ∃!R‘‘β . ≡ . ∃!β` -/
theorem domains_37_44 : isTheorem% q37_44 ForDomains := forDomains% q37_44
/-- ✱37·441 `D‘R = V . ⊃ : ∃!R̆‘‘α . ≡ . ∃!α` -/
theorem domains_37_441 : isTheorem% q37_441 ForDomains := forDomains% q37_441
/-- ✱37·12 `(β) . R‘‘β = Q‘β . ≡ . R_∈ = Q` -/
theorem domains_37_12 : isTheorem% q37_12 ForDomains := fun _ _ hS R Q => images_37_12 hS.low R (fun β => rep1_congr _ (fun x => .neg (.all fun y => .neg (QF.and (.app1 β y) (.app2 R x y))))
  (fun _ => byLogic% 1000) (rep1_neg hS.low (rep1_all hS (.neg (.neg (.or (.neg (.snd β)) (.neg (.app2 R)))))))) Q
/-! ## Where statements F!{x̂(xRy)} are granted -/
theorem contexts_37_262 : isTheorem% q37_262 ForContexts := fun _ _ hS R α β =>
  premiss (desc_convD R _) (EmptyGiven.of_convD hS.low) (hS.under (domains_37_262 _ _ forDomains R α β))
theorem contexts_37_263 : isTheorem% q37_263 ForContexts := fun _ _ hS R α β =>
  premiss (desc_D R _) (EmptyGiven.of_D hS.low) (hS.under (domains_37_263 _ _ forDomains R α β))
theorem contexts_37_43 : isTheorem% q37_43 ForContexts := fun _ _ hS R β =>
  premiss (desc_convD R _) (EmptyGiven.of_convD hS.low) (hS.under (domains_37_43 _ _ forDomains R β))
theorem contexts_37_431 : isTheorem% q37_431 ForContexts := fun _ _ hS R α =>
  premiss (desc_D R _) (EmptyGiven.of_D hS.low) (hS.under (domains_37_431 _ _ forDomains R α))
theorem contexts_37_44 : isTheorem% q37_44 ForContexts := fun _ _ hS R β =>
  premiss (desc_convD R _) (EmptyGiven.of_convD hS.low) (hS.under (domains_37_44 _ _ forDomains R β))
theorem contexts_37_441 : isTheorem% q37_441 ForContexts := fun _ _ hS R α =>
  premiss (desc_D R _) (EmptyGiven.of_D hS.low) (hS.under (domains_37_441 _ _ forDomains R α))
/-- Each side of ✱37·12 makes R_∈ given. -/
theorem contexts_37_12 : isTheorem% q37_12 ForContexts := fun V S hS R Q =>
  let p : QF V := clsAll fun β => descCls (relCCApp Q ʻ β) fun γ => clsEq (pf2 R ʻʻ β) γ
  let q : QF V := relCCEq (pf2 R)₍∈₎ (relCCApp Q)
  have h1 : QThm S (imp p (GivenEps (pf2 R))) :=
    have at_ (β χ : V (Ty.pred1 .ind)) : QThm S (imp p (iff ((pf2 R)₍∈₎ (pf χ) (pf β)) (relCCApp Q (pf χ) (pf β)))) :=
      have l (A I : V (Ty.pred1 .ind) → QF V) (D : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (B : V (Ty.pred1 .ind) → QF V) (r : V .ind → QF V) :
          QThm S (imp (.all fun χ => .all fun γ => iff (D χ γ) (fiff (pf χ) (pf γ))) (imp (.all fun γ => iff (B γ) (fiff r (pf γ))) (imp (.all fun χ => iff (I χ) (fiff (pf χ) r))
            (imp (ex fun γ => QF.and (.all fun χ => iff (A χ) (D χ γ)) (B γ)) (.all fun χ => iff (I χ) (A χ)))))) := byLogic% 100000
      have k := QThm.mp (q10_11 fun χ => clsEq_rep hS.low (pf χ) (pf2 R ʻʻ pf β) (rep1_var χ)) (QThm.mp (q10_11 fun γ => clsEq_rep_right hS.low (pf2 R ʻʻ pf β) (pf γ) (rep1_var γ))
        (QThm.mp (q10_11 fun χ => q10_11 fun γ => clsEq_rep hS.low (pf χ) (pf γ) (rep1_var χ)) (l (fun χ => relCCHolds (pf χ) (relCCApp Q) (pf β)) (fun χ => (pf2 R)₍∈₎ (pf χ) (pf β))
          (fun χ γ => clsEq (pf χ) (pf γ)) (fun γ => clsEq (pf2 R ʻʻ pf β) (pf γ)) (pf2 R ʻʻ pf β))))
      qimpIffTransR (qsyl (q10_1 _ β) (qsyl k (q10_1 _ χ))) (holdsCCApp Q χ β)
    qsyl (q10_11_21 fun χ => q10_11_21 fun β => at_ β χ) (QThm.mp (qcomp (QL.t2_08 _) (weak _ T_thm)) (QThm.mp (q10_24 (fun φ => QF.and (clsAll fun α => clsAll fun β => iff ((pf2 R)₍∈₎ α β) (relCCApp φ α β)) T) Q) (QL.t2_05 _ _ _)))
  have h2 : QThm S (imp q (GivenEps (pf2 R))) := q10_11_28 fun _ => qcomp (QL.t3_26 _ _) (weak _ T_thm)
  have l (h a b : QF V) : QThm S (imp (imp a h) (imp (imp b h) (imp (imp h (iff a b)) (iff a b)))) := byLogic% 1000
  QThm.mp (hS.under (domains_37_12 _ _ forDomains R Q)) (QThm.mp (qsyl h2 (EmptyGiven.of_eps hS.low R)) (QThm.mp (qsyl h1 (EmptyGiven.of_eps hS.low R)) (l _ p q)))
/-! ## Where statements about classes given by formulas are granted -/
/-- ✱34·35 `∃̇!R . ᗡ‘R ⊂ D‘P . ⊃ . ∃̇!R | P` -/
theorem statements_34_35 : isTheorem% q34_35 ForStatements := fun _ _ hS R P =>
  premiss (qsyl (QL.t3_27 _ _) (desc_convD R _)) (EmptyGiven.of_convD hS.low) (hS.under ((forIndividuals% q34_35) forIndividuals R P))
/-- ✱34·351 `∃̇!R . D‘R ⊂ ᗡ‘P . ⊃ . ∃̇!P | R` -/
theorem statements_34_351 : isTheorem% q34_351 ForStatements := fun _ _ hS R P =>
  premiss (qsyl (QL.t3_27 _ _) (desc_D R _)) (EmptyGiven.of_D hS.low) (hS.under ((forIndividuals% q34_351) forIndividuals R P))
/-- ✱34·361 `∃̇!R . D‘R ⊂ ᗡ‘P . ᗡ‘R ⊂ D‘Q . ⊃ . ∃̇!P | R | Q` -/
theorem statements_34_361 : isTheorem% q34_361 ForStatements := fun _ _ hS P R Q =>
  premiss (qsyl (QL.t3_27 _ _) (desc_convD R _)) (EmptyGiven.of_convD hS.low) (hS.under ((forIndividuals% q34_361) forIndividuals P R Q))
/-- ✱34·73 `C‘P ∩ C‘Q = Λ . ⊃ . (P ⊍ Q)² = P² ⊍ Q²` -/
theorem statements_34_73 : isTheorem% q34_73 ForStatements := fun _ _ hS P Q =>
  premiss (desc_C P _) (EmptyGiven.of_C hS.low) (hS.under ((forIndividuals% q34_73) forIndividuals P Q))
/-- ✱34·84 `R = R̆ . R² ⪽ R . y ∈ D‘R . R⃖‘x = R⃖‘y . ⊃ . xRy` -/
theorem statements_34_84 : isTheorem% q34_84 ForStatements := fun _ _ hS R x y =>
  premiss (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (desc_D R _))) (EmptyGiven.of_D hS.low) (hS.under ((forIndividuals% q34_84) forIndividuals R x y))
/-- ✱34·841 `R = R̆ . R² ⪽ R . x ∈ D‘R . R⃖‘x = R⃖‘y . ⊃ . xRy` -/
theorem statements_34_841 : isTheorem% q34_841 ForStatements := fun _ _ hS R x y =>
  premiss (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (desc_D R _))) (EmptyGiven.of_D hS.low) (hS.under ((forIndividuals% q34_841) forIndividuals R x y))
/-- ✱35·48 `ᗡ‘P ⊂ α . ⊃ . P | (α ↿ R) = P | R` -/
theorem statements_35_48 : isTheorem% q35_48 ForStatements := fun _ _ hS P α R =>
  premiss (desc_convD P _) (EmptyGiven.of_convD hS.low) (hS.under ((forIndividuals% q35_48) forIndividuals P α R))
/-- ✱35·481 `D‘R ⊂ β . ⊃ . (P ↾ β) | R = P | R` -/
theorem statements_35_481 : isTheorem% q35_481 ForStatements := fun _ _ hS P β R =>
  premiss (desc_D R _) (EmptyGiven.of_D hS.low) (hS.under ((forIndividuals% q35_481) forIndividuals P β R))
/-- ✱37·321 `ᗡ‘P ⊂ D‘Q . ⊃ . D‘(P | Q) = D‘P` -/
theorem statements_37_321 : isTheorem% q37_321 ForStatements := fun _ _ hS P Q =>
  premiss (desc_convD P _) (EmptyGiven.of_convD hS.low) (hS.under ((forIndividuals% q37_321) forIndividuals P Q))
/-- ✱37·322 `D‘Q ⊂ ᗡ‘P . ⊃ . ᗡ‘(P | Q) = ᗡ‘Q` -/
theorem statements_37_322 : isTheorem% q37_322 ForStatements := fun _ _ hS P Q =>
  premiss (desc_D Q _) (EmptyGiven.of_D hS.low) (hS.under ((forIndividuals% q37_322) forIndividuals P Q))
/-- ✱37·323 `ᗡ‘P = D‘Q . ⊃ . D‘(P | Q) = D‘P . ᗡ‘(P | Q) = ᗡ‘Q` -/
theorem statements_37_323 : isTheorem% q37_323 ForStatements := fun _ _ hS P Q =>
  premiss (desc_convD P _) (EmptyGiven.of_convD hS.low) (hS.under ((forIndividuals% q37_323) forIndividuals P Q))
/-! ## On the third reading -/
/-- S grants what the third reading does, and the statements F!{x̂(xRy)} and F!{ŷ(xRy)} besides. -/
structure PresupposesContexts {V : Ty → Type} (S : Sys V) : Prop where
  third : Presupposes .presupposed S
  contexts : ForContexts S
/-- ✱37·71 `κ ⊂ R⃗‘‘β . ⊃ . κ = R⃗‘‘{(Cnv‘R⃗)‘‘κ ∩ β}` -/
theorem contexts_37_71 : isTheorem% q37_71 PresupposesContexts := fun _ _ hS R β κ => given_37_71 hS.third R β κ (hS.contexts.referents R κ)
/-- ✱37·711, the same for R⃖ -/
theorem contexts_37_711 : isTheorem% q37_711 PresupposesContexts := fun _ _ hS R β κ => given_37_711 hS.third R β κ (hS.contexts.relata R κ)
/-- ✱37·712 `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ` -/
theorem contexts_37_712 : isTheorem% q37_712 PresupposesContexts := fun _ _ hS R β κ => given_37_712 hS.third R β κ (hS.contexts.referents R κ)
/-- ✱37·713, the same for R⃖ -/
theorem contexts_37_713 : isTheorem% q37_713 PresupposesContexts := fun _ _ hS R β κ => given_37_713 hS.third R β κ (hS.contexts.relata R κ)
/-! Why the extensions stop at classes of individuals: where such statements are granted for classes of classes too, the third reading has got back what ✱12·1 gives for the
  second-order functions of an individual. -/
section
variable {V : Ty → Type} {S : Sys V}
/-- If F!{φ̂(f!(x, φ!ẑ))} is given as a function of x for every F, so is `(∃φ) . f!(x, φ!ẑ)`, by p. 56 a second-order function of x. For let F say of a function A of
    functions that it is true of some φ!ẑ: this is predicative on the third reading, since A presupposes φ. -/
theorem second_order_of_contexts (hS : Presupposes .presupposed S) (f : V (Ty.pred2 .ind (Ty.pred1 .ind)))
    (h : ∀ F : V (Ty.pred1 (Ty.pred1 (Ty.pred1 .ind))), Rep1 S fun x => cls (fun φ => .app2 f x φ) fun A => .app1 F A) : Rep1 S fun x => ex fun φ => .app2 f x φ :=
  have hF : Rep1 S fun A : V (Ty.pred1 (Ty.pred1 .ind)) => ex fun φ => .app1 A φ := given% hS
  have k (F : V (Ty.pred1 (Ty.pred1 (Ty.pred1 .ind)))) (x : V .ind) : QThm S (imp (ex fun A : V (Ty.pred1 (Ty.pred1 .ind)) => fiff (fun φ => .app2 f x φ) fun φ => .app1 A φ)
      (imp (fiff (fun A : V (Ty.pred1 (Ty.pred1 .ind)) => ex fun φ => .app1 A φ) fun A => .app1 F A)
        (iff (cls (fun φ => .app2 f x φ) fun A => .app1 F A) (ex fun φ => .app2 f x φ)))) := byLogic% 100000
  have l (C N : V .ind → QF V) : QThm S (imp (.all fun x => iff (C x) (N x)) (imp (ex (τ := Ty.pred1 .ind) fun f => fiff C fun x => .app1 f x)
      (ex (τ := Ty.pred1 .ind) fun f => fiff N fun x => .app1 f x))) := byLogic% 10000
  QThm.mp hF (QThm.mp (q10_11 fun F => QThm.mp (h F) (QThm.mp (qsyl (q10_11_21 fun x => QThm.mp (rep1_built hS.low _ (.right f x (Nat.zero_le _))) (k F x)) (l _ _)) (QL.t2_04 _ _ _)))
    (qiffMp (q10_23 _ _)))
/-- So R‘‘κ would be given, for a relation R of individuals to classes, which ✱37·351 lacks on the third reading. -/
theorem image_of_contexts (hS : Presupposes .presupposed S) (h : ∀ (f : V (Ty.pred2 .ind (Ty.pred1 .ind))) (F : V (Ty.pred1 (Ty.pred1 (Ty.pred1 .ind)))),
    Rep1 S fun x => cls (fun φ => .app2 f x φ) fun A => .app1 F A) (R : V (Ty.pred2 .ind (Ty.pred1 .ind))) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    Rep1 S (relICApp R ʻʻ clsApp κ) :=
  let ψ : V .ind → V (Ty.pred1 .ind) → QF V := fun x α => QF.and (clsApp κ (pf α)) (relICApp R x (pf α))
  have g : Rep2 S ψ := given% hS
  have e (x : V .ind) (α : V (Ty.pred1 .ind)) : QThm S (iff (QF.and (pf α ∈ clsApp κ) (relICHolds x (relICApp R) (pf α))) (ψ x α)) := byLogic% 1000
  have l : QThm S (imp (.all fun f : V (Ty.pred2 .ind (Ty.pred1 .ind)) => ex fun g : V (Ty.pred1 .ind) => fiff (fun x => ex fun φ => .app2 f x φ) fun x => .app1 g x)
      (imp (ex fun f : V (Ty.pred2 .ind (Ty.pred1 .ind)) => .all fun x => .all fun α => iff (ψ x α) (.app2 f x α))
        (ex fun g : V (Ty.pred1 .ind) => fiff (fun x => ex (ψ x)) fun x => .app1 g x))) := byLogic% 100000
  rep1_congr _ _ (fun x => QThm.mp (q10_11 (e x)) (q10_281 _ _)) (QThm.mp g (QThm.mp (q10_11 fun f => second_order_of_contexts hS f (h f)) l))
end
/-! ## The systems of the three readings with these statements

  What each grants at least, and within which bounds it is. The map's program (scripts/reducibility_map/Map.lean) has Lean check with these that every label N but
  those of the propositions above is a label of the two extended systems too. A label S is (`withContexts_of`, `withStatements_of`). -/
section
variable {V : Ty → Type}
theorem forContexts_matrixContexts : ForContexts (withContexts (sysMatrices (V := V))) := forContexts low_matrices
theorem forContexts_matrixStatements : ForContexts (withStatements (sysMatrices (V := V))) := (forStatements low_matrices).contexts
theorem forStatements_matrixStatements : ForStatements (withStatements (sysMatrices (V := V))) := forStatements low_matrices
theorem presupposesContexts_withinContexts : PresupposesContexts (withContexts (sysWithin (V := V) .presupposed)) :=
  ⟨(presupposes_within _).withContexts, forContexts low_within⟩
theorem presupposesContexts_withinStatements : PresupposesContexts (withStatements (sysWithin (V := V) .presupposed)) :=
  ⟨(presupposes_within _).withStatements, (forStatements low_within).contexts⟩
theorem matricesOnly_matrixContexts : MatricesOnly (withContexts (sysMatrices (V := V))) := matricesOnly_matrices.withContexts
theorem matricesOnly_matrixStatements : MatricesOnly (withStatements (sysMatrices (V := V))) := matricesOnly_matrices.withStatements
theorem matricesOnly_onIndividualsContexts : MatricesOnly (withContexts (sysOnIndividuals (V := V))) := matricesOnly_onIndividuals.withContexts
theorem matricesOnly_onIndividualsStatements : MatricesOnly (withStatements (sysOnIndividuals (V := V))) := matricesOnly_onIndividuals.withStatements
theorem firstOrderOnly_onIndividualsContexts : FirstOrderOnly .first (withContexts (sysOnIndividuals (V := V))) := individualsOnly_onIndividuals.firstOrder.withContexts
theorem firstOrderOnly_onIndividualsStatements : FirstOrderOnly .first (withStatements (sysOnIndividuals (V := V))) := individualsOnly_onIndividuals.firstOrder.withStatements
end
end
end WithoutRed
end PM
