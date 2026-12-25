import PM.WithoutRed.InShuffle
import PM.WithoutRed.OneStep.Statement
/-!
  Four plain statements, of which each proposition of ✱74, ✱80 and ✱81 that fails on the third reading gives back one, and from which it follows. Of individuals:

  - `Identity` (PM/WithoutRed/Settle.lean): identity is predicative.
  - `UnitIdentity`: identity is predicative, if some class of one individual is given.
  - `SumsGiven`: every class of classes has a sum, `(κ) : E!s‘κ`: some predicative function is equivalent to `(∃α) . α ∈ κ . x ∈ α`.
  - `ExclusiveSums`: the same for a class of mutually exclusive classes.

  All follow from one relative product, `LU` (PM/WithoutRed/OneStep/Statement.lean): `(∃S) . P!(x, S) . Q!(S, y)`, S being a relation between individuals, is equivalent to a predicative function of the individuals x and y. That is
  ✱12·11 for one kind of function, one step down.

  The commands. `with_sums c by t by t'`: `with_sums_c`, that c follows from `SumsGiven`; t is a proof of what c comes to in a structure where identity is predicative, t' where it is not, and `s` is at hand for
  `SumsGiven`. `gives_sums c by t by t'`: `gives_sums_c`, that `SumsGiven` follows from c for all letters (at hand as `h`); and `fails_c`, that no system within the bounds of the third reading proves c, not even
  from the premiss that identity is predicative. `with_exclusive` and `gives_exclusive` the same for `ExclusiveSums`, and `with_unit` and `gives_unit` for `UnitIdentity`, but without a
  `fails_c`: that these are no theorems is had from `needs_units` (PM/WithoutRed/Settle.lean). `with_product c`: `with_product_c`, that c follows from `LU`, from what one of the others gives.
-/
namespace PM
namespace WithoutRed
open QF
/-- Every class of classes of individuals has a sum (✱40·02). -/
@[reducible] def SumsGiven (V : Ty → Type) : QF V := .all fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => QF.ex fun z : V (Ty.pred1 .ind) =>
  .all fun u => iff (.app1 z u) (QF.ex fun θ => QF.and (.app1 κ θ) (.app1 θ u))
/-- Every class of mutually exclusive classes of individuals has a sum. -/
@[reducible] def ExclusiveSums (V : Ty → Type) : QF V := .all fun κ : V (Ty.pred1 (Ty.pred1 .ind)) =>
  imp (.all fun θ => .all fun χ => imp (.app1 κ θ) (imp (.app1 κ χ) (imp (QF.ex fun u => QF.and (.app1 θ u) (.app1 χ u)) (.all fun u => iff (.app1 θ u) (.app1 χ u)))))
    (QF.ex fun z : V (Ty.pred1 .ind) => .all fun u => iff (.app1 z u) (QF.ex fun θ => QF.and (.app1 κ θ) (.app1 θ u)))
/-- If the class of the individuals identical with a is given for some a, then identity between individuals is predicative. -/
@[reducible] def UnitIdentity (V : Ty → Type) : QF V := imp (QF.ex fun a => QF.ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.app1 φ x) (ident x a)) (Identity V)
namespace Sem
variable {M : PStruct}
theorem sum_raw (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) (u : M.den .ind) :
    (∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c) ↔ M.holds (QF.ex fun θ => QF.and (.app1 κ θ) (.app1 θ u)) :=
  ⟨fun ⟨_, ⟨ζ, s, a⟩, m⟩ => Read.ex.mpr ⟨ζ, Read.and.mpr ⟨Read.app1.mpr a, Read.app1.mpr ((s u).mp m)⟩⟩,
   fun h => have ⟨θ, h⟩ := Read.ex.mp h; have ⟨a, m⟩ := Read.and.mp h; ⟨θ, in_of_ap (k := .cls (.ind .ind)) (Read.app1.mp a), Read.app1.mp m⟩⟩
theorem sum_iff (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) :
    M.holds (QF.ex fun z : M.den (Ty.pred1 .ind) => .all fun u => iff (.app1 z u) (QF.ex fun θ => QF.and (.app1 κ θ) (.app1 θ u))) ↔
      ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c :=
  Read.ex.trans (exists_congr fun _ => forall_congr' fun u => Read.iff.trans (iff_congr Read.app1 (sum_raw κ u).symm))
theorem sums_iff : M.holds (SumsGiven M.den) ↔ ∀ κ : M.den (Ty.pred1 (Ty.pred1 .ind)), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c :=
  forall_congr' sum_iff
theorem exclusive_iff : M.holds (ExclusiveSums M.den) ↔ ∀ κ : M.den (Ty.pred1 (Ty.pred1 .ind)),
    (∀ c d : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c → In (.cls (.ind .ind)) κ d → (∃ u : M.den .ind, u ε c ∧ u ε d) → ∀ u : M.den .ind, u ε c ↔ u ε d) →
      ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c := by
  refine forall_congr' fun κ => Read.imp.trans (imp_congr ?_ (sum_iff κ))
  have raw : M.holds (.all fun θ => .all fun χ => imp (.app1 κ θ) (imp (.app1 κ χ) (imp (QF.ex fun u => QF.and (.app1 θ u) (.app1 χ u)) (.all fun u => iff (.app1 θ u) (.app1 χ u))))) ↔
      ∀ θ χ : M.den (Ty.pred1 .ind), M.ap1 κ θ → M.ap1 κ χ → (∃ u : M.den .ind, u ε θ ∧ u ε χ) → ∀ u : M.den .ind, u ε θ ↔ u ε χ :=
    forall_congr' fun θ => forall_congr' fun χ => Read.imp.trans (imp_congr Read.app1 (Read.imp.trans (imp_congr Read.app1 (Read.imp.trans (imp_congr
      (Read.ex.trans (exists_congr fun u => Read.and.trans (and_congr Read.app1 Read.app1))) (forall_congr' fun u => Read.iff.trans (iff_congr Read.app1 Read.app1)))))))
  exact raw.trans ⟨fun h c d ⟨θ, s, a⟩ ⟨χ, s', a'⟩ ⟨u, m, m'⟩ v => ((s v).trans (h θ χ a a' ⟨u, (s u).mp m, (s' u).mp m'⟩ v)).trans (s' v).symm,
    fun h θ χ a a' => h θ χ (in_of_ap (k := .cls (.ind .ind)) a) (in_of_ap (k := .cls (.ind .ind)) a')⟩
theorem identity_iff : M.holds (Identity M.den) ↔ Idt M := Read.ex.trans (exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => Read.iff.trans (iff_congr Read.app2 Iff.rfl))
theorem unit_iff : M.holds (UnitIdentity M.den) ↔ ((∃ (a : M.den .ind) (φ : M.den (Ty.pred1 .ind)), ∀ x : M.den .ind, x ε φ ↔ x ≈ a) → Idt M) :=
  Read.imp.trans (imp_congr (Read.ex.trans (exists_congr fun _ => Read.ex.trans (exists_congr fun _ => forall_congr' fun _ => Read.iff.trans (iff_congr Read.app1 Iff.rfl)))) identity_iff)
theorem product_iff : M.holds (LU (V := M.den)) ↔ ∀ (P : M.den (Ty.pred2 .ind (Ty.pred2 .ind .ind))) (Q : M.den (Ty.pred2 (Ty.pred2 .ind .ind) .ind)), ∃ f : M.den (Ty.pred2 .ind .ind), ∀ x y : M.den .ind,
    (∃ S, M.ap2 P x S ∧ M.ap2 Q S y) ↔ f⟪x, y⟫ :=
  forall_congr' fun _ => forall_congr' fun _ => Read.ex.trans (exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    Read.iff.trans (iff_congr (Read.ex.trans (exists_congr fun _ => Read.and.trans (and_congr Read.app2 Read.app2))) Read.app2))
end Sem
/-! ## Where they are false -/
namespace Exchange
open Limit (Pt)
/-- the class of one bₙ -/
def one (r : Reading) (d : Nat) : den true r (Ty.pred1 .ind) := ⟨fun x : Pt => x = .b d, fun _ => inv_eq (d := .b d) nofun⟩
/-- the classes of one bₙ, n even: mutually exclusive, and their sum is not given -/
def evenOnes (r : Reading) : den true r (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun θ => ∃ d, Shuffle.ev d = true ∧ ∀ u : Pt, holds (.app1 θ (u : den true r .ind)) ↔ u = .b d, fun _ => inv_fn _⟩
theorem no_exclusive (r : Reading) : ¬ holds (ExclusiveSums (den true r)) := fun h => by
  have ex : holds (.all fun θ => .all fun χ => imp (.app1 (evenOnes r) θ) (imp (.app1 (evenOnes r) χ) (imp (QF.ex fun u => QF.and (.app1 θ u) (.app1 χ u)) (.all fun u => iff (.app1 θ u) (.app1 χ u))))) :=
    fun θ χ => holds_imp.mpr fun a => holds_imp.mpr fun b => holds_imp.mpr fun c u => (struct true r).stable _ fun n =>
      a fun ⟨d, _, l⟩ => b fun ⟨e, _, k⟩ => holds_ex.mp c fun ⟨v, m⟩ =>
        have m := holds_and.mp m
        have q : d = e := b_inj (((l v).mp m.1).symm.trans ((k v).mp m.2))
        n (holds_iff.mpr ((l u).trans (q ▸ (k u).symm)))
  refine holds_ex.mp (holds_imp.mp (h (evenOnes r)) ex) fun ⟨z, h⟩ => ?_
  have at_ (n : Nat) : holds (.app1 z ((.b n : Pt) : den true r .ind)) ↔ Shuffle.ev n = true := (holds_iff.mp (h (.b n : Pt))).trans
    ⟨fun k => Shuffle.ev_dec fun c => holds_ex.mp k fun ⟨θ, k⟩ => (holds_and.mp k).1 fun ⟨d, m, l⟩ => c (b_inj ((l (.b n)).mp (holds_and.mp k).2) ▸ m),
     fun k => holds_ex.mpr fun c => c ⟨one r n, holds_and.mpr ⟨fun c => c ⟨n, k, fun _ => ⟨fun a => pt_stable a, fun a b => b a⟩⟩, fun c => c rfl⟩⟩⟩
  exact prop1 z fun ⟨n, k⟩ => have ⟨p, q, hp, hq, h1, h2, h3⟩ := Shuffle.parity n
    have m := (at_ q).mp ((k (.swap n p q hp hq) (Nat.le_refl n) (.b p) (.b q) h3).mp ((at_ p).mpr h1))
    nomatch h2.symm.trans m
end Exchange
namespace Shuffle
theorem no_exclusive (r : Reading) : ¬ holds (ExclusiveSums (den r)) := fun h => by
  have ex : holds (.all fun θ => .all fun χ => imp (.app1 (units r) θ) (imp (.app1 (units r) χ) (imp (QF.ex fun u => QF.and (.app1 θ u) (.app1 χ u)) (.all fun u => iff (.app1 θ u) (.app1 χ u))))) :=
    fun θ χ => holds_imp.mpr fun a => holds_imp.mpr fun b => holds_imp.mpr fun c u => (struct r).stable _ fun n =>
      a fun ⟨d, _, l⟩ => b fun ⟨e, _, k⟩ => holds_ex.mp c fun ⟨v, m⟩ =>
        have m := holds_and.mp m
        have q : d = e := ((l v).mp m.1).symm.trans ((k v).mp m.2)
        n (holds_iff.mpr ((l u).trans (q ▸ (k u).symm)))
  refine holds_ex.mp (holds_imp.mp (h (units r)) ex) fun ⟨z, h⟩ => ?_
  exact not_even fun u => (holds_iff.mp (h u)).trans ⟨fun k => ev_dec fun n => holds_ex.mp k fun ⟨θ, k⟩ => (holds_and.mp k).1 fun ⟨d, m, l⟩ => n ((l u).mp (holds_and.mp k).2 ▸ m),
    fun k => holds_ex.mpr fun c => c ⟨unit r u, holds_and.mpr ⟨fun c => c ⟨u, k, fun _ => dn_iff Iff.rfl stable⟩, fun c => c rfl⟩⟩⟩
end Shuffle
/-- If Q gives `ExclusiveSums`, or `SumsGiven`, by what the third reading grants, then Q is false in the structure Shuffle, where identity between individuals is predicative. -/
theorem false_by_exclusive {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (Q V) (ExclusiveSums V))) :
    ¬ Shuffle.holds (Q (Shuffle.den .second)) := fun h =>
  Shuffle.no_exclusive .second (Shuffle.holds_imp.mp (Shuffle.sound (individualsOnly_within .presupposed) (n (presupposes_within .presupposed))) h)
theorem false_by_all_sums {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (Q V) (SumsGiven V))) :
    ¬ Shuffle.holds (Q (Shuffle.den .second)) := fun h =>
  Shuffle.no_exclusive .second fun κ => Shuffle.holds_imp.mpr fun _ => Shuffle.holds_imp.mp (Shuffle.sound (individualsOnly_within .presupposed) (n (presupposes_within .presupposed))) h κ
end WithoutRed
end PM
set_option hygiene false in
/-- `X ∈ᵣ lam`: the relation X is a member of the class lam of relations -/
macro:50 u:term:51 " ∈ᵣ " a:term:51 : term => `(PM.WithoutRed.Sem.In (M := PM.WithoutRed.ofLetters V @ap1 @ap2) (PM.Arg.rel (PM.Arg.ind PM.Ty.ind) (PM.Arg.ind PM.Ty.ind)) $a $u)
set_option hygiene false in
/-- the letters for classes of classes, and those for classes of relations -/
macro "Famᵢ" : term => `((PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind.pred1.pred1)
set_option hygiene false in
macro "Famᵣ" : term => `((PM.WithoutRed.ofLetters V @ap1 @ap2).den (PM.Ty.ind.pred2 PM.Ty.ind).pred1)
set_option hygiene false in
/-- that a class of classes, or of relations, does not tell apart members with the same members: `ic`, `ir`; and `facts` -/
macro "factsK" : tactic => `(tactic| (
  have ic := fun (κ : Famᵢ) (c d : Clsᵢ) (h : ∀ u, u ∈ᵢ c ↔ u ∈ᵢ d) => PM.WithoutRed.Sem.in_congr ‹PM.WithoutRed.Good _› (k := .cls (.ind .ind)) κ h
  have ir := fun (κ : Famᵣ) (c d : Relᵢ) (h : ∀ u v, c⟪u, v⟫ᵢ ↔ d⟪u, v⟫ᵢ) => PM.WithoutRed.Sem.in_congr ‹PM.WithoutRed.Good _› (k := .rel (.ind .ind) (.ind .ind)) κ h
  facts))
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- a principle, and what it comes to in a structure -/
def principles : List (String × Name × Name × Name) :=
  [("sums", ``SumsGiven, ``Sem.sums_iff, ``false_by_all_sums), ("exclusive", ``ExclusiveSums, ``Sem.exclusive_iff, ``false_by_exclusive),
    ("unit", ``UnitIdentity, ``Sem.unit_iff, .anonymous)]
/-- that c, for all letters, follows from H; `s` is what H comes to -/
def fromPrinciple (H Hiff c : Name) (t1 t2 : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionT c V fun xs p => do
    let p' := mkApp3 (mkConst ``QF.imp) V (mkApp (mkConst H) V) p
    let pf ← FromModels.deriveAt V S hS p' fun M g => do
      let q ← atLetters c V M xs
      let H' := mkApp (mkConst H) (mkApp (mkConst ``PStruct.den) M)
      let holds (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
      let f ← withLocalDeclD `h0 (holds H') fun h0 => do
        let e ← mkAppOptM Hiff #[M]
        let b ← withLocalDeclD `s (← inferType e).appArg! fun s => do
          mkLambdaFVars #[s] (← byCase M g (holds q) (fun a => solve M g a q t1) (fun a => solve M g a q t2))
        mkLambdaFVars #[h0] (mkApp b (← mkAppM ``Iff.mp #[e, h0]))
      mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, H', q], f]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs pf)
/-- that H follows from c for all letters; `h` is what c comes to -/
def givesProof (H Hiff c : Name) (t1 t2 : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS => do
  let all (V : Expr) : TermElabM Expr := propositionT c V fun xs p => do bindAll V xs p
  let p' := mkApp3 (mkConst ``QF.imp) V (← all V) (mkApp (mkConst H) V)
  let pf ← FromModels.deriveAt V S hS p' fun M g => do
    let V' := mkApp (mkConst ``PStruct.den) M
    let A ← all V'
    let H' := mkApp (mkConst H) V'
    let holds (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
    let e ← mkAppOptM Hiff #[M]
    let P := (← inferType e).appArg!
    let f ← withLocalDeclD `h0 (holds A) fun h0 => do
      let one (t : Tacs) (a : Case) : TermElabM Expr := do
        let h ← propositionT c V' fun xs p => do
          let r ← readIn M g a p
          mkLambdaFVars xs (← mkAppM ``Iff.mp #[r.pf, ← mkExpectedTypeHint (mkAppN h0 xs) (holds p)])
        let ty ← propositionT c V' fun xs p => do mkForallFVars xs (← readIn M g a p).P
        let b ← withLocalDeclD `h ty fun hv => do mkLambdaFVars #[hv] (← byTactics P t)
        return mkApp b h
      mkLambdaFVars #[h0] (← mkAppM ``Iff.mpr #[e, ← byCase M g P (one t1) (one t2)])
    mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, A, H'], f]
  return (← thm S p', pf)
end SymbolReader
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
def the (s : String) : CommandElabM (Name × Name × Name) := match principles.lookup s with
  | some x => return x
  | none => throwError "no principle: {s}"
def saysOf (s : String) : String := if s == "unit" then "identity between individuals is predicative wherever some class of one individual is given" else if s == "sums" then "every class of classes has a sum" else "every class of mutually exclusive classes has a sum"
def withCmd (s : String) (cs : Array (TSyntax `ident)) (t t' : Option (TSyntax ``byProof)) : CommandElabM Unit := do
  let (H, Hiff, _) ← the s
  let d ← `(tacticSeq| fo?)
  let get (t : Option (TSyntax ``byProof)) : TSyntax ``Lean.Parser.Tactic.tacticSeq := (t.map fun s => ⟨s.raw[1]⟩).getD d
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    big do try record (`PM.WithoutRed ++ .mkSimple s!"with_{s}_{number n}") (← fromPrinciple H Hiff n (get t) (get t')) s!"If {saysOf s}, {star n}." catch e => throwErrorAt c "{n}: {e.toMessageData}"
def givesCmd (s : String) (cs : Array (TSyntax `ident)) (t t' : TSyntax ``Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let (H, Hiff, by_) ← the s
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let nn := Name.mkStr `PM.WithoutRed s!"gives_{s}_{number n}"
    big do
      try
        record nn (← givesProof H Hiff n t t') s!"If {star n} for all letters, {saysOf s}."
        unless by_.isAnonymous do record (Name.mkStr `PM.WithoutRed s!"fails_{number n}") (← sumsFails n nn by_) s!"{star n} is not a theorem of a system within the bounds of the third reading, not even from the premiss that identity between individuals is predicative."
      catch e => throwErrorAt c "{n}: {e.toMessageData}"
elab "with_sums " cs:(ppSpace ident)+ t:(byProof)? t':(byProof)? : command => withCmd "sums" cs t t'
elab "with_unit " cs:(ppSpace ident)+ t:(byProof)? t':(byProof)? : command => withCmd "unit" cs t t'
elab "gives_unit " cs:(ppSpace ident)+ " by " t:tacticSeq " by " t':tacticSeq : command => givesCmd "unit" cs t t'
elab "with_exclusive " cs:(ppSpace ident)+ t:(byProof)? t':(byProof)? : command => withCmd "exclusive" cs t t'
elab "gives_sums " cs:(ppSpace ident)+ " by " t:tacticSeq " by " t':tacticSeq : command => givesCmd "sums" cs t t'
elab "gives_exclusive " cs:(ppSpace ident)+ " by " t:tacticSeq " by " t':tacticSeq : command => givesCmd "exclusive" cs t t'
/-- that c follows from `LU`: from what `identical`, `with_sums` or `with_exclusive` recorded of c -/
def productProof (c : Name) : TermElabM (Expr × Expr) := withSystem fun V S hS => do
  let env ← getEnv
  let some (n, by_) := [(`identity, `product_identity), (`with_sums, `product_sums), (`with_exclusive, `product_exclusive)].findSome? fun (p, by_) =>
      let n := `PM.WithoutRed ++ .mkSimple s!"{p}_{number c}"
      if env.contains n then some (n, `PM.WithoutRed ++ by_) else none
    | throwError "nothing recorded of {c}"
  propositionT c V fun xs p => do
    let h ← mkAppOptM n ((#[some V, some S, some hS] : Array (Option Expr)) ++ xs.map some)
    let k ← mkAppOptM by_ #[some V, some S, some hS]
    let p' := mkApp3 (mkConst ``QF.imp) V (mkApp (mkConst ``LU) V) p
    let pf ← mkAppM ``qsyl #[k, h]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs (← mkExpectedTypeHint pf (← thm S p')))
elab "with_product " cs:(ppSpace ident)+ : command => do
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    big do try record (`PM.WithoutRed ++ .mkSimple s!"with_product_{number n}") (← productProof n) s!"If one relative product through relations is given, {star n}." catch e => throwErrorAt c "{n}: {e.toMessageData}"
end FoSearch
