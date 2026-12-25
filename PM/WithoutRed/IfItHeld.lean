import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.WithoutRed.Exchange
/-!
  Two steps to a proposition that fails on the second and on the third reading of "predicative" (docs/REDUCIBILITY_MAP_RELATIONS.md).

  First, in every system that is as the third reading asks: if the proposition held for some letters, of which it is supposed what their values are, then identity of individuals would
  be given, or some class would (`gives_71_16` and so on). Such an implication is a proof by ✱1 to ✱11 and the comprehension of that reading, and it says what the proposition needs.
  Second, in the structure of PM/WithoutRed/Exchange.lean there are such letters, and neither identity nor that class is given (`Exchange.refute`).
-/
namespace PM.WithoutRed
open QF
/-- That identity of individuals is given: `(∃φ) :. (x, y) : x = y . ≡ . φ!(x, y)`, written with a u, for which it adds nothing. -/
abbrev IdGiven {V : Ty → Type} (u : V .ind) : QF V := AnyKind.EqI u u
/-- That identity of individuals is given, and that the similarity of ✱73 is, between classes of individuals. -/
abbrev IdentGiven (V : Ty → Type) : QF V := AnyKind.IdG V
abbrev SimGiven (V : Ty → Type) : QF V := symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel (.cls (.ind .ind)) (.cls (.ind .ind))))
abbrev BothGiven (V : Ty → Type) : QF V := QF.and (IdentGiven V) (SimGiven V)
section
variable {V : Ty → Type}
/-- α is the class of b alone, or of all but b; R holds of b and b alone, or of b and everything, or of everything and b. -/
abbrev UnitOf (α : V (Ty.pred1 .ind)) (b : V .ind) : QF V := .all fun x => iff (AnyKind.Idn x b) (.app1 α x)
abbrev SqOf (R : V (Ty.pred2 .ind .ind)) (b : V .ind) : QF V := .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x b) (AnyKind.Idn y b)) (.app2 R x y)
abbrev RowAt (R : V (Ty.pred2 .ind .ind)) (b : V .ind) : QF V := .all fun x => .all fun y => iff (AnyKind.Idn x b) (.app2 R x y)
abbrev ColAt (R : V (Ty.pred2 .ind .ind)) (b : V .ind) : QF V := .all fun x => .all fun y => iff (AnyKind.Idn y b) (.app2 R x y)
abbrev Wholly (α : V (Ty.pred1 .ind)) : QF V := .all fun x => iff T (.app1 α x)
abbrev Nowhere1 (α : V (Ty.pred1 .ind)) : QF V := .all fun x => iff (.neg T) (.app1 α x)
abbrev Wholly2 (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => .all fun y => iff T (.app2 R x y)
/-- κ is the class of the null class alone. -/
abbrev NullOnly (κ : V (Ty.pred1 (Ty.pred1 .ind))) : QF V := .all fun γ => iff (.all fun x => .neg (.app1 γ x)) (Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) γ))
abbrev Nowhere2 (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => .all fun y => iff (.neg T) (.app2 R x y)
end
open Lean Meta Elab Term in
/-- `letters% h x …` is what h says of the letters x, …; a premise that a letter is given is supplied -/
elab "letters% " h:term:max xs:term:max* : term => do
  let mut r ← elabTerm h none
  let supply (r : Expr) : MetaM Expr := do
    let mut r := r
    repeat
      let .forallE _ d _ _ := (← instantiateMVars (← inferType r)).headBeta | break
      let (``QThm, #[_, S, g]) := d.getAppFnArgs | break
      let (``QF.symGiven, #[V, k, X]) := g.getAppFnArgs | break
      let φ := if X.isAppOfArity ``Arg.app 3 then X.appArg! else X
      r := mkApp r (mkAppN (mkConst ``symGiven_app) #[V, S, k, φ])
    return r
  for x in xs do
    r ← supply r
    let .forallE _ d _ _ := (← instantiateMVars (← inferType r)).headBeta | throwError "too many letters"
    r := mkApp r (← elabTermEnsuringType x d)
  supply r
namespace Exchange
open Limit (Pt)
abbrev W23 : Ty → Type := den false .second
abbrev S23 : Sys W23 := sysWithin .presupposed
/-- what is supposed of the letters holds, the proposition holds by its proof, and so what it gives would hold -/
theorem refute {S : Sys W23} (hS : FirstOrderOnly .second S) {p q r : QF W23} (h : QThm S p) (g : QThm S23 (imp p (imp q r))) (hq : holds q) : holds r :=
  holds_imp.mp (holds_imp.mp (sound_contexts (firstOrderOnly_within _) g) (sound_contexts hS h)) hq
theorem refute' {S : Sys W23} (hS : FirstOrderOnly .second S) {p r : QF W23} (h : QThm S p) (g : QThm S23 (imp p r)) : holds r :=
  holds_imp.mp (sound_contexts (firstOrderOnly_within _) g) (sound_contexts hS h)
theorem S23.is : Presupposes .presupposed S23 := presupposes_within _
/-- identity of individuals is not given: c and all aₙ from some n on are taken for one another -/
theorem id_not_given (u : Pt) : ¬ holds (IdGiven (V := W23) u) := fun h => holds_ex.mp (holds_and.mp h).1 fun ⟨φ, k⟩ =>
  prop2 (s := false) (r := .second) (a := .ind) (b := .ind) φ fun ⟨n, i⟩ =>
    have at_ (x y : Pt) : (¬¬ x = y) ↔ ¬¬ (struct false .second).ap2 (a := .ind) (b := .ind) φ x y :=
      Iff.trans (holds_ident (s := false) (r := .second) (τ := .ind) (x := x) (y := y)).symm (holds_iff.mp (k x y))
    ((at_ .c (.a n)).mpr ((i (.id n) (Nat.le_refl _) .c .c .c (.a n) trivial (Nat.le_refl n)).mp ((at_ .c .c).mp fun c => c rfl))) fun h => nomatch h
theorem holds_idn {x y : Pt} : holds (AnyKind.Idn (V := W23) x y) ↔ ¬¬ x = y := holds_ident (s := false) (r := .second) (τ := .ind)
/-! ## The letters -/
def b0 : W23 .ind := (.b 0 : Pt)
def unitB : W23 (Ty.pred1 .ind) := ⟨fun x => (x : Pt) = .b 0, fun _ => inv_eq nofun⟩
def allB : W23 (Ty.pred1 .ind) := ⟨fun _ => True, fun _ c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩
def no1B : W23 (Ty.pred1 .ind) := ⟨fun _ => False, fun _ c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩
def no2B : W23 (Ty.pred2 .ind .ind) := ⟨fun _ _ => False, fun _ c => c ⟨0, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩
def rowB : W23 (Ty.pred2 .ind .ind) := ⟨fun x _ => (x : Pt) = .b 0, fun _ c => inv_eq (s := false) (r := .second) (d := .b 0) nofun fun ⟨n, h⟩ => c ⟨n, fun e he x x' _ _ k _ => h e he x x' k⟩⟩
def colB : W23 (Ty.pred2 .ind .ind) := ⟨fun _ y => (y : Pt) = .b 0, fun _ c => inv_eq (s := false) (r := .second) (d := .b 0) nofun fun ⟨n, h⟩ => c ⟨n, fun e he _ _ y y' _ k => h e he y y' k⟩⟩
def sqB : W23 (Ty.pred2 .ind .ind) := ⟨fun x y => ¬ ((x : Pt) = .b 0 → ¬ (y : Pt) = .b 0), fun _ c => inv_eq (s := false) (r := .second) (d := .b 0) nofun fun ⟨n, h⟩ => c ⟨n, fun e he x x' y y' k k' =>
  not_congr (not_congr (not_congr ⟨fun u hx hy => h e he x x' k |>.mpr (fun c => c hx) fun hx => h e he y y' k' |>.mpr (fun c => c hy) (u hx),
    fun u hx hy => h e he x x' k |>.mp (fun c => c hx) fun hx => h e he y y' k' |>.mp (fun c => c hy) (u hx)⟩))⟩⟩
theorem is_true : holds (T : QF W23) := fun h => h.2 h.1
def allB2 : W23 (Ty.pred2 .ind .ind) := ⟨fun _ _ => True, fun _ c => c ⟨0, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩
def nullC : W23 (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun γ => holds (s := false) (r := .second) (.all fun x : W23 .ind => .neg (.app1 γ x)), fun _ => inv_fn _⟩
theorem is_allB2 : holds (Wholly2 allB2) := fun _ _ => holds_iff.mpr ⟨fun _ c => c trivial, fun _ => is_true⟩
theorem is_nullC : holds (NullOnly nullC) := fun γ => holds_iff.mpr
  ⟨fun h => (PStruct.holds_el (M := struct false .second) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) γ) fun θ => .app1 nullC θ).mpr fun c => c ⟨γ, PStruct.given_app _ _, fun c => c h⟩,
   fun h x k => (PStruct.holds_el (M := struct false .second) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) γ) fun θ => .app1 nullC θ).mp h fun ⟨θ, g, n⟩ => n fun n => n x ((g x).mp ((PStruct.given_app (M := struct false .second) (.cls (.ind .ind)) γ x).mpr k))⟩
theorem is_unitB : holds (UnitOf unitB b0) := fun x => holds_iff.mpr holds_idn
theorem is_allB : holds (Wholly allB) := fun _ => holds_iff.mpr ⟨fun _ c => c trivial, fun _ => is_true⟩
theorem is_no1B : holds (Nowhere1 no1B) := fun _ => holds_iff.mpr ⟨fun h => (h is_true).elim, fun h => (h id).elim⟩
theorem is_no2B : holds (Nowhere2 no2B) := fun _ _ => holds_iff.mpr ⟨fun h => (h is_true).elim, fun h => (h id).elim⟩
theorem is_rowB : holds (RowAt rowB b0) := fun _ _ => holds_iff.mpr holds_idn
theorem is_colB : holds (ColAt colB b0) := fun _ _ => holds_iff.mpr holds_idn
theorem is_sqB : holds (SqOf sqB b0) := fun _ _ => holds_iff.mpr ⟨fun h c => holds_idn.mp (holds_and.mp h).1 fun k => holds_idn.mp (holds_and.mp h).2 fun k' => c fun u => u k k',
  fun h => holds_and.mpr ⟨holds_idn.mpr fun c => h fun h => h fun k _ => c k, holds_idn.mpr fun c => h fun h => h fun _ k => c k⟩⟩
end Exchange
end PM.WithoutRed
