import PM.WithoutRed.NoImage
import PM.WithoutRed.Refute
import PM.WithoutRed.EveryReading
/-!
  What the program of PM/WithoutRed/Refute.lean refutes in the structure of PM/WithoutRed/Limit.lean, refuted where statements about classes and relations are
  granted as functions of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The program looks for values of the letters and for facts of that structure from which ∼p follows by ✱1 to ✱11 and with comprehension for matrices. The facts are
  about individuals, and about classes and relations of individuals: that the relation of each aₙ to its bₙ is given, that what stands in it to something is not, and so
  on. The structure of PM/WithoutRed/NoImage.lean that allows such statements (PM/WithoutRed/Closed.lean, `sound_contexts`) has the same individuals and the same
  predicative functions of one and of two of them, so that the same facts are true in it (`facts_true`, `none1`, `none2_left`, `none2_right`). It has fewer functions of
  functions. So the derivation can be read there: `inContexts` puts the values and facts of the one structure for those of the other in the proof found, and the
  kernel checks the result.
-/
namespace PM
namespace WithoutRed
open QF PStruct
open Far (Eqv)
open Limit (Pt Tail)
namespace LimitContexts
open Closed NoImage

/-! ## The values, under the names that they have in Limit -/
abbrev den : Ty → Type := Closed.den true NoImage.C
theorem two_pairs : NoImage.C.two Limit.Pairs := two_of
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b n => one_of ⟨n + 1, fun _ hk => ⟨fun h => (not_a hk h).elim, False.elim⟩⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  ⟨0, fun _ _ _ _ => Iff.rfl⟩ ⟨0, fun _ _ => Iff.rfl⟩ ⟨0, fun _ _ => Iff.rfl⟩
def pairs : den (Ty.pred2 .ind .ind) := re fit Limit.Pairs two_pairs
def conv : den (Ty.pred2 .ind .ind) := re fit (fun x y => Limit.Pairs y x) (fit.swap two_pairs)
def true1 : den (Ty.pred1 .ind) := univ fit
def false1 : den (Ty.pred1 .ind) := null fit
def true2 : den (Ty.pred2 .ind .ind) := re fit (fun _ _ => True) (fit.fst (fit.const True))
def false2 : den (Ty.pred2 .ind .ind) := re fit (fun _ _ => False) (fit.fst (fit.const False))
def oneA : den (Ty.pred1 .ind) := cl (fun x => x = .a 0) (one_a 0)
def oneB : den (Ty.pred1 .ind) := cl (fun x => x = .b 0) (one_b 0)
def onePair : den (Ty.pred2 .ind .ind) := re fit (fun x y => x = .a 0 ∧ y = .b 0) (fit.and2 (fit.fst (one_a 0)) (fit.swap (fit.fst (one_b 0))))
def c : den .ind := pt Pt.c
def a (n : Nat) : den .ind := pt (Pt.a n)
def b (n : Nat) : den .ind := pt (Pt.b n)

/-! ## The facts -/
abbrev holds : QF den → Prop := (struct true NoImage.C).holds
def facts (n : Nat) : QF den := Limit.Facts true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n
theorem basic_true (n : Nat) : holds (Limit.Basic true1 false1 true2 false2 pairs conv c a b n) :=
  have no (x : Pt) : ¬ Limit.Pairs x .c := Limit.not_pairs_c x
  and_is (and_is (and_is (fun _ h => h trivial) fun _ h => h id) (and_is (fun _ _ h => h trivial) fun _ _ h => h id))
    (and_is (and_is (fun h => h rfl) fun h => h rfl)
      (and_is (and_is (fun _ h => h id) fun x h => h (no x.1)) (and_is (fun x h => h (no x.1)) fun _ h => h id)))
theorem ident_a (n : Nat) (x : den .ind) : holds (ident x (a n)) ↔ ¬¬ x.1 = .a n := ident_pt fit (one_a n) x
theorem ident_b (n : Nat) (x : den .ind) : holds (ident x (b n)) ↔ ¬¬ x.1 = .b n := ident_pt fit (NoImage.one_b n) x
theorem ones_true : holds (Limit.Ones oneA oneB onePair c a b) :=
  and_is (and_is (and_is (fun h => h rfl) fun x => imp_of Iff.rfl (ident_a 0 x) id) (and_is (fun h => h rfl) fun x => imp_of Iff.rfl (ident_b 0 x) id))
    (and_is (fun _ _ => iff_of Iff.rfl (and_of Iff.rfl Iff.rfl) Iff.rfl)
      (and_is (and_is (fun h => h fun e => nomatch e) fun h => h fun e => nomatch e) (and_is (fun h => h fun e => nomatch e) fun h => h fun e => nomatch e)))
theorem pairs_b (n : Nat) : ∀ x : Pt, Limit.Pairs x (.b n) ↔ x = .a n
  | .a _ => ⟨fun h => congrArg Pt.a h, fun h => congrArg num h⟩
  | .b _ => ⟨fun h => h.elim, fun h => nomatch h⟩
  | .c => ⟨fun h => h.elim, fun h => nomatch h⟩
theorem pairs_a (n : Nat) : ∀ y : Pt, Limit.Pairs (.a n) y ↔ y = .b n
  | .b _ => ⟨fun h => congrArg Pt.b (Eq.symm h), fun h => (congrArg num h).symm⟩
  | .a _ => ⟨fun h => h.elim, fun h => nomatch h⟩
  | .c => ⟨fun h => h.elim, fun h => nomatch h⟩
theorem facts_true (n : Nat) : holds (facts n) := and_is (and_is (basic_true n) ones_true)
  (and_is (and_is (fun x => iff_of Iff.rfl (ident_a n x) (pairs_b n x.1)) fun y => iff_of Iff.rfl (ident_b n y) (pairs_a n y.1))
    (and_is (fun x => iff_of Iff.rfl (ident_b n x) (pairs_a n x.1)) fun y => iff_of Iff.rfl (ident_a n y) (pairs_b n y.1)))
theorem at_ {p : QF den} {n : Nat} (h : QThm (sysBuilt false) (imp (facts n) p)) : holds p := (struct true NoImage.C).holds_imp.mp (built fit h) (facts_true n)
/-- No predicative function has the values of ψ, if ψ is true of every aₙ and not of c. -/
theorem none_of {ψ : den .ind → QF den} {χ : Pt → Prop} (hχ : NoImage.C.one χ) (e : ∀ x, holds (ψ x) ↔ ¬¬ χ x.1) (h : ∀ n, holds (ψ (a n))) (k : holds (.neg (ψ c))) :
    False := Far.Local1.far hχ fun ⟨n, i⟩ => k ((e c).mpr fun no => (e (a n)).mp (h n) ((i (.a n) .c (Nat.le_refl n) trivial).mpr no))
theorem none1 (ψ : den .ind → QF den) (h : ∀ n, QThm (sysBuilt false) (imp (facts n) (ψ (a n))))
    (k : QThm (sysBuilt false) (imp (facts 0) (.neg (ψ c)))) : holds (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) ψ)) := fun e =>
  (struct true NoImage.C).holds_ex.mp e fun ⟨f, e⟩ => none_of (one_to (one_fn f)) (fun x => ((struct true NoImage.C).holds_iff.mp (e x)).symm) (fun n => at_ (h n)) (at_ k)
theorem none2_left (ψ : den .ind → den .ind → QF den) (w : den .ind) (h : ∀ n, QThm (sysBuilt false) (imp (facts n) (ψ (a n) w)))
    (k : QThm (sysBuilt false) (imp (facts 0) (.neg (ψ c w)))) : holds (.neg (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 (fun x y => .app2 f x y) ψ)) := fun e =>
  (struct true NoImage.C).holds_ex.mp e fun ⟨f, e⟩ => none_of (ψ := fun x => ψ x w) (one_to (one_left f w)) (fun x => ((struct true NoImage.C).holds_iff.mp (e x w)).symm)
    (fun n => at_ (h n)) (at_ k)
theorem none2_right (ψ : den .ind → den .ind → QF den) (w : den .ind) (h : ∀ n, QThm (sysBuilt false) (imp (facts n) (ψ w (a n))))
    (k : QThm (sysBuilt false) (imp (facts 0) (.neg (ψ w c)))) : holds (.neg (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 (fun x y => .app2 f x y) ψ)) := fun e =>
  (struct true NoImage.C).holds_ex.mp e fun ⟨f, e⟩ => none_of (one_to (one_right f w)) (fun x => ((struct true NoImage.C).holds_iff.mp (e w x)).symm)
    (fun n => at_ (h n)) (at_ k)
theorem valid_and (p q : QF den) (h : holds p) (k : holds q) : holds (QF.and p q) := and_is h k
theorem refute {S : Sys den} (hS : MatrixContexts S) {e p : QF den} (he : holds e) (h : QThm (sysBuilt false) (imp e (.neg p))) (hp : QThm S p) : False :=
  refute_contexts fit hS h he hp
end LimitContexts
section
open Closed NoImage LimitContexts
open Arg (Sym)
open Exchange (I K)
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` fails for individuals in that structure too: x ♀ y is M‘x, for the relation M of PM/WithoutRed/NoImage.lean, and α is
    universal. `u = x ♀ y` is given as a function of u and x, but α ♀,, y consists of all the aₙ (compare `not_38_2_individuals`). As there, nothing is asked of ♀. -/
theorem not_38_2_contexts (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixContexts (Sf V)) :
    ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I),
      QThm (Sf V) (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) := fun h =>
  let J : LimitContexts.den .ind → LimitContexts.den .ind → QF LimitContexts.den := fun u x => ident u (pt (m (show Pt from x.1)))
  have e : LimitContexts.holds (.all fun u => .all fun x => iff (J u x) (.app2 M2 u x)) := fun u x => iff_of (ident_pt fit (one_m x.1) u) Iff.rfl (M_m u.1 x.1).symm
  LimitContexts.refute (hS _) (and_is e (and_is M_noDom V1_all)) (no_img_of J M2 V1) (h LimitContexts.den (fun x _ => pt (m (show Pt from x.1))) V1 (pt Pt.c))
end
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- what stands in a proof about Limit, and what is put for it -/
def limitNames : List (Name × Name) :=
  [(``MatrixIndividuals, ``MatrixContexts)] ++
    ([`den, `true1, `false1, `true2, `false2, `pairs, `conv, `oneA, `oneB, `onePair, `c, `a, `b, `facts, `facts_true, `none1, `none2_left, `none2_right, `refute].map
      fun n => (`PM.WithoutRed.Limit ++ n, `PM.WithoutRed.LimitContexts ++ n))
partial def inContexts (e : Expr) : Expr := e.replace fun e =>
  -- `TStruct.valid_and` has the structure for its first argument
  if e.isAppOf ``TStruct.valid_and then some (mkAppN (mkConst ``LimitContexts.valid_and) ((e.getAppArgs.extract 1 e.getAppNumArgs).map inContexts)) else match e with
  | .const n ls => (limitNames.lookup n).map fun m => mkConst m ls
  | _ => none
/-- the proof that a proposition fails for predicative letters where predicative functions are matrices, and statements about classes and relations are granted -/
elab "failsWithContexts% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, _, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| LimitR.fails n
  return inContexts pf
end SpareRed
