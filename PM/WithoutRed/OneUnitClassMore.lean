import PM.WithoutRed.NoUnitClass
import PM.WithoutRed.Follows
import PM.Star62
import PM.Star71
import PM.Star72
import PM.Star73
/-!
  # ✱62 to ✱73 without the axiom of reducibility: twenty-three propositions, and one class of one individual

  For each of ✱62·53, ✱71·16·161·162·163·164·165·166·167·17·171·172·18·181·182·571·572·58·59, ✱72·93·931 and ✱73·25·28, for individuals and with predicative letters: `gives_unit_c`, that if c holds for all
  letters, then identity between individuals is predicative wherever some class of one individual is given (`UnitIdentity`, PM/WithoutRed/Principles.lean). And `with_unit_c`, the converse, of all but ✱73·25·28, which
  need besides that "sm" be given. The condition cannot be left out: what follows if there is an individual and no class of one individual is given does not give identity (`not_outright`, by the structure of
  PM/WithoutRed/NoUnitClass.lean). That is so of all that follows from `UnitIdentity` (`no_unit_identity`), and of ✱73·25·28 (`with_no_unit_73_25`).
  ✱62·52 gives identity without a condition (`needs_62_52`): of the null class it says that this is a class of one member if and only if ∈‘Λ exists.
  That the twenty-four are no theorems is shown in the files FailsStar62A, FailsStar71, FailsStar72A and FailsStar73A.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem
namespace PM.WithoutRed
open QF
/-- There is an individual, and no class of one individual is given. -/
@[reducible] def NoUnitClass (V : Ty → Type) : QF V := QF.ex fun _ : V .ind => .all fun a => .all fun φ : V (Ty.pred1 .ind) => .neg (.all fun x => iff (.app1 φ x) (ident x a))
theorem Sem.noUnit_iff {M : PStruct} : M.holds (NoUnitClass M.den) ↔ ∃ _ : M.den .ind, ∀ (a : M.den .ind) (φ : M.den (Ty.pred1 .ind)), ¬ ∀ x : M.den .ind, x ε φ ↔ x ≈ a :=
  Read.ex.trans (exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => Read.neg.trans (not_congr (forall_congr' fun _ => Read.iff.trans (iff_congr Read.app1 Iff.rfl))))
/-- What follows if no class of one individual is given does not give identity: the condition of `UnitIdentity` cannot be left out. -/
theorem not_outright {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (NoUnitClass V) (Q V)))
    {Sf : (V : Ty → Type) → Sys V} (hS : ∀ V, IndividualsOnly .second (Sf V)) : ¬ ∀ V, QThm (Sf V) (imp (Q V) (Identity V)) := fun h =>
  Sequences.no_identity (Sequences.struct.holds_imp.mp (Sequences.sound (hS _) (h _)) (Sequences.struct.holds_imp.mp (Sequences.sound (individualsOnly_within .presupposed) (n (presupposes_within .presupposed))) Sequences.no_unit_class))
/-- So for all that follows from `UnitIdentity`. -/
theorem no_unit_identity {V : Ty → Type} {S : Sys V} : QThm S (imp (NoUnitClass V) (UnitIdentity V)) :=
  FollowsFrom.imp_i (e := NoUnitClass V) fun _ l h => h.ex_e fun _ a l' k => k.ex_e fun _ φ l'' m =>
    ((l''.mono (l'.mono l)).ex_e fun _ _ l3 n => ((n.at_ a).at_ φ).no (l3.mono m) : FollowsFrom S _ (Identity V))
end PM.WithoutRed
namespace FoSearch
open Lean Meta Elab Command SymbolReader
/-- `with_no_unit c by t by t'`: `with_no_unit_c`, that c follows from `NoUnitClass` -/
elab "with_no_unit " cs:(ppSpace ident)+ " by " t:tacticSeq " by " t':tacticSeq : command => do
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    big do record (`PM.WithoutRed ++ .mkSimple s!"with_no_unit_{number n}") (← fromPrinciple ``NoUnitClass ``Sem.noUnit_iff n t t') s!"If there is an individual and no class of one individual is given, {star n}."
/-- `needs_only c by t`: `needs_c` as by `needs`, where `fails_c` is proved for a wider bound elsewhere -/
elab "needs_only " c:ident " by " t:tacticSeq : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (Name.mkStr `PM.WithoutRed s!"needs_{number n}") (← needsProof n false t) s!"If {star n} for all letters, then identity between individuals is predicative."
end FoSearch
needs_only q62_52 by (
  obtain ⟨c, hc⟩ := class% fun (_ : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind) => False
  facts
  obtain ⟨z, hz⟩ := (h c).1.2 fun u m => (hc u).1 m
  exact (hc z).1 ((hz z).2 (re z)))
set_option hygiene false in
/-- s is the class of a alone, and R holds of a and a alone -/
macro "square " a:ident s:ident hs:ident R:ident hR:ident : tactic => `(tactic| (
  have m := ($hs $a).2 (re $a)
  have aa := ($hR $a $a).2 ⟨m, m⟩
  have one := fun u v (p : u ∈ᵢ $s) (q : v ∈ᵢ $s) => tr (($hs u).1 p) (sy (($hs v).1 q))
  have fn := fun x u v (p : $R⟪u, x⟫ᵢ) (q : $R⟪v, x⟫ᵢ) => one u v (($hR u x).1 p).1 (($hR v x).1 q).1
  have fr := fun x u v (p : $R⟪x, u⟫ᵢ) (q : $R⟪x, v⟫ᵢ) => one u v (($hR x u).1 p).2 (($hR x v).1 q).2
  have col := fun x (p : x ∈ᵢ $s) u => ($hR u x).trans (⟨fun q => ($hs u).1 q.1, fun e => ⟨($hs u).2 e, p⟩⟩ : _ ↔ u ≈ᵢ $a)
  have row := fun x (p : x ∈ᵢ $s) u => ($hR x u).trans (⟨fun q => ($hs u).1 q.2, fun e => ⟨p, ($hs u).2 e⟩⟩ : _ ↔ u ≈ᵢ $a)))
gives_unit q71_16 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x u y p q => fn x u y p q) a a aa)
gives_unit q71_161 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x u y p q => fr x u y p q) a a aa)
gives_unit q71_162 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R).2 ⟨fun x u y p q => fn x u y p q, fun x u y p q => fr x u y p q⟩).1 a a aa)
gives_unit q71_163 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x => ⟨fun ⟨u, p⟩ => ⟨a, col x ((hR u x).1 p).2⟩, fun ⟨z, k⟩ => ⟨z, (k z).2 (re z)⟩⟩) a a aa)
gives_unit q71_164 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x => ⟨fun ⟨u, p⟩ => ⟨a, row x ((hR x u).1 p).1⟩, fun ⟨z, k⟩ => ⟨z, (k z).2 (re z)⟩⟩) a a aa)
gives_unit q71_165 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R).2 ⟨fun x => ⟨fun ⟨u, p⟩ => ⟨a, col x ((hR u x).1 p).2⟩, fun ⟨z, k⟩ => ⟨z, (k z).2 (re z)⟩⟩, fun x => ⟨fun ⟨u, p⟩ => ⟨a, row x ((hR x u).1 p).1⟩, fun ⟨z, k⟩ => ⟨z, (k z).2 (re z)⟩⟩⟩).1 a a aa)
gives_unit q71_17 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x y z ⟨p, q⟩ => fn z x y p q) a a aa)
gives_unit q71_171 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x y z ⟨p, q⟩ => fr x y z p q) a a aa)
gives_unit q71_172 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R).2 ⟨fun x y z ⟨p, q⟩ => fn z x y p q, fun x y z ⟨p, q⟩ => fr x y z p q⟩).1 a a aa)
gives_unit q71_18 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x y ⟨z, p, q⟩ => fn z x y p q) a a aa)
gives_unit q71_181 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R).2 (fun x y ⟨z, p, q⟩ => fr z x y p q) a a aa)
gives_unit q71_182 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R).2 fun x y k => k.elim (fun ⟨z, p, q⟩ => fn z x y p q) (fun ⟨z, p, q⟩ => fr z x y p q)).1 a a aa)
gives_unit q71_571 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R s).1 fun x p => ⟨a, col x p⟩).1 a a ⟨aa, m⟩)
gives_unit q71_572 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R s).1 (fun x ⟨p, _⟩ => ⟨a, col x p⟩) a a ⟨aa, m⟩)
gives_unit q71_58 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R s (fun x y ⟨p, q⟩ => ⟨fun _ => one x y p q, fun _ => ⟨a, col x p, col y q⟩⟩)).1.1 a a ⟨aa, m⟩)
gives_unit q71_59 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R s).1 (fun x y ⟨p, q⟩ => ⟨fun _ => one x y p q, fun _ => ⟨a, col x p, col y q⟩⟩)).1.1 a a ⟨aa, m⟩)
gives_unit q73_28 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact (h R s (fun x y ⟨p, q⟩ => ⟨fun _ => one x y p q, fun _ => ⟨a, col x p, col y q⟩⟩)).1.2 a m)
gives_unit q72_93 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R R).2 fun x ⟨u, p⟩ => ⟨a, col x ((hR u x).1 p).2, (hR a x).2 ⟨m, ((hR u x).1 p).2⟩⟩).1 a a aa)
gives_unit q72_931 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  square a s hs R hR
  exact ((h R R).2 fun x ⟨u, p⟩ => ⟨a, row x ((hR x u).1 p).1, (hR x a).2 ⟨((hR x u).1 p).1, m⟩⟩).1 a a aa)
gives_unit q71_166 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact h R (fun x => ⟨a, fun u => (hR u x).trans (hs u)⟩) a a ((hR a a).2 m))
gives_unit q71_167 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact h R (fun x => ⟨a, fun u => (hR x u).trans (hs u)⟩) a a ((hR a a).2 m))
gives_unit q73_25 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact (h R s ⟨fun x => ⟨a, fun u => (hR u x).trans (hs u)⟩, fun x y ⟨⟨p, q⟩, _⟩ => tr ((hs x).1 p) (sy ((hs y).1 q))⟩).2 a m)
gives_unit q62_53 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  facts
  have ⟨z, _, l⟩ := h s ⟨a, hs⟩
  exact ((l z).2 (re z) a ((hs a).2 (re a))).elim)
set_option hygiene false in
/-- where identity is not given, and no class of one individual is: no column and no row of R is one, nor is β if `none` can be had -/
macro "noOne " R:ident : tactic => `(tactic| (
  have un := fun x : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind => class% fun u => $R⟪u, x⟫ᵢ
  have un' := fun x : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind => class% fun u => $R⟪x, u⟫ᵢ
  have nu : ∀ a c, ¬ ∀ u, u ∈ᵢ c ↔ u ≈ᵢ a := fun a c h => ‹¬ PM.WithoutRed.Sem.Idt _› (s ⟨a, c, h⟩)
  have nc : ∀ x, ¬ ∃ z, ∀ u, $R⟪u, x⟫ᵢ ↔ u ≈ᵢ z := fun x ⟨z, h⟩ => have ⟨c, k⟩ := un x; nu z c fun u => (k u).trans (h u)
  have nr : ∀ x, ¬ ∃ z, ∀ u, $R⟪x, u⟫ᵢ ↔ u ≈ᵢ z := fun x ⟨z, h⟩ => have ⟨c, k⟩ := un' x; nu z c fun u => (k u).trans (h u)
  facts))
with_unit q71_163 by (
  fo?) by (
  noOne R
  exact ⟨fun n x => ⟨fun ⟨u, p⟩ => (n x u p).elim, fun k => (nc x k).elim⟩, fun k z u p => nc z ((k z).1 ⟨u, p⟩)⟩)
with_unit q71_164 by (
  fo?) by (
  noOne R
  exact ⟨fun n x => ⟨fun ⟨u, p⟩ => (n x u p).elim, fun k => (nr x k).elim⟩, fun k z u p => nr z ((k z).1 ⟨u, p⟩)⟩)
with_unit q71_165 by (
  facts
  exact ⟨fun ⟨f, g⟩ => ⟨fun x => ⟨fun ⟨u, p⟩ => ⟨u, fun v => ⟨fun q => f x v u q p, fun e => hol x R (sy e) p⟩⟩, fun ⟨z, k⟩ => ⟨z, (k z).2 (re z)⟩⟩, fun x => ⟨fun ⟨u, p⟩ => ⟨u, fun v => ⟨fun q => g x v u q p, fun e => hor x R (sy e) p⟩⟩, fun ⟨z, k⟩ => ⟨z, (k z).2 (re z)⟩⟩⟩,
    fun ⟨c, r⟩ => ⟨fun z x y p q => have ⟨_, k⟩ := (c z).1 ⟨x, p⟩; tr ((k x).1 p) (sy ((k y).1 q)), fun z x y p q => have ⟨_, k⟩ := (r z).1 ⟨x, p⟩; tr ((k x).1 p) (sy ((k y).1 q))⟩⟩) by (
  noOne R
  exact ⟨fun ⟨n, n'⟩ => ⟨fun x => ⟨fun ⟨u, p⟩ => (n x u p).elim, fun k => (nc x k).elim⟩, fun x => ⟨fun ⟨u, p⟩ => (n' x u p).elim, fun k => (nr x k).elim⟩⟩,
    fun ⟨k, l⟩ => ⟨fun z u p => nc z ((k z).1 ⟨u, p⟩), fun z u p => nr z ((l z).1 ⟨u, p⟩)⟩⟩)
with_unit q71_166 by (
  fo?) by (
  noOne R
  exact fun k z u _ => nc z (k z))
with_unit q71_167 by (
  fo?) by (
  noOne R
  exact fun k z u _ => nr z (k z))
with_unit q71_571 by (
  facts
  exact ⟨fun h => ⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨_, k⟩ := h z b; tr ((k x).1 p) (sy ((k y).1 q)), fun x b => have ⟨w, k⟩ := h x b; ⟨w, (k w).2 (re w)⟩⟩, fun ⟨f, d⟩ x b => have ⟨u, p⟩ := d x b; ⟨u, fun v => ⟨fun q => f x v u ⟨q, b⟩ ⟨p, b⟩, fun e => hol x R (sy e) p⟩⟩⟩) by (
  noOne R
  exact ⟨fun k => ⟨fun z _ ⟨_, b⟩ => nc z (k z b), fun x b => (nc x (k x b)).elim⟩, fun ⟨n, d⟩ x b => have ⟨u, p⟩ := d x b; (n x u ⟨p, b⟩).elim⟩)
with_unit q71_572 by (
  facts
  exact ⟨fun h z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨_, k⟩ := h z ⟨b, x, p⟩; tr ((k x).1 p) (sy ((k y).1 q)), fun f x ⟨b, u, p⟩ => ⟨u, fun v => ⟨fun q => f x v u ⟨q, b⟩ ⟨p, b⟩, fun e => hol x R (sy e) p⟩⟩⟩) by (
  noOne R
  exact ⟨fun k z u ⟨p, b⟩ => nc z (k z ⟨b, u, p⟩), fun n x ⟨b, u, p⟩ => (n x u ⟨p, b⟩).elim⟩)
with_unit q71_58 by (
  facts
  exact fun h => have one := fun x b => (h x x ⟨b, b⟩).2 (re x); ⟨⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨_, k, _⟩ := one z b; tr ((k x).1 p) (sy ((k y).1 q)), fun z x y ⟨p, a⟩ ⟨q, b⟩ =>
    have at_ : ∀ x, x ∈ᵢ β → R⟪z, x⟫ᵢ → ∀ v, R⟪v, x⟫ᵢ ↔ v ≈ᵢ z := fun x a p => have ⟨_, k, _⟩ := one x a; fun v => (k v).trans ⟨fun r => tr r (sy ((k z).1 p)), fun r => tr r ((k z).1 p)⟩
    (h x y ⟨a, b⟩).1 ⟨z, at_ x a p, at_ y b q⟩⟩, fun x b => have ⟨w, k, _⟩ := one x b; ⟨w, (k w).2 (re w)⟩⟩) by (
  noOne R
  have none : (∀ x y, x ∈ᵢ β ∧ y ∈ᵢ β → ((∃ z, (∀ u, R⟪u, x⟫ᵢ ↔ u ≈ᵢ z) ∧ ∀ u, R⟪u, y⟫ᵢ ↔ u ≈ᵢ z) ↔ x ≈ᵢ y)) → ∀ x, ¬ x ∈ᵢ β := fun k x b => have ⟨z, c, _⟩ := (k x x ⟨b, b⟩).2 (re x); nc x ⟨z, c⟩
  exact fun k => have no := none k; ⟨⟨fun z _ ⟨_, b⟩ => no z b, fun _ u ⟨_, b⟩ => no u b⟩, fun x b => (no x b).elim⟩)
with_unit q71_59 by (
  facts
  exact ⟨fun h => have one := fun x b => (h x x ⟨b, b⟩).2 (re x); ⟨⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨_, k, _⟩ := one z b; tr ((k x).1 p) (sy ((k y).1 q)), fun z x y ⟨p, a⟩ ⟨q, b⟩ =>
    have at_ : ∀ x, x ∈ᵢ β → R⟪z, x⟫ᵢ → ∀ v, R⟪v, x⟫ᵢ ↔ v ≈ᵢ z := fun x a p => have ⟨_, k, _⟩ := one x a; fun v => (k v).trans ⟨fun r => tr r (sy ((k z).1 p)), fun r => tr r ((k z).1 p)⟩
    (h x y ⟨a, b⟩).1 ⟨z, at_ x a p, at_ y b q⟩⟩, fun x b => have ⟨w, k, _⟩ := one x b; ⟨w, (k w).2 (re w)⟩⟩,
    fun ⟨⟨f, g⟩, d⟩ x y ⟨a, b⟩ => ⟨fun ⟨z, k, l⟩ => g z x y ⟨(k z).2 (re z), a⟩ ⟨(l z).2 (re z), b⟩, fun e => have ⟨u, p⟩ := d x a
      have at_ : ∀ x, x ∈ᵢ β → R⟪u, x⟫ᵢ → ∀ v, R⟪v, x⟫ᵢ ↔ v ≈ᵢ u := fun x b p v => ⟨fun q => f x v u ⟨q, b⟩ ⟨p, b⟩, fun e => hol x R (sy e) p⟩; ⟨u, at_ x a p, at_ y b (hor u R e p)⟩⟩⟩) by (
  noOne R
  have none : (∀ x y, x ∈ᵢ β ∧ y ∈ᵢ β → ((∃ z, (∀ u, R⟪u, x⟫ᵢ ↔ u ≈ᵢ z) ∧ ∀ u, R⟪u, y⟫ᵢ ↔ u ≈ᵢ z) ↔ x ≈ᵢ y)) → ∀ x, ¬ x ∈ᵢ β := fun k x b => have ⟨z, c, _⟩ := (k x x ⟨b, b⟩).2 (re x); nc x ⟨z, c⟩
  exact ⟨fun k => have no := none k; ⟨⟨fun z _ ⟨_, b⟩ => no z b, fun _ u ⟨_, b⟩ => no u b⟩, fun x b => (no x b).elim⟩, fun ⟨⟨n, _⟩, d⟩ x y ⟨b, _⟩ => have ⟨u, p⟩ := d x b; (n x u ⟨p, b⟩).elim⟩)
with_unit q72_93 by (
  facts
  exact ⟨fun ⟨f, t⟩ x ⟨u, p⟩ => ⟨u, fun v => ⟨fun q => f x v u q p, fun e => hol x R (sy e) p⟩, t u x p⟩, fun h => ⟨fun z x y p q => have ⟨_, k, _⟩ := h z ⟨x, p⟩; tr ((k x).1 p) (sy ((k y).1 q)), fun x y p => have ⟨_, k, m⟩ := h y ⟨x, p⟩; hol y T (sy ((k x).1 p)) m⟩⟩) by (
  noOne R
  exact ⟨fun ⟨n, _⟩ x ⟨u, p⟩ => (n x u p).elim, fun k => ⟨fun z u p => have ⟨w, c, _⟩ := k z ⟨u, p⟩; nc z ⟨w, c⟩, fun x y p => have ⟨w, c, _⟩ := k y ⟨x, p⟩; (nc y ⟨w, c⟩).elim⟩⟩)
with_unit q72_931 by (
  facts
  exact ⟨fun ⟨f, t⟩ x ⟨u, p⟩ => ⟨u, fun v => ⟨fun q => f x v u q p, fun e => hor x R (sy e) p⟩, t x u p⟩, fun h => ⟨fun z x y p q => have ⟨_, k, _⟩ := h z ⟨x, p⟩; tr ((k x).1 p) (sy ((k y).1 q)), fun x y p => have ⟨_, k, m⟩ := h x ⟨y, p⟩; hor x T (sy ((k y).1 p)) m⟩⟩) by (
  noOne R
  exact ⟨fun ⟨n, _⟩ x ⟨u, p⟩ => (n x u p).elim, fun k => ⟨fun z u p => have ⟨w, c, _⟩ := k z ⟨u, p⟩; nr z ⟨w, c⟩, fun x y p => have ⟨w, c, _⟩ := k x ⟨y, p⟩; (nr x ⟨w, c⟩).elim⟩⟩)
with_unit q71_16 by (
  fo?) by (
  noOne R
  exact ⟨fun n x u _ p => (n x u p).elim, fun k z u p => nc z ⟨u, fun v => ⟨fun q => k z v u q p, fun e => hol z R (sy e) p⟩⟩⟩)
with_unit q71_161 by (
  fo?) by (
  noOne R
  exact ⟨fun n x u _ p => (n x u p).elim, fun k z u p => nr z ⟨u, fun v => ⟨fun q => k z v u q p, fun e => hor z R (sy e) p⟩⟩⟩)
with_unit q71_17 by (
  fo?) by (
  noOne R
  exact ⟨fun n x _ z ⟨p, _⟩ => (n z x p).elim, fun k z u p => nc z ⟨u, fun v => ⟨fun q => k v u z ⟨q, p⟩, fun e => hol z R (sy e) p⟩⟩⟩)
with_unit q71_171 by (
  fo?) by (
  noOne R
  exact ⟨fun n x y _ ⟨p, _⟩ => (n x y p).elim, fun k z u p => nr z ⟨u, fun v => ⟨fun q => k z v u ⟨q, p⟩, fun e => hor z R (sy e) p⟩⟩⟩)
with_unit q71_18 by (
  fo?) by (
  noOne R
  exact ⟨fun n x _ ⟨z, p, _⟩ => (n z x p).elim, fun k z u p => nc z ⟨u, fun v => ⟨fun q => k v u ⟨z, q, p⟩, fun e => hol z R (sy e) p⟩⟩⟩)
with_unit q71_181 by (
  fo?) by (
  noOne R
  exact ⟨fun n x _ ⟨z, p, _⟩ => (n z x p).elim, fun k z u p => nr z ⟨u, fun v => ⟨fun q => k v u ⟨z, q, p⟩, fun e => hor z R (sy e) p⟩⟩⟩)
with_unit q71_162 by (
  fo?) by (
  noOne R
  exact ⟨fun ⟨n, n'⟩ => ⟨fun x u _ p => (n x u p).elim, fun x u _ p => (n' x u p).elim⟩, fun ⟨k, l⟩ => ⟨fun z u p => nc z ⟨u, fun v => ⟨fun q => k z v u q p, fun e => hol z R (sy e) p⟩⟩, fun z u p => nr z ⟨u, fun v => ⟨fun q => l z v u q p, fun e => hor z R (sy e) p⟩⟩⟩⟩)
with_unit q71_172 by (
  fo?) by (
  noOne R
  exact ⟨fun ⟨n, n'⟩ => ⟨fun x _ z ⟨p, _⟩ => (n z x p).elim, fun x y _ ⟨p, _⟩ => (n' x y p).elim⟩, fun ⟨k, l⟩ => ⟨fun z u p => nc z ⟨u, fun v => ⟨fun q => k v u z ⟨q, p⟩, fun e => hol z R (sy e) p⟩⟩, fun z u p => nr z ⟨u, fun v => ⟨fun q => l z v u ⟨q, p⟩, fun e => hor z R (sy e) p⟩⟩⟩⟩)
with_unit q71_182 by (
  fo?) by (
  noOne R
  exact ⟨fun ⟨n, n'⟩ x _ k => k.elim (fun ⟨z, p, _⟩ => (n z x p).elim) (fun ⟨z, p, _⟩ => (n' z x p).elim), fun k => ⟨fun z u p => nc z ⟨u, fun v => ⟨fun q => k v u (.inl ⟨z, q, p⟩), fun e => hol z R (sy e) p⟩⟩, fun z u p => nr z ⟨u, fun v => ⟨fun q => k v u (.inr ⟨z, q, p⟩), fun e => hor z R (sy e) p⟩⟩⟩⟩)
with_unit q62_53 by (
  facts
  exact fun ⟨z, k⟩ => ⟨z, k, fun x => ⟨fun l => (k x).1 ((l x).2 (re x)), fun e u => (k u).trans ⟨fun r => tr r (sy e), fun r => tr r e⟩⟩⟩) by (
  exact fun ⟨z, k⟩ => (no (s ⟨z, α, k⟩)).elim)
with_no_unit q73_25 by (
  obtain ⟨a, n⟩ := s
  obtain ⟨c, k⟩ := class% fun u => i⟪u, a⟫ᵢ
  exact (n a c fun u => (k u).trans (hi u a)).elim) by (
  obtain ⟨_, n⟩ := s
  have s : (∃ (a : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind) (φ : _), ∀ x, x ∈ᵢ φ ↔ x ≈ᵢ a) → PM.WithoutRed.Sem.Idt (PM.WithoutRed.ofLetters V @ap1 @ap2) := fun ⟨a, φ, k⟩ => (n a φ k).elim
  noOne R
  exact fun ⟨k, _⟩ => ⟨fun u => (nc u (k u)).elim, fun u => (nc u (k u)).elim⟩)
with_no_unit q73_28 by (
  obtain ⟨a, n⟩ := s
  obtain ⟨c, k⟩ := class% fun u => i⟪u, a⟫ᵢ
  exact (n a c fun u => (k u).trans (hi u a)).elim) by (
  obtain ⟨_, n⟩ := s
  have s : (∃ (a : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind) (φ : _), ∀ x, x ∈ᵢ φ ↔ x ≈ᵢ a) → PM.WithoutRed.Sem.Idt (PM.WithoutRed.ofLetters V @ap1 @ap2) := fun ⟨a, φ, k⟩ => (n a φ k).elim
  noOne R
  have none : (∀ x y, x ∈ᵢ β ∧ y ∈ᵢ β → ((∃ z, (∀ u, R⟪u, x⟫ᵢ ↔ u ≈ᵢ z) ∧ ∀ u, R⟪u, y⟫ᵢ ↔ u ≈ᵢ z) ↔ x ≈ᵢ y)) → ∀ x, ¬ x ∈ᵢ β := fun k x b => have ⟨z, c, _⟩ := (k x x ⟨b, b⟩).2 (re x); nc x ⟨z, c⟩
  exact fun k => have no := none k
    ⟨⟨fun _ ⟨x, b, _⟩ => no x b, no⟩, ⟨⟨fun z _ ⟨_, b⟩ => no z b, fun _ u ⟨_, b⟩ => no u b⟩, fun _ => ⟨fun ⟨x, b, _⟩ => (no x b).elim, fun ⟨x, _, b⟩ => (no x b).elim⟩⟩,
      fun u => ⟨fun b => (no u b).elim, fun ⟨_, _, b⟩ => b⟩⟩)
