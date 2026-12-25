import PM.WithoutRed.TwoSteps.ToStar81
/-!
  "sm" is not given even where far more is granted than page 57 has: ✱12·1 itself, for functions of every order; and ✱12·11, but for functions of two classes of individuals, or of a class of individuals and an individual, which
  are predicative as on page 57. In that system (`sysMore`) both relative products are theorems, and so are the 294, 72 of the 85, ✱62·44, ✱72·26 and the 32 (`system_has_the_rest`), but not "sm" (`system_without_sm`).

  The structure is that of Carried.lean. There the maps that move finitely many blocks carry every formula, whatever the types of its apparent variables (`firm`); only for the pairs named is more asked.
-/
namespace PM.WithoutRed
open QF
namespace Carried
/-- any formula at all, with constants and apparent variables of every type and order -/
def Any1 {V : Ty → Type} {a : Ty} (ψ : V a → QF V) : Prop := ∃ A : Frm V [a], ψ = fun x => A.den (x, ())
def Any2 {V : Ty → Type} {a b : Ty} (ψ : V a → V b → QF V) : Prop := ∃ A : Frm V [a, b], ψ = fun x y => A.den (x, y, ())
/-- every formula, for functions of one argument, and for functions of two unless they are predicative and of two classes of individuals or of a class and an individual; there what p. 57 has -/
abbrev sysMore {V : Ty → Type} : Sys V := Sys.predicative ⟨fun _ ψ => Any1 ψ, fun {a b} k ψ => (¬ shifted a b k ∧ Any2 ψ) ∨ (k = 0 ∧ Within2 .presupposed ψ)⟩
theorem more_is {V : Ty → Type} : Presupposes .presupposed (sysMore (V := V)) := ⟨rfl, fun _ ⟨A, _, e⟩ => ⟨A, e⟩, fun _ h => .inr ⟨rfl, h⟩⟩
theorem soundMore {p : QF den} (h : QThm sysMore p) : holds p :=
  struct.sound (S := sysMore) rfl
    (fun _ {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), have ⟨A, e⟩ := hψ
      fun q => firm A fun ⟨n, h⟩ => q ⟨n, fun α hα x y r => not_congr (not_congr (e ▸ h α hα (x, ()) (y, ()) ⟨r, trivial⟩))⟩⟩, fun x => nn (ψ x)⟩)
    (fun _ {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y),
      have ⟨A, e⟩ : Any2 ψ := hψ.elim (·.2) fun ⟨_, A, _, e⟩ => ⟨A, e⟩
      fun q => firm A fun ⟨n, h⟩ => q ⟨n, fun α hα x x' y y' r r' => not_congr (not_congr (e ▸ h α hα (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩))⟩,
      fun c => by
        rcases hψ with ⟨n, _⟩ | ⟨_, A, ok, e⟩
        · exact absurd c n
        have ⟨_, ha, hb, _⟩ := c
        have w (τ : Ty) (h : (Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) = true) : Blocks.low τ = true := match p : Apparent.presupposed.at_ a τ, h with
          | true, _ => Blocks.brings_low ha p
          | false, h => Blocks.brings_low hb h
        exact fun q => firm_sh w (Γ := [a, b]) ⟨ha, hb, trivial⟩ A ok fun ⟨n, h⟩ => q ⟨n, fun l hl x x' y y' r r' => not_congr (not_congr (e ▸ h l hl (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩))⟩⟩, fun x y => nn (ψ x y)⟩) h
end Carried
open Carried
variable {V : Ty → Type}
theorem more_lu : QThm (sysMore (V := V)) LU := q10_11 fun P => q10_11 fun Q => .compr2 rfl _ (.inl (And.intro (fun ⟨_, _, _, h⟩ => nomatch h)
  ⟨.neg (.all (Rl .ind) (.neg (.neg (.or (.neg (.app2 (.var P) (.place (.s .z)) (.place .z))) (.neg (.app2 (.var Q) (.place .z) (.place (.s (.s .z))))))))), rfl⟩))
theorem more_lb : QThm (sysMore (V := V)) LB := q10_11 fun P => q10_11 fun Q => .compr2 rfl _ (.inl (And.intro (fun ⟨_, h, _⟩ => nomatch h)
  ⟨.neg (.all (Rl (Rl .ind)) (.neg (.neg (.or (.neg (.app2 (.var P) (.place (.s .z)) (.place .z))) (.neg (.app2 (.var Q) (.place .z) (.place (.s (.s .z))))))))), rfl⟩))
theorem more_lbh : QThm (sysMore (V := V)) (LBh V) := QThm.mp (QThm.mp (QThm.mp more_lb (sumAt_of_lAt more_is _)) (hb_of_raw more_is)) (lbh_of_hb more_is)
/-- ✱12·11 for functions of two arguments of these types and of this excess of order: all but those named -/
theorem more_red2 (a b : Ty) (k : Nat) (F : V (.fn2 a b k)) (h : ¬ shifted a b 0) : QThm (sysMore (V := V)) (ex fun f : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (.app2 F x y) (.app2 f x y)) :=
  .compr2 rfl _ (.inl ⟨h, .app2 (.var F) (.place .z) (.place (.s .z)), rfl⟩)
/-- ✱12·1 itself: every function of one argument, of any order, has a predicative one that agrees with it -/
theorem more_red1 (a : Ty) (k : Nat) (F : V (.fn1 a k)) : QThm (sysMore (V := V)) (ex fun f : V (Ty.pred1 a) => fiff (fun x => .app1 F x) fun x => .app1 f x) := .compr1 rfl _ ⟨.app1 (.var F) (.place .z), rfl⟩
/-- A system that grants p. 57, in which both products are theorems, and "sm" is not. -/
theorem system_without_sm : ¬ ∀ V, QThm (sysMore (V := V)) (SimGiven V) := fun h => not_given (soundMore (h _))
theorem system_without_439 : ¬ ∀ V, (The294 (sysMore (V := V)) ∧ The85 (sysMore (V := V)) ∧ The28 (sysMore (V := V)) ∧ The32 (sysMore (V := V))) := fun h =>
  system_without_sm fun V => ((strength_printed_to_81 more_is).mp (h V)).2.2
theorem system_has_the_rest : The294 (sysMore (V := V)) ∧ The72 (sysMore (V := V)) ∧ FailCols (sysMore (V := V)) ∧ The32 (sysMore (V := V)) :=
  have ⟨u, c⟩ := (lu_iff more_is).mp (more_lu (V := V))
  ⟨(strength more_is).mpr ⟨u, QThm.mp more_lbh (hb_of_lbh more_is)⟩, the72_given more_is u, FailCols_given more_is u c, the32_given more_is u⟩
end PM.WithoutRed
