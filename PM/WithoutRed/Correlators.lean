import PM.WithoutRed.Closure
/-!
  Relations that correlate two classes of individuals (✱73·02): what the third reading of "predicative" gives of them, for the proofs of ✱73 (docs/REDUCIBILITY_MAP_RELATIONS.md).
  Identity stands here as x = y.
-/
namespace PM.WithoutRed.Given
open QF
section
variable {V : Ty → Type}
/-- z is one-many; z is many-one; z correlates α and β -/
abbrev One1 (z : V B) : QF V := .all fun y => imp (ex fun x => .app2 z x y) (.all fun x => .all fun x' => imp (.app2 z x y) (imp (.app2 z x' y) (AnyKind.Idn x x')))
abbrev One2 (z : V B) : QF V := .all fun x => imp (ex fun y => .app2 z x y) (.all fun y => .all fun y' => imp (.app2 z x y) (imp (.app2 z x y') (AnyKind.Idn y y')))
abbrev Pairs (z : V B) (α β : V C) : QF V := QF.and (QF.and (QF.and (One1 z) (One2 z)) (.all fun x => iff (.app1 α x) (ex fun y => .app2 z x y))) (.all fun y => iff (.app1 β y) (ex fun x => .app2 z x y))
end
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
include hS
omit hS in
theorem ex_then {τ : Ty} {p : V τ → QF V} {q : QF V} (h : ∀ z, QThm S (imp (p z) q)) : QThm S (imp (ex p) q) := qiffMp (q10_23 _ _) |> QThm.mp (q10_11 h)
/-- α and β are correlated, and so β and α -/
theorem pairs_conv : QThm S (.all fun α : V C => .all fun β : V C => imp (ex fun z => Pairs z α β) (ex fun z => Pairs z β α)) := q11_11 fun α β => ex_then fun z =>
  have h (T : V B) : QThm S (imp (.all fun x => .all fun y => iff (.app2 z y x) (.app2 T x y)) (imp (Pairs z α β) (Pairs T β α))) := byForms% hS 9 [] 800
  QThm.mp (QThm.mp (converse hS) (q10_1 _ z)) (ex_then fun T => QThm.mp (h T) (QThm.mp (q10_24 (fun z => Pairs z β α) T) (byLogic% 1000)))
/-- α and β are correlated, β and γ are, and so α and γ -/
theorem pairs_comp : QThm S (.all fun α : V C => .all fun β : V C => .all fun γ : V C => imp (ex fun z => Pairs z α β) (imp (ex fun z => Pairs z β γ) (ex fun z => Pairs z α γ))) := q11_11 fun α β => q10_11 fun γ => ex_then fun z =>
  have h (w T : V B) : QThm S (imp (.all fun x => .all fun y => iff (ex fun u => QF.and (.app2 z x u) (.app2 w u y)) (.app2 T x y)) (imp (Pairs z α β) (imp (Pairs w β γ) (Pairs T α γ)))) := byForms% hS 9 [] 1200
  have k (w : V B) : QThm S (imp (Pairs z α β) (imp (Pairs w β γ) (ex fun z => Pairs z α γ))) := QThm.mp (QThm.mp (QThm.mp (product hS) (q10_1 _ z)) (q10_1 _ w)) (ex_then fun T => QThm.mp (h w T) (QThm.mp (q10_24 (fun z => Pairs z α γ) T) (byLogic% 1000)))
  QThm.mp (q10_11 k) (byLogic% 1500)
end PM.WithoutRed.Given
