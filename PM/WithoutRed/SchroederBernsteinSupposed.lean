import PM.WithoutRed.SimilarOrders
/-!
  Suppositions under which ✱73·88 has a predicative correlation, without the axioms of reducibility, and some under which it has none (docs/SCHROEDER_BERNSTEIN.md). The classes are classes of individuals, and the correlations are written out.

  - `from_branching`: it is enough that there is a predicative class μ that says of each member of α whether to go by the one or by the other of the two given relations. What μ must satisfy is stated without any reference to the chain: what has nothing with T to it is in μ; and what y has T to is in μ if and only if something in μ has R to y.
  - `from_not_reflexive`: where a predicative function of individuals may have apparent variables for individuals (the second and third readings), it is enough that α is not similar, by a predicative relation, to a proper part of itself. Then R itself correlates α with β. This is the case of a class that is not reflexive in the sense of ✱124, the injection
    being written out.
  - `from_correlation`: if there is a correlation of α with β, the two suppositions of ✱73·88 hold.
  - `fails_included`: that α is a part of β is not enough, nor that α and β are both reflexive.
  - `fails_73_85_left`, `fails_73_85_right`: neither of the two parts of the conclusion of ✱73·85 is a theorem.
-/
namespace PM
namespace WithoutRed
open QF
local infixr:60 " ▹ " => detach
section
variable {V : Ty → Type} {S : Sys V}
/-! ## A class that says by which relation to go -/
/-- If a relation agrees with `joinedAt R T α μ`, where μ is as described, it correlates α with β. -/
theorem from_branching (hS : Low false S) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ μ : V (Ty.pred1 .ind)) : QThm S (imp (crossed R T α β γ δ)
    (imp (.all fun x => imp (.app1 α x) (imp (.neg (ex fun y => .app2 T y x)) (.app1 μ x))) (imp (.all fun x => .all fun y => imp (.app2 T y x) (iff (.app1 μ x) (ex fun w => QF.and (.app1 μ w) (.app2 R w y))))
      (ex fun U : V (Ty.pred2 .ind .ind) => correlates U α β)))) :=
  let H1 : QF V := .all fun x => imp (.app1 α x) (imp (.neg (ex fun y => .app2 T y x)) (.app1 μ x))
  let H2 : QF V := .all fun x => .all fun y => imp (.app2 T y x) (iff (.app1 μ x) (ex fun w => QF.and (.app1 μ w) (.app2 R w y)))
  let H := QF.and (QF.and (crossed R T α β γ δ) H1) H2
  let J := joinedAt R T α fun x => .app1 μ x
  have h : QThm S (imp H (crossed R T α β γ δ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have h1 (x) : QThm S (imp H (imp (.app1 α x) (imp (.neg (ex fun y => .app2 T y x)) (.app1 μ x)))) := qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (q10_1 _ x)
  have h2 (x y) : QThm S (imp H (imp (.app2 T y x) (iff (.app1 μ x) (ex fun w => QF.and (.app1 μ w) (.app2 R w y))))) := qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ x) (q10_1 _ y))
  have r : QThm S (imp H (correlates R α γ)) := qsyl h (crossed_R R T γ δ)
  have t : QThm S (imp H (correlates T β δ)) := qsyl h (crossed_T R T γ δ)
  have step (x y w : V .ind) : QThm S (imp (imp (.app2 T y w) (iff (.app1 μ w) (ex fun u => QF.and (.app1 μ u) (.app2 R u y)))) (imp (.app1 μ x) (imp (.app2 R x y) (imp (.app2 T y w) (.app1 μ w))))) := byLogic% 20000
  have next (x y w : V .ind) : QThm S (imp H (imp (.app1 μ x) (imp (.app2 R x y) (imp (.app2 T y w) (.app1 μ w))))) := qsyl (h2 w y) (step x y w)
  have back (x y : V .ind) : QThm S (imp (imp (.app2 T y x) (iff (.app1 μ x) (ex fun u => QF.and (.app1 μ u) (.app2 R u y)))) (imp (.app1 μ x) (imp (.app2 T y x) (ex fun u => QF.and (.app1 μ u) (.app2 R u y))))) := byLogic% 20000
  have main : QThm S (imp H (correlatesBy J α β)) := qcomp (qcomp (qcomp
    (q10_11_21 fun x => q10_11_21 fun x' => q10_11_21 fun y => next x' y x ▹ next x y x' ▹ qsyl t (right_one T δ y x x') ▹ qsyl r (left_one R γ x x' y) ▹ qput (joined_left R T α (fun x => .app1 μ x) ident x x' y))
    (q10_11_21 fun x => q10_11_21 fun y => q10_11_21 fun y' => qsyl t (left_one T δ y y' x) ▹ qsyl r (right_one R γ x y y') ▹ qput (joined_right R T α (fun x => .app1 μ x) ident x y y')))
    (q10_11_21 fun x => h1 x ▹ qsyl r (domain_is R γ x) ▹ qput (joined_dom R T α (fun x => .app1 μ x) x)))
    (q10_11_21 fun y => q10_11_21 (fun x => qsyl (h2 x y) (back x y)) ▹ q10_11_21 (fun x => qsyl h (into R T γ δ x y)) ▹ q10_11_21 (fun x => qsyl h (onto R T γ δ x y)) ▹ qsyl t (domain_is T δ y) ▹
      qput (joined_cdom R T α β (fun x => .app1 μ x) y))
  have rep : Rep2 S J := rep2_built hS J (.or (.neg (.or (.neg (.fst μ)) (.neg (.app2 R)))) (.neg (.or (.neg (.neg (.or (.neg (.fst α)) (.neg (.neg (.fst μ)))))) (.neg (.swap T)))))
  have e : QThm S (imp H (ex fun U : V (Ty.pred2 .ind .ind) => correlates U α β)) := from_ex_imp rep fun U =>
    QThm.mp (qsyl (detach (qsyl (QL.t3_26 _ _) main) (qsyl (QL.t3_27 _ _) (agree_correlates J U α β))) (q10_24 (fun U : V (Ty.pred2 .ind .ind) => correlates U α β) U)) (QL.t3_3 _ _ _)
  QThm.mp (QThm.mp e (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)

/-! ## A class that is not reflexive -/
/-- Some predicative relation correlates α with a proper part of α. -/
@[reducible] def reflexive (α : V (Ty.pred1 .ind)) : QF V := ex fun ρ : V (Ty.pred2 .ind .ind) => ex fun γ : V (Ty.pred1 .ind) =>
  QF.and (QF.and (correlates ρ α γ) (.all fun x => imp (.app1 γ x) (.app1 α x))) (ex fun x => QF.and (.app1 α x) (.neg (.app1 γ x)))
/-- If α is not reflexive, and ρ correlates α with a part of α, that part is α. -/
theorem ref_of (α : V (Ty.pred1 .ind)) (ρ : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) (x : V .ind) :
    QThm S (imp (.neg (reflexive α)) (imp (QF.and (correlates ρ α γ) (.all fun x => imp (.app1 γ x) (.app1 α x))) (imp (.app1 α x) (.app1 γ x)))) :=
  have l (r p a g : QF V) : QThm S (imp (imp (QF.and p (QF.and a (.neg g))) r) (imp (.neg r) (imp p (imp a g)))) := byLogic% 2000
  have k : QThm S (imp (QF.and (QF.and (correlates ρ α γ) (.all fun x => imp (.app1 γ x) (.app1 α x))) (QF.and (.app1 α x) (.neg (.app1 γ x)))) (reflexive α)) :=
    qsyl (qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_24 (fun x => QF.and (.app1 α x) (.neg (.app1 γ x))) x)))
      (q10_24 (fun γ : V (Ty.pred1 .ind) => QF.and (QF.and (correlates ρ α γ) (.all fun x => imp (.app1 γ x) (.app1 α x))) (ex fun x => QF.and (.app1 α x) (.neg (.app1 γ x)))) γ))
      (q10_24 (fun ρ : V (Ty.pred2 .ind .ind) => ex fun γ : V (Ty.pred1 .ind) => QF.and (QF.and (correlates ρ α γ) (.all fun x => imp (.app1 γ x) (.app1 α x))) (ex fun x => QF.and (.app1 α x) (.neg (.app1 γ x)))) ρ)
  QThm.mp k (l _ _ _ _)
/-- If α is not reflexive, the relation R that is given correlates α with β itself: for R | T correlates α with a part of α, and so with α, and then nothing in β is without something that has R to it. R | T and its converse domain have an apparent variable for individuals. -/
theorem from_not_reflexive (hS : ForIndividuals S) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) :
    QThm S (imp (.neg (reflexive α)) (imp (crossed R T α β γ δ) (correlates R α β))) :=
  let P := through (fun x y => .app2 R x y) (fun y z : V .ind => QF.app2 T y z)
  have rep : Rep2 S P := rep2_ind hS (.neg (.all .ind (.neg (.neg (.or (.neg (.app2 (.var R) (.place (.s .z)) (.place .z))) (.neg (.app2 (.var T) (.place .z) (.place (.s (.s .z))))))))) ) rfl
  from_ex_imp rep fun ρ =>
  have rep' : Rep1 S fun z => ex fun x => .app2 ρ x z := rep1_ind hS (.neg (.all .ind (.neg (.app2 (.var ρ) (.place .z) (.place (.s .z)))))) rfl
  have main (ε : V (Ty.pred1 .ind)) : QThm S (imp (QF.and (QF.and (.neg (reflexive α)) (fiff2 P fun x y => .app2 ρ x y)) (QF.and (fiff (fun z => ex fun x => .app2 ρ x z) fun z => .app1 ε z) (crossed R T α β γ δ))) (correlates R α β)) :=
    let H := QF.and (QF.and (.neg (reflexive α)) (fiff2 P fun x y => .app2 ρ x y)) (QF.and (fiff (fun z => ex fun x => .app2 ρ x z) fun z => .app1 ε z) (crossed R T α β γ δ))
    have n : QThm S (imp H (.neg (reflexive α))) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
    have p : QThm S (imp H (fiff2 P fun x y => .app2 ρ x y)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have e : QThm S (imp H (fiff (fun z => ex fun x => .app2 ρ x z) fun z => .app1 ε z)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have h : QThm S (imp H (crossed R T α β γ δ)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have r : QThm S (imp H (correlates R α γ)) := qsyl h (crossed_R R T γ δ)
    have t : QThm S (imp H (correlates T β δ)) := qsyl h (crossed_T R T γ δ)
    have inv (x y y' : V .ind) : QThm S (imp H (imp (ident y y') (imp (.app2 R x y) (.app2 R x y')))) := qput (mono_rep (fun y => .app2 R x y) (rep1_built hS.low _ (.right R x (Nat.le_refl _))) y y')
    have inv' (z y y' : V .ind) : QThm S (imp H (imp (ident y y') (imp (.app2 T y z) (.app2 T y' z)))) := qput (mono_rep (fun y => .app2 T y z) (rep1_built hS.low _ (.left T z (Nat.le_refl _))) y y')
    have sw (p q r : QF V) : QThm S (imp (imp p (imp q r)) (imp q (imp p r))) := QL.t2_04 _ _ _
    have l1 : QThm S (imp H (.all fun x => .all fun x' => .all fun z => imp (P x z) (imp (P x' z) (ident x x')))) := q10_11_21 fun x => q10_11_21 fun x' => q10_11_21 fun z =>
      q10_11_21 (fun y => qsyl r (left_one R γ x x' y)) ▹ q10_11_21 (fun y => q10_11_21 fun y' => inv x' y' y) ▹ q10_11_21 (fun y => q10_11_21 fun y' => qsyl (qsyl t (left_one T δ y' y z)) (sw _ _ _)) ▹
        qput (th_left (fun x y => .app2 R x y) (fun y z => .app2 T y z) ident ident x x' z)
    have l2 : QThm S (imp H (.all fun x => .all fun z => .all fun z' => imp (P x z) (imp (P x z') (ident z z')))) := q10_11_21 fun x => q10_11_21 fun z => q10_11_21 fun z' =>
      q10_11_21 (fun y => qsyl t (right_one T δ y z z')) ▹ q10_11_21 (fun y => q10_11_21 fun y' => inv' z' y' y) ▹ q10_11_21 (fun y => q10_11_21 fun y' => qsyl (qsyl r (right_one R γ x y' y)) (sw _ _ _)) ▹
        qput (th_right (fun x y => .app2 R x y) (fun y z => .app2 T y z) ident ident x z z')
    have d (x : V .ind) : QThm S (imp (iff (.app1 α x) (ex fun y => .app2 R x y)) (imp (.all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun y => iff (.app1 β y) (ex fun z => .app2 T y z)) (iff (.app1 α x) (ex fun z => P x z))))) := byLogic% 20000
    have l3 : QThm S (imp H (.all fun x => iff (.app1 α x) (ex fun z => P x z))) := q10_11_21 fun x => q10_11_21 (fun y => qsyl t (domain_is T δ y)) ▹ q10_11_21 (fun y => qsyl h (into R T γ δ x y)) ▹ qsyl r (domain_is R γ x) ▹ qput (d x)
    have flip (z : V .ind) : QThm S (imp (iff (ex fun x => .app2 ρ x z) (.app1 ε z)) (iff (.app1 ε z) (ex fun x => .app2 ρ x z))) := qiffMp (QL.t4_21 _ _)
    have cor : QThm S (imp H (correlates ρ α ε)) := qcomp (qcomp (qcomp (l1 ▹ p ▹ qput (agree_left P (fun x y => .app2 ρ x y) ident)) (l2 ▹ p ▹ qput (agree_right P (fun x y => .app2 ρ x y) ident)))
      (l3 ▹ p ▹ qput (agree_dom P (fun x y => .app2 ρ x y) fun x => .app1 α x))) (q10_11_21 fun z => qsyl (qsyl e (q10_1 _ z)) (flip z))
    have s (z : V .ind) : QThm S (imp (fiff2 P fun x y => .app2 ρ x y) (imp (iff (ex fun x => .app2 ρ x z) (.app1 ε z)) (imp (.all fun y => imp (.app2 T y z) (.app1 α z)) (imp (.app1 ε z) (.app1 α z))))) := byLogic% 20000
    have sub : QThm S (imp H (.all fun z => imp (.app1 ε z) (.app1 α z))) := q10_11_21 fun z => q10_11_21 (fun y => qsyl h (onto R T γ δ z y)) ▹ qsyl e (q10_1 _ z) ▹ p ▹ qput (s z)
    have full (z : V .ind) : QThm S (imp H (imp (.app1 α z) (.app1 ε z))) := qcomp cor sub ▹ n ▹ qput (ref_of α ρ ε z)
    have o (y : V .ind) : QThm S (imp (fiff2 P fun x y => .app2 ρ x y) (imp (.all fun z => iff (ex fun x => .app2 ρ x z) (.app1 ε z)) (imp (.all fun z => imp (.app1 α z) (.app1 ε z)) (imp (.all fun z => imp (.app2 T y z) (.app1 α z))
        (imp (iff (.app1 β y) (ex fun z => .app2 T y z)) (imp (.all fun y' => .all fun z => imp (.app2 T y' z) (imp (.app2 T y z) (ident y' y))) (imp (.all fun u => .all fun y' => imp (ident y' y) (imp (.app2 R u y') (.app2 R u y)))
          (imp (.all fun x => imp (.app2 R x y) (.app1 β y)) (iff (.app1 β y) (ex fun x => .app2 R x y)))))))))) := byLogic% 40000
    qcomp (qsyl r (QL.t3_26 _ _)) (q10_11_21 fun y => q10_11_21 (fun x => qsyl h (into R T γ δ x y)) ▹ q10_11_21 (fun u => q10_11_21 fun y' => inv u y' y) ▹ q10_11_21 (fun y' => q10_11_21 fun z => qsyl t (left_one T δ y' y z)) ▹
      qsyl t (domain_is T δ y) ▹ q10_11_21 (fun z => qsyl h (onto R T γ δ z y)) ▹ q10_11_21 full ▹ e ▹ p ▹ qput (o y))
  have z (n p e c q : QF V) : QThm S (imp (imp (QF.and (QF.and n p) (QF.and e c)) q) (imp n (imp e (imp p (imp c q))))) := byLogic% 2000
  from_ex_imp rep' fun ε => QThm.mp (main ε) (z _ _ _ _ _)
/-- If some predicative relation correlates α with β, the suppositions of ✱73·88 hold, β being taken for γ and α for δ. -/
theorem from_correlation (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) : QThm S (imp (correlates R α β) (ex fun T : V (Ty.pred2 .ind .ind) => crossed R T α β β α)) :=
  from_ex_imp (rep2_built hS (fun y x => .app2 R x y) (.swap R)) fun T =>
    have l (p : V .ind → QF V) : QThm S (.all fun x => imp (p x) (p x)) := q10_11 fun _ => QL.t2_08 _
    have t : QThm S (imp (QF.and (correlates R α β) (fiff2 (fun y x => .app2 R x y) fun y x => .app2 T y x)) (correlates T β α)) := detach
      (qcomp (qcomp (qcomp (q10_11_21 fun y => q10_11_21 fun y' => q10_11_21 fun x => qsyl (QL.t3_26 _ _) (right_one R β x y y')) (q10_11_21 fun y => q10_11_21 fun x => q10_11_21 fun x' => qsyl (QL.t3_26 _ _) (left_one R β x x' y)))
        (q10_11_21 fun y => qsyl (QL.t3_26 _ _) (converse_is R β y))) (q10_11_21 fun x => qsyl (QL.t3_26 _ _) (domain_is R β x))) (qsyl (QL.t3_27 _ _) (agree_correlates (fun y x => .app2 R x y) T β α))
    QThm.mp (qsyl (qcomp (qcomp (qcomp (QL.t3_26 _ _) t) (qput (l fun x => .app1 β x))) (qput (l fun x => .app1 α x))) (q10_24 (fun T : V (Ty.pred2 .ind .ind) => crossed R T α β β α) T)) (QL.t3_3 _ _ _)
end

/-! ## Suppositions that are not enough. The structure is that of PM/WithoutRed/Rows.lean. -/
namespace Rows
variable {r : Reading}
/-- the relation to the next, confined to all but b₀; -/
def nextMost : den r (Ty.pred2 .ind .ind) := ⟨fun x y => (y : Pt) = next x ∧ (x : Pt) ≠ .b 0, fun _ => fun c => c ⟨1, fun p hp x x' y y' h h' => not_congr (not_congr (and_congr (by
  rw [h.2, h'.2]
  exact next_even h'.1) (not_b0 hp h)))⟩⟩
/-- its converse domain, all but a₀, b₀ and b₁ -/
def laterMost : den r (Ty.pred1 .ind) := ⟨fun x => ht x ≠ 0 ∧ (x : Pt) ≠ .b 1, fun _ c => c ⟨2, fun p hp x _ h => not_congr (not_congr (and_congr
  (not_congr (iff_of_eq (congrArg (· = 0) ((congrArg ht h.2).trans (ht_cut p x)).symm))) (not_congr (moved_eq (d := .b 1) hp h))))⟩⟩
theorem corr_nextMost : PStruct.Corr (M := struct r) nextMost most laterMost where
  left := fun _ _ _ h h' c => h fun h => h' fun h' => c (next_inj (h.1.symm.trans h'.1))
  right := fun _ _ _ h h' c => h fun h => h' fun h' => c (h.1.trans h'.1.symm)
  dom := fun x => ⟨fun h c => h fun h => c ⟨next x, fun c => c ⟨rfl, h⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun h => c h.2⟩
  cdom := fun y => ⟨fun h c => h fun h => have ⟨x, e⟩ := before y h.1; c ⟨x, fun c => c ⟨e, fun k => h.2 (e.trans (congrArg next k))⟩⟩,
    fun h c => h fun ⟨x, h⟩ => h fun h => c ⟨fun e => (nomatch (ht_next x).symm.trans ((congrArg ht h.1).symm.trans e)), fun e => h.2 (next_inj (h.1.symm.trans e))⟩⟩
/-- No predicative relation correlates all but b₀ with all but a₀ and b₀. -/
theorem no_later (ρ : den r (Ty.pred2 .ind .ind)) : ¬ PStruct.Corr (M := struct r) ρ most later := fun h => by
  refine not_correlates' (T := fun x y : Pt => PStruct.Rel (M := struct r) ρ x (next y)) (fun c => even_rel ρ fun ⟨n, k⟩ => c ⟨n + 1, fun p hp x y hx hy => ?_⟩) ⟨fun x x' y t t' => h.left x x' (next y) t t',
    fun x y y' t t' c => h.right x _ _ t t' fun e => c (next_inj e), fun x => ⟨fun m c => (h.dom x).mp m fun ⟨y, t⟩ => (h.cdom y).mpr (fun c => c ⟨x, t⟩) fun ny => have ⟨z, e⟩ := before y ny; c ⟨z, e ▸ t⟩,
      fun m => (h.dom x).mpr fun c => m fun ⟨y, t⟩ => c ⟨next y, t⟩⟩,
    fun y => ⟨fun _ => (h.cdom (next y)).mp fun c => c fun e => (nomatch (ht_next y).symm.trans e), fun _ c => c trivial⟩⟩
  have hx' : Clear n (p + 1) x := hx.imp Nat.lt_succ_of_lt fun h => Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc p 1 n).trans (congrArg (p + ·) (Nat.add_comm 1 n)))) h
  have hy' : Clear n (p + 1) (next y) := by
    unfold Clear
    rw [ht_next]
    exact hy.imp Nat.succ_lt_succ fun h => Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.succ_add p n)) h) |> Nat.le_trans (Nat.le_succ _)
  have ex : cut (p + 1) x = cut p x := hx.elim (fun h => (cut_lt (Nat.lt_succ_of_lt h)).trans (cut_lt h).symm) fun h =>
    have h1 : p + 1 ≤ ht x := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 n) p) h
    (cut_ge h1).trans (cut_ge (Nat.le_of_succ_le h1)).symm
  have ey : cut (p + 1) (next y) = next (cut p y) := hy.elim (fun h => (cut_lt ((ht_next y).symm ▸ Nat.succ_lt_succ h)).trans (congrArg next (cut_lt h).symm)) fun h =>
    have h1 : p ≤ ht y := Nat.le_trans (Nat.le_add_right _ _) h
    (cut_ge ((ht_next y).symm ▸ Nat.succ_le_succ h1)).trans ((next_other y).symm.trans (congrArg next (cut_ge h1).symm))
  have := k (p + 1) (Nat.le_trans (Nat.le_succ n) (Nat.le_succ_of_le hp)) x (next y) hx' hy'
  rw [ex, ey] at this
  exact this
theorem holds_reflexive {α γ : den r (Ty.pred1 .ind)} {ρ : den r (Ty.pred2 .ind .ind)} (h : PStruct.Corr (M := struct r) ρ α γ) (s : ∀ x, holds (.app1 γ x) → holds (.app1 α x)) (x : Pt)
    (hx : holds (r := r) (.app1 α x)) (nx : ¬ holds (r := r) (.app1 γ x)) : holds (r := r) (reflexive α) :=
  (struct r).holds_ex.mpr fun c => c ⟨ρ, (struct r).holds_ex.mpr fun c => c ⟨γ, (struct r).holds_and.mpr ⟨(struct r).holds_and.mpr ⟨(PStruct.holds_correlates signs.ident _ _ _).mpr h,
    fun x => (struct r).holds_imp.mpr (s x)⟩, (struct r).holds_ex.mpr fun c => c ⟨x, (struct r).holds_and.mpr ⟨hx, nx⟩⟩⟩⟩⟩
end Rows
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V))
include hS
/-- ✱73·88 written out is not a theorem with the further suppositions that α is a part of β, and that both are reflexive. -/
theorem fails_included : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)),
    QThm (Sf V) (imp (.all fun x => imp (.app1 α x) (.app1 β x)) (imp (reflexive α) (imp (reflexive β) (written_73_88 R T α β γ δ)))) := fun h => by
  have k := PStruct.holds_correlates (M := Rows.struct r) Rows.signs.ident
  have im {p q : QF (Rows.den r)} : Rows.holds (imp p q) ↔ (Rows.holds p → Rows.holds q) := (Rows.struct r).holds_imp
  have t := im.mp (im.mp (im.mp (Rows.sound (hS _) (h (Rows.den r) Rows.sameRel Rows.nextRel Rows.most Rows.all Rows.most Rows.later)) fun x => im.mpr fun _ => Rows.mem_all x)
    (Rows.holds_reflexive Rows.corr_nextMost (fun x h c => h fun h => c fun e => h.1 (congrArg Rows.ht e)) (.a 0) (fun c => c nofun) fun h => h fun h => h.1 rfl))
    (Rows.holds_reflexive Rows.corr_next (fun x _ => Rows.mem_all x) (.a 0) (Rows.mem_all _) fun h => h fun h => h rfl)
  exact (Rows.struct r).holds_ex.mp (im.mp t ((Rows.struct r).holds_and.mpr ⟨(Rows.struct r).holds_and.mpr ⟨(Rows.struct r).holds_and.mpr ⟨(k _ _ _).mpr Rows.corr_same, (k _ _ _).mpr Rows.corr_next⟩,
    fun x => im.mpr fun _ => Rows.mem_all x⟩, fun x => im.mpr (Rows.later_most x)⟩)) fun ⟨U, h⟩ => Rows.no_correlation' U ((k _ _ _).mp h)
/-- R ∈ 1 → 1 . ᗡ‘R ⊂ β . β ⊂ D‘R . ⊃ . β sm ᗡ‘R, the first part of ✱73·85, written out, is not a theorem, -/
theorem fails_73_85_left : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (α β γ : V (Ty.pred1 .ind)),
    QThm (Sf V) (imp (QF.and (QF.and (correlates R α γ) (.all fun x => imp (.app1 γ x) (.app1 β x))) (.all fun x => imp (.app1 β x) (.app1 α x))) (ex fun U => correlates U β γ)) := fun h => by
  have k := PStruct.holds_correlates (M := Rows.struct r) Rows.signs.ident
  exact (Rows.struct r).holds_ex.mp ((Rows.struct r).holds_imp.mp (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.all Rows.most Rows.later)) ((Rows.struct r).holds_and.mpr ⟨(Rows.struct r).holds_and.mpr ⟨(k _ _ _).mpr Rows.corr_next,
    fun x => (Rows.struct r).holds_imp.mpr (Rows.later_most x)⟩, fun x => (Rows.struct r).holds_imp.mpr fun _ => Rows.mem_all x⟩)) fun ⟨U, h⟩ => Rows.no_later U ((k _ _ _).mp h)
/-- nor the second, that β sm D‘R. -/
theorem fails_73_85_right : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (α β γ : V (Ty.pred1 .ind)),
    QThm (Sf V) (imp (QF.and (QF.and (correlates R α γ) (.all fun x => imp (.app1 γ x) (.app1 β x))) (.all fun x => imp (.app1 β x) (.app1 α x))) (ex fun U => correlates U β α)) := fun h => by
  have k := PStruct.holds_correlates (M := Rows.struct r) Rows.signs.ident
  exact (Rows.struct r).holds_ex.mp ((Rows.struct r).holds_imp.mp (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.all Rows.most Rows.later)) ((Rows.struct r).holds_and.mpr ⟨(Rows.struct r).holds_and.mpr ⟨(k _ _ _).mpr Rows.corr_next,
    fun x => (Rows.struct r).holds_imp.mpr (Rows.later_most x)⟩, fun x => (Rows.struct r).holds_imp.mpr fun _ => Rows.mem_all x⟩)) fun ⟨U, h⟩ => Rows.no_correlation' U ((k _ _ _).mp h)
end
end WithoutRed
end PM
