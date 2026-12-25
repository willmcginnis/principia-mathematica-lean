import PM.WithoutRed.TwoSteps.Exact
import PM.WithoutRed.OneStep.Limits
/-!
  How the sums are linked with the relative products of PM/WithoutRed/OneStep/Statement.lean.

  - `LAt a` gives the sum of every class of relations between members of a, the class being applied to the functions themselves (`sumAt_of_lAt`). For individuals
    that is `HU` (`hu_of_raw`, `raw_of_hu`: with individuals for arguments it is the same whether λ is applied to the functions or, by ✱21·01, to
    the relations). For relations between individuals it gives `HB` (`hb_of_raw`). `HB` does not give back `LAt` for relations: `sums_not_lb`, PM/WithoutRed/TwoSteps/Tags.lean.
  - `LBh`: P | Q is given, for P a relation of relations of individuals to relations between these, and Q back, in PM's signs. It is equivalent to `HB`
    (`lbh_of_hb`, `hb_of_lbh`).
-/
namespace PM
namespace WithoutRed
open QF
/-- the sum of a class of relations is given, the class being applied to functions -/
@[reducible] def RU (V : Ty → Type) : QF V := sumAt .ind .ind
@[reducible] def RB (V : Ty → Type) : QF V := sumAt (Rl .ind) (Rl .ind)
/-- P | Q is given (✱34·01), P and Q being letters for predicative relations between relations of individuals and relations between these -/
@[reducible] def LBh (V : Ty → Type) : QF V :=
  .all fun P : V (Ty.pred2 (Rl .ind) (Rl (Rl .ind))) => .all fun Q : V (Ty.pred2 (Rl (Rl .ind)) (Rl .ind)) =>
    QF.symGiven (k := .rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind)))
      (QF.symRProd (l := .rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind))) (Arg.app (.rel _ _) P) (Arg.app (.rel _ _) Q))
namespace Sem
/-- what `LBh` comes to -/
@[reducible] def prodB (M : PStruct) : Prop := ∀ (P : M.den (Ty.pred2 (Rl .ind) (Rl (Rl .ind)))) (Q : M.den (Ty.pred2 (Rl (Rl .ind)) (Rl .ind))),
  ∃ z : M.den (Rl (Rl .ind)), ∀ u v : M.den (Rl .ind), Ho kL kL z u v ↔ ∃ N : M.den (Rl (Rl .ind)), Ho kL kM P u N ∧ Ho kM kL Q N v
end Sem
variable {V : Ty → Type} {S : Sys V}
/-- `⊢ : LAt a . ⊃ : (∃f) : (∃R) . λ!R . R!(x, y) . ≡ₓ,ᵧ . f!(x, y)`, for all λ -/
theorem sumAt_of_lAt (hS : Presupposes .presupposed S) (a : Ty) : QThm S (imp (LAt a) (sumAt a a)) :=
  have o : (Ty.fn1 (Rl a) 0).ord ≤ a.ord + 2 := Nat.le_of_eq (congrArg (· + 1) (rl_ord a))
  Under.one fun l => .all fun lam => Under.mp (.lift (fm_two hS (.ex .rel (.and (.app1 lam (.rel .z) o (.inr rfl)) (.rl .z (.el (.s .z)) (.el (.s (.s .z)))))))) l
end WithoutRed
end PM
open PM PM.WithoutRed PM.WithoutRed.Sem
yields hu_of_raw : | RU ⊢ HU at sumU by (
  intro lam
  obtain ⟨l, hl⟩ := rawRels% fun R => Sem.In kL lam R
  obtain ⟨z, hz⟩ := h1 l
  exact ⟨z, fun u v => (hz u v).symm.trans (exists_congr fun R => and_congr (hl R) Iff.rfl)⟩)
yields raw_of_hu : | HU ⊢ RU at RU by (
  intro lam
  obtain ⟨z, hz⟩ := h1 lam
  refine Read.ex.mpr ⟨z, fun u v => Read.iff.mpr ((Read.ex.trans ?_).trans ((hz u v).symm.trans Read.app2.symm))⟩
  exact ⟨fun ⟨R, k⟩ => have ⟨a, b⟩ := Read.and.mp k; ⟨R, in_of_ap (Read.app1.mp a), Read.app2.mp b⟩,
    fun ⟨R, a, b⟩ => have ⟨T, s, a⟩ := ap_of_in a; ⟨T, Read.and.mpr ⟨Read.app1.mpr a, Read.app2.mpr ((s u v).1 b)⟩⟩⟩)
yields hb_of_raw : | RB ⊢ HB at sumB by (
  intro lam
  obtain ⟨l, hl⟩ := rawRelsRels% fun N => ∃ N', Sem.In kM lam N' ∧ ∀ u v, (PM.WithoutRed.ofLetters V ap1 ap2).ap2 N u v ↔ Sem.Ho kL kL N' u v
  obtain ⟨z, hz⟩ := h1 l
  have hz' (u v) : (PM.WithoutRed.ofLetters V ap1 ap2).ap2 z u v ↔ ∃ c, Sem.In kM lam c ∧ Sem.Ho kL kL c u v :=
    (hz u v).symm.trans ⟨fun ⟨N, a, b⟩ => have ⟨N', c, d⟩ := (hl N).1 a; ⟨N', c, (d u v).1 b⟩,
      fun ⟨N', c, d⟩ => have ⟨N, hN⟩ := rawRelRel% fun u v => Sem.Ho kL kL N' u v; ⟨N, (hl N).2 ⟨N', c, hN⟩, (hN u v).2 d⟩⟩
  have r (u u' v v') (e : Same kL u u') (f : Same kL v v') : (∃ c, Sem.In kM lam c ∧ Sem.Ho kL kL c u v) ↔ ∃ c, Sem.In kM lam c ∧ Sem.Ho kL kL c u' v' :=
    exists_congr fun c => and_congr Iff.rfl ((ho_l ‹Good _› (k := kL) (l := kL) trivial c v e).trans (ho_r ‹Good _› (k := kL) (l := kL) trivial c u' f))
  exact ⟨z, fun u v => ⟨fun k => have ⟨u', e, v', f, k⟩ := k; (r _ _ _ _ e f).2 ((hz' u' v').1 k), fun k => ho_of_ap ((hz' u v).2 k)⟩⟩)
/-! λ is the class of the N, each of one pair (R, T) alone, such that R (P | Q) T. -/
yields lbh_of_hb : | HB ⊢ LBh at prodB by (
  intro P Q
  obtain ⟨lam, hl⟩ := relsRels% fun N => ∃ R T : Relᵢ, (∃ K, Sem.Ho kL kM P R K ∧ Sem.Ho kM kL Q K T) ∧
    ∀ u v : Relᵢ, Sem.Ho kL kL N u v ↔ ((∀ a b, u⟪a, b⟫ᵢ ↔ R⟪a, b⟫ᵢ) ∧ ∀ a b, v⟪a, b⟫ᵢ ↔ T⟪a, b⟫ᵢ)
  obtain ⟨z, hz⟩ := h1 lam
  refine ⟨z, fun u v => (hz u v).trans ⟨fun ⟨N, a, b⟩ => ?_, fun k => ?_⟩⟩
  · obtain ⟨R, T, ⟨K, p, q⟩, h⟩ := (hl N).1 a
    have ⟨e, f⟩ := (h u v).1 b
    exact ⟨K, (ho_l ‹Good _› (k := kL) (l := kM) trivial P K e).2 p, (ho_r ‹Good _› (k := kM) (l := kL) trivial Q K f).2 q⟩
  · obtain ⟨N, hN⟩ := relRel% fun a b => (∀ c d, a⟪c, d⟫ᵢ ↔ u⟪c, d⟫ᵢ) ∧ ∀ c d, b⟪c, d⟫ᵢ ↔ v⟪c, d⟫ᵢ
    exact ⟨N, (hl N).2 ⟨u, v, k, hN⟩, (hN u v).2 ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩)
/-! P is the relation of R to a relation K of one pair, R its first term, K being contained in a member of λ; Q that of K to its second term. -/
yields hb_of_lbh : | LBh ⊢ HB at sumB by (
  intro lam
  obtain ⟨P, hP⟩ := relPair% fun R K => (∃ N, Sem.In kM lam N ∧ ∀ u v : Relᵢ, Sem.Ho kL kL K u v → Sem.Ho kL kL N u v) ∧
    ∃ T : Relᵢ, ∀ u v : Relᵢ, Sem.Ho kL kL K u v ↔ ((∀ a b, u⟪a, b⟫ᵢ ↔ R⟪a, b⟫ᵢ) ∧ ∀ a b, v⟪a, b⟫ᵢ ↔ T⟪a, b⟫ᵢ)
  obtain ⟨Q, hQ⟩ := pairRel% fun K T => ∃ R : Relᵢ, Sem.Ho kL kL K R T
  obtain ⟨z, hz⟩ := h1 P Q
  refine ⟨z, fun u v => (hz u v).trans ⟨fun ⟨K, a, b⟩ => ?_, fun ⟨N, a, b⟩ => ?_⟩⟩
  · obtain ⟨⟨N, hN, i⟩, T, hT⟩ := (hP u K).1 a
    obtain ⟨R, k⟩ := (hQ K v).1 b
    exact ⟨N, hN, i u v ((hT u v).2 ⟨fun _ _ => Iff.rfl, ((hT R v).1 k).2⟩)⟩
  · obtain ⟨K, hK⟩ := relRel% fun a b => (∀ c d, a⟪c, d⟫ᵢ ↔ u⟪c, d⟫ᵢ) ∧ ∀ c d, b⟪c, d⟫ᵢ ↔ v⟪c, d⟫ᵢ
    have l : Sem.Ho kL kL K u v := (hK u v).2 ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    refine ⟨K, (hP u K).2 ⟨⟨N, a, fun c d k => ?_⟩, v, hK⟩, (hQ K v).2 ⟨u, l⟩⟩
    have ⟨e, f⟩ := (hK c d).1 k
    exact (ho_l ‹Good _› (k := kL) (l := kL) trivial N d e).2 ((ho_r ‹Good _› (k := kL) (l := kL) trivial N u f).2 b))
