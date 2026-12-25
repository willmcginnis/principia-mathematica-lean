import PM.WithoutRed.Principles
/-!
  What the plain statements of PM/WithoutRed/Principles.lean give in a structure where the third reading holds; PM/WithoutRed/OneProduct.lean turns these proofs into derivations. From one relative product: that identity
  between individuals is predicative (`idt_of_product`: x differs from y if and only if some relation has x to itself and not y to itself), and that every class of classes has a sum (`sums_of_product`: through
  the relations of a member's members to everything). And `sums_of_units`: where unit classes are given, from the sums of mutually exclusive classes, all sums.
-/
namespace PM
namespace WithoutRed
open QF
set_option pm.readTables true
namespace Sem
variable {M : PStruct}
/-- x differs from y if and only if some relation has x to itself and not y to itself. -/
theorem idt_of_product (g : Good M) (h : M.holds (LU (V := M.den))) : Idt M := by
  have h := product_iff.mp h
  obtain ⟨P, hP⟩ := Read.ex.mp (g.c2 (a := .ind) (b := Ty.pred2 .ind .ind) (.app2 (.place (.s .z)) (.place .z) (.place .z)) rfl)
  obtain ⟨Q, hQ⟩ := Read.ex.mp (g.c2 (a := Ty.pred2 .ind .ind) (b := .ind) (.neg (.app2 (.place .z) (.place (.s .z)) (.place (.s .z)))) rfl)
  have hP (x S) : M.ap2 P x S ↔ S⟪x, x⟫ := (Read.app2.symm.trans (Read.iff.mp (hP x S)).symm).trans Read.app2
  have hQ (S y) : M.ap2 Q S y ↔ ¬ S⟪y, y⟫ := (Read.app2.symm.trans (Read.iff.mp (hQ S y)).symm).trans (not_congr Read.app2)
  obtain ⟨f, hf⟩ := h P Q
  obtain ⟨i, hi⟩ := Read.ex.mp (g.c2 (a := .ind) (b := .ind) (.neg (.app2 (.var f) (.place .z) (.place (.s .z)))) rfl)
  refine ⟨i, fun x y => ((Read.app2.symm.trans (Read.iff.mp (hi x y)).symm).trans (not_congr Read.app2)).trans ((not_congr (hf x y)).symm.trans ⟨fun n φ => Read.imp.mpr fun a => ?_, fun s ⟨S, a, b⟩ => ?_⟩)⟩
  · refine Read.app1.mpr (Classical.byContradiction fun b => n ?_)
    obtain ⟨S, hS⟩ := Read.ex.mp (g.c2 (a := .ind) (b := .ind) (.app1 (.var φ) (.place .z)) rfl)
    have hS (u v) : S⟪u, v⟫ ↔ M.ap1 φ u := (Read.app2.symm.trans (Read.iff.mp (hS u v)).symm).trans Read.app1
    exact ⟨S, (hP x S).mpr ((hS x x).mpr (Read.app1.mp a)), (hQ S y).mpr fun c => b ((hS y y).mp c)⟩
  · exact (hQ S y).mp b (ho_subl g y S s (ho_subr g x S s ((hP x S).mp a)))
/-- x is a member of some member c of κ if and only if some relation c ↑ V has x to itself, c being a member of κ. -/
theorem sums_of_product (g : Good M) (h : M.holds (LU (V := M.den))) : ∀ κ : M.den (Ty.pred1 (Ty.pred1 .ind)), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c := by
  have h := product_iff.mp h
  intro κ
  have co := fun c : M.den (Ty.pred1 .ind) => rel% fun u _ => u ε c
  obtain ⟨μ, hμ⟩ := rels% fun X => ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ ∀ u v, X⟪u, v⟫ ↔ u ε c
  obtain ⟨P, hP⟩ := Read.ex.mp (g.c2 (a := .ind) (b := Ty.pred2 .ind .ind) (.app2 (.place (.s .z)) (.place .z) (.place .z)) rfl)
  obtain ⟨Q, hQ⟩ := Read.ex.mp (g.c2 (a := Ty.pred2 .ind .ind) (b := .ind) (.app1 (.var μ) (.place .z)) rfl)
  have hP (x S) : M.ap2 P x S ↔ S⟪x, x⟫ := (Read.app2.symm.trans (Read.iff.mp (hP x S)).symm).trans Read.app2
  have hQ (S y) : M.ap2 Q S y ↔ M.ap1 μ S := (Read.app2.symm.trans (Read.iff.mp (hQ S y)).symm).trans Read.app1
  obtain ⟨f, hf⟩ := h P Q
  obtain ⟨z, hz⟩ := class% fun u => f⟪u, u⟫
  refine ⟨z, fun u => (hz u).trans ((hf u u).symm.trans ⟨fun ⟨S, a, b⟩ => ?_, fun ⟨c, k, a⟩ => ?_⟩)⟩
  · have ⟨c, k, e⟩ := (hμ S).mp (in_of_ap (k := .rel (.ind .ind) (.ind .ind)) ((hQ S u).mp b))
    exact ⟨c, k, (e u u).mp ((hP u S).mp a)⟩
  · have ⟨S, e⟩ := co c
    have ⟨S', s, b⟩ := (hμ S).mpr ⟨c, k, e⟩
    exact ⟨S', (hP u S').mpr ((s u u).mp ((e u u).mpr a)), (hQ S' u).mpr b⟩
theorem sums_of_units (g : Good M) (i : Idt M) (h : ∀ κ : M.den (Ty.pred1 (Ty.pred1 .ind)),
    (∀ c d : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c → In (.cls (.ind .ind)) κ d → (∃ u : M.den .ind, u ε c ∧ u ε d) → ∀ u : M.den .ind, u ε c ↔ u ε d) →
      ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c) :
    ∀ κ : M.den (Ty.pred1 (Ty.pred1 .ind)), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c := by
  intro κ
  obtain ⟨i, hi⟩ := i
  obtain ⟨μ, hμ⟩ := fam% fun c => ∃ x : M.den .ind, (∃ d : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ d ∧ x ε d) ∧ ∀ u : M.den .ind, u ε c ↔ u ≈ x
  have un := fun x : M.den .ind => class% fun u => u ≈ x
  have sy := @symm _ g
  have tr := @id_trans M (Ty.ind)
  have mem := @in_sub _ g
  obtain ⟨z, hz⟩ := h μ fun c d hc hd ⟨u, a, b⟩ => by
    obtain ⟨x, _, e⟩ := (hμ c).1 hc
    obtain ⟨y, _, e'⟩ := (hμ d).1 hd
    have q : x ≈ y := tr (sy ((e u).1 a)) ((e' u).1 b)
    exact fun v => (e v).trans (Iff.trans ⟨fun k => tr k q, fun k => tr k (sy q)⟩ (e' v).symm)
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, k, a⟩ => have ⟨x, ⟨d, l, b⟩, e⟩ := (hμ c).1 k; ⟨d, l, mem d (sy ((e u).1 a)) b⟩, fun ⟨d, l, b⟩ => have ⟨c, e⟩ := un u; ⟨c, (hμ c).2 ⟨u, ⟨d, l, b⟩, e⟩, (e u).2 (id_refl u)⟩⟩⟩
end Sem
end WithoutRed
end PM
