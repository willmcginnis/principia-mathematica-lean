import PM.WithoutRed.FarRelations
/-!
  ✱41·32, ✱41·33 and ✱42·21 are no theorems when comprehension is granted for matrices only, whatever functions of individuals are granted
  (docs/REDUCIBILITY_MAP_RELATIONS.md).

  For the first two the relations of m to m alone are far out, as for ✱43 (PM/WithoutRed/FarRelations.lean). Each is its own converse, and so Cnv is not given; then
  Cnv‘‘ṗ‘‘κ is Λ. But the relation of Cnv‘‘λ to λ is given: it is that of Λ to every λ. If κ is the class of all classes of relations, Cnv‘‘‘κ has the member Λ, and
  ṗ‘Λ is the universal relation and ṡ‘Λ the null relation.

  For ✱42·21 the null class of relations and the classes of the relation of m to m alone are far out. The relation C between classes of relations and relations between
  relations is then not given, for C‘Λ is Λ, and with it there is no C‘ṡ‘C‘P.
-/
namespace PM
namespace WithoutRed
open QF
open PStruct (Given Lacks given_app rel_of_given mem_of_given)
open Arg (Sym)
namespace Far
/-! ## Cnv, ṗ and ṡ where the relations of m to m alone are far out -/
theorem lacks_cnv : Lacks (M := struct W) (.rel L L) 𝐂𝐧𝐯ₖ := lacks_id (f := fun q x y => q y x) (fun P Q =>
  ⟨fun h x y => (Eqv.of_nn (((vals_app P).rel fitW (num x) (num y)).symm.trans (((struct W).holds_iff.mp (h (num x) (num y))).trans ((vals_app Q).rel fitW (num y) (num x))))).symm,
   fun h x y => (struct W).holds_iff.mpr (((vals_app P).rel fitW x y).trans ((h x.1 y.1).nn.symm.trans ((vals_app Q).rel fitW y x).symm))⟩) fun _ _ _ => Eqv.of ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
/-- the class of all classes of relations -/
abbrev allC : den W (Arg.cls (.cls L)).ty := ⟨fun _ => True, fun _ => .const True⟩
abbrev noC : den W (Arg.cls L).ty := ⟨fun _ => False, fun _ => .const False⟩
def Empty1 (α : Full (Arg.cls L).ty) : Prop := ∀ T : den W L.ty, ¬ α T.1
theorem empty_same {α α' : den W (Arg.cls L).ty} (h : Same α α') : Eqv (Empty1 α.1) (Empty1 α'.1) := Eqv.of (forall_congr' fun T => h T)
theorem empty_stable {α : Full (Arg.cls L).ty} (h : ¬¬ Empty1 α) : Empty1 α := fun T a => h fun h => h T a
theorem empty_iff (α : den W (Arg.cls L).ty) : Empty1 α.1 ↔ ∀ T, ¬ holds (Arg.app (.cls L) α (Arg.app L T)) := forall_congr' fun T =>
  ⟨fun h k => (val1 (k := L) α T).mp k h, fun h k => h ((val1 (k := L) α T).mpr fun n => n k)⟩
/-- α = Cnv‘‘λ says that α has no members. -/
theorem cnv_eps (α β : den W (Arg.cls L).ty) : holds (Arg.app (.cls L) α =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ Arg.app (.cls L) β) ↔ Empty1 α.1 :=
  have no (T : den W L.ty) : ¬ holds ((𝐂𝐧𝐯ₖ ʻʻₖ Arg.app (.cls L) β) (Arg.app L T)) := fun c => (struct W).holds_ex.mp c fun ⟨_, c⟩ => lacks_cnv.no_rel ((struct W).holds_and.mp c).2
  ⟨fun h => (empty_iff α).mpr fun T a => no T ((eq_at1 fitW h T).mp a),
   fun h => (eq_far fitW).mpr fun c => c ⟨α, given_app (.cls L) α, given1.mpr fun T => ⟨fun k => (no T k).elim, fun k => (k (h T)).elim⟩⟩⟩
theorem eps_cnv_given : ¬¬ ∃ ρ, Given (M := struct W) (.rel (.cls L) (.cls L)) (symEps 𝐂𝐧𝐯ₖ) ρ := there2.mpr fun c =>
  c ((still (a := (Arg.cls L).ty) (b := (Arg.cls L).ty) (g := fun α _ => Empty1 α.1) (fun _ _ h => h) (fun _ _ h => h) fun h _ => empty_same h).congr fun α β => Eqv.of (cnv_eps α β).symm)
/-- Λ is a member of Cnv‘‘‘κ. -/
theorem mem_cnvs : holds (Arg.app (.cls L) noC ∈ₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls L)) allC) := (struct W).stable _ fun c => eps_cnv_given fun ⟨_, g⟩ =>
  have b (α : den W (Arg.cls L).ty) : holds ((𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls L)) allC) (Arg.app (.cls L) α)) ↔ ¬¬ Empty1 α.1 := (struct W).holds_ex.trans
    ⟨fun h c => h fun ⟨β, h⟩ => c ((cnv_eps α β).mp ((rel_of_given g (given_app _ _) (given_app _ _)).mp ((struct W).holds_and.mp h).2)),
     fun h c => c ⟨noC, (struct W).holds_and.mpr ⟨(mem1 (k := .cls L) allC noC).mpr fun n => n trivial, (rel_of_given g (given_app _ _) (given_app _ _)).mpr ((cnv_eps α noC).mpr (empty_stable h))⟩⟩⟩
  c ((mem_of_given (given1.mpr b : Given (M := struct W) (.cls (.cls L)) _ ⟨Empty1, fun _ => ⟨fun h => empty_same h, fun c => c ⟨0, fun _ _ h => h.elim⟩⟩⟩) (given_app (.cls L) noC)).mpr ((b noC).mpr fun c => c fun _ h => h))
/-- ṗ‘α and ṡ‘α, for a class α of relations -/
def prodV (α : Full (Arg.cls L).ty) : Nat → Nat → Prop := fun x y => ∀ T : den W L.ty, ¬¬ α T.1 → ¬¬ T.1 x y
def sumV (α : Full (Arg.cls L).ty) : Nat → Nat → Prop := fun x y => ∃ T : den W L.ty, ¬¬ α T.1 ∧ ¬¬ T.1 x y
theorem vals_prod (α : den W (Arg.cls L).ty) : Vals (ṗʻArg.app (.cls L) α) (prodV α.1) := fun x y =>
  (forall_congr' fun T => (struct W).holds_imp.trans (imp_congr (mem1 (k := L) α T) ((vals_app T).rel fitW x y))).trans ⟨fun h c => c h, fun h T a c => h fun h => h T a c⟩
theorem vals_sum (α : den W (Arg.cls L).ty) : Vals (ṡʻArg.app (.cls L) α) (sumV α.1) := fun x y =>
  (struct W).holds_ex.trans (not_congr (not_congr (exists_congr fun T => (struct W).holds_and.trans (and_congr (mem1 (k := L) α T) ((vals_app T).rel fitW x y)))))
theorem prod_same {α α' : den W (Arg.cls L).ty} (h : Same α α') : Is2 (prodV α.1) (prodV α'.1) := fun _ _ => Eqv.of (forall_congr' fun T => imp_congr (h T).nn Iff.rfl)
theorem sum_same {α α' : den W (Arg.cls L).ty} (h : Same α α') : Is2 (sumV α.1) (sumV α'.1) := fun _ _ => Eqv.of (exists_congr fun T => and_congr (h T).nn Iff.rfl)
/-- The relation of f(α) to α is given for an f that regards the members of α alone. -/
theorem given_of {A : Sym (den W) (.rel L (.cls L))} {f : Full (Arg.cls L).ty → Nat → Nat → Prop} (h : ∀ P α, holds (A (Arg.app L P) (Arg.app (.cls L) α)) ↔ Is2 P.1 (f α.1))
    (e : ∀ {α α' : den W (Arg.cls L).ty}, Same α α' → Is2 (f α.1) (f α'.1)) : ¬¬ ∃ ρ, Given (M := struct W) (.rel L (.cls L)) A ρ := there2.mpr fun c => c
  ((show Local2 (Same (F := W)) (Beyond (a := L.ty)) (Same (F := W)) (Beyond (a := (Arg.cls L).ty)) fun P α => Is2 P.1 (f α.1) from
    ⟨fun p a => Eqv.of ⟨fun k => (Is2.of_same p).symm.trans (k.trans (e a)), fun k => (Is2.of_same p).trans (k.trans (e a).symm)⟩,
     fun α => W_once (P := fun p => Is2 p (f α.1)) fun _ _ k k' => pair_inj (k.trans k'.symm), fun _ c => c ⟨0, fun _ _ h => h.elim⟩, fun c => c ⟨0, fun _ _ _ _ _ _ h => h.elim⟩⟩).congr fun P α => Eqv.of (h P α).symm)
theorem prod_given : ¬¬ ∃ ρ, Given (M := struct W) (.rel L (.cls L)) 𝐩̇ₖ ρ := given_of (fun P α => eq_vals2 fitW (vals_app P) (vals_prod α)) prod_same
theorem sum_given : ¬¬ ∃ ρ, Given (M := struct W) (.rel L (.cls L)) 𝐬̇ₖ ρ := given_of (fun P α => eq_vals2 fitW (vals_app P) (vals_sum α)) sum_same
/-- What such a relation assigns to Λ is a member of its image of Cnv‘‘‘κ, but Cnv‘‘ of anything has no members. -/
theorem image_differs {A : Sym (den W) (.rel L (.cls L))} (g : ¬¬ ∃ ρ, Given (M := struct W) (.rel L (.cls L)) A ρ) (P : den W L.ty) (h : holds (A (Arg.app L P) (Arg.app (.cls L) noC))) {Y : Sym (den W) (.cls L)}
    (t : holds (𝐂𝐧𝐯ₖ ʻʻₖ Y =ₖ A ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls L)) allC)) : False := g fun ⟨_, g⟩ =>
  (struct W).holds_ex.mp ((eq_at1 fitW t P).mpr ((struct W).holds_ex.mpr fun c => c ⟨noC, (struct W).holds_and.mpr ⟨mem_cnvs, (rel_of_given g (given_app _ _) (given_app _ _)).mpr h⟩⟩))
    fun ⟨_, c⟩ => lacks_cnv.no_rel ((struct W).holds_and.mp c).2

/-! ## Classes of relations far out -/
/-- the null class of relations, and the class of the relation of m to m alone, m ≥ n -/
def G : Out := out nil nil (Tail (· = fun _ => False) fun m T => Is2 T (pair m m))
theorem fitG : Fit G := out_fit nil_down nil_down (tail_down _ _) (fun _ => nil_same) (fun _ _ => nil_same)
  (fun ρ => Tail.none (P := fun κ : (Nat → Nat → Prop) → Prop => κ ρ) (fun _ e => e ▸ id) fun _ _ h k => pair_inj (h.symm.trans k)) fun _ _ _ _ h => h
abbrev justFar (m : Nat) : den G (Arg.cls L).ty := ⟨fun T => Is2 T (pair m m), fun _ => ⟨fun h => Eqv.of ⟨fun k => (Is2.of_same h).symm.trans k, fun k => (Is2.of_same h).trans k⟩, fun c => c ⟨0, fun _ _ h => h.elim⟩⟩⟩
abbrev noG : den G (Arg.cls L).ty := ⟨fun _ => False, fun _ => .const False⟩
abbrev nullLL : den G (Arg.rel L L).ty := ⟨fun _ _ => False, fun _ => (Local1.const False).fst⟩
theorem no_fld_null (T : den G L.ty) : ¬ holds (QF.symFldCls (Arg.app (.rel L L) nullLL) (Arg.app L T)) := none_fld nullLL (fun X Y c => (val2 (k := L) (l := L) nullLL X Y).mp c id) T
/-- `α = C‘R` for the null relation R is true of the null class and of no class of a far relation. -/
theorem lacks_C : Lacks (M := struct G) (.rel (.cls L) (.rel L L)) 𝐂ₖ := fun ρ g => (ok2 ρ).left nullLL fun ⟨n, far⟩ =>
  have k := (far noG (justFar n) (.inl rfl) (.inr ⟨n, Nat.le_refl n, rfl⟩)).nn.mp ((given2.mp g noG nullLL).mp ((eq_far fitG).mpr fun c => c ⟨noG, given_app (.cls L) noG,
    given1.mpr fun T => ⟨fun k => (no_fld_null T k).elim, fun k => (k id).elim⟩⟩))
  no_fld_null (re fitG (pair n n)) ((eq_at1 fitG ((given2.mp g (justFar n) nullLL).mpr k) _).mp ((val1 (k := L) (justFar n) _).mpr fun c => c (Is2.refl _)))
end Far

open Far (I K L)
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V))
open Far
include hS
/-- ✱41·32 `Cnv‘‘ṗ‘‘κ = ṗ‘‘Cnv‘‘‘κ` -/
theorem not_41_32_functions : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls L)).ty), QThm (Sf V) (𝐂𝐧𝐯ₖ ʻʻₖ 𝐩̇ₖ ʻʻₖ Arg.app (.cls (.cls L)) κ =ₖ 𝐩̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls L)) κ) := fun h =>
  image_differs prod_given (re fitW all2') ((eq_vals2 fitW (vals_app _) (vals_prod noC)).mpr fun _ _ => Eqv.of ⟨fun _ _ k => (k id).elim, fun _ => trivial⟩) (Far.sound fitW (hS _) (h _ allC))
/-- ✱41·33 `Cnv‘‘ṡ‘‘κ = ṡ‘‘Cnv‘‘‘κ` -/
theorem not_41_33_functions : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls L)).ty), QThm (Sf V) (𝐂𝐧𝐯ₖ ʻʻₖ 𝐬̇ₖ ʻʻₖ Arg.app (.cls (.cls L)) κ =ₖ 𝐬̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls L)) κ) := fun h =>
  image_differs sum_given Nu2 ((eq_vals2 fitW (vals_app _) (vals_sum noC)).mpr fun _ _ => Eqv.of ⟨fun k => k.elim, fun ⟨_, k, _⟩ => k id⟩) (Far.sound fitW (hS _) (h _ allC))
/-- ✱42·21 `s‘C‘‘‘C‘‘C‘P = C‘‘s‘C‘‘C‘P = C‘‘C‘ṡ‘C‘P = C‘‘F‘‘C‘P = C‘‘(F²)⃗‘P`: there is no C‘ṡ‘C‘P -/
theorem not_42_21_functions : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel (.rel L L) (.rel L L)).ty), QThm (Sf V) (symGiven (Arg.app (.rel (.rel L L) (.rel L L)) P)) → QThm (Sf V) (QF.and (QF.and (QF.and (symDesc (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P) fun α => symDesc (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P) fun β => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P)) fun γ => 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P)) fun γ => symDesc (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P) fun α => 𝐂ₖ ʻʻₖ γ =ₖ 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α)) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ Arg.app (.rel (.rel L L) (.rel L L)) P) fun γ => 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) := fun h =>
  have t := Far.sound fitG (hS _) (h _ ⟨fun _ _ => False, fun _ => (Local1.const False).fst⟩ (symGiven_app _ _))
  desc_get fitG ((struct G).holds_and.mp ((struct G).holds_and.mp ((struct G).holds_and.mp t).1).1).2 fun ⟨_, _, a⟩ =>
    no_desc_far fitG (fun _ a => desc_get fitG a fun ⟨_, _, c⟩ => lacks_C.no_rel c) a
end
end WithoutRed
end PM
