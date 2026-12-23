import PM.WithoutRed.Entries
import PM.WithoutRed.Steps
/-!
  Relations of classes and relations that are not there where comprehension is granted for matrices only
  (docs/REDUCIBILITY_MAP_RELATIONS.md).

  By ✱21·08 a proposition about D, that is α̂R̂[α = x̂{(∃y) . xRy}] (✱33·01), says that some predicative function φ!(α̂, R̂) has
  the values of the defining function. In the structure of PM/WithoutRed/Entries.lean every function of individuals is
  predicative, so that every class and every relation between individuals is given by a predicative function; but a predicative
  function of a class depends on finitely many of its values. `α = β`, as a function of α, depends on all, whatever β is
  (`absent_cls`, `absent_rel`). So none is there for D, ᗡ and C (✱33), for Cnv (✱31·01), for R⃗ and R⃖ (✱32·01·02) and for R_∈
  (✱37·02), whatever the relation R is: each is defined by an identity of classes or of relations. Nor is there one for F
  (✱33·04), `(∃y) : xRy . ∨ . yRx` as a function of x and R (`absent_some`).

  A proposition in which such a relation occurs is then what it becomes when `(∃φ) : … : f(φ!)` is put false. The programs
  of scripts/reducibility_map/ refute propositions in this way (`refute`).
-/
namespace PM
namespace WithoutRed
open QF Cohen
/-! Steps by which `(∃φ) : … : f(φ!)` is put false, under a hypothesis e -/
section
variable {V : Ty → Type} {S : Sys V}
theorem absent_ctx {τ : Ty} {e : QF V} (A G : V τ → QF V) (h : QThm S (imp e (.neg (ex A)))) :
    QThm S (imp e (iff (ex fun φ => QF.and (A φ) (G φ)) Fm)) :=
  have h1 := QThm.mp (q10_11_28 (φ := fun φ => QF.and (A φ) (G φ)) (ψ := A) fun _ => QL.t3_26 _ _) (QL.t2_16 _ _)
  qsyl (qsyl h (qcomp h1 (QThm.mp Fm_thm (QL.t2_02 _ _)))) (QL.t5_21 _ _)
theorem iff_T_of {e p : QF V} (h : QThm S (imp e p)) : QThm S (imp e (iff p T)) :=
  qsyl (qcomp h (QThm.mp T_thm (QL.t2_02 _ _))) (QL.t5_1 _ _)
theorem iff_F_of {e p : QF V} (h : QThm S (imp e (.neg p))) : QThm S (imp e (iff p Fm)) :=
  qsyl (qcomp h (QThm.mp Fm_thm (QL.t2_02 _ _))) (QL.t5_21 _ _)
theorem at_all {τ : Ty} {e : QF V} (φ : V τ → QF V) (h : QThm S (imp e (.all φ))) (z : V τ) : QThm S (imp e (φ z)) :=
  qsyl h (q10_1 φ z)
theorem left_of {e p q : QF V} (h : QThm S (imp e (QF.and p q))) : QThm S (imp e p) := qsyl h (QL.t3_26 _ _)
theorem right_of {e p q : QF V} (h : QThm S (imp e (QF.and p q))) : QThm S (imp e q) := qsyl h (QL.t3_27 _ _)
/-- ∼p under e, from the two rewritings of p -/
theorem no_from {e p q r : QF V} (h1 : QThm S (imp e (iff p q))) (h2 : QThm S (iff q r)) (h3 : QThm S (imp e (.neg r))) :
    QThm S (imp e (.neg p)) :=
  have h4 : QThm S (imp e (.neg q)) := qsyl h3 (qiffMpr (qiffNeg h2))
  have h5 : QThm S (imp e (imp p q)) := qsyl h1 (QL.t3_26 _ _)
  qsyl (qcomp (qsyl h5 (QL.t2_16 _ _)) h4) (QThm.mp (QL.t2_08 _) (QL.t3_31 _ _ _))
theorem yes_from {e p q r : QF V} (h1 : QThm S (imp e (iff p q))) (h2 : QThm S (iff q r)) (h3 : QThm S (imp e r)) : QThm S (imp e p) :=
  have h4 : QThm S (imp e q) := qsyl h3 (qiffMpr h2)
  qsyl (qcomp h4 (qsyl h1 (QL.t3_27 _ _))) (QL.t3_35 _ _)
/-- a class or relation context whose defining function has the values of no predicative one -/
theorem none_ctx1 {a : Ty} {e : QF V} (ψ : V a → QF V) (G : V (Ty.pred1 a) → QF V)
    (h : QThm S (imp e (.neg (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ)))) : QThm S (imp e (iff (cls ψ G) Fm)) :=
  qsyl h (nonrepAny1 ψ G)
theorem none_ctx2 {a b : Ty} {e : QF V} (ψ : V a → V b → QF V) (G : V (Ty.pred2 a b) → QF V)
    (h : QThm S (imp e (.neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)))) : QThm S (imp e (iff (rel ψ G) Fm)) :=
  qsyl h (nonrepAny2 ψ G)
end
namespace Entries

/-! ## A function that depends on finitely many values -/
/-- a function of numbers as a class, or as a relation, of the structure -/
abbrev cls1 (f : Nat → TV) : den (Ty.pred1 .ind) := f
abbrev rel2 (f : Nat → Nat → TV) : den (Ty.pred2 .ind .ind) := f
/-- A formula G of a function χ of a number, with a parameter i, depends on the values of χ below n only, whatever i is. -/
def Dep1 {I : Type} (G : I → den (Ty.pred1 .ind) → QF den) : Prop :=
  ∃ n, ∀ i (χ χ' : Nat → TV), (∀ x, x < n → Same (χ x) (χ' x)) → Same (eval (G i χ)) (eval (G i χ'))
/-- The same for a function of two numbers. -/
def Dep2 {I : Type} (G : I → den (Ty.pred2 .ind .ind) → QF den) : Prop :=
  ∃ n, ∀ i (χ χ' : Nat → Nat → TV), (∀ x y, x < n → y < n → Same (χ x y) (χ' x y)) → Same (eval (G i χ)) (eval (G i χ'))
/-- f below n, and g from n on -/
def upto (n : Nat) (f g : Nat → TV) : Nat → TV := fun x => match Nat.decLt x n with | .isTrue _ => f x | .isFalse _ => g x
theorem upto_lt {n x : Nat} {f g : Nat → TV} (h : x < n) : Same (upto n f g x) (f x) := by
  unfold upto; cases Nat.decLt x n with | isTrue _ => exact Same.refl _ | isFalse k => exact (k h).elim
theorem upto_ge {n x : Nat} {f g : Nat → TV} (h : ¬ x < n) : Same (upto n f g x) (g x) := by
  unfold upto; cases Nat.decLt x n with | isTrue k => exact (h k).elim | isFalse _ => exact Same.refl _
def upto2 (n : Nat) (f g : Nat → Nat → TV) : Nat → Nat → TV := fun x y =>
  match Nat.decLt x n, Nat.decLt y n with | .isTrue _, .isTrue _ => f x y | _, _ => g x y
theorem upto2_lt {n x y : Nat} {f g : Nat → Nat → TV} (h : x < n) (k : y < n) : Same (upto2 n f g x y) (f x y) := by
  unfold upto2
  cases Nat.decLt x n with
  | isTrue _ => cases Nat.decLt y n with
    | isTrue _ => exact Same.refl _
    | isFalse k' => exact (k' k).elim
  | isFalse h' => exact (h' h).elim
theorem upto2_ge {n x y : Nat} {f g : Nat → Nat → TV} (h : ¬ (x < n ∧ y < n)) : Same (upto2 n f g x y) (g x y) := by
  unfold upto2
  cases Nat.decLt x n with
  | isTrue h' => cases Nat.decLt y n with
    | isTrue k' => exact (h ⟨h', k'⟩).elim
    | isFalse _ => exact Same.refl _
  | isFalse _ => exact Same.refl _
/-- A class context `f{ẑ(χ!z)}` depends on finitely many values of χ if f does. -/
theorem Dep1.cls {I : Type} {G : I → den (Ty.pred1 .ind) → QF den} : Dep1 G → Dep1 fun i χ => QF.cls (pf χ) (G i)
  | ⟨n, h⟩ => ⟨n, fun i χ χ' e s => ⟨half i χ χ' e s h, half i χ' χ (fun x hx => (e x hx).symm) s h⟩⟩
where
  half {n : Nat} {G : I → den (Ty.pred1 .ind) → QF den} (i : I) (χ χ' : Nat → TV) (e : ∀ x, x < n → Same (χ x) (χ' x)) (s : List Bool)
      (h : ∀ i (χ χ' : Nat → TV), (∀ x, x < n → Same (χ x) (χ' x)) → Same (eval (G i χ)) (eval (G i χ')))
      (k : (eval (QF.cls (pf (cls1 χ)) (G i))).val s) : (eval (QF.cls (pf (cls1 χ')) (G i))).val s :=
    TV.negneg_elim fun _ ht hn => struct.ex_absurd ((eval (QF.cls (pf (cls1 χ)) (G i))).mono ht k) fun θ r hr m => by
      have ⟨m1, m2⟩ := struct.and_elim m
      refine hn r hr (struct.ex_intro (upto n θ χ') (struct.and_intro (fun x : Nat => struct.iff_val.mpr fun u hu => ?_)
        ((h i θ (upto n θ χ') (fun _ hx => (upto_lt hx).symm) r).mp m2)))
      show (upto n θ χ' x).val u ↔ (χ' x).val u
      cases Nat.decLt x n with
      | isTrue hx => exact (upto_lt hx u).trans ((struct.iff_val.mp (m1 x) u hu).trans (e x hx u))
      | isFalse hx => exact upto_ge hx u
/-- So with a relation context. -/
theorem Dep2.rel {I : Type} {G : I → den (Ty.pred2 .ind .ind) → QF den} : Dep2 G → Dep2 fun i χ => QF.rel (pf2 χ) (G i)
  | ⟨n, h⟩ => ⟨n, fun i χ χ' e s => ⟨half i χ χ' e s h, half i χ' χ (fun x y hx hy => (e x y hx hy).symm) s h⟩⟩
where
  half {n : Nat} {G : I → den (Ty.pred2 .ind .ind) → QF den} (i : I) (χ χ' : Nat → Nat → TV)
      (e : ∀ x y, x < n → y < n → Same (χ x y) (χ' x y)) (s : List Bool)
      (h : ∀ i (χ χ' : Nat → Nat → TV), (∀ x y, x < n → y < n → Same (χ x y) (χ' x y)) → Same (eval (G i χ)) (eval (G i χ')))
      (k : (eval (QF.rel (pf2 (rel2 χ)) (G i))).val s) : (eval (QF.rel (pf2 (rel2 χ')) (G i))).val s :=
    TV.negneg_elim fun _ ht hn => struct.ex_absurd ((eval (QF.rel (pf2 (rel2 χ)) (G i))).mono ht k) fun θ r hr m => by
      have ⟨m1, m2⟩ := struct.and_elim m
      refine hn r hr (struct.ex_intro (upto2 n θ χ') (struct.and_intro (fun x y : Nat => struct.iff_val.mpr fun u hu => ?_)
        ((h i θ (upto2 n θ χ') (fun x y hx hy => (upto2_lt hx hy).symm) r).mp m2)))
      show (upto2 n θ χ' x y).val u ↔ (χ' x y).val u
      cases Nat.decLt x n with
      | isTrue hx => cases Nat.decLt y n with
        | isTrue hy => exact (upto2_lt hx hy u).trans ((struct.iff_val.mp (m1 x y) u hu).trans (e x y hx hy u))
        | isFalse hy => exact upto2_ge (fun h => hy h.2) u
      | isFalse hx => exact upto2_ge (fun h => hx h.1) u
/-- A context of another variable, in which χ may stand. -/
theorem Dep1.ex {I : Type} {τ : Ty} (A : I → den τ → QF den) {G : I × den τ → den (Ty.pred1 .ind) → QF den} :
    Dep1 G → Dep1 fun i χ => QF.ex fun θ => QF.and (A i θ) (G (i, θ) χ)
  | ⟨n, h⟩ => ⟨n, fun i χ χ' e => struct.same_ex fun θ => struct.same_and (Same.refl _) (h (i, θ) χ χ' e)⟩
theorem Dep2.ex {I : Type} {τ : Ty} (A : I → den τ → QF den) {G : I × den τ → den (Ty.pred2 .ind .ind) → QF den} :
    Dep2 G → Dep2 fun i χ => QF.ex fun θ => QF.and (A i θ) (G (i, θ) χ)
  | ⟨n, h⟩ => ⟨n, fun i χ χ' e => struct.same_ex fun θ => struct.same_and (Same.refl _) (h (i, θ) χ χ' e)⟩
/-! What a predicative function of χ, and of another argument of one of these types, depends on. -/
/-- The types of which near does not depend on the point. -/
def Even (τ : Ty) : Prop := ∃ d : den τ, ∀ n θ, (dom τ).near d n θ θ
theorem even_cls : Even (Ty.pred1 .ind) := ⟨some1, fun _ _ _ _ => Same.refl _⟩
theorem even_rel : Even (Ty.pred2 .ind .ind) := ⟨some2, fun _ _ _ _ _ _ => Same.refl _⟩
theorem dep_cls_left {τ : Ty} (ev : Even τ) (g : den (Ty.pred2 (Ty.pred1 .ind) τ)) : Dep1 fun (θ : den τ) χ => .app2 g χ θ :=
  have ⟨d, u⟩ := ev
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (Ty.pred1 .ind)) (dom τ)) g some1 d
  ⟨n, fun θ _ _ e => h _ _ θ θ e (u n θ)⟩
theorem dep_rel_left {τ : Ty} (ev : Even τ) (g : den (Ty.pred2 (Ty.pred2 .ind .ind) τ)) : Dep2 fun (θ : den τ) χ => .app2 g χ θ :=
  have ⟨d, u⟩ := ev
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (Ty.pred2 .ind .ind)) (dom τ)) g some2 d
  ⟨n, fun θ _ _ e => h _ _ θ θ e (u n θ)⟩
theorem dep_cls_ind (g : den (Ty.pred2 (Ty.pred1 .ind) .ind)) (z : Nat) : Dep1 fun (_ : Unit) χ => .app2 g χ (z : den .ind) :=
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (Ty.pred1 .ind)) (dom .ind)) g some1 z
  ⟨n, fun _ _ _ e => h _ _ z z e ⟨rfl, rfl⟩⟩
theorem dep_rel_ind (g : den (Ty.pred2 (Ty.pred2 .ind .ind) .ind)) (z : Nat) : Dep2 fun (_ : Unit) χ => .app2 g χ (z : den .ind) :=
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (Ty.pred2 .ind .ind)) (dom .ind)) g some2 z
  ⟨n, fun _ _ _ e => h _ _ z z e ⟨rfl, rfl⟩⟩
theorem dep_ind_cls (g : den (Ty.pred2 .ind (Ty.pred1 .ind))) (z : Nat) : Dep1 fun (_ : Unit) χ => .app2 g (z : den .ind) χ :=
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom .ind) (dom (Ty.pred1 .ind))) g z some1
  ⟨n, fun _ _ _ e => h z z _ _ ⟨rfl, rfl⟩ e⟩
theorem dep_ind_rel (g : den (Ty.pred2 .ind (Ty.pred2 .ind .ind))) (z : Nat) : Dep2 fun (_ : Unit) χ => .app2 g (z : den .ind) χ :=
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom .ind) (dom (Ty.pred2 .ind .ind))) g z some2
  ⟨n, fun _ _ _ e => h z z _ _ ⟨rfl, rfl⟩ e⟩

/-! ## What depends on all -/
/-- A truth value and its negation are not equivalent below any condition. -/
theorem neg_not {x : TV} {s : List Bool} (h : ∀ t, Ext t s → (x.neg.val t ↔ x.val t)) : False :=
  have no : ∀ t, Ext t s → ¬ x.val t := fun t ht k => (h t ht).mpr k t (Ext.refl t) k
  no s (Ext.refl s) ((h s (Ext.refl s)).mp fun t ht => no t ht)
/-- `χ!z ≡_z Kz` is not equivalent, for every χ, to a formula that depends on finitely many values of χ. -/
theorem dep1_fiff (K : Nat → TV) {F G : den (Ty.pred1 .ind) → QF den} (hG : Dep1 fun (_ : Unit) χ => G χ) {s : List Bool}
    (hF : ∀ χ : Nat → TV, (eval (F χ)).val s ↔ ∀ x t, Ext t s → ((χ x).val t ↔ (K x).val t))
    (h : ∀ χ, (eval (iff (F χ) (G χ))).val s) : False :=
  have ⟨n, hn⟩ := hG
  let χ' : Nat → TV := upto n K fun x => (K x).neg
  have h1 := (struct.iff_val.mp (h K) s (Ext.refl s)).mp ((hF K).mpr fun _ _ _ => Iff.rfl)
  have h2 := (hF χ').mp ((struct.iff_val.mp (h χ') s (Ext.refl s)).mpr ((hn () K χ' (fun _ hx => (upto_lt hx).symm) s).mp h1))
  neg_not (x := K n) fun t ht => (upto_ge (Nat.lt_irrefl n) t).symm.trans (h2 n t ht)
theorem dep2_fiff (K : Nat → Nat → TV) {F G : den (Ty.pred2 .ind .ind) → QF den} (hG : Dep2 fun (_ : Unit) χ => G χ) {s : List Bool}
    (hF : ∀ χ : Nat → Nat → TV, (eval (F χ)).val s ↔ ∀ x y t, Ext t s → ((χ x y).val t ↔ (K x y).val t))
    (h : ∀ χ, (eval (iff (F χ) (G χ))).val s) : False :=
  have ⟨n, hn⟩ := hG
  let χ' : Nat → Nat → TV := upto2 n K fun x y => (K x y).neg
  have h1 := (struct.iff_val.mp (h K) s (Ext.refl s)).mp ((hF K).mpr fun _ _ _ _ => Iff.rfl)
  have h2 := (hF χ').mp ((struct.iff_val.mp (h χ') s (Ext.refl s)).mpr ((hn () K χ' (fun _ _ hx hy => (upto2_lt hx hy).symm) s).mp h1))
  neg_not (x := K n n) fun t ht => (upto2_ge (fun h => Nat.lt_irrefl n h.1) t).symm.trans (h2 n n t ht)

/-! ## Nothing in the structure is an identity of classes, as a function of the first of them -/
/-- `(∃φ) :. (χ, θ) : L(χ, θ) . ≡ . φ!(χ, θ)`, φ!(χ, θ) being by ✱20·01 and ✱21·01 what `EL φ χ θ` is, is not true where L is, for one
    θ, the formal equivalence of χ and something else, and `EL φ χ θ` depends on finitely many values of χ. -/
theorem absent_cls {τ : Ty} (L : den (Ty.pred1 .ind) → den τ → QF den)
    (EL : den (Ty.pred2 (Ty.pred1 .ind) τ) → den (Ty.pred1 .ind) → den τ → QF den) (θ : den τ)
    (dep : ∀ φ, Dep1 fun (_ : Unit) χ => EL φ χ θ) (K : den .ind → QF den)
    (hL : ∀ χ, QThm (sysBuilt false) (iff (L χ θ) (fiff (pf χ) K))) :
    (eval (.neg (ex (τ := Ty.pred2 (Ty.pred1 .ind) τ) fun φ => .all fun χ => .all fun θ => iff (L χ θ) (EL φ χ θ)))).Valid :=
  fun _ t _ hv => hv t (Ext.refl t) fun φ u _ h => dep1_fiff (fun x => eval (K x)) (F := fun χ => L χ θ) (dep φ) (s := u)
    (fun χ => (struct.iff_val.mp (sound matricesOnly_built (hL χ) u) u (Ext.refl u)).trans
      ⟨fun k (x : Nat) => struct.iff_val.mp (k x), fun k (x : Nat) => struct.iff_val.mpr (k x)⟩) fun χ => h χ θ
theorem absent_rel {τ : Ty} (L : den (Ty.pred2 .ind .ind) → den τ → QF den)
    (EL : den (Ty.pred2 (Ty.pred2 .ind .ind) τ) → den (Ty.pred2 .ind .ind) → den τ → QF den) (θ : den τ)
    (dep : ∀ φ, Dep2 fun (_ : Unit) χ => EL φ χ θ) (K : den .ind → den .ind → QF den)
    (hL : ∀ χ, QThm (sysBuilt false) (iff (L χ θ) (fiff2 (pf2 χ) K))) :
    (eval (.neg (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) τ) fun φ => .all fun χ => .all fun θ => iff (L χ θ) (EL φ χ θ)))).Valid :=
  fun _ t _ hv => hv t (Ext.refl t) fun φ u _ h => dep2_fiff (fun x y => eval (K x y)) (F := fun χ => L χ θ) (dep φ) (s := u)
    (fun χ => (struct.iff_val.mp (sound matricesOnly_built (hL χ) u) u (Ext.refl u)).trans
      ⟨fun k (x y : Nat) => struct.iff_val.mp (k x y), fun k (x y : Nat) => struct.iff_val.mpr (k x y)⟩) fun χ => h χ θ
/-- The same for a class of classes or of relations, κ̂{…} with a formal equivalence for its defining function. -/
theorem absent_clsCls (L : den (Ty.pred1 .ind) → QF den) (EL : den (Ty.pred1 (Ty.pred1 .ind)) → den (Ty.pred1 .ind) → QF den)
    (dep : ∀ φ, Dep1 fun (_ : Unit) χ => EL φ χ) (K : den .ind → QF den) (hL : ∀ χ, QThm (sysBuilt false) (iff (L χ) (fiff (pf χ) K))) :
    (eval (.neg (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun φ => .all fun χ => iff (L χ) (EL φ χ)))).Valid :=
  fun _ t _ hv => hv t (Ext.refl t) fun φ u _ h => dep1_fiff (fun x => eval (K x)) (F := L) (dep φ) (s := u)
    (fun χ => (struct.iff_val.mp (sound matricesOnly_built (hL χ) u) u (Ext.refl u)).trans
      ⟨fun k (x : Nat) => struct.iff_val.mp (k x), fun k (x : Nat) => struct.iff_val.mpr (k x)⟩) h
theorem absent_relCls (L : den (Ty.pred2 .ind .ind) → QF den) (EL : den (Ty.pred1 (Ty.pred2 .ind .ind)) → den (Ty.pred2 .ind .ind) → QF den)
    (dep : ∀ φ, Dep2 fun (_ : Unit) χ => EL φ χ) (K : den .ind → den .ind → QF den)
    (hL : ∀ χ, QThm (sysBuilt false) (iff (L χ) (fiff2 (pf2 χ) K))) :
    (eval (.neg (ex (τ := Ty.pred1 (Ty.pred2 .ind .ind)) fun φ => .all fun χ => iff (L χ) (EL φ χ)))).Valid :=
  fun _ t _ hv => hv t (Ext.refl t) fun φ u _ h => dep2_fiff (fun x y => eval (K x y)) (F := L) (dep φ) (s := u)
    (fun χ => (struct.iff_val.mp (sound matricesOnly_built (hL χ) u) u (Ext.refl u)).trans
      ⟨fun k (x y : Nat) => struct.iff_val.mp (k x y), fun k (x y : Nat) => struct.iff_val.mpr (k x y)⟩) h

/-! What `φ!(χ, θ)` is by ✱20·01 and ✱21·01, for each kind of θ. -/
theorem dep_CI (φ : den (Ty.pred2 (Ty.pred1 .ind) .ind)) (z : den .ind) :
    Dep1 fun (_ : Unit) χ => QF.cls (pf χ) fun χ' => .app2 φ χ' z := (dep_cls_ind φ z).cls
theorem dep_CR (φ : den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind))) (θ : den (Ty.pred2 .ind .ind)) :
    Dep1 fun (_ : Unit) χ => QF.cls (pf χ) fun χ' => QF.rel (pf2 θ) fun θ' => .app2 φ χ' θ' :=
  (Dep1.ex (I := Unit) (fun _ θ' => fiff2 (pf2 θ') (pf2 θ)) (have ⟨n, h⟩ := dep_cls_left even_rel φ; ⟨n, fun i => h i.2⟩)).cls
theorem dep_CC (φ : den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) (θ : den (Ty.pred1 .ind)) :
    Dep1 fun (_ : Unit) χ => QF.cls (pf χ) fun χ' => QF.cls (pf θ) fun θ' => .app2 φ χ' θ' :=
  (Dep1.ex (I := Unit) (fun _ θ' => fiff (pf θ') (pf θ)) (have ⟨n, h⟩ := dep_cls_left even_cls φ; ⟨n, fun i => h i.2⟩)).cls
theorem dep_RR (φ : den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind))) (θ : den (Ty.pred2 .ind .ind)) :
    Dep2 fun (_ : Unit) χ => QF.rel (pf2 χ) fun χ' => QF.rel (pf2 θ) fun θ' => .app2 φ χ' θ' :=
  (Dep2.ex (I := Unit) (fun _ θ' => fiff2 (pf2 θ') (pf2 θ)) (have ⟨n, h⟩ := dep_rel_left even_rel φ; ⟨n, fun i => h i.2⟩)).rel
theorem dep_RI (φ : den (Ty.pred2 (Ty.pred2 .ind .ind) .ind)) (z : den .ind) :
    Dep2 fun (_ : Unit) χ => QF.rel (pf2 χ) fun χ' => .app2 φ χ' z := (dep_rel_ind φ z).rel
theorem dep_RC (φ : den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred1 .ind))) (θ : den (Ty.pred1 .ind)) :
    Dep2 fun (_ : Unit) χ => QF.rel (pf2 χ) fun χ' => QF.cls (pf θ) fun θ' => .app2 φ χ' θ' :=
  (Dep2.ex (I := Unit) (fun _ θ' => fiff (pf θ') (pf θ)) (have ⟨n, h⟩ := dep_rel_left even_cls φ; ⟨n, fun i => h i.2⟩)).rel
theorem dep_C (φ : den (Ty.pred1 (Ty.pred1 .ind))) : Dep1 fun (_ : Unit) χ => QF.cls (pf χ) fun χ' => .app1 φ χ' :=
  (have ⟨n, h⟩ := dep1 φ; ⟨n, fun _ χ χ' e => h χ χ' e⟩ : Dep1 fun (_ : Unit) χ => .app1 φ χ).cls
theorem dep_R (φ : den (Ty.pred1 (Ty.pred2 .ind .ind))) : Dep2 fun (_ : Unit) χ => QF.rel (pf2 χ) fun χ' => .app1 φ χ' :=
  (have ⟨n, h⟩ := dep1' φ; ⟨n, fun _ χ χ' e => h χ χ' e⟩ : Dep2 fun (_ : Unit) χ => .app1 φ χ).rel

/-! ## `(∃y) : xRy . ∨ . yRx`, as a function of R -/
/-- What is true of the relation that holds of (x, n) only, for every n, and not of the null relation, depends on infinitely many
    values. -/
theorem absent_some {τ : Ty} (L : den τ → den (Ty.pred2 .ind .ind) → QF den)
    (EL : den (Ty.pred2 τ (Ty.pred2 .ind .ind)) → den τ → den (Ty.pred2 .ind .ind) → QF den) (z : den τ) (x : Nat)
    (dep : ∀ φ, Dep2 fun (_ : Unit) χ => EL φ z χ) (hL : ∀ χ, QThm (sysBuilt false)
      (iff (L z χ) (ex fun y : den .ind => .or (.app2 χ (x : den .ind) y) (.app2 χ y (x : den .ind))))) :
    (eval (.neg (ex (τ := Ty.pred2 τ (Ty.pred2 .ind .ind)) fun φ => .all fun z => .all fun χ => iff (L z χ) (EL φ z χ)))).Valid :=
  fun _ t _ hv => hv t (Ext.refl t) fun φ u _ h => by
    have ⟨n, hn⟩ := dep φ
    let P (m : Nat) : Nat → Nat → TV := fun i j => ofProp (i = x ∧ j = m)
    let O : Nat → Nat → TV := fun _ _ => TV.bot
    have at_ (χ : Nat → Nat → TV) := struct.iff_val.mp (sound matricesOnly_built (hL (rel2 χ)) u) u (Ext.refl u)
    have h1 : (eval (L z (rel2 (P n)))).val u := (at_ (P n)).mpr
      (struct.ex_intro (φ := fun y : den .ind => .or (.app2 (rel2 (P n)) (x : den .ind) y) (.app2 (rel2 (P n)) y (x : den .ind))) (n : Nat)
        fun r _ k => k.1 r (Ext.refl r) fun k => k ⟨rfl, rfl⟩)
    have h2 := (struct.iff_val.mp (h z (rel2 (P n))) u (Ext.refl u)).mp h1
    have h3 := (hn () (P n) O (fun i j _ hj r => ⟨fun k => (k fun e => Nat.lt_irrefl n (e.2 ▸ hj)).elim, fun k => k.elim⟩) u).mp h2
    have h4 := (at_ O).mp ((struct.iff_val.mp (h z (rel2 O)) u (Ext.refl u)).mpr h3)
    exact struct.ex_absurd h4 fun _ r _ k => k r (Ext.refl r) ⟨fun _ _ k => k, fun _ _ k => k⟩
theorem dep_IR (φ : den (Ty.pred2 .ind (Ty.pred2 .ind .ind))) (z : den .ind) :
    Dep2 fun (_ : Unit) χ => QF.rel (pf2 χ) fun χ' => .app2 φ z χ' := (dep_ind_rel φ z).rel

/-! ## Refutation -/
/-- letters for which something definite is put: the class and the relation of everything, and of nothing -/
def true1 : den (Ty.pred1 .ind) := cls1 fun _ => ofProp True
def false1 : den (Ty.pred1 .ind) := cls1 fun _ => TV.bot
def true2 : den (Ty.pred2 .ind .ind) := rel2 fun _ _ => ofProp True
def false2 : den (Ty.pred2 .ind .ind) := rel2 fun _ _ => TV.bot
theorem true1_all : (eval (.all fun x => .app1 true1 x)).Valid := fun _ _ h => h trivial
theorem false1_all : (eval (.all fun x => .neg (.app1 false1 x))).Valid := fun _ _ _ _ h => h
theorem true2_all : (eval (.all fun x => .all fun y => .app2 true2 x y)).Valid := fun _ _ _ h => h trivial
theorem false2_all : (eval (.all fun x => .all fun y => .neg (.app2 false2 x y))).Valid := fun _ _ _ _ _ h => h
/-- the class of 0 alone, and the relation of 0 to 0 alone -/
def one1 : den (Ty.pred1 .ind) := cls1 fun x => ofProp (x = 0)
def one2 : den (Ty.pred2 .ind .ind) := rel2 fun x y => ofProp (x = 0 ∧ y = 0)
/-- `x = y` is true of a number and itself only. -/
theorem ident_val (x y : Nat) (s : List Bool) : (eval (ident (V := den) (a := .ind) x y)).val s ↔ ¬¬ x = y := by
  constructor
  · intro h
    have k : ¬¬ x = x → ¬¬ y = x := TV.imp_elim (x := ofProp (x = x)) (y := ofProp (y = x)) (h (cls1 fun z => ofProp (z = x))) (Ext.refl s)
    exact fun hn => k (fun h => h rfl) fun h => hn h.symm
  · intro h φ
    exact TV.negneg_elim fun _ _ hn => h fun e => hn _ (Ext.refl _) (e ▸ TV.imp_intro fun _ _ k => k)
theorem one1_all : (eval (.all fun x => iff (.app1 one1 x) (ident x (0 : Nat)))).Valid := fun s (x : Nat) =>
  TV.valid_iff (fun s => (ident_val x 0 s).symm) s
theorem one2_all : (eval (.all fun x => .all fun y => iff (.app2 one2 x y) (QF.and (ident x (0 : Nat)) (ident y (0 : Nat))))).Valid := fun s (x y : Nat) =>
  TV.valid_iff (x := eval (.app2 one2 x y)) (fun s => ⟨fun (h : ¬¬ (x = 0 ∧ y = 0)) => struct.and_intro ((ident_val x 0 s).mpr fun hn => h fun a => hn a.1)
    ((ident_val y 0 s).mpr fun hn => h fun a => hn a.2), fun h =>
      have k := struct.and_elim h
      fun hn => (ident_val x 0 s).mp k.1 fun p => (ident_val y 0 s).mp k.2 fun q => hn ⟨p, q⟩⟩) s
/-- the relation of 0 to everything, and that of everything to 0 -/
def from0 : den (Ty.pred2 .ind .ind) := rel2 fun x _ => ofProp (x = 0)
def to0 : den (Ty.pred2 .ind .ind) := rel2 fun _ y => ofProp (y = 0)
theorem from0_all : (eval (.all fun x => .all fun y => iff (.app2 from0 x y) (ident x (0 : Nat)))).Valid := fun s (x _ : Nat) =>
  TV.valid_iff (fun s => (ident_val x 0 s).symm) s
theorem to0_all : (eval (.all fun x => .all fun y => iff (.app2 to0 x y) (ident y (0 : Nat)))).Valid := fun s (_ y : Nat) =>
  TV.valid_iff (fun s => (ident_val y 0 s).symm) s
/-- 1 is not 0. -/
theorem one_zero : (eval (.neg (ident (V := den) (a := .ind) (1 : Nat) (0 : Nat)))).Valid := fun _ t _ h => (ident_val 1 0 t).mp h (fun h => nomatch h)
/-- p is no theorem where, by the rules and comprehension for matrices, something true in the structure contradicts it. -/
theorem refute {S : Sys den} (hS : MatricesOnly S) {e p : QF den} (he : (eval e).Valid)
    (h : QThm (sysBuilt false) (imp e (.neg p))) (hp : QThm S p) : False :=
  struct.absurd (sound matricesOnly_built h) he (sound hS hp)
end Entries
end WithoutRed
end PM
