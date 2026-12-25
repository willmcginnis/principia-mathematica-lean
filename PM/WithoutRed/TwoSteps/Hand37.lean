import PM.WithoutRed.TwoSteps.Col
/-!
  ✱37·351 and ✱37·354 from `HU`. In the library's statement the letters are for functions of an individual and of a class, and a class or a relation is applied
  as ✱20·01 and ✱21·01 say; `HatR`, `HatK` and the rest are those expressions, in a structure of letters, and the lemmas say what they come to.
  That R‘α is described makes the columns of R! respect identity.
-/
namespace FoSearch
open Lean
elab "rawRelCC% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) kC kC) t
end FoSearch
namespace PM
namespace WithoutRed
namespace Sem
variable {M : PStruct} (g : Good M)
def Tab (χ : M.den (Ty.pred1 .ind)) (t : M.den .ind → Prop) : Prop := ∀ x, M.ap1 χ x ↔ t x
def HatR (R : M.den (Ty.pred2 .ind (Ty.pred1 .ind))) (u : M.den .ind) (t : M.den .ind → Prop) : Prop :=
  ∃ ρ : M.den (Ty.pred2 .ind (Ty.pred1 .ind)), (∀ (u' : M.den .ind) (θ : M.den (Ty.pred1 .ind)), (∃ χ : M.den (Ty.pred1 .ind), Tab χ (M.ap1 θ) ∧ M.ap2 R u' χ) ↔ ∃ χ : M.den (Ty.pred1 .ind), Tab χ (M.ap1 θ) ∧ M.ap2 ρ u' χ) ∧
    ∃ χ : M.den (Ty.pred1 .ind), Tab χ t ∧ M.ap2 ρ u χ
def AppC (α : M.den (Ty.pred1 .ind)) (y : M.den .ind) : Prop := ∃ χ : M.den (Ty.pred1 .ind), Tab χ (M.ap1 α) ∧ M.ap1 χ y
def AppQ (Q : M.den (Ty.pred2 .ind .ind)) (u y : M.den .ind) : Prop := ∃ q : M.den (Ty.pred2 .ind .ind), (∀ s t, M.ap2 q s t ↔ M.ap2 Q s t) ∧ M.ap2 q u y
def ImQ (Q : M.den (Ty.pred2 .ind .ind)) (α : M.den (Ty.pred1 .ind)) (u : M.den .ind) : Prop := ∃ y, AppC α y ∧ AppQ Q u y
def HatK (K : M.den (Ty.pred1 .ind) → Prop) (α : M.den (Ty.pred1 .ind)) : Prop := ∃ k : M.den (Ty.pred1 (Ty.pred1 .ind)), (∀ θ, K θ ↔ ∃ χ, Tab χ (M.ap1 θ) ∧ M.ap1 k χ) ∧ ∃ χ, Tab χ (M.ap1 α) ∧ M.ap1 k χ
def MemK (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) (α : M.den (Ty.pred1 .ind)) : Prop := HatK (fun θ => ∃ χ, Tab χ (M.ap1 θ) ∧ M.ap1 κ χ) α
def Eps (Q : M.den (Ty.pred2 .ind .ind)) (x y : M.den (Ty.pred1 .ind)) : Prop := ∃ z : M.den (Ty.pred1 .ind), Tab z (M.ap1 x) ∧ ∃ w : M.den (Ty.pred1 .ind), Tab w (ImQ Q y) ∧ ∀ f : M.den (Ty.pred1 (Ty.pred1 .ind)), M.ap1 f z → M.ap1 f w
def ImK (Q : M.den (Ty.pred2 .ind .ind)) (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) (θ : M.den (Ty.pred1 .ind)) : Prop := ∃ γ, MemK κ γ ∧ ∃ E : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)),
  (∀ x y, Eps Q x y ↔ ∃ z, Tab z (M.ap1 x) ∧ ∃ w, Tab w (M.ap1 y) ∧ M.ap2 E z w) ∧ ∃ z, Tab z (M.ap1 θ) ∧ ∃ w, Tab w (M.ap1 γ) ∧ M.ap2 E z w
def IdI (u v : M.den .ind) : Prop := ∀ φ : M.den (Ty.pred1 .ind), M.ap1 φ u → M.ap1 φ v
def IdK (u v : M.den (Ty.pred1 .ind)) : Prop := ∀ f : M.den (Ty.pred1 (Ty.pred1 .ind)), M.ap1 f u → M.ap1 f v

theorem hatR_iff {R : M.den (Ty.pred2 .ind (Ty.pred1 .ind))} {u : M.den .ind} {t : M.den .ind → Prop} : HatR R u t ↔ ∃ χ : M.den (Ty.pred1 .ind), Tab χ t ∧ M.ap2 R u χ :=
  ⟨fun ⟨_, h, χ, a, b⟩ => have ⟨χ', a', b'⟩ := (h u χ).mpr ⟨χ, fun _ => Iff.rfl, b⟩; ⟨χ', fun x => (a' x).trans (a x), b'⟩, fun h => ⟨R, fun _ _ => Iff.rfl, h⟩⟩
theorem hatK_iff {K : M.den (Ty.pred1 .ind) → Prop} (e : ∃ k : M.den (Ty.pred1 (Ty.pred1 .ind)), ∀ θ, K θ ↔ ∃ χ, Tab χ (M.ap1 θ) ∧ M.ap1 k χ) {α : M.den (Ty.pred1 .ind)} : HatK K α ↔ K α :=
  ⟨fun ⟨_, h, k⟩ => (h α).mpr k, fun h => have ⟨k, e⟩ := e; ⟨k, e, (e α).mp h⟩⟩
theorem memK_iff {κ : M.den (Ty.pred1 (Ty.pred1 .ind))} {α : M.den (Ty.pred1 .ind)} : MemK κ α ↔ ∃ χ, Tab χ (M.ap1 α) ∧ M.ap1 κ χ := hatK_iff ⟨κ, fun _ => Iff.rfl⟩
theorem appC_iff {α : M.den (Ty.pred1 .ind)} {y : M.den .ind} : AppC α y ↔ M.ap1 α y := ⟨fun ⟨_, h, k⟩ => (h y).mp k, fun h => ⟨α, fun _ => Iff.rfl, h⟩⟩
theorem appQ_iff {Q : M.den (Ty.pred2 .ind .ind)} {u y : M.den .ind} : AppQ Q u y ↔ M.ap2 Q u y := ⟨fun ⟨_, h, k⟩ => (h u y).mp k, fun h => ⟨Q, fun _ _ => Iff.rfl, h⟩⟩
theorem imQ_iff {Q : M.den (Ty.pred2 .ind .ind)} {α : M.den (Ty.pred1 .ind)} {u : M.den .ind} : ImQ Q α u ↔ ∃ y, M.ap1 α y ∧ M.ap2 Q u y := exists_congr fun _ => and_congr appC_iff appQ_iff
theorem imQ_congr {Q : M.den (Ty.pred2 .ind .ind)} {α β : M.den (Ty.pred1 .ind)} (h : Tab α (M.ap1 β)) {u : M.den .ind} : ImQ Q α u ↔ ImQ Q β u :=
  imQ_iff.trans ((exists_congr fun y => and_congr (h y) Iff.rfl).trans imQ_iff.symm)
theorem idI_of {x y : M.den .ind} : IdI x y → x ≈ y := fun h => same_of h
theorem of_idI {x y : M.den .ind} : x ≈ y → IdI x y := fun h φ k => Read.app1.mp (Read.imp.mp (h φ) (Read.app1.mpr k))
include g
theorem eps_iff {Q : M.den (Ty.pred2 .ind .ind)} {x y : M.den (Ty.pred1 .ind)} : Eps Q x y ↔ Tab x (ImQ Q y) :=
  ⟨fun ⟨z, a, w, b, c⟩ => by
    obtain ⟨f, hf⟩ : ∃ f : M.den (Ty.pred1 (Ty.pred1 .ind)), ∀ χ, M.ap1 f χ ↔ ∀ u : M.den .ind, u ε χ ↔ u ε z := rawFam% fun χ => ∀ u : M.den .ind, u ε χ ↔ u ε z
    have k := (hf w).mp (c f ((hf z).mpr fun _ => Iff.rfl))
    exact fun u => (a u).symm.trans ((k u).symm.trans (b u)),
   fun h => ⟨x, fun _ => Iff.rfl, x, h, fun _ h => h⟩⟩
theorem imK_iff {Q : M.den (Ty.pred2 .ind .ind)} {κ : M.den (Ty.pred1 (Ty.pred1 .ind))} {θ : M.den (Ty.pred1 .ind)} : ImK Q κ θ ↔ ∃ γ, M.ap1 κ γ ∧ Tab θ (ImQ Q γ) := by
  constructor
  · intro ⟨γ, m, E, h, k⟩
    have t := (eps_iff g).mp ((h θ γ).mpr k)
    have ⟨χ, a, b⟩ := memK_iff.mp m
    exact ⟨χ, b, fun u => (t u).trans (imQ_congr a).symm⟩
  · intro ⟨γ, m, t⟩
    obtain ⟨E, hE⟩ : ∃ E : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ z w, M.ap2 E z w ↔ ∀ u : M.den .ind, u ε z ↔ ∃ y : M.den .ind, y ε w ∧ Q⟪u, y⟫ :=
      rawRelCC% fun z w => ∀ u : M.den .ind, u ε z ↔ ∃ y : M.den .ind, y ε w ∧ Q⟪u, y⟫
    have e (z w : M.den (Ty.pred1 .ind)) : M.ap2 E z w ↔ Tab z (ImQ Q w) := (hE z w).trans (forall_congr' fun u => iff_congr Iff.rfl imQ_iff.symm)
    refine ⟨γ, memK_iff.mpr ⟨γ, fun _ => Iff.rfl, m⟩, E, fun x y => (eps_iff g).trans ⟨fun h => ⟨x, fun _ => Iff.rfl, y, fun _ => Iff.rfl, (e x y).mpr h⟩, fun ⟨z, a, w, b, c⟩ u => ?_⟩,
      θ, fun _ => Iff.rfl, γ, fun _ => Iff.rfl, (e θ γ).mpr t⟩
    exact (a u).symm.trans (((e z w).mp c u).trans (imQ_congr b))
theorem memQ_iff {Q : M.den (Ty.pred2 .ind .ind)} {κ : M.den (Ty.pred1 (Ty.pred1 .ind))} {θ : M.den (Ty.pred1 .ind)} : HatK (ImK Q κ) θ ↔ ∃ γ, M.ap1 κ γ ∧ Tab θ (ImQ Q γ) := by
  obtain ⟨k, hk⟩ : ∃ k : M.den (Ty.pred1 (Ty.pred1 .ind)), ∀ θ, M.ap1 k θ ↔ ∃ γ : M.den (Ty.pred1 .ind), M.ap1 κ γ ∧ ∀ u : M.den .ind, u ε θ ↔ ∃ y : M.den .ind, y ε γ ∧ Q⟪u, y⟫ :=
    rawFam% fun θ => ∃ γ : M.den (Ty.pred1 .ind), M.ap1 κ γ ∧ ∀ u : M.den .ind, u ε θ ↔ ∃ y : M.den .ind, y ε γ ∧ Q⟪u, y⟫
  have e (θ : M.den (Ty.pred1 .ind)) : M.ap1 k θ ↔ ∃ γ, M.ap1 κ γ ∧ Tab θ (ImQ Q γ) := (hk θ).trans (exists_congr fun γ => and_congr Iff.rfl (forall_congr' fun u => iff_congr Iff.rfl imQ_iff.symm))
  exact (hatK_iff ⟨k, fun θ => (imK_iff g).trans ⟨fun h => ⟨θ, fun _ => Iff.rfl, (e θ).mpr h⟩, fun ⟨χ, a, b⟩ => have ⟨γ, m, t⟩ := (e χ).mp b; ⟨γ, m, fun u => (a u).symm.trans (t u)⟩⟩⟩).trans (imK_iff g)
/-- P‘‘Q‘‘‘κ -/
theorem imgP_iff {P : M.den (Ty.pred2 .ind (Ty.pred1 .ind))} {Q : M.den (Ty.pred2 .ind .ind)} {κ : M.den (Ty.pred1 (Ty.pred1 .ind))} {u : M.den .ind} :
    (∃ β, HatK (ImK Q κ) β ∧ HatR P u (M.ap1 β)) ↔ ∃ γ, M.ap1 κ γ ∧ HatR P u (ImQ Q γ) := by
  constructor
  · intro ⟨β, m, h⟩
    obtain ⟨γ, k, t⟩ := (memQ_iff g).mp m
    obtain ⟨χ, a, b⟩ := hatR_iff.mp h
    exact ⟨γ, k, hatR_iff.mpr ⟨χ, fun x => (a x).trans (t x), b⟩⟩
  · intro ⟨γ, k, h⟩
    obtain ⟨χ, a, b⟩ := hatR_iff.mp h
    exact ⟨χ, (memQ_iff g).mpr ⟨γ, k, a⟩, hatR_iff.mpr ⟨χ, fun _ => Iff.rfl, b⟩⟩
theorem sums_37_351 (h : sumU M) (R P : M.den (Ty.pred2 .ind (Ty.pred1 .ind))) (Q : M.den (Ty.pred2 .ind .ind))
    (H : ∀ α : M.den (Ty.pred1 .ind), ∃ v, (∀ u, HatR R u (M.ap1 α) ↔ IdI u v) ∧ ∃ w, (∀ u, HatR P u (ImQ Q α) ↔ IdI u w) ∧ IdI v w) (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) :
    ∃ c : M.den (Ty.pred1 .ind), (∀ u, M.ap1 c u ↔ ∃ α, MemK κ α ∧ HatR R u (M.ap1 α)) ∧ ∃ d : M.den (Ty.pred1 .ind), (∀ u, M.ap1 d u ↔ ∃ β, HatK (ImK Q κ) β ∧ HatR P u (M.ap1 β)) ∧ IdK c d := by
  have eA (u : M.den .ind) : (∃ α, MemK κ α ∧ HatR R u (M.ap1 α)) ↔ ∃ γ, M.ap1 κ γ ∧ HatR R u (M.ap1 γ) :=
    ⟨fun ⟨α, m, h⟩ => have ⟨γ, a, k⟩ := memK_iff.mp m; have ⟨χ, b, r⟩ := hatR_iff.mp h; ⟨γ, k, hatR_iff.mpr ⟨χ, fun x => (b x).trans (a x).symm, r⟩⟩,
     fun ⟨γ, k, h⟩ => ⟨γ, memK_iff.mpr ⟨γ, fun _ => Iff.rfl, k⟩, h⟩⟩
  have eq (γ : M.den (Ty.pred1 .ind)) (u : M.den .ind) : HatR R u (M.ap1 γ) ↔ HatR P u (ImQ Q γ) := by
    obtain ⟨v, a, w, b, c⟩ := H γ
    exact (a u).trans (Iff.trans ⟨fun k => of_idI (id_trans (idI_of k) (idI_of c)), fun k => of_idI (id_trans (idI_of k) (id_symm g (idI_of c)))⟩ (b u).symm)
  obtain ⟨z, hz⟩ := big1 g h (P := fun u => ∃ γ : M.den (Ty.pred1 .ind), M.ap1 κ γ ∧ ∃ χ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, x ε χ ↔ x ε γ) ∧ M.ap2 R u χ)
    (fun u u' e => exists_congr fun γ => and_congr Iff.rfl (by
      obtain ⟨v, a, _⟩ := H γ
      exact hatR_iff.symm.trans ((a u).trans (Iff.trans ⟨fun k => of_idI (id_trans (id_symm g e) (idI_of k)), fun k => of_idI (id_trans e (idI_of k))⟩ ((a u').symm.trans hatR_iff)))))
    (rawRelCls% fun T w => ∃ y : M.den .ind, (∃ γ : M.den (Ty.pred1 .ind), M.ap1 κ γ ∧ ∃ χ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, x ε χ ↔ x ε γ) ∧ M.ap2 R y χ) ∧
      ∀ u v : M.den .ind, T⟪u, v⟫ ↔ ((u ≈ y ∨ u ε w) ∧ (v ≈ y ∨ v ε w)))
  have hc (u : M.den .ind) : M.ap1 z u ↔ ∃ γ, M.ap1 κ γ ∧ HatR R u (M.ap1 γ) := (hz u).trans (exists_congr fun γ => and_congr Iff.rfl hatR_iff.symm)
  exact ⟨z, fun u => (hc u).trans (eA u).symm, z, fun u => (hc u).trans ((exists_congr fun γ => and_congr Iff.rfl (eq γ u)).trans (imgP_iff g).symm), fun _ h => h⟩
theorem sums_37_354 (h : sumU M) (R : M.den (Ty.pred2 .ind .ind)) (T P : M.den (Ty.pred2 .ind (Ty.pred1 .ind))) (Q : M.den (Ty.pred2 .ind .ind))
    (H : ∀ α : M.den (Ty.pred1 .ind), ∃ v, (∀ u, (∃ s, (∀ x, HatR T x (M.ap1 α) ↔ IdI x s) ∧ AppQ R u s) ↔ IdI u v) ∧ ∃ w, (∀ u, HatR P u (ImQ Q α) ↔ IdI u w) ∧ IdI v w) (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) :
    ∃ c : M.den (Ty.pred1 .ind), (∀ u, M.ap1 c u ↔ ∃ y, (∃ χ : M.den (Ty.pred1 .ind), (∀ x, M.ap1 χ x ↔ ∃ α, MemK κ α ∧ HatR T x (M.ap1 α)) ∧ M.ap1 χ y) ∧ AppQ R u y) ∧
      ∃ d : M.den (Ty.pred1 .ind), (∀ u, M.ap1 d u ↔ ∃ β, HatK (ImK Q κ) β ∧ HatR P u (M.ap1 β)) ∧ IdK c d := by
  have eA (u : M.den .ind) : (∃ α, MemK κ α ∧ HatR T u (M.ap1 α)) ↔ ∃ γ, M.ap1 κ γ ∧ HatR T u (M.ap1 γ) :=
    ⟨fun ⟨α, m, h⟩ => have ⟨γ, a, k⟩ := memK_iff.mp m; have ⟨χ, b, r⟩ := hatR_iff.mp h; ⟨γ, k, hatR_iff.mpr ⟨χ, fun x => (b x).trans (a x).symm, r⟩⟩,
     fun ⟨γ, k, h⟩ => ⟨γ, memK_iff.mpr ⟨γ, fun _ => Iff.rfl, k⟩, h⟩⟩
  -- T‘γ is s, and R‘s is v
  have at_ (γ : M.den (Ty.pred1 .ind)) : ∃ s v, (∀ x, HatR T x (M.ap1 γ) ↔ x ≈ s) ∧ (∀ u, M.ap2 R u s ↔ u ≈ v) ∧ ∀ u, HatR P u (ImQ Q γ) ↔ u ≈ v := by
    obtain ⟨v, a, w, b, c⟩ := H γ
    have ⟨s, hs, _⟩ := (a v).mpr fun _ h => h
    refine ⟨s, v, fun x => (hs x).trans ⟨idI_of, of_idI⟩, fun u => ⟨fun k => idI_of ((a u).mp ⟨s, hs, appQ_iff.mpr k⟩), fun k => ?_⟩,
      fun u => (b u).trans ⟨fun k => id_trans (idI_of k) (id_symm g (idI_of c)), fun k => of_idI (id_trans k (idI_of c))⟩⟩
    have ⟨s', hs', r⟩ := (a u).mpr (of_idI k)
    exact (ho_id g R (id_refl u) (idI_of ((hs s').mp ((hs' s').mpr fun _ h => h)))).mp (appQ_iff.mp r)
  obtain ⟨z, hz⟩ := big1 g h (P := fun u => ∃ γ : M.den (Ty.pred1 .ind), M.ap1 κ γ ∧ ∃ χ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, x ε χ ↔ x ε γ) ∧ M.ap2 T u χ)
    (fun u u' e => exists_congr fun γ => and_congr Iff.rfl (by
      obtain ⟨s, _, a, _⟩ := at_ γ
      exact hatR_iff.symm.trans ((a u).trans (Iff.trans ⟨fun k => id_trans (id_symm g e) k, fun k => id_trans e k⟩ ((a u').symm.trans hatR_iff)))))
    (rawRelCls% fun T' w => ∃ y : M.den .ind, (∃ γ : M.den (Ty.pred1 .ind), M.ap1 κ γ ∧ ∃ χ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, x ε χ ↔ x ε γ) ∧ M.ap2 T y χ) ∧
      ∀ u v : M.den .ind, T'⟪u, v⟫ ↔ ((u ≈ y ∨ u ε w) ∧ (v ≈ y ∨ v ε w)))
  have hc (u : M.den .ind) : M.ap1 z u ↔ ∃ γ, M.ap1 κ γ ∧ HatR T u (M.ap1 γ) := (hz u).trans (exists_congr fun γ => and_congr Iff.rfl hatR_iff.symm)
  have ht : ∀ x, M.ap1 z x ↔ ∃ α, MemK κ α ∧ HatR T x (M.ap1 α) := fun u => (hc u).trans (eA u).symm
  obtain ⟨c, hd⟩ := class% fun u => ∃ y : M.den .ind, y ε z ∧ R⟪u, y⟫
  refine ⟨c, fun u => (hd u).trans (exists_congr fun y => and_congr ⟨fun k => ⟨z, ht, k⟩, fun ⟨χ, a, k⟩ => (ht y).mpr ((a y).mp k)⟩ appQ_iff.symm),
    c, fun u => (hd u).trans (Iff.trans ⟨fun ⟨y, m, r⟩ => ?_, fun ⟨γ, m, p⟩ => ?_⟩ (imgP_iff g).symm), fun _ h => h⟩
  · obtain ⟨γ, m, t⟩ := (hc y).mp m
    obtain ⟨s, v, a, b, c⟩ := at_ γ
    exact ⟨γ, m, (c u).mpr ((b u).mp ((ho_id g R (id_refl u) ((a y).mp t)).mp r))⟩
  · obtain ⟨s, v, a, b, c⟩ := at_ γ
    exact ⟨s, (hc s).mpr ⟨γ, m, (a s).mpr (id_refl s)⟩, (b u).mpr ((c u).mp p)⟩
end Sem
end WithoutRed
end PM
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums_op q37_351 4 by (exact fun H κ => sums_37_351 ‹Good _› hU _ _ _ H κ)
by_sums_op q37_354 4 by (exact fun H κ => sums_37_354 ‹Good _› hU _ _ _ _ H κ)
