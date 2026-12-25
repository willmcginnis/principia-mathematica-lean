import PM.WithoutRed.TwoSteps.Converse
import PM.Star73
/-!
  Correlators in a structure of letters, for ✱73: `Match A B`, that some predicative one-one relation between individuals has A for its domain and B for its converse domain. Identity is
  used throughout, and in `match_sb`, the theorem of Schröder and Bernstein (✱73·8 to ✱73·85), the product `p‘κ` as well; `HU` gives both.
-/
namespace FoSearch
open Lean
elab "rawRelC% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) kC kC) t
elab "rawRelFC% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) (mkApp (mkConst ``PM.Arg.cls) kC) kC) t
elab "rawRelLC% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) (mkApp (mkConst ``PM.Arg.cls) kL) kC) t
end FoSearch
namespace PM.WithoutRed.Sem
variable {M : PStruct}
/-- `R ∈ 1 → 1` -/
@[reducible] def OneOne (x : M.den (Rl .ind)) : Prop := (∀ w : M.den .ind, (∃ y : M.den .ind, x⟪y, w⟫) → ∃ a : M.den .ind, ∀ u : M.den .ind, x⟪u, w⟫ ↔ u ≈ a) ∧
  ∀ w : M.den .ind, (∃ y : M.den .ind, x⟪w, y⟫) → ∃ a : M.den .ind, ∀ u : M.den .ind, x⟪w, u⟫ ↔ u ≈ a
@[reducible] def Match (A B : M.den .ind → Prop) : Prop := ∃ x : M.den (Rl .ind), (OneOne x ∧ ∀ u : M.den .ind, A u ↔ ∃ y : M.den .ind, x⟪u, y⟫) ∧ ∀ u : M.den .ind, B u ↔ ∃ y : M.den .ind, x⟪y, u⟫
/-- "sm" is given between classes of individuals -/
@[reducible] def simG (M : PStruct) : Prop := ∃ z : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ α β : M.den (Ty.pred1 .ind), Ho kC kC z α β ↔ Match (fun u : M.den .ind => u ε α) (fun u : M.den .ind => u ε β)
/-- the same with a predicative relation from things of the kind k to individuals, with the clauses of ✱70 and ✱71 as they stand: `ᗡ‘R` is given, and `R̆“ι‘c`, if it is given, is a unit class -/
@[reducible] def MatchI (I : M.den .ind → M.den .ind → Prop) (k : PM.Arg) (A : M.den k.ty → Prop) (B : M.den .ind → Prop) : Prop := ∃ x : M.den (Ty.pred2 k.ty .ind),
  ((((∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den k.ty, Ho k kI x c u) ∧
    ∀ w : M.den .ind, (∃ c : M.den k.ty, Ho k kI x c w) → ∃ c : M.den k.ty, ∀ d : M.den k.ty, Ho k kI x d w ↔ Same k d c) ∧
    ∀ (w : M.den k.ty) (γ : M.den (Ty.pred1 .ind)), ((∃ v : M.den .ind, Ho k kI x w v) ∧ ∀ u : M.den .ind, u ε γ ↔ Ho k kI x w u) → ∃ a : M.den .ind, ∀ u : M.den .ind, u ε γ ↔ I u a) ∧
    ∀ c : M.den k.ty, A c ↔ ∃ v : M.den .ind, Ho k kI x c v) ∧ ∀ u : M.den .ind, B u ↔ ∃ c : M.den k.ty, Ho k kI x c u
@[reducible] def MatchK (k : PM.Arg) (A : M.den k.ty → Prop) (B : M.den .ind → Prop) : Prop := MatchI (fun u v : M.den .ind => u ≈ v) k A B
@[reducible] def simK (k : PM.Arg) (M : PStruct) : Prop := ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ (α : M.den (Ty.pred1 k.ty)) (β : M.den (Ty.pred1 .ind)),
  Ho (.cls k) kC z α β ↔ MatchK k (fun c => In k α c) (fun u : M.den .ind => u ε β)
/-- `u ≈ v` written out: v has every predicative property that u has -/
@[reducible] def Idr (u v : M.den .ind) : Prop := ∀ φ : M.den (Ty.pred1 .ind), M.ap1 φ u → M.ap1 φ v
theorem idr_iff (u v : M.den .ind) : Idr u v ↔ u ≈ v := ⟨same_of, fun h φ k => Read.app1.mp (Read.imp.mp (h φ) (Read.app1.mpr k))⟩
theorem matchI_iff {k : PM.Arg} {A : M.den k.ty → Prop} {B : M.den .ind → Prop} : MatchI Idr k A B ↔ MatchK k A B :=
  exists_congr fun _ => and_congr (and_congr (and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun a => forall_congr' fun u =>
    ⟨fun h => h.trans (idr_iff u a), fun h => h.trans (idr_iff u a).symm⟩)) Iff.rfl) Iff.rfl
theorem MatchK.congr {k : PM.Arg} {A A' : M.den k.ty → Prop} {B B' : M.den .ind → Prop} (h : ∀ c, A c ↔ A' c) (h' : ∀ u, B u ↔ B' u) : MatchK k A B → MatchK k A' B' :=
  fun ⟨x, ⟨o, a⟩, b⟩ => ⟨x, ⟨o, fun c => (h c).symm.trans (a c)⟩, fun u => (h' u).symm.trans (b u)⟩
theorem Match.congr {A A' B B' : M.den .ind → Prop} (h : ∀ c, A c ↔ A' c) (h' : ∀ u, B u ↔ B' u) : Match A B → Match A' B' :=
  fun ⟨x, ⟨o, a⟩, b⟩ => ⟨x, ⟨o, fun c => (h c).symm.trans (a c)⟩, fun u => (h' u).symm.trans (b u)⟩
/-- what `SimF`, and the formula for things of the kind k, come to, word for word -/
@[reducible] def simR (M : PStruct) : Prop := ∃ z : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ α β : M.den (Ty.pred1 .ind),
  (∃ x : M.den (Rl .ind), (((∀ w u v : M.den .ind, (M.ap2 x u w ∧ M.ap2 x v w) → Idr u v) ∧ ∀ w u v : M.den .ind, (M.ap2 x w u ∧ M.ap2 x w v) → Idr u v) ∧
    ∀ u : M.den .ind, M.ap1 α u ↔ ∃ v : M.den .ind, M.ap2 x u v) ∧ ∀ u : M.den .ind, M.ap1 β u ↔ ∃ v : M.den .ind, M.ap2 x v u) ↔ M.ap2 z α β
@[reducible] def simKR (k : PM.Arg) (M : PStruct) : Prop := ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ (α : M.den (Ty.pred1 k.ty)) (β : M.den (Ty.pred1 .ind)),
  MatchI Idr k (fun c => In k α c) (fun u : M.den .ind => u ε β) ↔ M.ap2 z α β
abbrev simCR := simKR kC
abbrev simLR := simKR kL
theorem simK_of {k : PM.Arg} : simKR k M → simK k M := fun ⟨z, h⟩ => ⟨z, fun α β => ho_of_table (.cls k) kC (fun α β => (h α β).symm.trans matchI_iff)
  (fun _ _ _ _ s t => ⟨MatchK.congr s t, MatchK.congr (fun c => (s c).symm) fun u => (t u).symm⟩) α β⟩
theorem matchK_of {k : PM.Arg} (x : M.den (Ty.pred2 k.ty .ind)) {F : M.den k.ty → M.den .ind → Prop} {A : M.den k.ty → Prop} {B : M.den .ind → Prop} (hx : ∀ c v, Ho k kI x c v ↔ F c v)
    (h1 : ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ ∃ c, F c u) (h2 : ∀ c d v, F c v → (F d v ↔ Same k d c)) (h3 : ∀ c u v, F c v → F c u → u ≈ v)
    (h4 : ∀ (c : M.den k.ty) (u v : M.den .ind), u ≈ v → F c v → F c u) (hA : ∀ c, A c ↔ ∃ v, F c v) (hB : ∀ u, B u ↔ ∃ c, F c u) : MatchK k A B :=
  have ⟨z, hz⟩ := h1
  ⟨x, ⟨⟨⟨⟨z, fun u => (hz u).trans (exists_congr fun c => (hx c u).symm)⟩, fun w ⟨c, m⟩ => ⟨c, fun d => (hx d w).trans (h2 c d w ((hx c w).mp m))⟩⟩,
    fun w γ ⟨⟨v, m⟩, hγ⟩ => ⟨v, fun u => (hγ u).trans ((hx w u).trans ⟨fun l => h3 w u v ((hx w v).mp m) l, fun e => h4 w u v e ((hx w v).mp m)⟩)⟩⟩,
    fun c => (hA c).trans (exists_congr fun v => (hx c v).symm)⟩, fun u => (hB u).trans (exists_congr fun c => (hx c u).symm)⟩
theorem Match.symm {A B : M.den .ind → Prop} (g : Good M) : Match A B → Match B A := fun ⟨x, ⟨o, a⟩, b⟩ => by
  obtain ⟨y, hy⟩ := rel% fun u v => x⟪v, u⟫
  exact ⟨y, ⟨⟨fun w ⟨z, k⟩ => have ⟨c, hc⟩ := o.2 w ⟨z, (hy z w).mp k⟩; ⟨c, fun u => (hy u w).trans (hc u)⟩,
    fun w ⟨z, k⟩ => have ⟨c, hc⟩ := o.1 w ⟨z, (hy w z).mp k⟩; ⟨c, fun u => (hy w u).trans (hc u)⟩⟩, fun u => (b u).trans (exists_congr fun v => (hy u v).symm)⟩,
    fun u => (a u).trans (exists_congr fun v => (hy v u).symm)⟩
/-- a relation that is one-one as far as it goes from things to the same thing -/
theorem oneOne_of (g : Good M) (x : M.den (Rl .ind)) (h : ∀ u u' w : M.den .ind, x⟪u, w⟫ → x⟪u', w⟫ → u ≈ u') (k : ∀ w u u' : M.den .ind, x⟪w, u⟫ → x⟪w, u'⟫ → u ≈ u') : OneOne x :=
  ⟨fun w ⟨a, m⟩ => ⟨a, fun u => ⟨fun l => h _ _ _ l m, fun e => ho_subl g _ x (symm g e) m⟩⟩, fun w ⟨a, m⟩ => ⟨a, fun u => ⟨fun l => k _ _ _ l m, fun e => ho_subr g _ x (symm g e) m⟩⟩⟩
theorem OneOne.left {x : M.den (Rl .ind)} (g : Good M) (o : OneOne x) {u u' w : M.den .ind} (a : x⟪u, w⟫) (b : x⟪u', w⟫) : u ≈ u' :=
  have ⟨_, hc⟩ := o.1 w ⟨u, a⟩; id_trans ((hc u).mp a) (symm g ((hc u').mp b))
theorem OneOne.right {x : M.den (Rl .ind)} (g : Good M) (o : OneOne x) {w u u' : M.den .ind} (a : x⟪w, u⟫) (b : x⟪w, u'⟫) : u ≈ u' :=
  have ⟨_, hc⟩ := o.2 w ⟨u, a⟩; id_trans ((hc u).mp a) (symm g ((hc u').mp b))
theorem simG_of (g : Good M) : simR M → simG M := fun ⟨z, h⟩ => ⟨z, fun α β => ho_of_table kC kC (fun α β => (h α β).symm.trans (exists_congr fun x => and_congr (and_congr
    ⟨fun o => oneOne_of g x (fun u v w a b => (idr_iff u v).mp (o.1 w u v ⟨a, b⟩)) fun w u v a b => (idr_iff u v).mp (o.2 w u v ⟨a, b⟩),
      fun o => ⟨fun _ u v a => (idr_iff u v).mpr (o.left g a.1 a.2), fun _ u v a => (idr_iff u v).mpr (o.right g a.1 a.2)⟩⟩ Iff.rfl) Iff.rfl))
  (fun _ _ _ _ s t => ⟨Match.congr s t, Match.congr (fun c => (s c).symm) fun u => (t u).symm⟩) α β⟩
/-- and back: what holds of α and β by ✱20·01 is itself a table -/
theorem simR_of (g : Good M) : simG M → simR M := fun ⟨z, h⟩ =>
  have ⟨z', h'⟩ : ∃ z' : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ α β, M.ap2 z' α β ↔ Ho kC kC z α β := rawRelC% fun α β => Ho kC kC z α β
  ⟨z', fun α β => Iff.trans (exists_congr fun x => and_congr (and_congr
    ⟨fun o => oneOne_of g x (fun u v w a b => (idr_iff u v).mp (o.1 w u v ⟨a, b⟩)) fun w u v a b => (idr_iff u v).mp (o.2 w u v ⟨a, b⟩),
      fun o => ⟨fun _ u v a => (idr_iff u v).mpr (o.left g a.1 a.2), fun _ u v a => (idr_iff u v).mpr (o.right g a.1 a.2)⟩⟩ Iff.rfl) Iff.rfl) ((h α β).symm.trans (h' α β).symm)⟩
theorem simCR_of (g : Good M) : simK kC M → simCR M := fun ⟨z, h⟩ =>
  have ⟨z', h'⟩ : ∃ z' : M.den (Ty.pred2 (Ty.pred1 (Ty.pred1 .ind)) (Ty.pred1 .ind)), ∀ α β, M.ap2 z' α β ↔ Ho (.cls kC) kC z α β := rawRelFC% fun α β => Ho (.cls kC) kC z α β
  ⟨z', fun α β => matchI_iff.trans ((h α β).symm.trans (h' α β).symm)⟩
theorem simLR_of (g : Good M) : simK kL M → simLR M := fun ⟨z, h⟩ =>
  have ⟨z', h'⟩ : ∃ z' : M.den (Ty.pred2 (Ty.pred1 (Rl .ind)) (Ty.pred1 .ind)), ∀ α β, M.ap2 z' α β ↔ Ho (.cls kL) kC z α β := rawRelLC% fun α β => Ho (.cls kL) kC z α β
  ⟨z', fun α β => matchI_iff.trans ((h α β).symm.trans (h' α β).symm)⟩
theorem match_comp (g : Good M) {A B C : M.den .ind → Prop} : Match A B → Match B C → Match A C := fun ⟨x, ⟨o, a⟩, b⟩ ⟨y, ⟨p, c⟩, d⟩ => by
  obtain ⟨z, hz⟩ := rel% fun u v => ∃ w : M.den .ind, x⟪u, w⟫ ∧ y⟪w, v⟫
  refine ⟨z, ⟨oneOne_of g z (fun u u' w h k => ?_) (fun w u u' h k => ?_), fun u => ⟨fun h => ?_, fun ⟨v, h⟩ => ?_⟩⟩, fun u => ⟨fun h => ?_, fun ⟨v, h⟩ => ?_⟩⟩
  · have ⟨s, h1, h2⟩ := (hz _ _).mp h; have ⟨t, k1, k2⟩ := (hz _ _).mp k
    exact o.left g h1 (ho_subr g _ x (p.left g k2 h2) k1)
  · have ⟨s, h1, h2⟩ := (hz _ _).mp h; have ⟨t, k1, k2⟩ := (hz _ _).mp k
    exact p.right g h2 (ho_subl g _ y (o.right g k1 h1) k2)
  · have ⟨w, h1⟩ := (a u).mp h; have ⟨v, h2⟩ := (c w).mp ((b w).mpr ⟨u, h1⟩)
    exact ⟨v, (hz u v).mpr ⟨w, h1, h2⟩⟩
  · have ⟨w, h1, _⟩ := (hz u v).mp h; exact (a u).mpr ⟨w, h1⟩
  · have ⟨w, h1⟩ := (d u).mp h; have ⟨v, h2⟩ := (b w).mp ((c w).mpr ⟨u, h1⟩)
    exact ⟨v, (hz v u).mpr ⟨w, h2, h1⟩⟩
  · have ⟨w, _, h1⟩ := (hz v u).mp h; exact (d u).mpr ⟨w, h1⟩
theorem match_same (g : Good M) (h : Idt M) (α : M.den (Ty.pred1 .ind)) : Match (fun u : M.den .ind => u ε α) (fun u : M.den .ind => u ε α) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨z, hz⟩ := rel% fun u v => u ε α ∧ i⟪u, v⟫
  have hz := fun u v => (hz u v).trans (and_congr Iff.rfl (hi u v))
  exact ⟨z, ⟨oneOne_of g z (fun u u' w h k => id_trans ((hz _ _).mp h).2 (symm g ((hz _ _).mp k).2)) (fun w u u' h k => id_trans (symm g ((hz _ _).mp h).2) ((hz _ _).mp k).2),
    fun u => ⟨fun h => ⟨u, (hz u u).mpr ⟨h, id_refl u⟩⟩, fun ⟨v, h⟩ => ((hz u v).mp h).1⟩⟩, fun u => ⟨fun h => ⟨u, (hz u u).mpr ⟨h, id_refl u⟩⟩, fun ⟨v, h⟩ => in_sub g α ((hz v u).mp h).2 ((hz v u).mp h).1⟩⟩
/-- ✱73·8: the classes α contained in `D‘R` that contain `β − ᗡ‘R` and `R̆“α` -/
@[reducible] def Chain (R : M.den (Rl .ind)) (β α : M.den (Ty.pred1 .ind)) : Prop :=
  ((∀ x : M.den .ind, x ε α → ∃ y : M.den .ind, R⟪x, y⟫) ∧ ∀ x : M.den .ind, (x ε β ∧ ¬ ∃ y : M.den .ind, R⟪y, x⟫) → x ε α) ∧ ∀ x : M.den .ind, (∃ y : M.den .ind, y ε α ∧ R⟪y, x⟫) → x ε α
section
variable {R : M.den (Rl .ind)} {β : M.den (Ty.pred1 .ind)} {κ : M.den (Ty.pred1 (Ty.pred1 .ind))}
theorem chain_whole (h1 : ∀ x : M.den .ind, (∃ y : M.den .ind, R⟪y, x⟫) → x ε β) (h2 : ∀ x : M.den .ind, x ε β → ∃ y : M.den .ind, R⟪x, y⟫) : Chain R β β := ⟨⟨h2, fun _ h => h.1⟩, fun x ⟨y, _, h⟩ => h1 x ⟨y, h⟩⟩
/-- the premisses of ✱73·81 to ·85 -/
@[reducible] def Prem (R : M.den (Rl .ind)) (β : M.den (Ty.pred1 .ind)) : Prop := (∀ x : M.den .ind, (∃ y : M.den .ind, R⟪y, x⟫) → x ε β) ∧ ∀ x : M.den .ind, x ε β → ∃ y : M.den .ind, R⟪x, y⟫
@[reducible] def IsProd (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) (z : M.den (Ty.pred1 .ind)) : Prop := ∀ u : M.den .ind, u ε z ↔ ∀ α : M.den (Ty.pred1 .ind), α ε₁ κ → u ε α
variable {z : M.den (Ty.pred1 .ind)}
/-- ✱73·81 -/
theorem chain_prod (h : Prem R β) (hκ : ∀ α : M.den (Ty.pred1 .ind), α ε₁ κ ↔ Chain R β α) (hz : IsProd κ z) : z ε₁ κ :=
  (hκ z).mpr ⟨⟨fun x k => h.2 x ((hz x).mp k β ((hκ β).mpr (chain_whole h.1 h.2))), fun x k => (hz x).mpr fun α a => ((hκ α).mp a).1.2 x k⟩,
    fun x ⟨y, k, l⟩ => (hz x).mpr fun α a => ((hκ α).mp a).2 x ⟨y, (hz y).mp k α a, l⟩⟩
/-- ✱73·83: `p‘κ = (β − ᗡ‘R) ∪ R̆“p‘κ` -/
theorem chain_split (g : Good M) (hi : Idt M) (h : Prem R β) (hκ : ∀ α : M.den (Ty.pred1 .ind), α ε₁ κ ↔ Chain R β α) (hz : IsProd κ z) (u : M.den .ind) :
    u ε z ↔ (u ε β ∧ ¬ ∃ y : M.den .ind, R⟪y, u⟫) ∨ ∃ y : M.den .ind, y ε z ∧ R⟪y, u⟫ := by
  have c := (hκ z).mp (chain_prod h hκ hz)
  refine ⟨fun k => Classical.byContradiction fun n => ?_, fun k => k.elim (c.1.2 u) (c.2 u)⟩
  obtain ⟨i, hi⟩ := hi
  obtain ⟨α, hα⟩ := class% fun x => x ε z ∧ ¬ i⟪x, u⟫
  have hα := fun x => (hα x).trans (and_congr Iff.rfl (not_congr (hi x u)))
  have o : Chain R β α := ⟨⟨fun x a => c.1.1 x ((hα x).mp a).1, fun x a => (hα x).mpr ⟨c.1.2 x a, fun e => n (.inl ⟨in_sub g β e a.1, fun ⟨y, l⟩ => a.2 ⟨y, ho_subr g _ R (symm g e) l⟩⟩)⟩⟩,
    fun x ⟨y, a, l⟩ => (hα x).mpr ⟨c.2 x ⟨y, ((hα y).mp a).1, l⟩, fun e => n (.inr ⟨y, ((hα y).mp a).1, ho_subr g _ R e l⟩)⟩⟩
  exact ((hα u).mp ((hz u).mp k α ((hκ α).mpr o))).2 (id_refl u)
/-- ✱73·841, its first half: β has a correlator with `ᗡ‘R` -/
theorem match_chain (g : Good M) (hi : Idt M) (o : OneOne R) (h : Prem R β) (hκ : ∀ α : M.den (Ty.pred1 .ind), α ε₁ κ ↔ Chain R β α) (hz : IsProd κ z) :
    Match (fun u : M.den .ind => u ε β) (fun u : M.den .ind => ∃ y : M.den .ind, R⟪y, u⟫) := by
  have c := (hκ z).mp (chain_prod h hκ hz)
  have sp := chain_split g hi h hκ hz
  have zb (u : M.den .ind) (k : u ε z) : u ε β := (hz u).mp k β ((hκ β).mpr (chain_whole h.1 h.2))
  obtain ⟨i, hi⟩ := hi
  obtain ⟨S, hS⟩ := rel% fun u v => (u ε z ∧ R⟪u, v⟫) ∨ (¬ u ε z ∧ u ε β ∧ i⟪u, v⟫)
  have hS := fun u v => (hS u v).trans (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hi u v))))
  have nz {u v : M.den .ind} (e : u ≈ v) (k : ¬ u ε z) : ¬ v ε z := fun l => k (in_sub g z (symm g e) l)
  refine ⟨S, ⟨oneOne_of g S (fun u u' w a b => ?_) (fun w u u' a b => ?_), fun u => ⟨fun a => ?_, fun ⟨v, a⟩ => ?_⟩⟩, fun u => ⟨fun ⟨y, a⟩ => ?_, fun ⟨v, a⟩ => ?_⟩⟩
  · rcases (hS _ _).mp a with ⟨a1, a2⟩ | ⟨a1, _, a2⟩ <;> rcases (hS _ _).mp b with ⟨b1, b2⟩ | ⟨b1, _, b2⟩
    · exact o.left g a2 b2
    · exact absurd (c.2 _ ⟨_, a1, a2⟩) (nz b2 b1)
    · exact absurd (c.2 _ ⟨_, b1, b2⟩) (nz a2 a1)
    · exact id_trans a2 (symm g b2)
  · rcases (hS _ _).mp a with ⟨a1, a2⟩ | ⟨a1, _, a2⟩ <;> rcases (hS _ _).mp b with ⟨b1, b2⟩ | ⟨b1, _, b2⟩
    · exact o.right g a2 b2
    · exact absurd a1 b1
    · exact absurd b1 a1
    · exact id_trans (symm g a2) b2
  · by_cases k : u ε z
    · have ⟨y, l⟩ := c.1.1 u k; exact ⟨y, (hS u y).mpr (.inl ⟨k, l⟩)⟩
    · exact ⟨u, (hS u u).mpr (.inr ⟨k, a, id_refl u⟩)⟩
  · exact ((hS u v).mp a).elim (fun k => zb u k.1) fun k => k.2.1
  · by_cases k : u ε z
    · exact ((sp u).mp k).elim (fun l => absurd ⟨y, a⟩ l.2) fun ⟨x, l, m⟩ => ⟨x, (hS x u).mpr (.inl ⟨l, m⟩)⟩
    · exact ⟨u, (hS u u).mpr (.inr ⟨k, h.1 u ⟨y, a⟩, id_refl u⟩)⟩
  · refine ((hS v u).mp a).elim (fun k => ⟨v, k.2⟩) fun ⟨k, l, e⟩ => Classical.byContradiction fun n => nz e k ((sp u).mpr (.inl ⟨in_sub g β e l, n⟩))
/-- a one-one relation correlates its domain and its converse domain -/
theorem match_rel (o : OneOne R) : Match (fun u : M.den .ind => ∃ y : M.den .ind, R⟪u, y⟫) (fun u : M.den .ind => ∃ y : M.den .ind, R⟪y, u⟫) := ⟨R, ⟨o, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
/-- ✱73·85: the classes of ✱73·8 make up a given class -/
theorem match_sb (g : Good M) (hU : sumU M) (o : OneOne R) (h : Prem R β) : Match (fun u : M.den .ind => u ε β) (fun u : M.den .ind => ∃ y : M.den .ind, R⟪y, u⟫) := by
  obtain ⟨κ, hκ⟩ := fam% fun α => ((∀ x : M.den .ind, x ε α → ∃ y : M.den .ind, R⟪x, y⟫) ∧ ∀ x : M.den .ind, (x ε β ∧ ¬ ∃ y : M.den .ind, R⟪y, x⟫) → x ε α) ∧ ∀ x : M.den .ind, (∃ y : M.den .ind, y ε α ∧ R⟪y, x⟫) → x ε α
  obtain ⟨z, hz⟩ := prod_cls g hU κ
  exact match_chain g (idt_of_sums g hU) o h hκ hz
/-- ✱73·87 -/
theorem match_two (g : Good M) (hU : sumU M) {T : M.den (Rl .ind)} (o : OneOne R) (p : OneOne T) (h : ∀ x : M.den .ind, (∃ y : M.den .ind, R⟪y, x⟫) → ∃ y : M.den .ind, T⟪x, y⟫)
    (k : ∀ x : M.den .ind, (∃ y : M.den .ind, T⟪y, x⟫) → ∃ y : M.den .ind, R⟪x, y⟫) :
    Match (fun u : M.den .ind => ∃ y : M.den .ind, R⟪u, y⟫) (fun u : M.den .ind => ∃ y : M.den .ind, T⟪u, y⟫) := by
  obtain ⟨Q, hQ⟩ := rel% fun u v => ∃ w : M.den .ind, R⟪u, w⟫ ∧ T⟪w, v⟫
  obtain ⟨β, hβ⟩ := class% fun u => ∃ y : M.den .ind, T⟪y, u⟫
  have q : OneOne Q := oneOne_of g Q (fun u u' w a b => have ⟨_, a1, a2⟩ := (hQ _ _).mp a; have ⟨_, b1, b2⟩ := (hQ _ _).mp b; o.left g a1 (ho_subr g _ R (p.left g b2 a2) b1))
    fun w u u' a b => have ⟨_, a1, a2⟩ := (hQ _ _).mp a; have ⟨_, b1, b2⟩ := (hQ _ _).mp b; p.right g a2 (ho_subl g _ T (o.right g b1 a1) b2)
  have d (u : M.den .ind) : (∃ y : M.den .ind, Q⟪u, y⟫) ↔ ∃ y : M.den .ind, R⟪u, y⟫ := ⟨fun ⟨y, a⟩ => have ⟨w, a1, _⟩ := (hQ _ _).mp a; ⟨w, a1⟩,
    fun ⟨w, a⟩ => have ⟨v, b⟩ := h w ⟨u, a⟩; ⟨v, (hQ u v).mpr ⟨w, a, b⟩⟩⟩
  have m := match_sb (β := β) g hU q ⟨fun x ⟨y, a⟩ => have ⟨w, _, b⟩ := (hQ _ _).mp a; (hβ x).mpr ⟨w, b⟩, fun x a => (d x).mpr (k x ((hβ x).mp a))⟩
  have n := match_comp g (match_rel q) (Match.symm g m)
  have ⟨x, a, b⟩ := match_comp g n (⟨T, ⟨p, fun _ => Iff.rfl⟩, fun u => hβ u⟩ |> Match.symm g)
  exact ⟨x, ⟨a.1, fun u => (d u).symm.trans (a.2 u)⟩, b⟩
/-- ✱73·88: from ✱73·87, for the domains of a correlator of A with C and of one of B with D -/
theorem match_crossed (g : Good M) (hU : sumU M) {A B C D : M.den .ind → Prop} (m : Match A C) (n : Match B D) (h : ∀ x : M.den .ind, C x → B x) (k : ∀ x : M.den .ind, D x → A x) : Match A B :=
  have ⟨_, ⟨o, a⟩, c⟩ := m
  have ⟨_, ⟨p, b⟩, d⟩ := n
  Match.congr (fun u => (a u).symm) (fun u => (b u).symm) (match_two g hU o p (fun x l => (b x).mp (h x ((c x).mpr l))) fun x l => (a x).mp (k x ((d x).mpr l)))
/-- R with its converse domain limited to β, where `E!R‘v` for the members v of β, and different ones have different `R‘v` -/
theorem match_limit (g : Good M) (x : M.den (Rl .ind)) (hx : ∀ u v : M.den .ind, x⟪u, v⟫ ↔ (R⟪u, v⟫ ∧ v ε β)) (a : ∀ v : M.den .ind, v ε β → ∃ z : M.den .ind, ∀ u : M.den .ind, R⟪u, v⟫ ↔ u ≈ z)
    (b : ∀ v w u : M.den .ind, v ε β → w ε β → R⟪u, v⟫ → R⟪u, w⟫ → v ≈ w) :
    (OneOne x ∧ ∀ u : M.den .ind, (∃ v : M.den .ind, v ε β ∧ R⟪u, v⟫) ↔ ∃ v : M.den .ind, x⟪u, v⟫) ∧ ∀ u : M.den .ind, u ε β ↔ ∃ v : M.den .ind, x⟪v, u⟫ :=
  ⟨⟨oneOne_of g x (fun _ _ w h k => have ⟨_, hz⟩ := a w ((hx _ _).mp h).2; id_trans ((hz _).mp ((hx _ _).mp h).1) (symm g ((hz _).mp ((hx _ _).mp k).1)))
      (fun w _ _ h k => b _ _ w ((hx _ _).mp h).2 ((hx _ _).mp k).2 ((hx _ _).mp h).1 ((hx _ _).mp k).1),
    fun u => ⟨fun ⟨v, h, k⟩ => ⟨v, (hx u v).mpr ⟨k, h⟩⟩, fun ⟨v, h⟩ => ⟨v, ((hx u v).mp h).2, ((hx u v).mp h).1⟩⟩⟩,
    fun u => ⟨fun h => have ⟨z, hz⟩ := a u h; ⟨z, (hx z u).mpr ⟨(hz z).mpr (id_refl z), h⟩⟩, fun ⟨v, h⟩ => ((hx v u).mp h).2⟩⟩
/-- ✱73·69: R, and identity on a class γ that has nothing in common with its domain or its converse domain -/
theorem match_union (g : Good M) {α γ : M.den (Ty.pred1 .ind)} (x : M.den (Rl .ind)) (hx : ∀ u v : M.den .ind, x⟪u, v⟫ ↔ (R⟪u, v⟫ ∨ (u ≈ v ∧ v ε γ))) (o : OneOne R)
    (a : ∀ u : M.den .ind, u ε α ↔ ∃ y : M.den .ind, R⟪u, y⟫) (b : ∀ u : M.den .ind, u ε β ↔ ∃ y : M.den .ind, R⟪y, u⟫) (c : ∀ u : M.den .ind, ¬ (u ε α ∧ u ε γ)) (d : ∀ u : M.den .ind, ¬ (u ε β ∧ u ε γ)) :
    (OneOne x ∧ ∀ u : M.den .ind, (u ε α ∨ u ε γ) ↔ ∃ v : M.den .ind, x⟪u, v⟫) ∧ ∀ u : M.den .ind, (u ε β ∨ u ε γ) ↔ ∃ v : M.den .ind, x⟪v, u⟫ := by
  refine ⟨⟨oneOne_of g x (fun u u' w h k => ?_) (fun w u u' h k => ?_), fun u => ⟨fun h => ?_, fun ⟨v, h⟩ => ?_⟩⟩, fun u => ⟨fun h => ?_, fun ⟨v, h⟩ => ?_⟩⟩
  · rcases (hx _ _).mp h with h | ⟨h, h'⟩ <;> rcases (hx _ _).mp k with k | ⟨k, k'⟩
    · exact o.left g h k
    · exact absurd ⟨(b w).mpr ⟨u, h⟩, k'⟩ (d w)
    · exact absurd ⟨(b w).mpr ⟨u', k⟩, h'⟩ (d w)
    · exact id_trans h (symm g k)
  · rcases (hx _ _).mp h with h | ⟨h, h'⟩ <;> rcases (hx _ _).mp k with k | ⟨k, k'⟩
    · exact o.right g h k
    · exact absurd ⟨(a w).mpr ⟨u, h⟩, in_sub g γ (symm g k) k'⟩ (c w)
    · exact absurd ⟨(a w).mpr ⟨u', k⟩, in_sub g γ (symm g h) h'⟩ (c w)
    · exact id_trans (symm g h) k
  · exact h.elim (fun h => have ⟨y, k⟩ := (a u).mp h; ⟨y, (hx u y).mpr (.inl k)⟩) fun h => ⟨u, (hx u u).mpr (.inr ⟨id_refl u, h⟩)⟩
  · exact ((hx u v).mp h).imp (fun k => (a u).mpr ⟨v, k⟩) fun k => in_sub g γ (symm g k.1) k.2
  · exact h.elim (fun h => have ⟨y, k⟩ := (b u).mp h; ⟨y, (hx y u).mpr (.inl k)⟩) fun h => ⟨u, (hx u u).mpr (.inr ⟨id_refl u, h⟩)⟩
  · exact ((hx v u).mp h).imp (fun k => (b u).mpr ⟨v, k⟩) fun k => k.2
/-- the couples and the unit classes of the members of α, with the members: F c v says that c is that of v -/
theorem matchK_units (g : Good M) {k : PM.Arg} {α : M.den (Ty.pred1 .ind)} (x : M.den (Ty.pred2 k.ty .ind)) {F : M.den k.ty → M.den .ind → Prop} (hx : ∀ c v, Ho k kI x c v ↔ (v ε α ∧ F c v))
    (h1 : ∀ v : M.den .ind, ∃ c, F c v) (h2 : ∀ c d v, F c v → (F d v ↔ Same k d c)) (h3 : ∀ c u v, F c v → F c u → u ≈ v) (h4 : ∀ (c : M.den k.ty) (u v : M.den .ind), u ≈ v → F c v → F c u) :
    MatchK k (fun c => ∃ v : M.den .ind, v ε α ∧ F c v) (fun u : M.den .ind => u ε α) :=
  have a (u : M.den .ind) : u ε α ↔ ∃ c, u ε α ∧ F c u := ⟨fun h => have ⟨c, k⟩ := h1 u; ⟨c, h, k⟩, fun ⟨_, h⟩ => h.1⟩
  matchK_of x hx ⟨α, a⟩ (fun c d v h => ⟨fun k => (h2 c d v h.2).mp k.2, fun k => ⟨h.1, (h2 c d v h.2).mpr k⟩⟩) (fun c u v h k => h3 c u v h.2 k.2)
    (fun c u v e h => ⟨in_sub g α (symm g e) h.1, h4 c u v e h.2⟩) (fun _ => Iff.rfl) a
end
end PM.WithoutRed.Sem
open PM PM.WithoutRed PM.WithoutRed.Sem
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- `withProof` of Converse.lean, but that B is read where identity, i, is at hand -/
def withProofI (B semB : Name) (c : Name) (t : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionT c V fun xs p => do
    let prem (V : Expr) := mkApp3 (mkConst ``QF.and) V (mkApp (mkConst ``PM.WithoutRed.HU) V) (mkApp (mkConst B) V)
    let p' := mkApp3 (mkConst ``QF.imp) V (prem V) p
    let pf ← FromModels.deriveAt V S hS p' fun M g => do
      let V' := mkApp (mkConst ``PStruct.den) M
      let q ← propositionOf c V' fun ys p => return p.replaceFVars ys xs
      let hol (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
      let u := mkApp (mkConst ``PM.WithoutRed.HU) V'; let b := mkApp (mkConst B) V'
      let tU := mkApp (mkConst ``Sem.sumU) M; let tB := mkApp (mkConst semB) M
      let read (c : Case) (q h ty : Expr) : TermElabM Expr := do let r ← readIn M g c q; mkExpectedTypeHint (← mkAppM ``Iff.mp #[r.pf, h]) ty
      let f ← withLocalDeclD `h (hol (prem V')) fun h => do
        let a ← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, u, b], h]
        let inner ← withLocalDeclD `hU tU fun hU => do
          let idt ← mkAppM ``Sem.idt_of_sums #[g, hU]
          withLocalDeclD `i (mkApp2 (mkConst ``PStruct.den) M (mkApp2 (mkConst ``Ty.pred2) letterI letterI)) fun i => do
            withLocalDeclD `hi (← hiType M i) fun hi => do
              let e ← withLocalDeclD `hB tB fun hB => do mkLambdaFVars #[hB] (← solveS M g hU none (.yes i hi) q t)
              let e := mkApp e (← read (.yes i hi) b (← mkAppM ``And.right #[a]) tB)
              mkLambdaFVars #[hU] (← exElim M (hol q) idt (← mkLambdaFVars #[i, hi] e))
        mkLambdaFVars #[h] (mkApp inner (← read (.no (mkConst ``True)) u (← mkAppM ``And.left #[a]) tU))
      mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, prem V', q], f]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs pf)
end SymbolReader
namespace PM.WithoutRed
open QF
section
variable {V : Ty → Type}
@[reducible] def OneOneF (R : V (Rl .ind)) : QF V := QF.and (.all fun w => .all fun u => .all fun v => imp (QF.and (.app2 R u w) (.app2 R v w)) (ident u v))
  (.all fun w => .all fun u => .all fun v => imp (QF.and (.app2 R w u) (.app2 R w v)) (ident u v))
end
/-- α sm β, for classes of individuals: some predicative one-one relation has them for its domain and its converse domain -/
@[reducible] def SimT (V : Ty → Type) (α β : V (Ty.pred1 .ind)) : QF V :=
  QF.ex fun R : V (Rl .ind) => QF.and (QF.and (OneOneF R) (.all fun u => iff (.app1 α u) (QF.ex fun v => .app2 R u v))) (.all fun u => iff (.app1 β u) (QF.ex fun v => .app2 R v u))
/-- "sm" is given between classes of individuals: some predicative relation agrees with it -/
@[reducible] def SimF (V : Ty → Type) : QF V := QF.ex fun z : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) => .all fun α => .all fun β => iff (SimT V α β) (.app2 z α β)
/-- a function of things of the type T applied by ✱20·01 or ✱21·01, e being agreement in all values -/
@[reducible] def OfSame {V : Ty → Type} {T : Ty} (e : V T → V T → QF V) (F : V T → QF V) (c : V T) : QF V := QF.ex fun d => QF.and (e c d) (F d)
/-- α sm β, for α a class of things of the type T, by ✱73·01, ✱71·03 and ✱70·01 as they stand: `ᗡ‘R` is given, every `R⃗‘w` that exists is a unit class, and so is every `R̆⃗‘w` that is given -/
@[reducible] def SimAtT {V : Ty → Type} (T : Ty) (e : V T → V T → QF V) (α : V (Ty.pred1 T)) (β : V (Ty.pred1 .ind)) : QF V :=
  QF.ex fun R : V (Ty.pred2 T .ind) => QF.and (QF.and (QF.and (QF.and (QF.ex fun γ : V (Ty.pred1 .ind) => .all fun u => iff (.app1 γ u) (QF.ex fun c => OfSame e (fun d => .app2 R d u) c))
      (.all fun w => imp (QF.ex fun c => OfSame e (fun d => .app2 R d w) c) (QF.ex fun c => .all fun d => iff (OfSame e (fun d => .app2 R d w) d) (e d c))))
      (.all fun w => .all fun γ : V (Ty.pred1 .ind) => imp (QF.and (QF.ex fun v => OfSame e (fun d => .app2 R d v) w) (.all fun u => iff (.app1 γ u) (OfSame e (fun d => .app2 R d u) w))) (QF.ex fun a => .all fun u => iff (.app1 γ u) (ident u a))))
      (.all fun c => iff (OfSame e (fun d => .app1 α d) c) (QF.ex fun v => OfSame e (fun d => .app2 R d v) c))) (.all fun u => iff (.app1 β u) (QF.ex fun c => OfSame e (fun d => .app2 R d u) c))
@[reducible] def SimAtF {V : Ty → Type} (T : Ty) (e : V T → V T → QF V) : QF V := QF.ex fun z : V (Ty.pred2 (Ty.pred1 T) (Ty.pred1 .ind)) => .all fun α => .all fun β => iff (SimAtT T e α β) (.app2 z α β)
/-- "sm" is given between classes of classes of individuals and classes of individuals; -/
@[reducible] def SimCF (V : Ty → Type) : QF V := SimAtF (Ty.pred1 .ind) fun c d => .all fun t => iff (.app1 c t) (.app1 d t)
/-- between classes of relations between individuals and classes of individuals -/
@[reducible] def SimLF (V : Ty → Type) : QF V := SimAtF (Rl .ind) fun c d => .all fun s => .all fun t => iff (.app2 c s t) (.app2 d s t)
end PM.WithoutRed
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
elab "relInd% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) kL ind0) t
/-- `beside "n" P at s : c by t`: the proposition c from `HU` and the formula P, that comes to s in a structure, where it is called `hB`; name `n_c` -/
elab "beside " n:str p:ident " at " s:ident " : " c:ident " by " t:tacticSeq : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let p ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo p
  let s ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
  big do record (Name.mkStr `PM.WithoutRed s!"{n.getString}_{number k}") (← withProofI p s k t) s!"{star k} follows from HU with {p}."
end FoSearch
