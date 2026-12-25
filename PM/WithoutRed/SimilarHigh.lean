import PM.WithoutRed.SimilarLow
/-!
  Similarity between a class of classes of relations and a class of classes, as ✱80·84 has it: that the relation `sm` is given, on the third reading. Here κ is of higher order than lam, and one class ζ of the
  kind of κ is to hold both. Put m for the class of the relations `xu` with x a member of a, for a a member of lam: one member of the kind of the members of κ, from which lam can be read. The classes of
  relations go in pairs, each with its complement, and the empty relation O is a member of one of each pair. κ is first put in order: where of a pair only the class with O in it is a member of κ, the
  other is taken in its stead, which alters no correlation but by an exchange of its terms (`swap`). Then no pair has only its class with O in κ, and m can be marked by making this so of its own pair; what κ had there, and which of the
  pair m is, is said outright, there being few cases. No class `{a : some x has T to a}` is supposed given here but that of a correlation's whole converse domain, which ✱73·02 requires.
-/
namespace PM
namespace WithoutRed
namespace Sem
set_option pm.readTables true
variable {M : PStruct}
local notation "𝒞" => Arg.cls (Arg.ind Ty.ind)
local notation "ℬ" => Arg.rel (Arg.ind Ty.ind) (Arg.ind Ty.ind)
local notation "𝒳" => Arg.cls (Arg.rel (Arg.ind Ty.ind) (Arg.ind Ty.ind))
/-- T is one-one, as ✱70·01 and ✱71 have it for a relation of this type: its converse domain is given, and so on -/
macro "one_oneₕ% " T:ident : term => `(((∃ z : M.den (Arg.cls 𝒞).ty, ∀ u : M.den (𝒞).ty, In 𝒞 z u ↔ ∃ x, Ho 𝒳 𝒞 $T x u) ∧
  ∀ (z : M.den (𝒞).ty) (x y : M.den (𝒳).ty), Ho 𝒳 𝒞 $T x z → Ho 𝒳 𝒞 $T y z → ∀ u : M.den (ℬ).ty, In ℬ x u ↔ In ℬ y u) ∧
  ∀ c : M.den (Arg.cls 𝒞).ty, (∃ x, (∃ a, Ho 𝒳 𝒞 $T x a) ∧ ∀ u : M.den (𝒞).ty, In 𝒞 c u ↔ Ho 𝒳 𝒞 $T x u) → ∃ a : M.den (𝒞).ty, ∀ u : M.den (𝒞).ty, In 𝒞 c u ↔ ∀ v : M.den .ind, v ε u ↔ v ε a)
macro "corrₕ% " T:ident κ:ident lam:ident : term => `(((one_oneₕ% $T) ∧ ∀ x : M.den (𝒳).ty, In 𝒳 $κ x ↔ ∃ a, Ho 𝒳 𝒞 $T x a) ∧ ∀ a : M.den (𝒞).ty, In 𝒞 $lam a ↔ ∃ x, Ho 𝒳 𝒞 $T x a)
/-- the complement of x is a member of ζ -/
macro "co% " ζ:ident x:ident : term => `(∃ y : M.den (𝒳).ty, (∀ S : M.den (ℬ).ty, In ℬ y S ↔ ¬ In ℬ $x S) ∧ In 𝒳 $ζ y)
/-- of x and its complement, only the one with O in it is a member of ζ -/
macro "odd% " O:ident ζ:ident x:ident : term => `((In ℬ $x $O ↔ In 𝒳 $ζ $x) ∧ (In ℬ $x $O ↔ ¬ co% $ζ $x))
/-- the members of κ put in order -/
macro "sorted% " O:ident κ:ident x:ident : term => `((In ℬ $x $O ∧ In 𝒳 $κ $x ∧ co% $κ $x) ∨ (¬ In ℬ $x $O ∧ (In 𝒳 $κ $x ∨ co% $κ $x)))
/-! What is needed of the calculus of propositions; b stands for O ∈ x, p for x ∈ κ, q for the complement of x being a member of κ. -/
section
variable {P b b' p p' q r s t u v p0 q0 : Prop}
theorem flip (h : b ↔ ¬ p) : p ↔ ¬ b := by grind
theorem same_of_co (h : p ↔ q) (e : p ↔ ¬ r) (e' : q ↔ ¬ s) : r ↔ s := by grind
theorem odd_c (a : r ↔ q) (b1 : s ↔ p) (c : b' ↔ ¬ b) (d : (b ↔ p) ∧ (b ↔ ¬ r)) : (b' ↔ q) ∧ (b' ↔ ¬ s) := by grind
theorem odd_s (a : r ↔ t) (b1 : s ↔ t) (c : b ↔ b') (e : p ↔ p') (d : (b ↔ p) ∧ (b ↔ ¬ r)) : (b' ↔ p') ∧ (b' ↔ ¬ s) := by grind
theorem sorted_there : ((b ∧ p ∧ q) ∨ (¬ b ∧ (p ∨ q))) ↔ (¬ ((b ↔ p) ∧ (b ↔ ¬ q)) ∧ p) ∨ (((b ↔ p) ∧ (b ↔ ¬ q)) ∧ q) := by grind
theorem sorted_back (c : b' ↔ ¬ b) : p ↔ (¬ ((b ↔ p) ∧ (b ↔ ¬ q)) ∧ ((b ∧ p ∧ q) ∨ (¬ b ∧ (p ∨ q)))) ∨ (((b ↔ p) ∧ (b ↔ ¬ q)) ∧ ((b' ∧ q ∧ p) ∨ (¬ b' ∧ (q ∨ p)))) := by grind
theorem odd_m (c : b' ↔ ¬ b) : ((b ↔ (P ∧ b) ∨ (¬ P ∧ ((b ∧ p ∧ q) ∨ (¬ b ∧ (p ∨ q))))) ∧ (b ↔ ¬ ((P ∧ b') ∨ (¬ P ∧ ((b' ∧ q ∧ p) ∨ (¬ b' ∧ (q ∨ p))))))) ↔ P := by grind
theorem first_m (e : P → ((p ∨ q) ↔ p0) ∧ ((p ∧ q) ↔ q0)) :
    ((P ∧ ((b ∧ q0) ∨ (¬ b ∧ p0))) ∨ (¬ P ∧ ((P ∧ b) ∨ (¬ P ∧ ((b ∧ p ∧ q) ∨ (¬ b ∧ (p ∨ q))))))) ↔ ((b ∧ p ∧ q) ∨ (¬ b ∧ (p ∨ q))) := by grind
theorem not_other (e : b ↔ ¬ r) (h : b ↔ q) (h' : r ↔ q) : False := by grind
end
theorem compl (g : Good M) (x : M.den (𝒳).ty) : ∃ y : M.den (𝒳).ty, ∀ S, In ℬ y S ↔ ¬ In ℬ x S := tab% 𝒳 fun S => ¬ In ℬ x S
theorem in_co (g : Good M) {x y : M.den (𝒳).ty} (h : ∀ S, In ℬ y S ↔ ¬ In ℬ x S) (ζ : M.den (Arg.cls 𝒳).ty) : (co% ζ x) ↔ In 𝒳 ζ y :=
  ⟨fun ⟨y', h', m⟩ => (in_congr g (k := 𝒳) ζ (fun S => (h' S).trans (h S).symm)).1 m, fun m => ⟨y, h, m⟩⟩
theorem compl_symm {x y : M.den (𝒳).ty} (h : ∀ S, In ℬ y S ↔ ¬ In ℬ x S) : ∀ S, In ℬ x S ↔ ¬ In ℬ y S := fun S => flip (h S)
theorem odd_compl (g : Good M) (O : M.den (ℬ).ty) (κ : M.den (Arg.cls 𝒳).ty) {x y : M.den (𝒳).ty} (h : ∀ S, In ℬ y S ↔ ¬ In ℬ x S) : (odd% O κ x) → odd% O κ y := fun d => odd_c (in_co g h κ) (in_co g (compl_symm h) κ) (h O) d
theorem odd_congr (g : Good M) (O : M.den (ℬ).ty) (κ : M.den (Arg.cls 𝒳).ty) {x y : M.den (𝒳).ty} (h : Same 𝒳 x y) : (odd% O κ x) → odd% O κ y := fun d => by
  obtain ⟨x', hx⟩ := compl g x
  exact odd_s (in_co g hx κ) (in_co g (x := y) (fun S => (hx S).trans (not_congr (h S))) κ) (h O) (in_congr g (k := 𝒳) κ h) d
theorem swap (g : Good M) (O : M.den (ℬ).ty) (κ : M.den (Arg.cls 𝒳).ty) (T : M.den (Arg.rel 𝒳 𝒞).ty) (n : one_oneₕ% T) : ∃ T' : M.den (Arg.rel 𝒳 𝒞).ty, (one_oneₕ% T') ∧
    (∀ x, (∃ a, Ho 𝒳 𝒞 T' x a) ↔ (¬ (odd% O κ x) ∧ ∃ a, Ho 𝒳 𝒞 T x a) ∨ ((odd% O κ x) ∧ ∃ y : M.den (𝒳).ty, (∀ S, In ℬ y S ↔ ¬ In ℬ x S) ∧ ∃ a, Ho 𝒳 𝒞 T y a)) ∧ ∀ a, (∃ x, Ho 𝒳 𝒞 T' x a) ↔ ∃ x, Ho 𝒳 𝒞 T x a := by
  obtain ⟨T', h⟩ := tab% (.rel 𝒳 𝒞) fun x a => (¬ (odd% O κ x) ∧ Ho 𝒳 𝒞 T x a) ∨ ((odd% O κ x) ∧ ∃ y : M.den (𝒳).ty, (∀ S : M.den (ℬ).ty, In ℬ y S ↔ ¬ In ℬ x S) ∧ Ho 𝒳 𝒞 T y a)
  have cod : ∀ a, (∃ x, Ho 𝒳 𝒞 T' x a) ↔ ∃ x, Ho 𝒳 𝒞 T x a := fun a => by
    refine ⟨fun ⟨x, p⟩ => ((h x a).1 p).elim (fun p => ⟨x, p.2⟩) (fun ⟨_, y, _, p⟩ => ⟨y, p⟩), fun ⟨x, p⟩ => ?_⟩
    by_cases d : odd% O κ x
    · obtain ⟨y, hy⟩ := compl g x
      exact ⟨y, (h y a).2 (.inr ⟨odd_compl g O κ hy d, x, compl_symm hy, p⟩)⟩
    · exact ⟨x, (h x a).2 (.inl ⟨d, p⟩)⟩
  obtain ⟨⟨⟨z, hz⟩, f⟩, r⟩ := n
  refine ⟨T', ⟨⟨⟨z, fun a => (hz a).trans (cod a).symm⟩, fun a x y p q => ?_⟩, fun c ⟨x, ⟨a, p⟩, e⟩ => ?_⟩, fun x => ⟨fun ⟨a, p⟩ => ((h x a).1 p).imp (fun p => ⟨p.1, a, p.2⟩) (fun ⟨d, y, e, p⟩ => ⟨d, y, e, a, p⟩), fun k => ?_⟩, cod⟩
  · rcases (h x a).1 p with ⟨d, p⟩ | ⟨d, x', e, p⟩ <;> rcases (h y a).1 q with ⟨d', q⟩ | ⟨d', y', e', q⟩
    · exact f a x y p q
    · exact (d (odd_congr g O κ (fun S => (f a x y' p q S).symm) (odd_compl g O κ e' d'))).elim
    · exact (d' (odd_congr g O κ (fun S => (f a y x' q p S).symm) (odd_compl g O κ e d))).elim
    · exact fun S => same_of_co (f a x' y' p q S) (e S) (e' S)
  · rcases (h x a).1 p with ⟨d, p⟩ | ⟨d, x', e', p⟩
    · exact r c ⟨x, ⟨a, p⟩, fun u => (e u).trans ((h x u).trans ⟨fun k => k.elim (·.2) fun k => (d k.1).elim, fun k => .inl ⟨d, k⟩⟩)⟩
    · exact r c ⟨x', ⟨a, p⟩, fun u => (e u).trans ((h x u).trans ⟨fun k => k.elim (fun k => (k.1 d).elim) fun ⟨_, y, i, q⟩ => (ho_l g (k := 𝒳) (l := 𝒞) trivial T u (fun S => (i S).trans (e' S).symm)).1 q, fun k => .inr ⟨d, x', e', k⟩⟩)⟩
  · rcases k with ⟨d, a, p⟩ | ⟨d, y, e, a, p⟩
    · exact ⟨a, (h x a).2 (.inl ⟨d, p⟩)⟩
    · exact ⟨a, (h x a).2 (.inr ⟨d, y, e, p⟩)⟩
/-- κ is similar to lam if and only if κ put in order is -/
theorem corr_sorted (g : Good M) (O : M.den (ℬ).ty) (κ : M.den (Arg.cls 𝒳).ty) (lam : M.den (Arg.cls 𝒞).ty) : (∃ T : M.den (Arg.rel 𝒳 𝒞).ty, corrₕ% T κ lam) ↔
    ∃ T : M.den (Arg.rel 𝒳 𝒞).ty, ((one_oneₕ% T) ∧ ∀ x : M.den (𝒳).ty, (sorted% O κ x) ↔ ∃ a, Ho 𝒳 𝒞 T x a) ∧ ∀ a : M.den (𝒞).ty, In 𝒞 lam a ↔ ∃ x, Ho 𝒳 𝒞 T x a := by
  constructor
  · intro ⟨T, ⟨n, hk⟩, hl⟩
    obtain ⟨T', n', dom, cod⟩ := swap g O κ T n
    refine ⟨T', ⟨n', fun x => Iff.trans ?_ (dom x).symm⟩, fun a => (hl a).trans (cod a).symm⟩
    obtain ⟨x', hx⟩ := compl g x
    have e : (∃ y : M.den (𝒳).ty, (∀ S, In ℬ y S ↔ ¬ In ℬ x S) ∧ ∃ a, Ho 𝒳 𝒞 T y a) ↔ co% κ x := exists_congr fun y => and_congr_right fun _ => (hk y).symm
    have e' := (hk x).symm
    rw [e, e']
    exact sorted_there
  · intro ⟨T, ⟨n, hk⟩, hl⟩
    obtain ⟨T', n', dom, cod⟩ := swap g O κ T n
    refine ⟨T', ⟨n', fun x => Iff.trans ?_ (dom x).symm⟩, fun a => (hl a).trans (cod a).symm⟩
    obtain ⟨x', hx⟩ := compl g x
    have e : (∃ y : M.den (𝒳).ty, (∀ S, In ℬ y S ↔ ¬ In ℬ x S) ∧ ∃ a, Ho 𝒳 𝒞 T y a) ↔ sorted% O κ x' :=
      ⟨fun ⟨y, h, k⟩ => (hk x').2 (have ⟨a, p⟩ := k; ⟨a, (ho_l g (k := 𝒳) (l := 𝒞) trivial T a (fun S => (h S).trans (hx S).symm)).1 p⟩), fun k => ⟨x', hx, (hk x').1 k⟩⟩
    have e' := (hk x).symm
    have a := in_co g hx κ; have b := in_co g (compl_symm hx) κ; have c := hx O
    rw [e, e', a, b]
    exact sorted_back c
/-- what is read from ζ for κ in order: at the marked pair, p for the class without O in it and q for the other -/
macro "first% " O:ident ζ:ident p:ident q:ident x:ident : term => `(((odd% $O $ζ $x) ∧ ((In ℬ $x $O ∧ In ℬ $q $O) ∨ (¬ In ℬ $x $O ∧ In ℬ $p $O))) ∨ (¬ (odd% $O $ζ $x) ∧ In 𝒳 $ζ $x))
/-- what is read from ζ for lam: the classes whose relation is a member of the marked class, that of the pair which has O in it if k has -/
macro "second% " O:ident ζ:ident k:ident a:ident : term => `(∃ m : M.den (𝒳).ty, (odd% $O $ζ m) ∧ (In ℬ m $O ↔ In ℬ $k $O) ∧ ∃ S : M.den (ℬ).ty, (∀ u v : M.den .ind, S⟪u, v⟫ ↔ u ε $a) ∧ In ℬ m S)
theorem sm_oneₕ (g : Good M) (O : M.den (ℬ).ty) (p q k : M.den (𝒳).ty) : ∃ φ : M.den (Arg.cls (.cls 𝒳)).ty, ∀ ζ : M.den (Arg.cls 𝒳).ty, In (.cls 𝒳) φ ζ ↔
    ∃ T : M.den (Arg.rel 𝒳 𝒞).ty, ((one_oneₕ% T) ∧ ∀ x : M.den (𝒳).ty, (first% O ζ p q x) ↔ ∃ a, Ho 𝒳 𝒞 T x a) ∧ ∀ a : M.den (𝒞).ty, (second% O ζ k a) ↔ ∃ x, Ho 𝒳 𝒞 T x a := by
  obtain ⟨ν, hν⟩ := tab% (.cls (.rel 𝒳 𝒞)) fun T => one_oneₕ% T
  obtain ⟨φ, h⟩ := tab% (.cls (.cls 𝒳)) fun ζ => ∃ T : M.den (Arg.rel 𝒳 𝒞).ty, (In (.rel 𝒳 𝒞) ν T ∧ ∀ x : M.den (𝒳).ty, (first% O ζ p q x) ↔ ∃ a, Ho 𝒳 𝒞 T x a) ∧ ∀ a : M.den (𝒞).ty, (second% O ζ k a) ↔ ∃ x, Ho 𝒳 𝒞 T x a
  exact ⟨φ, fun ζ => (h ζ).trans (exists_congr fun T => and_congr_left fun _ => and_congr_left fun _ => hν T)⟩
/-- m is the class of the relations `xu` with x a member of a, a being a member of lam -/
macro "coded% " m:ident lam:ident : term => `(∀ S : M.den (ℬ).ty, In ℬ $m S ↔ ∃ a : M.den (𝒞).ty, In 𝒞 $lam a ∧ ∀ u v : M.den .ind, S⟪u, v⟫ ↔ u ε a)
macro "pair% " m:ident x:ident : term => `((∀ S : M.den (ℬ).ty, In ℬ $x S ↔ In ℬ $m S) ∨ ∀ S : M.den (ℬ).ty, In ℬ $x S ↔ ¬ In ℬ $m S)
/-- which case it is: what κ has at the pair of m, and which of the pair m is -/
macro "case% " O:ident κ:ident m:ident p:ident q:ident k:ident : term => `((In ℬ $m $O ↔ In ℬ $k $O) ∧ ((In 𝒳 $κ $m ∨ co% $κ $m) ↔ In ℬ $p $O) ∧ ((In 𝒳 $κ $m ∧ co% $κ $m) ↔ In ℬ $q $O))
/-- ζ is κ put in order but for the pair of m, which it has as an odd one -/
macro "marked% " O:ident κ:ident m:ident ζ:ident : term => `(∀ x : M.den (𝒳).ty, In 𝒳 $ζ x ↔ ((pair% $m x) ∧ In ℬ x $O) ∨ (¬ (pair% $m x) ∧ sorted% $O $κ x))
theorem odd_marked (g : Good M) (O : M.den (ℬ).ty) (κ ζ : M.den (Arg.cls 𝒳).ty) (m : M.den (𝒳).ty) (h : marked% O κ m ζ) (x : M.den (𝒳).ty) : (odd% O ζ x) ↔ pair% m x := by
  obtain ⟨x', hx⟩ := compl g x
  have a := in_co g hx κ; have b := in_co g (compl_symm hx) κ; have c := hx O; have d := in_co g hx ζ
  have e : (pair% m x) ↔ pair% m x' :=
    ⟨fun k => k.elim (fun k => .inr fun S => (hx S).trans (not_congr (k S))) (fun k => .inl fun S => (hx S).trans ((not_congr (k S)).trans Classical.not_not)),
     fun k => k.elim (fun k => .inr fun S => (compl_symm hx S).trans (not_congr (k S))) (fun k => .inl fun S => (compl_symm hx S).trans ((not_congr (k S)).trans Classical.not_not))⟩
  have i := h x; have j := h x'
  rw [d, i, j, ← e, a, b]
  exact odd_m c
theorem first_marked (g : Good M) (O : M.den (ℬ).ty) (κ ζ : M.den (Arg.cls 𝒳).ty) (m p q k : M.den (𝒳).ty) (h : marked% O κ m ζ) (hc : case% O κ m p q k) (x : M.den (𝒳).ty) : (first% O ζ p q x) ↔ sorted% O κ x := by
  have o := odd_marked g O κ ζ m h x
  have i := h x
  rw [o, i]
  have e : (pair% m x) → ((In 𝒳 κ x ∨ co% κ x) ↔ In ℬ p O) ∧ ((In 𝒳 κ x ∧ co% κ x) ↔ In ℬ q O) := by
    intro P
    obtain ⟨m', hm⟩ := compl g m
    have a := in_co g hm κ
    rcases P with P | P
    · have b := in_co g (x := x) (y := m') (fun S => (hm S).trans (not_congr (P S).symm)) κ
      have c := in_congr g (k := 𝒳) κ (χ := x) (ζ := m) P
      rw [b, c, ← a]; exact hc.2
    · have b := in_co g (x := x) (y := m) (fun S => (compl_symm P S)) κ
      have c := in_congr g (k := 𝒳) κ (χ := x) (ζ := m') (fun S => (P S).trans (hm S).symm)
      rw [b, c, ← a]; exact ⟨or_comm.trans hc.2.1, and_comm.trans hc.2.2⟩
  exact first_m e
theorem second_marked (g : Good M) (O : M.den (ℬ).ty) (κ ζ : M.den (Arg.cls 𝒳).ty) (lam : M.den (Arg.cls 𝒞).ty) (m p q k : M.den (𝒳).ty) (h : marked% O κ m ζ) (hc : case% O κ m p q k) (hm : coded% m lam) (a : M.den (𝒞).ty) :
    (second% O ζ k a) ↔ In 𝒞 lam a := by
  constructor
  · intro ⟨x, o, b, S, hS, i⟩
    have e : ∀ S, In ℬ x S ↔ In ℬ m S := ((odd_marked g O κ ζ m h x).1 o).resolve_right fun e => not_other (e O) b hc.1
    obtain ⟨a', j, h'⟩ := (hm S).1 ((e S).1 i)
    exact (in_congr g (k := 𝒞) lam (fun u => (h' u u).symm.trans (hS u u))).1 j
  · intro j
    obtain ⟨S, hS⟩ := tab% ℬ fun u _ => u ε a
    exact ⟨m, (odd_marked g O κ ζ m h m).2 (.inl fun _ => Iff.rfl), hc.1, S, hS, (hm S).2 ⟨a, j, hS⟩⟩
theorem sm_case (g : Good M) (O : M.den (ℬ).ty) (p q k : M.den (𝒳).ty) : ∃ ψ : M.den (Arg.rel (.cls 𝒳) (.cls 𝒞)).ty, ∀ (κ : M.den (Arg.cls 𝒳).ty) (lam : M.den (Arg.cls 𝒞).ty), Ho (.cls 𝒳) (.cls 𝒞) ψ κ lam ↔
    (∃ m : M.den (𝒳).ty, (coded% m lam) ∧ case% O κ m p q k) ∧ ∃ T : M.den (Arg.rel 𝒳 𝒞).ty, corrₕ% T κ lam := by
  obtain ⟨φ, hφ⟩ := sm_oneₕ g O p q k
  obtain ⟨ψ, h⟩ := tab% (.rel (.cls 𝒳) (.cls 𝒞)) fun κ lam => ∃ ζ : M.den (Arg.cls 𝒳).ty, ∃ m : M.den (𝒳).ty, ((coded% m lam) ∧ case% O κ m p q k) ∧ (marked% O κ m ζ) ∧ In (.cls 𝒳) φ ζ
  have key : ∀ κ lam m ζ, (coded% m lam) → (case% O κ m p q k) → (marked% O κ m ζ) → (In (.cls 𝒳) φ ζ ↔ ∃ T : M.den (Arg.rel 𝒳 𝒞).ty, corrₕ% T κ lam) := fun κ lam m ζ hm hc hz =>
    ((hφ ζ).trans (exists_congr fun T => and_congr (and_congr_right fun _ => forall_congr' fun x => iff_congr (first_marked g O κ ζ m p q k hz hc x) Iff.rfl)
      (forall_congr' fun a => iff_congr (second_marked g O κ ζ lam m p q k hz hc hm a) Iff.rfl))).trans (corr_sorted g O κ lam).symm
  refine ⟨ψ, fun κ lam => (h κ lam).trans ⟨fun ⟨ζ, m, ⟨hm, hc⟩, hz, i⟩ => ⟨⟨m, hm, hc⟩, (key κ lam m ζ hm hc hz).1 i⟩, fun ⟨⟨m, hm, hc⟩, t⟩ => ?_⟩⟩
  obtain ⟨ζ, hz⟩ := tab% (.cls 𝒳) fun x => ((pair% m x) ∧ In ℬ x O) ∨ (¬ (pair% m x) ∧ sorted% O κ x)
  exact ⟨ζ, m, ⟨hm, hc⟩, hz, (key κ lam m ζ hm hc hz).2 t⟩
/-- Similarity between classes of classes of relations and classes of classes is given. -/
theorem sm_high (g : Good M) : ∃ s : M.den (Arg.rel (.cls 𝒳) (.cls 𝒞)).ty, ∀ (κ : M.den (Arg.cls 𝒳).ty) (lam : M.den (Arg.cls 𝒞).ty), Ho (.cls 𝒳) (.cls 𝒞) s κ lam ↔ ∃ T : M.den (Arg.rel 𝒳 𝒞).ty, corrₕ% T κ lam := by
  obtain ⟨O, _⟩ := tab% ℬ fun _ _ => False
  obtain ⟨N, hN⟩ := tab% 𝒳 fun _ => False
  obtain ⟨W, hW⟩ := tab% 𝒳 fun _ => True
  obtain ⟨ψ1, h1⟩ := sm_case g O N N N
  obtain ⟨ψ2, h2⟩ := sm_case g O W N N
  obtain ⟨ψ3, h3⟩ := sm_case g O W W N
  obtain ⟨ψ4, h4⟩ := sm_case g O N N W
  obtain ⟨ψ5, h5⟩ := sm_case g O W N W
  obtain ⟨ψ6, h6⟩ := sm_case g O W W W
  obtain ⟨s, hs⟩ := tab% (.rel (.cls 𝒳) (.cls 𝒞)) fun κ lam => Ho (.cls 𝒳) (.cls 𝒞) ψ1 κ lam ∨ Ho (.cls 𝒳) (.cls 𝒞) ψ2 κ lam ∨ Ho (.cls 𝒳) (.cls 𝒞) ψ3 κ lam ∨ Ho (.cls 𝒳) (.cls 𝒞) ψ4 κ lam ∨ Ho (.cls 𝒳) (.cls 𝒞) ψ5 κ lam ∨ Ho (.cls 𝒳) (.cls 𝒞) ψ6 κ lam
  refine ⟨s, fun κ lam => (hs κ lam).trans ⟨fun h => ?_, fun t => ?_⟩⟩
  · rcases h with h | h | h | h | h | h
    · exact ((h1 κ lam).1 h).2
    · exact ((h2 κ lam).1 h).2
    · exact ((h3 κ lam).1 h).2
    · exact ((h4 κ lam).1 h).2
    · exact ((h5 κ lam).1 h).2
    · exact ((h6 κ lam).1 h).2
  · obtain ⟨m, hm⟩ := tab% 𝒳 fun S => ∃ a : M.den (𝒞).ty, In 𝒞 lam a ∧ ∀ u v : M.den .ind, S⟪u, v⟫ ↔ u ε a
    have n := (hN O).1
    have w := (hW O).2 trivial
    have yes : ∀ {P : Prop}, P → (P ↔ In ℬ W O) := fun p => ⟨fun _ => w, fun _ => p⟩
    have no : ∀ {P : Prop}, ¬ P → (P ↔ In ℬ N O) := fun p => ⟨fun h => (p h).elim, fun h => (n h).elim⟩
    by_cases b : In ℬ m O <;> by_cases c : In 𝒳 κ m ∧ co% κ m <;> by_cases d : In 𝒳 κ m ∨ co% κ m
    · exact .inr (.inr (.inr (.inr (.inr ((h6 κ lam).2 ⟨⟨m, hm, yes b, yes d, yes c⟩, t⟩)))))
    · exact (d (.inl c.1)).elim
    · exact .inr (.inr (.inr (.inr (.inl ((h5 κ lam).2 ⟨⟨m, hm, yes b, yes d, no c⟩, t⟩)))))
    · exact .inr (.inr (.inr (.inl ((h4 κ lam).2 ⟨⟨m, hm, yes b, no d, no c⟩, t⟩))))
    · exact .inr (.inr (.inl ((h3 κ lam).2 ⟨⟨m, hm, no b, yes d, yes c⟩, t⟩)))
    · exact (d (.inl c.1)).elim
    · exact .inr (.inl ((h2 κ lam).2 ⟨⟨m, hm, no b, yes d, no c⟩, t⟩))
    · exact .inl ((h1 κ lam).2 ⟨⟨m, hm, no b, no d, no c⟩, t⟩)
end Sem
end WithoutRed
end PM
