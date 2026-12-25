import PM.WithoutRed.ModelKinds
import PM.Star56
/-!
  Meta code that says what a proposition about classes, relations and descriptions comes to in a structure that has a predicative function for each formula that the third reading grants
  (`Good`), as a proposition of first-order logic whose atoms are `In` (a letter for a class is true of something), `Ho` (a letter for a relation holds) and identity of individuals.
  It is not part of any argument: it returns the proposition with a proof of the equivalence, from the lemmas of PM/WithoutRed/ModelKinds.lean, and Lean's kernel checks what is made of it.

  A description that comes to `the class of the u such that Pu` is put away, if some predicative function agrees with P; that one does is found by writing P out as a formula of the
  list granted (`Frm`, PM/WithoutRed/Presupposed.lean). Identity between individuals is not on the list. Where it is supposed that some predicative i!(x, y) agrees with x = y, i! is put for
  it. Where it is supposed that none does, the relation I has nothing that is true of it.
-/
namespace PM
namespace WithoutRed
open QF
namespace Sem
open Arg (Sym)
variable {M : PStruct}
/-! ## Small steps -/
namespace Tidy
variable {p q r p' q' : Prop}
theorem andT (h : p ↔ True) (k : q ↔ q') : (p ∧ q) ↔ q' := ⟨fun x => k.mp x.2, fun x => ⟨h.mpr trivial, k.mpr x⟩⟩
theorem andT' (h : p ↔ p') (k : q ↔ True) : (p ∧ q) ↔ p' := ⟨fun x => h.mp x.1, fun x => ⟨h.mpr x, k.mpr trivial⟩⟩
theorem andF (q : Prop) (h : p ↔ False) : (p ∧ q) ↔ False := ⟨fun x => h.mp x.1, fun x => x.elim⟩
theorem andF' (p : Prop) (h : q ↔ False) : (p ∧ q) ↔ False := ⟨fun x => h.mp x.2, fun x => x.elim⟩
theorem orT (q : Prop) (h : p ↔ True) : (p ∨ q) ↔ True := ⟨fun _ => trivial, fun _ => .inl (h.mpr trivial)⟩
theorem orT' (p : Prop) (h : q ↔ True) : (p ∨ q) ↔ True := ⟨fun _ => trivial, fun _ => .inr (h.mpr trivial)⟩
theorem orF (h : p ↔ False) (k : q ↔ q') : (p ∨ q) ↔ q' := ⟨fun x => x.elim (fun x => (h.mp x).elim) k.mp, fun x => .inr (k.mpr x)⟩
theorem orF' (h : p ↔ p') (k : q ↔ False) : (p ∨ q) ↔ p' := ⟨fun x => x.elim h.mp (fun x => (k.mp x).elim), fun x => .inl (h.mpr x)⟩
theorem notT (h : p ↔ True) : ¬ p ↔ False := ⟨fun x => x (h.mpr trivial), fun x => x.elim⟩
theorem notF (h : p ↔ False) : ¬ p ↔ True := ⟨fun _ => trivial, fun _ x => h.mp x⟩
theorem impT (h : p ↔ True) (k : q ↔ q') : (p → q) ↔ q' := ⟨fun x => k.mp (x (h.mpr trivial)), fun x _ => k.mpr x⟩
theorem impT' (p : Prop) (k : q ↔ True) : (p → q) ↔ True := ⟨fun _ => trivial, fun _ _ => k.mpr trivial⟩
theorem impF (q : Prop) (h : p ↔ False) : (p → q) ↔ True := ⟨fun _ => trivial, fun _ x => (h.mp x).elim⟩
theorem impF' (h : p ↔ p') (k : q ↔ False) : (p → q) ↔ ¬ p' := ⟨fun x y => k.mp (x (h.mpr y)), fun x y => (x (h.mp y)).elim⟩
theorem impSelf (h : p ↔ r) (k : q ↔ r) : (p → q) ↔ True := ⟨fun _ => trivial, fun _ x => k.mpr (h.mp x)⟩
theorem iffT (h : p ↔ True) (k : q ↔ q') : (p ↔ q) ↔ q' := ⟨fun x => k.mp (x.mp (h.mpr trivial)), fun x => ⟨fun _ => k.mpr x, fun _ => h.mpr trivial⟩⟩
theorem iffT' (h : p ↔ p') (k : q ↔ True) : (p ↔ q) ↔ p' := ⟨fun x => h.mp (x.mpr (k.mpr trivial)), fun x => ⟨fun _ => k.mpr trivial, fun _ => h.mpr x⟩⟩
theorem iffF (h : p ↔ False) (k : q ↔ q') : (p ↔ q) ↔ ¬ q' := ⟨fun x y => h.mp (x.mpr (k.mpr y)), fun x => ⟨fun y => (h.mp y).elim, fun y => (x (k.mp y)).elim⟩⟩
theorem iffF' (h : p ↔ p') (k : q ↔ False) : (p ↔ q) ↔ ¬ p' := ⟨fun x y => k.mp (x.mp (h.mpr y)), fun x => ⟨fun y => (x (h.mp y)).elim, fun y => (k.mp y).elim⟩⟩
theorem iffSelf (h : p ↔ r) (k : q ↔ r) : (p ↔ q) ↔ True := ⟨fun _ => trivial, fun _ => h.trans k.symm⟩
theorem flip (h : (p ↔ q) ↔ r) : (q ↔ p) ↔ r := ⟨fun x => h.mp x.symm, fun x => (h.mpr x).symm⟩
theorem allT {T : Type} {f : T → Prop} (h : ∀ x, f x ↔ True) : (∀ x, f x) ↔ True := ⟨fun _ => trivial, fun _ x => (h x).mpr trivial⟩
theorem exF {T : Type} {f : T → Prop} (h : ∀ x, f x ↔ False) : (∃ x, f x) ↔ False := ⟨fun ⟨x, k⟩ => (h x).mp k, fun k => k.elim⟩
theorem isT (h : p) : p ↔ True := ⟨fun _ => trivial, fun _ => h⟩
theorem isF (h : ¬ p) : p ↔ False := ⟨h, fun k => k.elim⟩
theorem one (p : Prop) : p ↔ (True ∧ p) := ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
theorem assoc (h : q ↔ (p' ∧ q')) : (p ∧ q) ↔ ((p ∧ p') ∧ q') := ⟨fun x => ⟨⟨x.1, (h.mp x.2).1⟩, (h.mp x.2).2⟩, fun x => ⟨x.1.1, h.mpr ⟨x.1.2, x.2⟩⟩⟩
theorem assoc' (h : p ↔ (p' ∧ q')) : (p ∧ q) ↔ ((p' ∧ q) ∧ q') := ⟨fun x => ⟨⟨(h.mp x.1).1, x.2⟩, (h.mp x.1).2⟩, fun x => ⟨h.mpr ⟨x.1.1, x.2⟩, x.1.2⟩⟩
theorem pt {a : Ty} (x e : M.den a) : Same (.ind a) x e ↔ (Same (.ind a) x e ∧ True) := ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
theorem pt' (g : Good M) {a : Ty} (x e : M.den a) : Same (.ind a) e x ↔ (Same (.ind a) x e ∧ True) := ⟨fun h => ⟨id_symm g h, trivial⟩, fun h => id_symm g h.1⟩
theorem ptL {s : Prop} (h : p ↔ (s ∧ p')) : (p ∧ q) ↔ (s ∧ (p' ∧ q)) := ⟨fun x => ⟨(h.mp x.1).1, (h.mp x.1).2, x.2⟩, fun x => ⟨h.mpr ⟨x.1, x.2.1⟩, x.2.2⟩⟩
theorem ptR {s : Prop} (h : q ↔ (s ∧ q')) : (p ∧ q) ↔ (s ∧ (p ∧ q')) := ⟨fun x => ⟨(h.mp x.2).1, x.1, (h.mp x.2).2⟩, fun x => ⟨x.2.1, h.mpr ⟨x.1, x.2.2⟩⟩⟩
theorem exPt {a : Ty} {e : M.den a} {P P' : M.den a → Prop} {Q : Prop} (h : ∀ x, P x ↔ (Same (.ind a) x e ∧ P' x)) (k : ∀ x, Same (.ind a) x e → (P' x ↔ Q)) : (∃ x, P x) ↔ Q :=
  ⟨fun ⟨x, i⟩ => (k x ((h x).mp i).1).mp ((h x).mp i).2, fun i => ⟨e, (h e).mpr ⟨id_refl e, (k e (id_refl e)).mpr i⟩⟩⟩
theorem allPt {a : Ty} {e : M.den a} {P P' Q : M.den a → Prop} {Q' : Prop} (h : ∀ x, P x ↔ (Same (.ind a) x e ∧ P' x)) (k : ∀ x, Same (.ind a) x e → ((P' x → Q x) ↔ Q')) : (∀ x, P x → Q x) ↔ Q' :=
  ⟨fun i => (k e (id_refl e)).mp fun j => i e ((h e).mpr ⟨id_refl e, j⟩), fun i x j => (k x ((h x).mp j).1).mpr i ((h x).mp j).2⟩
end Tidy
theorem gn1 {k : Arg} {X : Sym M.den (.cls k)} {P : M.den k.ty → Prop} (h : ∀ u, M.holds (X (Arg.app k u)) ↔ P u) : Gn (.cls k) X ↔ ∃ φ, ∀ u, In k φ u ↔ P u :=
  exists_congr fun _ => forall_congr' fun u => ⟨fun e => e.symm.trans (h u), fun e => (h u).trans e.symm⟩
theorem gn2 {k l : Arg} {X : Sym M.den (.rel k l)} {P : M.den k.ty → M.den l.ty → Prop} (h : ∀ u v, M.holds (X (Arg.app k u) (Arg.app l v)) ↔ P u v) :
    Gn (.rel k l) X ↔ ∃ φ, ∀ u v, Ho k l φ u v ↔ P u v :=
  exists_congr fun _ => forall_congr' fun u => forall_congr' fun v => ⟨fun e => e.symm.trans (h u v), fun e => (h u v).trans e.symm⟩
theorem gv1 {k : Arg} {X : Sym M.den (.cls k)} {P : M.den k.ty → Prop} (h : ∀ u, M.holds (X (Arg.app k u)) ↔ P u) (φ : M.den (Ty.pred1 k.ty)) : Gv (.cls k) X φ ↔ ∀ u, In k φ u ↔ P u :=
  forall_congr' fun u => ⟨fun e => e.symm.trans (h u), fun e => (h u).trans e.symm⟩
theorem gv2 {k l : Arg} {X : Sym M.den (.rel k l)} {P : M.den k.ty → M.den l.ty → Prop} (h : ∀ u v, M.holds (X (Arg.app k u) (Arg.app l v)) ↔ P u v) (φ : M.den (Ty.pred2 k.ty l.ty)) :
    Gv (.rel k l) X φ ↔ ∀ u v, Ho k l φ u v ↔ P u v := forall_congr' fun u => forall_congr' fun v => ⟨fun e => e.symm.trans (h u v), fun e => (h u v).trans e.symm⟩
theorem descTab1 (g : Good M) {k : Arg} {Φ G : Sym M.den (.cls k) → QF M.den} {A Q : Prop} {P : M.den k.ty → Prop}
    (h : ∀ χ, M.holds (Φ (Arg.app (.cls k) χ)) ↔ (A ∧ ∀ u, In k χ u ↔ P u)) (q : ∀ θ, (∀ u, In k θ u ↔ P u) → (M.holds (G (Arg.app (.cls k) θ)) ↔ Q)) :
    M.holds (symDesc Φ G) ↔ (A ∧ (∃ θ, ∀ u, In k θ u ↔ P u) ∧ Q) :=
  (desc_iff g Φ G).trans ⟨fun ⟨θ, h1, h2⟩ => have ⟨a, c⟩ := (only1 h θ).mp h1; ⟨a, ⟨θ, c⟩, (q θ c).mp h2⟩, fun ⟨a, ⟨θ, c⟩, h2⟩ => ⟨θ, (only1 h θ).mpr ⟨a, c⟩, (q θ c).mpr h2⟩⟩
theorem descTab2 (g : Good M) {k l : Arg} {Φ G : Sym M.den (.rel k l) → QF M.den} {A Q : Prop} {P : M.den k.ty → M.den l.ty → Prop}
    (h : ∀ χ, M.holds (Φ (Arg.app (.rel k l) χ)) ↔ (A ∧ ∀ u v, Ho k l χ u v ↔ P u v)) (q : ∀ θ, (∀ u v, Ho k l θ u v ↔ P u v) → (M.holds (G (Arg.app (.rel k l) θ)) ↔ Q)) :
    M.holds (symDesc Φ G) ↔ (A ∧ (∃ θ, ∀ u v, Ho k l θ u v ↔ P u v) ∧ Q) :=
  (desc_iff g Φ G).trans ⟨fun ⟨θ, h1, h2⟩ => have ⟨a, c⟩ := (only2 h θ).mp h1; ⟨a, ⟨θ, c⟩, (q θ c).mp h2⟩, fun ⟨a, ⟨θ, c⟩, h2⟩ => ⟨θ, (only2 h θ).mpr ⟨a, c⟩, (q θ c).mpr h2⟩⟩
theorem descPt (g : Good M) {a : Ty} {Φ G : Sym M.den (.ind a) → QF M.den} {A : Prop} {Q : M.den a → Prop} {e : M.den a}
    (h : ∀ χ, M.holds (Φ χ) ↔ (A ∧ Same (.ind a) χ e)) (q : ∀ θ, M.holds (G θ) ↔ Q θ) (r : ∀ θ, Same (.ind a) θ e → (Q θ ↔ Q e)) : M.holds (symDesc Φ G) ↔ (A ∧ Q e) :=
  (desc_iff g Φ G).trans ⟨fun ⟨θ, h1, h2⟩ => have ⟨a, c⟩ := (only0 g h θ).mp h1; ⟨a, (r θ c).mp ((q θ).mp h2)⟩, fun ⟨a, h2⟩ => ⟨e, (only0 g h e).mpr ⟨a, id_refl e⟩, (q e).mpr h2⟩⟩
theorem descAny (g : Good M) {k : Arg} {Φ G : Sym M.den k → QF M.den} {P : M.den k.ty → Prop} {Q : M.den k.ty → Prop} {E : M.den k.ty → M.den k.ty → Prop}
    (h : ∀ χ, M.holds (Φ (Arg.app k χ)) ↔ P χ) (e : ∀ χ θ, Same k χ θ ↔ E χ θ) (q : ∀ θ, M.holds (G (Arg.app k θ)) ↔ Q θ) : M.holds (symDesc Φ G) ↔ ∃ θ, (∀ χ, P χ ↔ E χ θ) ∧ Q θ :=
  (desc_iff g Φ G).trans (exists_congr fun θ => and_congr (forall_congr' fun χ => iff_congr (h χ) (e χ θ)) (q θ))
theorem eTab1 (g : Good M) {k : Arg} {Φ : Sym M.den (.cls k) → QF M.den} {A : Prop} {P : M.den k.ty → Prop}
    (h : ∀ χ, M.holds (Φ (Arg.app (.cls k) χ)) ↔ (A ∧ ∀ u, In k χ u ↔ P u)) : M.holds (symE Φ) ↔ (A ∧ ∃ θ, ∀ u, In k θ u ↔ P u) :=
  (e_iff g Φ).trans ⟨fun ⟨θ, h1⟩ => have ⟨a, c⟩ := (only1 h θ).mp h1; ⟨a, θ, c⟩, fun ⟨a, θ, c⟩ => ⟨θ, (only1 h θ).mpr ⟨a, c⟩⟩⟩
theorem eTab2 (g : Good M) {k l : Arg} {Φ : Sym M.den (.rel k l) → QF M.den} {A : Prop} {P : M.den k.ty → M.den l.ty → Prop}
    (h : ∀ χ, M.holds (Φ (Arg.app (.rel k l) χ)) ↔ (A ∧ ∀ u v, Ho k l χ u v ↔ P u v)) : M.holds (symE Φ) ↔ (A ∧ ∃ θ, ∀ u v, Ho k l θ u v ↔ P u v) :=
  (e_iff g Φ).trans ⟨fun ⟨θ, h1⟩ => have ⟨a, c⟩ := (only2 h θ).mp h1; ⟨a, θ, c⟩, fun ⟨a, θ, c⟩ => ⟨θ, (only2 h θ).mpr ⟨a, c⟩⟩⟩
theorem ePt (g : Good M) {a : Ty} {Φ : Sym M.den (.ind a) → QF M.den} {A : Prop} {e : M.den a} (h : ∀ χ, M.holds (Φ χ) ↔ (A ∧ Same (.ind a) χ e)) : M.holds (symE Φ) ↔ A :=
  (e_iff g Φ).trans ⟨fun ⟨θ, h1⟩ => ((only0 g h θ).mp h1).1, fun a => ⟨e, (only0 g h e).mpr ⟨a, id_refl e⟩⟩⟩
theorem eAny (g : Good M) {k : Arg} {Φ : Sym M.den k → QF M.den} {P : M.den k.ty → Prop} {E : M.den k.ty → M.den k.ty → Prop}
    (h : ∀ χ, M.holds (Φ (Arg.app k χ)) ↔ P χ) (e : ∀ χ θ, Same k χ θ ↔ E χ θ) : M.holds (symE Φ) ↔ ∃ θ, ∀ χ, P χ ↔ E χ θ :=
  (e_iff g Φ).trans (exists_congr fun θ => forall_congr' fun χ => iff_congr (h χ) (e χ θ))
/-- If no predicative function agrees with identity, there are two individuals. -/
theorem two (g : Good M) (no : ¬ Idt M) : ∃ a b : M.den .ind, ¬ a ≈ b := Classical.byContradiction fun c => no (by
  have hx := g.c2 (a := .ind) (b := .ind) (.or (.atom "p" []) (.neg (.atom "p" []))) rfl
  obtain ⟨i, hi⟩ := Read.ex.mp hx
  exact ⟨i, fun x y => ⟨fun _ => Classical.byContradiction fun k => c ⟨x, y, k⟩, fun _ => Read.app2.mp ((Read.iff.mp (Read.all.mp (Read.all.mp hi x) y)).mp
    (Read.or.mpr (Classical.em _)))⟩⟩)
theorem exIdle {T : Type} {Q : T → T → Prop} (h : ∃ a b, Q a b) {f : T → Prop} {p : Prop} (k : ∀ x, f x ↔ p) : (∃ x, f x) ↔ p := ⟨fun ⟨x, i⟩ => (k x).mp i, fun i => have ⟨a, _⟩ := h; ⟨a, (k a).mpr i⟩⟩
theorem allIdle {T : Type} {Q : T → T → Prop} (h : ∃ a b, Q a b) {f : T → Prop} {p : Prop} (k : ∀ x, f x ↔ p) : (∀ x, f x) ↔ p := ⟨fun i => have ⟨a, _⟩ := h; (k a).mp (i a), fun i x => (k x).mpr i⟩
theorem descF (g : Good M) {k : Arg} {Φ : Sym M.den k → QF M.den} (G : Sym M.den k → QF M.den) (h : ∀ χ, M.holds (Φ (Arg.app k χ)) ↔ False) : M.holds (symDesc Φ G) ↔ False :=
  (desc_iff g Φ G).trans ⟨fun ⟨θ, h1, _⟩ => (h θ).mp ((h1 θ).mpr (same_refl k θ)), fun h => h.elim⟩
theorem eF (g : Good M) {k : Arg} {Φ : Sym M.den k → QF M.den} (h : ∀ χ, M.holds (Φ (Arg.app k χ)) ↔ False) : M.holds (symE Φ) ↔ False :=
  (e_iff g Φ).trans ⟨fun ⟨θ, h1⟩ => (h θ).mp ((h1 θ).mpr (same_refl k θ)), fun h => h.elim⟩
/-! the table of what is true of everything, or of nothing -/
theorem tabT1 {T : Type} {f : T → Prop} : (∀ u, f u) ↔ ∀ u, (f u ↔ True) := ⟨fun h u => ⟨fun _ => trivial, fun _ => h u⟩, fun h u => (h u).mpr trivial⟩
theorem tabF1 {T : Type} {f : T → Prop} : (∀ u, ¬ f u) ↔ ∀ u, (f u ↔ False) := ⟨fun h u => ⟨h u, fun k => k.elim⟩, fun h u => (h u).mp⟩
theorem tabS1 {T : Type} {f p : T → Prop} : (∀ u, (p u ↔ f u)) ↔ ∀ u, (f u ↔ p u) := ⟨fun h u => (h u).symm, fun h u => (h u).symm⟩
theorem tabT2 {T U : Type} {f : T → U → Prop} : (∀ u v, f u v) ↔ ∀ u v, (f u v ↔ True) := ⟨fun h u v => ⟨fun _ => trivial, fun _ => h u v⟩, fun h u v => (h u v).mpr trivial⟩
theorem tabF2 {T U : Type} {f : T → U → Prop} : (∀ u v, ¬ f u v) ↔ ∀ u v, (f u v ↔ False) := ⟨fun h u v => ⟨h u v, fun k => k.elim⟩, fun h u v => (h u v).mp⟩
theorem tabS2 {T U : Type} {f p : T → U → Prop} : (∀ u v, (p u v ↔ f u v)) ↔ ∀ u v, (f u v ↔ p u v) := ⟨fun h u v => (h u v).symm, fun h u v => (h u v).symm⟩
theorem ho_tab_l (g : Good M) {k l : Arg} (hk : Fn k) {C : M.den k.ty → Prop} (hC : ∀ θ ζ, C θ → C ζ → Same k θ ζ) (ρ : M.den (Ty.pred2 k.ty l.ty)) {θ : M.den k.ty} (h : C θ) (v : M.den l.ty) :
    Ho k l ρ θ v ↔ ∃ ζ, C ζ ∧ Ho k l ρ ζ v := ⟨fun i => ⟨θ, h, i⟩, fun ⟨ζ, h', i⟩ => (ho_l g hk ρ v (hC ζ θ h' h)).mp i⟩
theorem ho_tab_r (g : Good M) {k l : Arg} (hl : Fn l) {C : M.den l.ty → Prop} (hC : ∀ θ ζ, C θ → C ζ → Same l θ ζ) (ρ : M.den (Ty.pred2 k.ty l.ty)) {θ : M.den l.ty} (h : C θ) (v : M.den k.ty) :
    Ho k l ρ v θ ↔ ∃ ζ, C ζ ∧ Ho k l ρ v ζ := ⟨fun i => ⟨θ, h, i⟩, fun ⟨ζ, h', i⟩ => (ho_r g hl ρ v (hC ζ θ h' h)).mp i⟩
/-! ## Comprehension, for a formula written out -/
theorem comp1 (g : Good M) {k : Arg} (A : Frm M.den [k.ty]) (ok : A.ok (Apparent.presupposed.at_ k.ty) k.ty.ord = true) {P : M.den k.ty → Prop}
    (h : ∀ χ, M.holds (A.den (χ, ())) ↔ P χ) (r : ∀ χ ζ, Same k χ ζ → (P χ ↔ P ζ)) : ∃ φ, ∀ χ, In k φ χ ↔ P χ :=
  have ⟨φ, e⟩ := Read.ex.mp (g.c1 A ok)
  ⟨φ, in_of_table k (fun χ => Read.app1.symm.trans ((Read.iff.mp (Read.all.mp e χ)).symm.trans (h χ))) r⟩
theorem comp1i (g : Good M) {a : Ty} (A : Frm M.den [a]) (ok : A.ok (Apparent.presupposed.at_ a) a.ord = true) {P : M.den a → Prop}
    (h : ∀ χ, M.holds (A.den (χ, ())) ↔ P χ) : ∃ φ, ∀ χ, In (.ind a) φ χ ↔ P χ :=
  have ⟨φ, e⟩ := Read.ex.mp (g.c1 A ok)
  ⟨φ, fun χ => Read.app1.symm.trans ((Read.iff.mp (Read.all.mp e χ)).symm.trans (h χ))⟩
section
variable (g : Good M) {a b : Ty} (A : Frm M.den [a, b]) (ok : A.ok (fun τ => Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) (max a.ord b.ord) = true) {P : M.den a → M.den b → Prop}
  (h : ∀ χ ζ, M.holds (A.den (χ, ζ, ())) ↔ P χ ζ)
include g ok h
theorem comp2ii : ∃ φ, ∀ χ ζ, Ho (.ind a) (.ind b) φ χ ζ ↔ P χ ζ :=
  have ⟨φ, e⟩ := Read.ex.mp (g.c2 A ok)
  ⟨φ, fun χ ζ => Read.app2.symm.trans ((Read.iff.mp (Read.all.mp (Read.all.mp e χ) ζ)).symm.trans (h χ ζ))⟩
end
theorem ho_fi : {k : Arg} → Fn k → {a : Ty} → {ρ : M.den (Ty.pred2 k.ty a)} → {P : M.den k.ty → M.den a → Prop} → (∀ χ ζ, M.ap2 ρ χ ζ ↔ P χ ζ) → (∀ ζ χ χ', Same k χ χ' → (P χ ζ ↔ P χ' ζ)) →
    ∀ χ ζ, Ho k (.ind a) ρ χ ζ ↔ P χ ζ
  | .ind _, f, _, _, _, _, _, _, _ => f.elim
  | .cls _, _, _, _, _, h, r, χ, ζ => ⟨fun ⟨z, s, i⟩ => (r ζ χ z s).mpr ((h z ζ).mp i), fun i => ⟨χ, same_refl _ χ, (h χ ζ).mpr i⟩⟩
  | .rel _ _, _, _, _, _, h, r, χ, ζ => ⟨fun ⟨z, s, i⟩ => (r ζ χ z s).mpr ((h z ζ).mp i), fun i => ⟨χ, same_refl _ χ, (h χ ζ).mpr i⟩⟩
theorem ho_if : {l : Arg} → Fn l → {a : Ty} → {ρ : M.den (Ty.pred2 a l.ty)} → {P : M.den a → M.den l.ty → Prop} → (∀ χ ζ, M.ap2 ρ χ ζ ↔ P χ ζ) → (∀ χ ζ ζ', Same l ζ ζ' → (P χ ζ ↔ P χ ζ')) →
    ∀ χ ζ, Ho (.ind a) l ρ χ ζ ↔ P χ ζ
  | .ind _, f, _, _, _, _, _, _, _ => f.elim
  | .cls _, _, _, _, _, h, r, χ, ζ => ⟨fun ⟨z, s, i⟩ => (r χ ζ z s).mpr ((h χ z).mp i), fun i => ⟨ζ, same_refl _ ζ, (h χ ζ).mpr i⟩⟩
  | .rel _ _, _, _, _, _, h, r, χ, ζ => ⟨fun ⟨z, s, i⟩ => (r χ ζ z s).mpr ((h χ z).mp i), fun i => ⟨ζ, same_refl _ ζ, (h χ ζ).mpr i⟩⟩
section
variable (g : Good M) {k l : Arg} (A : Frm M.den [k.ty, l.ty]) (ok : A.ok (fun τ => Apparent.presupposed.at_ k.ty τ || Apparent.presupposed.at_ l.ty τ) (max k.ty.ord l.ty.ord) = true)
  {P : M.den k.ty → M.den l.ty → Prop} (h : ∀ χ ζ, M.holds (A.den (χ, ζ, ())) ↔ P χ ζ)
include g ok h
theorem ap2_of : ∃ φ : M.den (Ty.pred2 k.ty l.ty), ∀ χ ζ, M.ap2 φ χ ζ ↔ P χ ζ :=
  have ⟨φ, e⟩ := Read.ex.mp (g.c2 A ok)
  ⟨φ, fun χ ζ => Read.app2.symm.trans ((Read.iff.mp (Read.all.mp (Read.all.mp e χ) ζ)).symm.trans (h χ ζ))⟩
theorem comp2ff (r : ∀ ζ χ χ', Same k χ χ' → (P χ ζ ↔ P χ' ζ)) (r' : ∀ χ ζ ζ', Same l ζ ζ' → (P χ ζ ↔ P χ ζ')) : ∃ φ, ∀ χ ζ, Ho k l φ χ ζ ↔ P χ ζ :=
  have ⟨φ, e⟩ := ap2_of g A ok h
  ⟨φ, ho_of_table k l e fun χ χ' ζ ζ' s s' => (r ζ χ χ' s).trans (r' χ' ζ ζ' s')⟩
end
theorem comp2fi (g : Good M) {k : Arg} (hk : Fn k) {a : Ty} (A : Frm M.den [k.ty, a]) (ok : A.ok (fun τ => Apparent.presupposed.at_ k.ty τ || Apparent.presupposed.at_ a τ) (max k.ty.ord a.ord) = true)
    {P : M.den k.ty → M.den a → Prop} (h : ∀ χ ζ, M.holds (A.den (χ, ζ, ())) ↔ P χ ζ) (r : ∀ ζ χ χ', Same k χ χ' → (P χ ζ ↔ P χ' ζ)) : ∃ φ, ∀ χ ζ, Ho k (.ind a) φ χ ζ ↔ P χ ζ :=
  have ⟨φ, e⟩ := ap2_of g (l := .ind a) A ok h
  ⟨φ, ho_fi hk e r⟩
theorem comp2if (g : Good M) {l : Arg} (hl : Fn l) {a : Ty} (A : Frm M.den [a, l.ty]) (ok : A.ok (fun τ => Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ l.ty τ) (max a.ord l.ty.ord) = true)
    {P : M.den a → M.den l.ty → Prop} (h : ∀ χ ζ, M.holds (A.den (χ, ζ, ())) ↔ P χ ζ) (r : ∀ χ ζ ζ', Same l ζ ζ' → (P χ ζ ↔ P χ ζ')) : ∃ φ, ∀ χ ζ, Ho (.ind a) l φ χ ζ ↔ P χ ζ :=
  have ⟨φ, e⟩ := ap2_of g (k := .ind a) A ok h
  ⟨φ, ho_if hl e r⟩
/-- a letter for a class or a relation has its own values -/
def Own : (k : Arg) → M.den k.ty → Prop
  | .ind _, _ => True
  | .cls k, φ => ∃ θ : M.den (Ty.pred1 k.ty), ∀ u, In k θ u ↔ In k φ u
  | .rel k l, φ => ∃ θ : M.den (Ty.pred2 k.ty l.ty), ∀ u v, Ho k l θ u v ↔ Ho k l φ u v
theorem gn_self' : (k : Arg) → (φ : M.den k.ty) → Own k φ
  | .ind _, _ => trivial
  | .cls _, φ => ⟨φ, fun _ => Iff.rfl⟩
  | .rel _ _, φ => ⟨φ, fun _ _ => Iff.rfl⟩
theorem no_flip (g : Good M) (h : ¬ Idt M) : ¬ ∃ i : M.den (Ty.pred2 .ind .ind), ∀ x y, Ho (.ind .ind) (.ind .ind) i x y ↔ Same (.ind .ind) y x :=
  fun ⟨i, k⟩ => h ⟨i, fun x y => (k x y).trans ⟨id_symm g, id_symm g⟩⟩
theorem ex_congr_of {T : Type} {p q : T → Prop} (h : ∀ x, p x ↔ q x) (k : ∃ x, q x) : ∃ x, p x := have ⟨x, i⟩ := k; ⟨x, (h x).mpr i⟩
end Sem
end WithoutRed
end PM
