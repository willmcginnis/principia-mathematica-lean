import PM.WithoutRed.EveryReading
import PM.Star43
/-!
  Classes and relations of which some family is given and its sum or product is not, in the structure of PM/WithoutRed/Exchange.lean: what the
  refutations of ✱40 to ✱43 have in common (docs/REDUCIBILITY_MAP_RELATIONS.md).

  s‘κ is x̂{(∃α) . α ∈ κ . x ∈ α} and p‘κ is x̂(α ∈ κ . ⊃_α . x ∈ α) (✱40·01·02). x is an individual and α a class, so on each reading of
  "predicative" the defining function has an apparent variable that x does not presuppose. In the structure every class of classes is given that
  has the same members for classes with the same members. So the class κ of the classes that have one aₙ alone is given, and s‘κ consists of all the aₙ and
  not of c. No predicative function has these values (`missing`). By PM's definitions (✱20·01, ✱20·02) nothing is then a member of s‘κ, and s‘κ is
  identical with nothing.

  `Fam f`: the class of f0, f1, f2, …  `Enum f`: the relation of fₙ to the individuals of the number n (`Exchange.num`), which is given on both readings of
  F!(φ!ẑ, x), the bₙ not being exchanged (s = false).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)

namespace PStruct
variable {M : PStruct} {k l m : Arg}
/-! ## What is not given has no members, and is identical with nothing -/
/-- no predicative function gives X -/
def Lacks (k : Arg) (X : Sym M.den k) : Prop := ∀ φ, ¬ Given k X φ
theorem Lacks.no_mem {α : Sym M.den (.cls k)} (h : Lacks (.cls k) α) {X : Sym M.den k} : ¬ M.holds (X ∈ₖ α) := fun c => holds_mem.mp c fun ⟨φ, _, g, _⟩ => h φ g
theorem Lacks.no_rel {R : Sym M.den (.rel k l)} (h : Lacks (.rel k l) R) {X : Sym M.den k} {Y : Sym M.den l} : ¬ M.holds (symHolds X R Y) :=
  fun c => holds_rel.mp c fun ⟨ρ, _, _, g, _⟩ => h ρ g
theorem Lacks.no_eq [M.Leibniz] {X Y : Sym M.den k} (h : Lacks k X) : ¬ M.holds (X =ₖ Y) := fun c => holds_eq.mp c fun ⟨φ, g, _⟩ => h φ g
theorem Lacks.no_eq_right [M.Leibniz] {X Y : Sym M.den k} (h : Lacks k Y) : ¬ M.holds (X =ₖ Y) := fun c => holds_eq.mp c fun ⟨φ, _, g⟩ => h φ g
/-- [(ιX)(ΦX)] . G(ιX)(ΦX) and E!(ιX)(ΦX) assert ΦX of some letter X. -/
theorem desc_some [M.Leibniz] {Φ G : Sym M.den k → QF M.den} (h : M.holds (symDesc Φ G)) : ¬¬ ∃ θ, M.holds (Φ (Arg.app k θ)) := fun c =>
  M.holds_ex.mp h fun ⟨θ, h⟩ => c ⟨θ, (M.holds_iff.mp ((M.holds_and.mp h).1 θ)).mpr (holds_eq.mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩)⟩
theorem no_desc [M.Leibniz] {Φ G : Sym M.den k → QF M.den} (h : ∀ θ, ¬ M.holds (Φ (Arg.app k θ))) : ¬ M.holds (symDesc Φ G) := fun c =>
  desc_some c fun ⟨θ, k⟩ => h θ k
theorem Given.symm : {k : Arg} → {φ θ : M.den k.ty} → Given k (Arg.app k φ) θ → Given k (Arg.app k θ) φ
  | .ind _, _, _, h => Eq.symm (α := M.den _) h
  | .cls _, _, _, h => fun θ => (h θ).symm
  | .rel _ _, _, _, h => fun θ η => (h θ η).symm
/-- f{X} is the same for symbols that the same functions give. -/
theorem el_same {X Y : Sym M.den k} (h : ∀ φ, Given k X φ ↔ Given k Y φ) (f : M.den k.ty → QF M.den) : M.holds (Arg.el k X f) ↔ M.holds (Arg.el k Y f) :=
  (holds_el k X f).trans ((not_congr (not_congr (exists_congr fun φ => and_congr (h φ) Iff.rfl))).trans (holds_el k Y f).symm)
/-- G regards only the values of its argument, among letters. -/
def Reg (k : Arg) (G : Sym M.den k → QF M.den) : Prop := ∀ θ χ, Given k (Arg.app k θ) χ → (M.holds (G (Arg.app k θ)) ↔ M.holds (G (Arg.app k χ)))
theorem same_of {θ χ : M.den k.ty} (h : Given k (Arg.app k θ) χ) (φ : M.den k.ty) : Given k (Arg.app k θ) φ ↔ Given k (Arg.app k χ) φ :=
  ⟨fun g => h.symm.trans g, fun g => h.trans g⟩
theorem reg_el (f : M.den k.ty → QF M.den) : Reg k fun X => Arg.el k X f := fun _ _ h => el_same (same_of h) f
theorem reg_const (p : QF M.den) : Reg k fun _ => p := fun _ _ _ => Iff.rfl
theorem Reg.neg {G : Sym M.den k → QF M.den} (h : Reg k G) : Reg k fun X => .neg (G X) := fun θ χ e => not_congr (h θ χ e)
theorem Reg.or {G H : Sym M.den k → QF M.den} (h : Reg k G) (h' : Reg k H) : Reg k fun X => .or (G X) (H X) :=
  fun θ χ e => not_congr (and_congr (not_congr (h θ χ e)) (not_congr (h' θ χ e)))
theorem Reg.all {τ : Ty} {G : M.den τ → Sym M.den k → QF M.den} (h : ∀ d, Reg k (G d)) : Reg k fun X => .all fun d => G d X :=
  fun θ χ e => ⟨fun k d => (h d θ χ e).mp (k d), fun k d => (h d θ χ e).mpr (k d)⟩
theorem Reg.imp {G H : Sym M.den k → QF M.den} (h : Reg k G) (h' : Reg k H) : Reg k fun X => QF.imp (G X) (H X) := h.neg.or h'
theorem Reg.and {G H : Sym M.den k → QF M.den} (h : Reg k G) (h' : Reg k H) : Reg k fun X => QF.and (G X) (H X) := (h.neg.or h'.neg).neg
theorem Reg.iff {G H : Sym M.den k → QF M.den} (h : Reg k G) (h' : Reg k H) : Reg k fun X => QF.iff (G X) (H X) := (h.imp h').and (h'.imp h)
theorem Reg.ex {τ : Ty} {G : M.den τ → Sym M.den k → QF M.den} (h : ∀ d, Reg k (G d)) : Reg k fun X => QF.ex fun d => G d X := (Reg.all fun d => (h d).neg).neg
/-- X ∈ α, X = Y and XRY, as functions of X -/
theorem reg_mem (α : Sym M.den (.cls k)) : Reg k fun X => X ∈ₖ α := fun _ _ h =>
  el_same (k := .cls k) (X := α) (Y := α) (fun _ => Iff.rfl) _ |>.trans <| (holds_el _ _ _).trans <| (not_congr (not_congr (exists_congr fun _ =>
    and_congr Iff.rfl (reg_el _ _ _ h)))).trans (holds_el _ _ _).symm
theorem reg_eq (Y : Sym M.den k) : Reg k fun X => X =ₖ Y := reg_el _
theorem reg_eqR (Y : Sym M.den k) : Reg k fun X => Y =ₖ X := fun _ _ h => (holds_el _ _ _).trans <| (not_congr (not_congr (exists_congr fun _ =>
    and_congr Iff.rfl (reg_el _ _ _ h)))).trans (holds_el _ _ _).symm
theorem reg_rel (R : Sym M.den (.rel k l)) (Y : Sym M.den l) : Reg k fun X => symHolds X R Y := fun _ _ h => (holds_el _ _ _).trans <| (not_congr (not_congr (exists_congr fun _ =>
    and_congr Iff.rfl (reg_el _ _ _ h)))).trans (holds_el _ _ _).symm
theorem reg_relR (R : Sym M.den (.rel k l)) (X : Sym M.den k) : Reg l fun Y => symHolds X R Y := fun _ _ h => (holds_el _ _ _).trans <| (not_congr (not_congr (exists_congr fun _ =>
    and_congr Iff.rfl ((holds_el _ _ _).trans <| (not_congr (not_congr (exists_congr fun _ => and_congr Iff.rfl (reg_el _ _ _ h)))).trans (holds_el _ _ _).symm)))).trans (holds_el _ _ _).symm
end PStruct

/-! ## The structure: what is given there -/
namespace Exchange
open Limit (Pt)
open PStruct
variable {s : Bool} {r : Reading} {k l : Arg}
/-- a kind other than that of individuals -/
class Fn (k : Arg) : Prop where
  pt : ∀ s r, (dom s r k.ty).pt = false
  rel : ∀ s r e x y, (dom s r k.ty).rel e x y → x = y
instance : Fn (.cls k) := ⟨fun _ _ => rfl, fun _ _ _ _ _ h => h⟩
instance : Fn (.rel k l) := ⟨fun _ _ => rfl, fun _ _ _ _ _ h => h⟩
/-- a predicative function of things of such a kind, with any values -/
def mk1 (k : Arg) [Fn k] (P : den s r k.ty → Prop) : den s r (Ty.pred1 k.ty) := ⟨P, fun _ c => c ⟨0, fun e _ x y h => Fn.rel s r e x y h ▸ Iff.rfl⟩⟩
theorem ok2_fn {A B : Dom} (hA : A.pt = false) (hB : B.pt = false) (f : A.T → B.T → Prop) : Ok2 r A B f := by unfold Ok2; rw [hA, hB]; trivial
def mk2 (k l : Arg) [Fn k] [Fn l] (P : den s r k.ty → den s r l.ty → Prop) : den s r (Ty.pred2 k.ty l.ty) := ⟨P, fun _ => ok2_fn (Fn.pt s r) (Fn.pt s r) P⟩
/-- Every class of classes or of relations is given that regards only their values, -/
theorem given_reg [Fn k] {α : Sym (den s r) (.cls k)} (h : Reg (M := struct s r) k α) : ∃ φ, Given (M := struct s r) (.cls k) α φ :=
  ⟨mk1 k fun θ => holds (α (Arg.app k θ)), given_cls fun θ χ e => (h θ χ e).trans ⟨fun h c => c h, (struct s r).stable _⟩⟩
/-- and every relation between such. -/
theorem given_reg2 [Fn k] [Fn l] {R : Sym (den s r) (.rel k l)} (h1 : ∀ Y, Reg (M := struct s r) k fun X => R X Y) (h2 : ∀ X, Reg (M := struct s r) l (R X)) :
    ∃ ρ, Given (M := struct s r) (.rel k l) R ρ :=
  ⟨mk2 k l fun θ η => holds (R (Arg.app k θ) (Arg.app l η)), given_rel fun θ χ η ζ e e' => ((h1 _ θ χ e).trans (h2 _ η ζ e')).trans ⟨fun h c => c h, (struct s r).stable _⟩⟩
theorem mem_reg [Fn k] {α : Sym (den s r) (.cls k)} (h : Reg (M := struct s r) k α) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ α) ↔ holds (α (Arg.app k θ)) :=
  have ⟨_, g⟩ := given_reg h
  mem_of_given g (given_app _ _)
theorem rel_reg [Fn k] [Fn l] {R : Sym (den s r) (.rel k l)} (h1 : ∀ Y, Reg (M := struct s r) k fun X => R X Y) (h2 : ∀ X, Reg (M := struct s r) l (R X)) (θ : den s r k.ty)
    (η : den s r l.ty) : holds (symHolds (Arg.app k θ) R (Arg.app l η)) ↔ holds (R (Arg.app k θ) (Arg.app l η)) :=
  have ⟨_, g⟩ := given_reg2 h1 h2
  rel_of_given g (given_app _ _) (given_app _ _)
theorem mem_let (α : den s r (Ty.pred1 k.ty)) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ Arg.app (.cls k) α) ↔ holds (Arg.app (.cls k) α (Arg.app k θ)) :=
  mem_of_given (given_app (.cls k) α) (given_app k θ)
theorem rel_let (R : den s r (Ty.pred2 k.ty l.ty)) (θ : den s r k.ty) (η : den s r l.ty) :
    holds (symHolds (Arg.app k θ) (Arg.app (.rel k l) R) (Arg.app l η)) ↔ holds (Arg.app (.rel k l) R (Arg.app k θ) (Arg.app l η)) :=
  rel_of_given (given_app (.rel k l) R) (given_app k θ) (given_app l η)
/-- x ∈ α and xRy, for individuals and letters -/
theorem mem_pt (α : den s r (Ty.pred1 .ind)) (x : Pt) : holds (symMem (k := I) (x : den s r .ind) (Arg.app K α)) ↔ ¬¬ (struct s r).ap1 α x := mem_let (k := I) α x
theorem rel_pt (R : den s r (Ty.pred2 .ind .ind)) (x y : Pt) :
    holds (symHolds (k := I) (l := I) (x : den s r .ind) (Arg.app (.rel I I) R) (y : den s r .ind)) ↔ ¬¬ (struct s r).ap2 R x y := rel_let (k := I) (l := I) R x y
theorem given_stable : {k : Arg} → {X : Sym (den s r) (.cls k)} → {φ : den s r (Ty.pred1 k.ty)} → ¬¬ Given (M := struct s r) (.cls k) X φ → Given (M := struct s r) (.cls k) X φ :=
  fun h θ => ⟨fun a => (struct s r).stable _ fun c => h fun h => c ((h θ).mp a), fun a => (struct s r).stable _ fun c => h fun h => c ((h θ).mpr a)⟩
theorem given_stable2 {R : Sym (den s r) (.rel k l)} {ρ : den s r (Ty.pred2 k.ty l.ty)} (h : ¬¬ Given (M := struct s r) (.rel k l) R ρ) : Given (M := struct s r) (.rel k l) R ρ :=
  fun θ η => ⟨fun a => (struct s r).stable _ fun c => h fun h => c ((h θ η).mp a), fun a => (struct s r).stable _ fun c => h fun h => c ((h θ η).mpr a)⟩
/-- Letters are identical if the one gives the other. -/
theorem eq_let {φ θ : den s r k.ty} : holds (Arg.app k φ =ₖ Arg.app k θ) ↔ ¬¬ Given (M := struct s r) k (Arg.app k φ) θ :=
  holds_eq.trans ⟨fun h c => h fun ⟨_, h1, h2⟩ => c (h1.trans h2.symm), fun h c => h fun h => c ⟨θ, h, given_app _ _⟩⟩
/-- X = Y where the values are the same and one is given -/
theorem eq_same {X Y : Sym (den s r) k} {φ : den s r k.ty} (h : Given (M := struct s r) k X φ) (h' : Given (M := struct s r) k Y φ) : holds (X =ₖ Y) := holds_eq.mpr fun c => c ⟨φ, h, h'⟩
/-- A description that θ satisfies, and what has the values of θ, and nothing else -/
theorem desc_intro {Φ G : Sym (den s r) k → QF (den s r)} (θ : den s r k.ty) (h : ∀ χ, holds (Φ (Arg.app k χ)) ↔ ¬¬ Given (M := struct s r) k (Arg.app k χ) θ)
    (g : holds (G (Arg.app k θ))) : holds (symDesc Φ G) := holds_ex.mpr fun c => c ⟨θ, holds_and.mpr ⟨fun χ => holds_iff.mpr ((h χ).trans eq_let.symm), g⟩⟩
theorem exists_intro {Φ : Sym (den s r) k → QF (den s r)} (θ : den s r k.ty) (h : ∀ χ, holds (Φ (Arg.app k χ)) ↔ ¬¬ Given (M := struct s r) k (Arg.app k χ) θ) : holds (symE Φ) :=
  holds_ex.mpr fun c => c ⟨θ, fun χ => holds_iff.mpr ((h χ).trans eq_let.symm)⟩

/-! ## A class of individuals that is not given: of c and the aₙ it has all but c, or c alone -/
theorem missing {X : Sym (den s r) K} (h : ∀ n, holds (X (.a n : Pt)) ↔ ¬ holds (X (.c : Pt))) : Lacks (M := struct s r) K X := fun φ g => prop1 φ fun ⟨n, i⟩ =>
  have e : holds (X (.c : Pt)) ↔ holds (X (.a n : Pt)) := (g .c).trans ((i (.id n) (Nat.le_refl n) .c (.a n) (Corr.id_c n)).trans (g (.a n)).symm)
  have no (c : holds (X (.c : Pt))) : False := (h n).mp (e.mp c) c
  no (e.mpr ((h n).mpr no))
theorem missing2 {R : Sym (den s r) (.rel I I)} (y : Pt) (h : ∀ n, holds (R (.a n : Pt) y) ↔ ¬ holds (R (.c : Pt) y)) : Lacks (M := struct s r) (.rel I I) R := fun ρ g => prop2 ρ fun ⟨n, i⟩ =>
  have e (n' : Nat) (hn : n ≤ n') (hy : num y < n') : holds (R (.c : Pt) y) ↔ holds (R (.a n' : Pt) y) :=
    (g .c y).trans ((i (.id n') hn .c (.a n') y y (Corr.id_c n') (((Corr.id n').at s).self y ((Corr.id n').at_le hy))).trans (g (.a n') y).symm)
  have e := e (n + (num y + 1)) (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_refl _) (Nat.le_add_left (num y + 1) n))
  have no (c : holds (R (.c : Pt) y)) : False := (h _).mp (e.mp c) c
  no (e.mpr ((h _).mpr no))

/-! ## The class of f0, f1, f2, … -/
def Fam [Fn k] (f : Nat → den s r k.ty) : den s r (Ty.pred1 k.ty) := mk1 k fun θ => ∃ n, Given (M := struct s r) k (Arg.app k θ) (f n)
theorem mem_fam [Fn k] {f : Nat → den s r k.ty} {θ : den s r k.ty} : holds (Arg.app k θ ∈ₖ Arg.app (.cls k) (Fam f)) ↔ ¬¬ ∃ n, Given (M := struct s r) k (Arg.app k θ) (f n) :=
  (mem_let _ _).trans ((holds_el k _ _).trans ⟨fun h c => h fun ⟨_, e, h⟩ => h fun ⟨n, h⟩ => c ⟨n, e.trans h⟩, fun h c => h fun h => c ⟨θ, given_app k θ, fun c => c h⟩⟩)
theorem fam_mem [Fn k] (f : Nat → den s r k.ty) (n : Nat) : holds (Arg.app k (f n) ∈ₖ Arg.app (.cls k) (Fam f)) := mem_fam.mpr fun c => c ⟨n, given_app _ _⟩
/-- a class of classes of individuals whose members are the fₙ -/
def Lists (κ : Sym (den s r) (.cls K)) (f : Nat → den s r (Ty.pred1 .ind)) : Prop :=
  ∀ θ : den s r (Ty.pred1 .ind), holds (Arg.app K θ ∈ₖ κ) ↔ ¬¬ ∃ n, Given (M := struct s r) K (Arg.app K θ) (f n)
def Lists2 (κ : Sym (den s r) (.cls (.rel I I))) (f : Nat → den s r (Ty.pred2 .ind .ind)) : Prop :=
  ∀ θ : den s r (Ty.pred2 .ind .ind), holds (Arg.app (.rel I I) θ ∈ₖ κ) ↔ ¬¬ ∃ n, Given (M := struct s r) (.rel I I) (Arg.app (.rel I I) θ) (f n)
section
variable {κ : Sym (den s r) (.cls K)} {f : Nat → den s r (Ty.pred1 .ind)} (h : Lists κ f)
include h
theorem Lists.sum (x : Pt) : holds ((sʻκ) x) ↔ ¬¬ ∃ n, ¬¬ (struct s r).ap1 (f n) x :=
  holds_ex.trans ⟨fun k c => k fun ⟨θ, k⟩ => have k := holds_and.mp k; (h θ).mp k.1 fun ⟨n, g⟩ => c ⟨n, (g x).mp ((mem_pt θ x).mp k.2)⟩,
    fun k c => k fun ⟨n, k⟩ => c ⟨f n, holds_and.mpr ⟨(h _).mpr fun c => c ⟨n, given_app _ _⟩, (mem_pt _ x).mpr k⟩⟩⟩
theorem Lists.product (x : Pt) : holds ((pʻκ) x) ↔ ∀ n, ¬¬ (struct s r).ap1 (f n) x :=
  ⟨fun k n => (mem_pt _ x).mp (holds_imp.mp (k (f n)) ((h _).mpr fun c => c ⟨n, given_app _ _⟩)),
    fun k θ => holds_imp.mpr fun m => (mem_pt θ x).mpr fun c => (h θ).mp m fun ⟨n, g⟩ => (g x).mpr (k n) c⟩
end
section
variable {κ : Sym (den s r) (.cls (.rel I I))} {f : Nat → den s r (Ty.pred2 .ind .ind)} (h : Lists2 κ f)
include h
theorem Lists2.sum (x y : Pt) : holds ((ṡʻκ) x y) ↔ ¬¬ ∃ n, ¬¬ (struct s r).ap2 (f n) x y :=
  holds_ex.trans ⟨fun k c => k fun ⟨θ, k⟩ => have k := holds_and.mp k; (h θ).mp k.1 fun ⟨n, g⟩ => c ⟨n, (g x y).mp ((rel_pt θ x y).mp k.2)⟩,
    fun k c => k fun ⟨n, k⟩ => c ⟨f n, holds_and.mpr ⟨(h _).mpr fun c => c ⟨n, given_app _ _⟩, (rel_pt _ x y).mpr k⟩⟩⟩
theorem Lists2.product (x y : Pt) : holds ((ṗʻκ) x y) ↔ ∀ n, ¬¬ (struct s r).ap2 (f n) x y :=
  ⟨fun k n => (rel_pt _ x y).mp (holds_imp.mp (k (f n)) ((h _).mpr fun c => c ⟨n, given_app _ _⟩)),
    fun k θ => holds_imp.mpr fun m => (rel_pt θ x y).mpr fun c => (h θ).mp m fun ⟨n, g⟩ => (g x y).mpr (k n) c⟩
end
theorem lists_fam (f : Nat → den s r (Ty.pred1 .ind)) : Lists (Arg.app (.cls K) (Fam (k := K) f)) f := fun _ => mem_fam
theorem lists2_fam (f : Nat → den s r (Ty.pred2 .ind .ind)) : Lists2 (Arg.app (.cls (.rel I I)) (Fam (k := .rel I I) f)) f := fun _ => mem_fam
/-- α ∪ β and α ∩ β, for classes of classes or of relations -/
theorem mem_union [Fn k] (α β : Sym (den s r) (.cls k)) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ α ∪ₖ β) ↔ ¬ (¬ holds (Arg.app k θ ∈ₖ α) ∧ ¬ holds (Arg.app k θ ∈ₖ β)) :=
  mem_reg ((reg_mem α).or (reg_mem β)) θ
theorem mem_inter [Fn k] (α β : Sym (den s r) (.cls k)) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ α ∩ₖ β) ↔ holds (Arg.app k θ ∈ₖ α) ∧ holds (Arg.app k θ ∈ₖ β) :=
  (mem_reg ((reg_mem α).and (reg_mem β)) θ).trans holds_and
theorem mem_twice [Fn k] (α : Sym (den s r) (.cls k)) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ α ∪ₖ α) ↔ holds (Arg.app k θ ∈ₖ α) :=
  (mem_union α α θ).trans ⟨fun h => (struct s r).stable _ fun c => h ⟨c, c⟩, fun h c => c.1 h⟩
/-- What is a member of α ∩ β, α ∪ β is one of α, β, for things of any kind. -/
theorem of_inter {α β : Sym (den s r) (.cls k)} {X : Sym (den s r) k} (h : holds (X ∈ₖ α ∩ₖ β)) : ¬¬ ∃ χ, holds (Arg.app k χ ∈ₖ α) ∧ holds (Arg.app k χ ∈ₖ β) :=
  fun c => holds_mem.mp h fun ⟨_, χ, _, _, h⟩ => c ⟨χ, holds_and.mp h⟩

/-! ## The relation of fₙ to the individuals of number n -/
/-- What depends on the number of an individual only is given, where the bₙ are not exchanged. -/
theorem num_rel {e : Corr} : ∀ {x y : Pt}, (e.at false).rel x y → num x = num y
  | .c, .c, _ => rfl
  | .c, .a _, _ => rfl
  | .a _, .c, _ => rfl
  | .a _, .a _, _ => rfl
  | .b _, .b _, h => h
theorem inv_num (P : Nat → Prop) : Inv1 (dom false r .ind) fun x : Pt => P (num x) := fun c => c ⟨0, fun _ _ x y h =>
  have e : num x = num y := num_rel h
  show ¬¬ P (num x) ↔ ¬¬ P (num y) from e ▸ Iff.rfl⟩
/-- the individuals whose number is a P -/
def Nums (P : Nat → Prop) : den false r (Ty.pred1 .ind) := ⟨fun x => P (num x), fun _ => inv_num P⟩
theorem ok2_num {A : Dom} (hA : A.pt = false) (f : A.T → Nat → Prop) : Ok2 r A (dom false r .ind) fun θ (y : Pt) => f θ (num y) := by
  unfold Ok2; rw [hA]; exact fun _ θ => inv_num (f θ)
def Enum [Fn k] (f : Nat → den false r k.ty) : den false r (Ty.pred2 k.ty .ind) :=
  ⟨fun θ (y : Pt) => Given (M := struct false r) k (Arg.app k θ) (f (num y)), fun _ => ok2_num (Fn.pt false r) fun θ n => Given (M := struct false r) k (Arg.app k θ) (f n)⟩
theorem rel_enum [Fn k] (f : Nat → den false r k.ty) (θ : den false r k.ty) (y : Pt) :
    holds (symHolds (l := I) (Arg.app k θ) (Arg.app (.rel k I) (Enum f)) y) ↔ ¬¬ Given (M := struct false r) k (Arg.app k θ) (f (num y)) :=
  (rel_let (l := I) _ θ y).trans ((holds_el k _ _).trans ⟨fun h c => h fun ⟨_, e, h⟩ => h fun h => c (e.trans h), fun h c => h fun h => c ⟨θ, given_app k θ, fun c => c h⟩⟩)
/-- its image of a class β of individuals -/
theorem mem_enum [Fn k] (f : Nat → den false r k.ty) (β : Sym (den false r) K) (θ : den false r k.ty) :
    holds (Arg.app k θ ∈ₖ Arg.app (.rel k I) (Enum f) ʻʻₖ β) ↔ ¬¬ ∃ y : Pt, holds (symMem (k := I) (y : den false r .ind) β) ∧ Given (M := struct false r) k (Arg.app k θ) (f (num y)) :=
  have hr : Reg (M := struct false r) k (Arg.app (.rel k I) (Enum f) ʻʻₖ β) := Reg.ex fun y : den false r .ind => (reg_const _).and (reg_rel (l := I) _ y)
  (mem_reg hr θ).trans (holds_ex.trans ⟨fun h c => h fun ⟨(y : Pt), h⟩ => have h := holds_and.mp h; (rel_enum f θ y).mp h.2 fun g => c ⟨y, h.1, g⟩,
    fun h c => h fun ⟨y, h, g⟩ => c ⟨(y : Pt), holds_and.mpr ⟨h, (rel_enum f θ y).mpr fun c => c g⟩⟩⟩)
/-- the individual by which n is a number -/
theorem num_b (n : Nat) : num (.b n) = n := rfl
theorem enum_exists [Fn k] (f : Nat → den false r k.ty) (y : Pt) : holds (symE (symFn (l := I) (Arg.app (.rel k I) (Enum f)) (y : den false r .ind))) := exists_intro (f (num y)) fun χ => rel_enum f χ y
theorem enum_desc [Fn k] (f : Nat → den false r k.ty) (y : Pt) {G : Sym (den false r) k → QF (den false r)} (g : holds (G (Arg.app k (f (num y))))) :
    holds (symDesc (symFn (l := I) (Arg.app (.rel k I) (Enum f)) (y : den false r .ind)) G) := desc_intro (f (num y)) (fun χ => rel_enum f χ y) g
/-! ## The image of a family by a relation X = FY: D‘‘λ, R_∈‘‘κ, Cnv‘‘λ and the like -/
theorem same_cls {X Y : Sym (den s r) (.cls k)} (h : ∀ θ, holds (X (Arg.app k θ)) ↔ holds (Y (Arg.app k θ))) (φ : den s r (Ty.pred1 k.ty)) :
    Given (M := struct s r) (.cls k) X φ ↔ Given (M := struct s r) (.cls k) Y φ := ⟨fun g θ => (h θ).symm.trans (g θ), fun g θ => (h θ).trans (g θ)⟩
theorem same_rel {X Y : Sym (den s r) (.rel k l)} (h : ∀ θ η, holds (X (Arg.app k θ) (Arg.app l η)) ↔ holds (Y (Arg.app k θ) (Arg.app l η))) (φ : den s r (Ty.pred2 k.ty l.ty)) :
    Given (M := struct s r) (.rel k l) X φ ↔ Given (M := struct s r) (.rel k l) Y φ := ⟨fun g θ η => (h θ η).symm.trans (g θ η), fun g θ η => (h θ η).trans (g θ η)⟩
/-- FY is given by the same functions for letters Y with the same values. -/
def Even (F : Sym (den s r) l → Sym (den s r) k) : Prop := ∀ θ χ, Given (M := struct s r) l (Arg.app l θ) χ → ∀ φ, Given (M := struct s r) k (F (Arg.app l θ)) φ ↔ Given (M := struct s r) k (F (Arg.app l χ)) φ
theorem even_cls {F : Sym (den s r) l → Sym (den s r) (.cls k)} (h : ∀ ζ, Reg (M := struct s r) l fun Y => F Y (Arg.app k ζ)) : Even F := fun _ _ e => same_cls fun ζ => h ζ _ _ e
theorem even_rel {m : Arg} {F : Sym (den s r) l → Sym (den s r) (.rel k m)} (h : ∀ ζ ξ, Reg (M := struct s r) l fun Y => F Y (Arg.app k ζ) (Arg.app m ξ)) : Even F :=
  fun _ _ e => same_rel fun ζ ξ => h ζ ξ _ _ e
theorem Even.reg {F : Sym (den s r) l → Sym (den s r) k} (h : Even F) (X : Sym (den s r) k) : Reg (M := struct s r) l fun Y => X =ₖ F Y := fun θ χ e =>
  holds_eq.trans ((not_congr (not_congr (exists_congr fun φ => and_congr Iff.rfl (h θ χ e φ)))).trans holds_eq.symm)
theorem rel_fun [Fn k] [Fn l] {F : Sym (den s r) l → Sym (den s r) k} (h : Even F) (θ : den s r k.ty) (η : den s r l.ty) :
    holds (symHolds (Arg.app k θ) (fun X Y => X =ₖ F Y) (Arg.app l η)) ↔ holds (Arg.app k θ =ₖ F (Arg.app l η)) := rel_reg (R := fun X Y => X =ₖ F Y) (fun Y => reg_eq (F Y)) (fun X => h.reg X) θ η
theorem eq_given {X : Sym (den s r) k} {θ φ : den s r k.ty} (g : Given (M := struct s r) k X φ) : holds (Arg.app k θ =ₖ X) ↔ ¬¬ Given (M := struct s r) k (Arg.app k θ) φ :=
  holds_eq.trans ⟨fun h c => h fun ⟨_, h1, h2⟩ => c (h1.trans (h2.both g)), fun h c => h fun h => c ⟨φ, h, g⟩⟩
theorem mem_fun [Fn k] [Fn l] {F : Sym (den s r) l → Sym (den s r) k} (h : Even F) (κ : Sym (den s r) (.cls l)) (θ : den s r k.ty) :
    holds (Arg.app k θ ∈ₖ (fun X Y => X =ₖ F Y : Sym (den s r) (.rel k l)) ʻʻₖ κ) ↔ ¬¬ ∃ η, holds (Arg.app l η ∈ₖ κ) ∧ holds (Arg.app k θ =ₖ F (Arg.app l η)) :=
  have hr : Reg (M := struct s r) k ((fun X Y => X =ₖ F Y : Sym (den s r) (.rel k l)) ʻʻₖ κ) := Reg.ex fun η => (reg_const _).and (reg_rel _ (Arg.app l η))
  (mem_reg hr θ).trans (holds_ex.trans (not_congr (not_congr (exists_congr fun η => holds_and.trans (and_congr Iff.rfl (rel_fun h θ η))))))
theorem mem_fun_fam [Fn k] [Fn l] {F : Sym (den s r) l → Sym (den s r) k} (h : Even F) {f : Nat → den s r l.ty} {g : Nat → den s r k.ty}
    (hg : ∀ n, Given (M := struct s r) k (F (Arg.app l (f n))) (g n)) (θ : den s r k.ty) :
    holds (Arg.app k θ ∈ₖ (fun X Y => X =ₖ F Y : Sym (den s r) (.rel k l)) ʻʻₖ Arg.app (.cls l) (Fam f)) ↔ ¬¬ ∃ n, Given (M := struct s r) k (Arg.app k θ) (g n) :=
  (mem_fun h _ θ).trans ⟨fun a c => a fun ⟨_, m, e⟩ => mem_fam.mp m fun ⟨n, m⟩ => (eq_given ((h _ _ m _).mpr (hg n))).mp e fun e => c ⟨n, e⟩,
    fun a c => a fun ⟨n, e⟩ => c ⟨f n, fam_mem f n, (eq_given (hg n)).mpr fun c => c e⟩⟩
/-- X ∈ α, as a function of α, and XRY, as a function of R -/
theorem reg_memR (X : Sym (den s r) k) : Reg (M := struct s r) (.cls k) fun α => X ∈ₖ α := reg_el _
theorem reg_relM (X : Sym (den s r) k) (Y : Sym (den s r) l) : Reg (M := struct s r) (.rel k l) fun R => symHolds X R Y := reg_el _
/-! ## More on relations of the form X = FY, and on sums of classes of classes -/
theorem _root_.PM.WithoutRed.PStruct.Lacks.no_rel_right {M : PStruct} {k l : Arg} {Y : Sym M.den l} (h : Lacks l Y) {X : Sym M.den k} {R : Sym M.den (.rel k l)} : ¬ M.holds (symHolds X R Y) :=
  fun c => holds_rel.mp c fun ⟨_, _, η, _, _, g, _⟩ => h η g
/-- R‘Y does not exist if Y is not given. -/
theorem _root_.PM.WithoutRed.PStruct.Lacks.no_fn {M : PStruct} [M.Leibniz] {k l : Arg} {Y : Sym M.den l} (h : Lacks l Y) {R : Sym M.den (.rel k l)} {G : Sym M.den k → QF M.den} :
    ¬ M.holds (symDesc (symFn R Y) G) := no_desc fun _ => h.no_rel_right
theorem eq_vals {X Y : Sym (den s r) (.cls k)} (h : holds (X =ₖ Y)) (θ : den s r k.ty) : holds (X (Arg.app k θ)) ↔ holds (Y (Arg.app k θ)) :=
  ⟨fun a => (struct s r).stable _ fun c => holds_eq.mp h fun ⟨_, h1, h2⟩ => c ((h2 θ).mpr ((h1 θ).mp a)), fun a => (struct s r).stable _ fun c => holds_eq.mp h fun ⟨_, h1, h2⟩ => c ((h1 θ).mpr ((h2 θ).mp a))⟩
theorem eq_vals2 {X Y : Sym (den s r) (.rel k l)} (h : holds (X =ₖ Y)) (θ : den s r k.ty) (η : den s r l.ty) : holds (X (Arg.app k θ) (Arg.app l η)) ↔ holds (Y (Arg.app k θ) (Arg.app l η)) :=
  ⟨fun a => (struct s r).stable _ fun c => holds_eq.mp h fun ⟨_, h1, h2⟩ => c ((h2 θ η).mpr ((h1 θ η).mp a)), fun a => (struct s r).stable _ fun c => holds_eq.mp h fun ⟨_, h1, h2⟩ => c ((h1 θ η).mpr ((h2 θ η).mp a))⟩
/-- [R‘Y]G(R‘Y), R being X = FY, says that some function gives FY, and G of it. -/
theorem desc_fun [Fn k] [Fn l] {F : Sym (den s r) l → Sym (den s r) k} (h : Even F) {η : den s r l.ty} {G : Sym (den s r) k → QF (den s r)}
    (a : holds (symDesc (symFn (fun X Y => X =ₖ F Y : Sym (den s r) (.rel k l)) (Arg.app l η)) G)) : ¬¬ ∃ θ, Given (M := struct s r) k (F (Arg.app l η)) θ ∧ holds (G (Arg.app k θ)) := fun c =>
  holds_ex.mp a fun ⟨θ, a⟩ => have a := holds_and.mp a
    holds_eq.mp ((rel_fun h θ η).mp ((holds_iff.mp (a.1 θ)).mpr (eq_let.mpr fun c => c (given_app _ _)))) fun ⟨_, h1, h2⟩ => c ⟨θ, h2.trans h1.symm, a.2⟩
/-- X ∈ s‘κ, for classes or relations X -/
theorem mem_sum [Fn k] (κ : Sym (den s r) (.cls (.cls k))) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ sʻκ) ↔ ¬¬ ∃ α, holds (Arg.app (.cls k) α ∈ₖ κ) ∧ holds (Arg.app k θ ∈ₖ Arg.app (.cls k) α) :=
  have hr : Reg (M := struct s r) k (sʻκ) := Reg.ex fun α => (reg_const _).and (reg_mem (Arg.app (.cls k) α))
  (mem_reg hr θ).trans (holds_ex.trans (not_congr (not_congr (exists_congr fun _ => holds_and))))
/-- the sum of the class of one class of classes alone -/
theorem mem_sum_just [Fn k] (α : den s r (Ty.pred1 k.ty)) (θ : den s r k.ty) : holds (Arg.app k θ ∈ₖ sʻArg.app (.cls (.cls k)) (Fam (k := .cls k) fun _ => α)) ↔ holds (Arg.app k θ ∈ₖ Arg.app (.cls k) α) :=
  (mem_sum _ θ).trans ⟨fun h => (struct s r).stable _ fun c => h fun ⟨_, h1, h2⟩ => (mem_fam (k := .cls k)).mp h1 fun ⟨_, g⟩ => c ((reg_memR (Arg.app k θ) _ _ g).mp h2),
    fun h c => c ⟨α, fam_mem (k := .cls k) (fun _ => α) 0, h⟩⟩
/-- X ∈ s‘λ ♀,,‘‘μ says that X is a P ♀ Q for a P in λ and a Q in μ. -/
theorem mem_double {m : Arg} [Fn k] [Fn l] [Fn m] {op : Sym (den s r) k → Sym (den s r) l → Sym (den s r) m} (h1 : ∀ Q, Even fun P => op P Q) (h2 : ∀ P, Even (op P))
    (lam : Sym (den s r) (.cls k)) (μ : Sym (den s r) (.cls l)) (θ : den s r m.ty) : holds (Arg.app m θ ∈ₖ sʻopLeft (opImg op) lam ʻʻₖ μ) ↔
      ¬¬ ∃ χ η, holds (Arg.app k χ ∈ₖ lam) ∧ holds (Arg.app l η ∈ₖ μ) ∧ holds (Arg.app m θ =ₖ op (Arg.app k χ) (Arg.app l η)) :=
  have in_ (θ : den s r m.ty) (η : den s r l.ty) : holds (opImg op lam (Arg.app l η) (Arg.app m θ)) ↔ ¬¬ ∃ χ, holds (Arg.app k χ ∈ₖ lam) ∧ holds (Arg.app m θ =ₖ op (Arg.app k χ) (Arg.app l η)) :=
    holds_ex.trans (not_congr (not_congr (exists_congr fun χ => holds_and.trans (and_congr Iff.rfl (rel_fun (h1 _) θ χ)))))
  have e : Even fun Q => opImg op lam Q := even_cls fun ζ η η' g => (in_ ζ η).trans ((not_congr (not_congr (exists_congr fun χ => and_congr Iff.rfl ((h2 (Arg.app k χ)).reg _ _ _ g)))).trans (in_ ζ η').symm)
  have rg (η : den s r l.ty) : Reg (M := struct s r) m (opImg op lam (Arg.app l η)) := Reg.ex fun χ => (reg_const _).and (reg_rel _ (Arg.app k χ))
  (mem_sum _ θ).trans ⟨fun a c => a fun ⟨α, a, b⟩ => (mem_fun e μ α).mp a fun ⟨η, a, a'⟩ => holds_eq.mp a' fun ⟨_, g1, g2⟩ =>
      (in_ θ η).mp ((g2 θ).mpr ((g1 θ).mp ((mem_let α θ).mp b))) fun ⟨χ, h, h'⟩ => c ⟨χ, η, h, a, h'⟩,
    fun a c => a fun ⟨χ, η, a, b, h⟩ => have ⟨α, g⟩ := given_reg (rg η)
      c ⟨α, (mem_fun e μ α).mpr fun c => c ⟨η, b, eq_same (given_app _ _) g⟩, (mem_let α θ).mpr ((g θ).mp ((in_ θ η).mpr fun c => c ⟨χ, a, h⟩))⟩⟩
end Exchange
end WithoutRed
end PM
