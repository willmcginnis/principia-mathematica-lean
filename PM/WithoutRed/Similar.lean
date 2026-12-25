import PM.WithoutRed.Symbols
import PM.Star73
/-!
  What α sm β (✱73·02), for classes of individuals, comes to in a structure (docs/SCHROEDER_BERNSTEIN.md).

  By ✱73·02 sm is α̂β̂(∃!α s̄m̄ β), and by ✱21·08 a proposition about sm says something of a predicative function that has the values of this one. Where no
  predicative function gives the relation sm, α sm β is therefore false for all α and β, even for the null class and itself. The signs by which PM defines sm are
  defined in the same way: D, ᗡ, D⃖, ᗡ⃖, R⃗, R⃖, ι, 1 and 1 → 1. `SimSigns M` and `SimClasses M` say that in the structure M all of these are given. That is enough for α sm β to
  have its intended meaning, if sm is given too (`holds_sim`): α sm β is true if and only if there is a predicative relation ρ, that is, a value of a variable for predicative
  functions of two individuals, which is one-one and has α for its domain and β for its converse domain (`Corr`). It is not said that each of these signs is needed for this.

  Nothing here is about a system, and no axiom of reducibility is supposed.
-/
namespace PM
namespace WithoutRed
open QF
namespace PStruct
open Arg (Sym)
variable {M : PStruct} {k l m : Arg}

/-- Lean's own `iff_congr` uses an axiom. -/
theorem iff_both {p q p' q' : Prop} (h : p ↔ p') (k : q ↔ q') : (p ↔ q) ↔ (p' ↔ q') := ⟨fun i => h.symm.trans (i.trans k), fun i => h.trans (i.trans k.symm)⟩
/-! ## Symbols that the same functions give -/
/-- a class or a relation -/
def Plain : Arg → Prop
  | .ind _ => False
  | .cls _ => True
  | .rel _ _ => True
theorem Plain.cls : Plain (.cls k) := trivial
theorem Plain.rel : Plain (.rel k l) := trivial
/-- If x = y is true of two functions, they have the same values. In a structure where identity is identity (`Leibniz`) this is so. -/
class Alike (M : PStruct) : Prop where
  given : ∀ {k : Arg}, Plain k → ∀ {φ θ : M.den k.ty}, M.holds (ident φ θ) → Given k (Arg.app k φ) θ
theorem given_stable : {k : Arg} → Plain k → {X : Sym M.den k} → {φ : M.den k.ty} → ¬¬ Given k X φ → Given k X φ
  | .cls _, _, _, _, h => fun θ => ⟨fun k => M.stable _ fun c => h fun h => c ((h θ).mp k), fun k => M.stable _ fun c => h fun h => c ((h θ).mpr k)⟩
  | .rel _ _, _, _, _, h => fun θ η => ⟨fun k => M.stable _ fun c => h fun h => c ((h θ η).mp k), fun k => M.stable _ fun c => h fun h => c ((h θ η).mpr k)⟩
instance [M.Leibniz] : M.Alike := ⟨fun {_} p {_ _} h => given_stable p fun c => (Leibniz.ident (M := M)).mp h fun e => c (e ▸ given_app _ _)⟩
/-- X = Y, for classes or relations: one function gives both. -/
theorem holds_symEq [M.Alike] (p : Plain k) {X Y : Sym M.den k} : M.holds (symEq X Y) ↔ ¬¬ ∃ φ, Given k X φ ∧ Given k Y φ :=
  (holds_el k X _).trans
    ⟨fun h c => h fun ⟨_, hX, h⟩ => (holds_el k Y _).mp h fun ⟨θ, hY, h⟩ => c ⟨θ, hX.trans (Alike.given p h), hY⟩,
     fun h c => h fun ⟨φ, hX, hY⟩ => c ⟨φ, hX, (holds_el k Y _).mpr fun c => c ⟨φ, hY, fun _ => M.holds_imp.mpr id⟩⟩⟩
/-- A predicative class is identical with X if it gives X. -/
theorem eq_app [M.Alike] {θ : M.den (Arg.cls k).ty} {X : Sym M.den (.cls k)} : M.holds (symEq (Arg.app (.cls k) θ) X) ↔ Given (.cls k) X θ :=
  (holds_symEq .cls).trans ⟨fun h => given_stable .cls fun c => h fun ⟨_, h, h'⟩ => c fun ζ => (h' ζ).trans (h ζ).symm, fun h c => c ⟨θ, given_app _ _, h⟩⟩
/-- The same functions give X and Y. -/
def Like (X Y : Sym M.den k) : Prop := ∀ φ : M.den k.ty, Given k X φ ↔ Given k Y φ
theorem Like.refl (X : Sym M.den k) : Like X X := fun _ => Iff.rfl
theorem like_cls {X Y : Sym M.den (.cls k)} (h : ∀ θ, M.holds (X (Arg.app k θ)) ↔ M.holds (Y (Arg.app k θ))) : Like X Y :=
  fun _ => ⟨fun k θ => (h θ).symm.trans (k θ), fun k θ => (h θ).trans (k θ)⟩
theorem like_app : {k : Arg} → {θ χ : M.den k.ty} → Given k (Arg.app k θ) χ → Like (Arg.app k θ) (Arg.app k χ)
  | .ind _, _, _, h => fun _ => ⟨fun e => (Eq.symm (α := M.den _) h).trans e, fun e => Eq.trans (α := M.den _) h e⟩
  | .cls _, _, _, h => fun _ => ⟨fun e => h.both e, fun e => h.trans e⟩
  | .rel _ _, _, _, h => fun _ => ⟨fun e => h.both e, fun e => h.trans e⟩
theorem el_like {X Y : Sym M.den k} (h : Like X Y) (f : M.den k.ty → QF M.den) : M.holds (Arg.el k X f) ↔ M.holds (Arg.el k Y f) :=
  (holds_el k X f).trans ((not_congr (not_congr (exists_congr fun φ => and_congr (h φ) Iff.rfl))).trans (holds_el k Y f).symm)
theorem holds_likeL {X X' : Sym M.den k} (h : Like X X') (R : Sym M.den (.rel k l)) (Y : Sym M.den l) : M.holds (symHolds X R Y) ↔ M.holds (symHolds X' R Y) :=
  holds_rel.trans ((not_congr (not_congr (exists_congr fun _ => exists_congr fun χ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (h χ) Iff.rfl)))).trans holds_rel.symm)
theorem holds_likeR {Y Y' : Sym M.den l} (h : Like Y Y') (R : Sym M.den (.rel k l)) (X : Sym M.den k) : M.holds (symHolds X R Y) ↔ M.holds (symHolds X R Y') :=
  holds_rel.trans ((not_congr (not_congr (exists_congr fun _ => exists_congr fun _ => exists_congr fun η =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr (h η) Iff.rfl))))).trans holds_rel.symm)
theorem holds_likeRel {R R' : Sym M.den (.rel k l)} (h : Like R R') (X : Sym M.den k) (Y : Sym M.den l) : M.holds (symHolds X R Y) ↔ M.holds (symHolds X R' Y) :=
  el_like (k := .rel k l) h _
theorem mem_like {X X' : Sym M.den k} (h : Like X X') (α : Sym M.den (.cls k)) : M.holds (symMem X α) ↔ M.holds (symMem X' α) :=
  ⟨fun k => holds_mem.mpr fun c => holds_mem.mp k fun ⟨φ, χ, hα, hX, i⟩ => c ⟨φ, χ, hα, (h χ).mp hX, i⟩,
   fun k => holds_mem.mpr fun c => holds_mem.mp k fun ⟨φ, χ, hα, hX, i⟩ => c ⟨φ, χ, hα, (h χ).mpr hX, i⟩⟩
theorem eq_like [M.Alike] (p : Plain k) {X X' Y Y' : Sym M.den k} (h : Like X X') (h' : Like Y Y') : M.holds (symEq X Y) ↔ M.holds (symEq X' Y') :=
  (holds_symEq p).trans ((not_congr (not_congr (exists_congr fun φ => and_congr (h φ) (h' φ)))).trans (holds_symEq p).symm)

/-! ## Descriptions A‘Y, where XAY is X = Z -/
/-- What is said of A‘Y is said of a function that gives the class Z, if XAY comes to X = Z. -/
theorem holds_desc [M.Alike] {A : Sym M.den (.rel (.cls k) l)} {Y : Sym M.den l} {Z : Sym M.den (.cls k)} (G : Sym M.den (.cls k) → QF M.den)
    (h : ∀ θ, M.holds (symHolds (Arg.app (.cls k) θ) A Y) ↔ Given (.cls k) Z θ) :
    M.holds (symDesc (symFn A Y) G) ↔ ¬¬ ∃ θ, Given (.cls k) Z θ ∧ M.holds (G (Arg.app (.cls k) θ)) :=
  M.holds_ex.trans (not_congr (not_congr (exists_congr fun θ => M.holds_and.trans (and_congr
    ⟨fun i => (h θ).mp ((M.holds_iff.mp (i θ)).mpr (eq_app.mpr (given_app _ _))),
     fun i χ => M.holds_iff.mpr ((h χ).trans ((Iff.intro (fun j => i.both j) (fun j => i.trans j) : Given (.cls k) Z χ ↔ Given (.cls k) (Arg.app (.cls k) θ) χ).trans eq_app.symm))⟩
    Iff.rfl))))

/-! ## The signs in the definition of sm, for individuals -/
abbrev I : Arg := .ind .ind
abbrev K : Arg := .cls I
abbrev L : Arg := .rel I I
/-- x is a member of α. -/
abbrev Mem (α : M.den (Ty.pred1 .ind)) (x : M.den .ind) : Prop := ¬¬ M.ap1 α x
/-- x has ρ to y. -/
abbrev Rel (ρ : M.den (Ty.pred2 .ind .ind)) (x y : M.den .ind) : Prop := ¬¬ M.ap2 ρ x y
theorem mem_app (α : M.den (Ty.pred1 .ind)) (x : M.den .ind) : M.holds (symMem (k := I) x (Arg.app K α)) ↔ Mem α x :=
  mem_of_given (k := I) (given_app K α) rfl
theorem rel_app (ρ : M.den (Ty.pred2 .ind .ind)) (x y : M.den .ind) : M.holds (symHolds (k := I) (l := I) x (Arg.app L ρ) y) ↔ Rel ρ x y :=
  rel_of_given (k := I) (l := I) (given_app L ρ) rfl rfl
/-- θ has the values of a function that comes to P. -/
theorem given_iff {X : Sym M.den K} {P : M.den .ind → Prop} (h : ∀ x : M.den .ind, M.holds (X x) ↔ P x) (θ : M.den (Ty.pred1 .ind)) : Given K X θ ↔ ∀ x, Mem θ x ↔ P x :=
  ⟨fun k x => (k x).symm.trans (h x), fun k x => (h x).trans (k x).symm⟩
/-- α is the domain of ρ; -/
def IsDom (ρ : M.den (Ty.pred2 .ind .ind)) (α : M.den (Ty.pred1 .ind)) : Prop := ∀ x, Mem α x ↔ ¬¬ ∃ y, Rel ρ x y
/-- its converse domain; -/
def IsCdom (ρ : M.den (Ty.pred2 .ind .ind)) (β : M.den (Ty.pred1 .ind)) : Prop := ∀ y, Mem β y ↔ ¬¬ ∃ x, Rel ρ x y
theorem given_dom (ρ : M.den (Ty.pred2 .ind .ind)) (α : M.den (Ty.pred1 .ind)) : Given K (symDomCls (Arg.app L ρ)) α ↔ IsDom ρ α :=
  given_iff (fun x => M.holds_ex.trans (not_congr (not_congr (exists_congr fun y => rel_app ρ x y)))) α
theorem given_cdom (ρ : M.den (Ty.pred2 .ind .ind)) (β : M.den (Ty.pred1 .ind)) : Given K (symCdomCls (Arg.app L ρ)) β ↔ IsCdom ρ β :=
  given_iff (fun y => M.holds_ex.trans (not_congr (not_congr (exists_congr fun x => rel_app ρ x y)))) β
/-! What the defining functions come to, before it is known that a predicative function gives them -/
section
variable [M.Alike]
/-- αDR; -/
theorem dom_val (α : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) : M.holds ((𝐃ₖ : Sym M.den (.rel K L)) (Arg.app K α) (Arg.app L ρ)) ↔ IsDom ρ α := eq_app.trans (given_dom ρ α)
theorem cdom_val (β : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) : M.holds ((ᗡₖ : Sym M.den (.rel K L)) (Arg.app K β) (Arg.app L ρ)) ↔ IsCdom ρ β := eq_app.trans (given_cdom ρ β)
/-- θ is x̂(xRy), or ŷ(xRy); -/
theorem ref_val (ρ : M.den (Ty.pred2 .ind .ind)) (θ : M.den (Ty.pred1 .ind)) (y : M.den .ind) :
    M.holds (symReferents (Arg.app L ρ) (Arg.app K θ) y) ↔ ∀ x, Mem θ x ↔ Rel ρ x y := eq_app.trans (given_iff (fun x => rel_app ρ x y) θ)
theorem rela_val (ρ : M.den (Ty.pred2 .ind .ind)) (θ : M.den (Ty.pred1 .ind)) (x : M.den .ind) :
    M.holds (symRelata (Arg.app L ρ) (Arg.app K θ) x) ↔ ∀ y, Mem θ y ↔ Rel ρ x y := eq_app.trans (given_iff (fun y => rel_app ρ x y) θ)
/-- α ∈ R⃗‘‘γ, or α ∈ R⃖‘‘γ, if R⃗, or R⃖, is given; -/
theorem refs_val {ρ : M.den (Ty.pred2 .ind .ind)} (g : ∃ φ, Given (.rel K I) (symReferents (Arg.app L ρ)) φ) (α γ : M.den (Ty.pred1 .ind)) :
    M.holds (symImg (symReferents (Arg.app L ρ)) (Arg.app K γ) (Arg.app K α)) ↔ ¬¬ ∃ y, Mem γ y ∧ ∀ x, Mem α x ↔ Rel ρ x y :=
  have ⟨_, e⟩ := g
  M.holds_ex.trans (not_congr (not_congr (exists_congr fun y => M.holds_and.trans (and_congr (mem_app γ y)
    ((rel_of_given (l := I) (η := y) e (given_app K α) rfl).trans (ref_val ρ α y))))))
theorem relas_val {ρ : M.den (Ty.pred2 .ind .ind)} (g : ∃ φ, Given (.rel K I) (symRelata (Arg.app L ρ)) φ) (α γ : M.den (Ty.pred1 .ind)) :
    M.holds (symImg (symRelata (Arg.app L ρ)) (Arg.app K γ) (Arg.app K α)) ↔ ¬¬ ∃ x, Mem γ x ∧ ∀ y, Mem α y ↔ Rel ρ x y :=
  have ⟨_, e⟩ := g
  M.holds_ex.trans (not_congr (not_congr (exists_congr fun x => M.holds_and.trans (and_congr (mem_app γ x)
    ((rel_of_given (l := I) (η := x) e (given_app K α) rfl).trans (rela_val ρ α x))))))
variable (ident : ∀ {x y : M.den .ind}, M.holds (ident x y) ↔ ¬¬ x = y) (same : ∃ φ, Given (.rel I I) (𝐈ₖ : Sym M.den (.rel I I)) φ)
include ident same
omit [M.Alike] in
/-- θ is ι‘y, if I is given; -/
theorem given_unit (θ : M.den (Ty.pred1 .ind)) (y : M.den .ind) : Given K (symRefCls (k := I) (l := I) 𝐈ₖ y) θ ↔ ∀ x, Mem θ x ↔ ¬¬ x = y :=
  have ⟨_, d⟩ := same
  given_iff (fun x => (rel_of_given (k := I) (l := I) (χ := x) (η := y) d rfl rfl).trans ident) θ
theorem iota_val (θ : M.den (Ty.pred1 .ind)) (y : M.den .ind) : M.holds ((ιₖ : Sym M.den (.rel K I)) (Arg.app K θ) y) ↔ ∀ x, Mem θ x ↔ ¬¬ x = y :=
  (eq_app (X := symRefCls (k := I) (l := I) 𝐈ₖ y)).trans (given_unit ident same θ y)
/-- α ∈ 1, if ι is given too: α has one member and no more. -/
theorem one_val (iota : ∃ φ, Given (.rel K I) (ιₖ : Sym M.den (.rel K I)) φ) (α : M.den (Ty.pred1 .ind)) :
    M.holds ((𝟏ₖ : Sym M.den (.cls K)) (Arg.app K α)) ↔ ¬¬ ∃ y, ∀ x, Mem α x ↔ ¬¬ x = y :=
  have ⟨_, d⟩ := iota
  have at_ (y : M.den .ind) (θ) : M.holds (symHolds (l := I) (Arg.app K θ) ιₖ y) ↔ Given K (symRefCls (k := I) (l := I) 𝐈ₖ y) θ :=
    (rel_of_given (l := I) (η := y) d (given_app K θ) rfl).trans (eq_app (X := symRefCls (k := I) (l := I) 𝐈ₖ y))
  M.holds_ex.trans
    ⟨fun h c => h fun ⟨y, h⟩ => (holds_desc _ (at_ y)).mp h fun ⟨θ, h, e⟩ =>
        have e := eq_app.mp e
        c ⟨y, fun x => (e x).symm.trans ((given_unit ident same θ y).mp h x)⟩,
     fun h c => h fun ⟨y, h⟩ => c ⟨y, (holds_desc _ (at_ y)).mpr fun c => c ⟨α, (given_unit ident same α y).mpr h, eq_app.mpr (given_app K α)⟩⟩⟩
end
/-- D, ᗡ, D⃖, ᗡ⃖, I, ι, 1, and, for each predicative relation R between individuals and each predicative class γ of them, R⃗, R⃖, R⃗‘‘γ, R⃖‘‘γ and the
    classes x̂(xRy) and ŷ(xRy) are given. -/
structure SimSigns (M : PStruct) : Prop where
  ident : ∀ {x y : M.den .ind}, M.holds (ident x y) ↔ ¬¬ x = y
  same : ∃ φ, Given (.rel I I) (𝐈ₖ : Sym M.den (.rel I I)) φ
  dom : ∃ φ, Given (.rel K L) (𝐃ₖ : Sym M.den (.rel K L)) φ
  cdom : ∃ φ, Given (.rel K L) (ᗡₖ : Sym M.den (.rel K L)) φ
  ofDom : ∃ φ, Given (.rel (.cls L) K) (symRelata (𝐃ₖ : Sym M.den (.rel K L))) φ
  ofCdom : ∃ φ, Given (.rel (.cls L) K) (symRelata (ᗡₖ : Sym M.den (.rel K L))) φ
  withDom : ∀ α : M.den (Ty.pred1 .ind), ∃ φ, Given (.cls L) (symRelCls (𝐃ₖ : Sym M.den (.rel K L)) (Arg.app K α)) φ
  withCdom : ∀ α : M.den (Ty.pred1 .ind), ∃ φ, Given (.cls L) (symRelCls (ᗡₖ : Sym M.den (.rel K L)) (Arg.app K α)) φ
  iota : ∃ φ, Given (.rel K I) (ιₖ : Sym M.den (.rel K I)) φ
  one : ∃ φ, Given (.cls K) (𝟏ₖ : Sym M.den (.cls K)) φ
  ref : ∀ ρ : M.den (Ty.pred2 .ind .ind), ∃ φ, Given (.rel K I) (symReferents (Arg.app L ρ)) φ
  rela : ∀ ρ : M.den (Ty.pred2 .ind .ind), ∃ φ, Given (.rel K I) (symRelata (Arg.app L ρ)) φ
  refs : ∀ (ρ : M.den (Ty.pred2 .ind .ind)) (γ : M.den (Ty.pred1 .ind)), ∃ φ, Given (.cls K) (symImg (symReferents (Arg.app L ρ)) (Arg.app K γ)) φ
  relas : ∀ (ρ : M.den (Ty.pred2 .ind .ind)) (γ : M.den (Ty.pred1 .ind)), ∃ φ, Given (.cls K) (symImg (symRelata (Arg.app L ρ)) (Arg.app K γ)) φ
  at_ : ∀ (ρ : M.den (Ty.pred2 .ind .ind)) (y : M.den .ind), ∃ θ : M.den (Ty.pred1 .ind), ∀ x, Mem θ x ↔ Rel ρ x y
  from_ : ∀ (ρ : M.den (Ty.pred2 .ind .ind)) (x : M.den .ind), ∃ θ : M.den (Ty.pred1 .ind), ∀ y, Mem θ y ↔ Rel ρ x y
/-- Different things do not have ρ to the same; -/
def OneL (ρ : M.den (Ty.pred2 .ind .ind)) : Prop := ∀ x x' y, Rel ρ x y → Rel ρ x' y → ¬¬ x = x'
/-- nor has a thing it to different ones. -/
def OneR (ρ : M.den (Ty.pred2 .ind .ind)) : Prop := ∀ x y y', Rel ρ x y → Rel ρ x y' → ¬¬ y = y'
/-- ρ is one-one, α is its domain, and β its converse domain. -/
structure Corr (ρ : M.den (Ty.pred2 .ind .ind)) (α β : M.den (Ty.pred1 .ind)) : Prop where
  left : OneL ρ
  right : OneR ρ
  dom : IsDom ρ α
  cdom : IsCdom ρ β
section
variable [M.Alike] (g : SimSigns M)
include g
theorem SimSigns.holds_dom (α : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) : M.holds (symHolds (Arg.app K α) 𝐃ₖ (Arg.app L ρ)) ↔ IsDom ρ α :=
  have ⟨_, d⟩ := g.dom
  (rel_of_given d (given_app K α) (given_app L ρ)).trans (dom_val α ρ)
theorem SimSigns.holds_cdom (β : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) : M.holds (symHolds (Arg.app K β) ᗡₖ (Arg.app L ρ)) ↔ IsCdom ρ β :=
  have ⟨_, d⟩ := g.cdom
  (rel_of_given d (given_app K β) (given_app L ρ)).trans (cdom_val β ρ)
theorem SimSigns.mem_one (α : M.den (Ty.pred1 .ind)) : M.holds (symMem (Arg.app K α) 𝟏ₖ) ↔ ¬¬ ∃ y, ∀ x, Mem α x ↔ ¬¬ x = y :=
  have ⟨_, d⟩ := g.one
  (mem_of_given d (given_app K α)).trans (one_val g.ident g.same g.iota α)
theorem SimSigns.mem_refs (α γ : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) :
    M.holds (symMem (Arg.app K α) (symImg (symReferents (Arg.app L ρ)) (Arg.app K γ))) ↔ ¬¬ ∃ y, Mem γ y ∧ ∀ x, Mem α x ↔ Rel ρ x y :=
  have ⟨_, d⟩ := g.refs ρ γ
  (mem_of_given d (given_app K α)).trans (refs_val (g.ref ρ) α γ)
theorem SimSigns.mem_relas (α γ : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) :
    M.holds (symMem (Arg.app K α) (symImg (symRelata (Arg.app L ρ)) (Arg.app K γ))) ↔ ¬¬ ∃ x, Mem γ x ∧ ∀ y, Mem α y ↔ Rel ρ x y :=
  have ⟨_, d⟩ := g.relas ρ γ
  (mem_of_given d (given_app K α)).trans (relas_val (g.rela ρ) α γ)
/-- R ∈ 1 → 1, for the defining function of the class: R is one-one, and its domain and its converse domain are given. -/
theorem SimSigns.holds_oneOne (ρ : M.den (Ty.pred2 .ind .ind)) :
    M.holds ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym M.den (.cls L)) (Arg.app L ρ)) ↔ ((¬¬ ∃ γ, IsCdom ρ γ) ∧ OneL ρ) ∧ ((¬¬ ∃ γ, IsDom ρ γ) ∧ OneR ρ) :=
  M.holds_and.trans (and_congr
    ((holds_desc _ fun θ => (g.holds_cdom θ ρ).trans (given_cdom ρ θ).symm).trans
      ⟨fun h => ⟨fun c => h fun ⟨γ, i, _⟩ => c ⟨γ, (given_cdom ρ γ).mp i⟩, fun x x' y r r' c => h fun ⟨γ, i, h⟩ =>
          have i := (given_cdom ρ γ).mp i
          have ⟨θ, t⟩ := g.at_ ρ y
          (g.mem_one θ).mp (M.holds_imp.mp (h θ) ((g.mem_refs θ γ ρ).mpr fun c => c ⟨y, (i y).mpr fun c => c ⟨x, r⟩, t⟩)) fun ⟨_, e⟩ =>
            (e x).mp ((t x).mpr r) fun e₁ => (e x').mp ((t x').mpr r') fun e₂ => c (e₁.trans e₂.symm)⟩,
       fun ⟨h, one⟩ c => h fun ⟨γ, i⟩ => c ⟨γ, (given_cdom ρ γ).mpr i, fun θ => M.holds_imp.mpr fun m => (g.mem_one θ).mpr fun c => (g.mem_refs θ γ ρ).mp m fun ⟨y, m, t⟩ =>
          (i y).mp m fun ⟨x, r⟩ => c ⟨x, fun z => (t z).trans ⟨fun r' => one z x y r' r, fun e c => e fun e => (e ▸ r) c⟩⟩⟩⟩)
    ((holds_desc _ fun θ => (g.holds_dom θ ρ).trans (given_dom ρ θ).symm).trans
      ⟨fun h => ⟨fun c => h fun ⟨γ, i, _⟩ => c ⟨γ, (given_dom ρ γ).mp i⟩, fun x y y' r r' c => h fun ⟨γ, i, h⟩ =>
          have i := (given_dom ρ γ).mp i
          have ⟨θ, t⟩ := g.from_ ρ x
          (g.mem_one θ).mp (M.holds_imp.mp (h θ) ((g.mem_relas θ γ ρ).mpr fun c => c ⟨x, (i x).mpr fun c => c ⟨y, r⟩, t⟩)) fun ⟨_, e⟩ =>
            (e y).mp ((t y).mpr r) fun e₁ => (e y').mp ((t y').mpr r') fun e₂ => c (e₁.trans e₂.symm)⟩,
       fun ⟨h, one⟩ c => h fun ⟨γ, i⟩ => c ⟨γ, (given_dom ρ γ).mpr i, fun θ => M.holds_imp.mpr fun m => (g.mem_one θ).mpr fun c => (g.mem_relas θ γ ρ).mp m fun ⟨x, m, t⟩ =>
          (i x).mp m fun ⟨y, r⟩ => c ⟨y, fun z => (t z).trans ⟨fun r' => one x z y r' r, fun e c => e fun e => (e ▸ r) c⟩⟩⟩⟩))
/-- R ∈ D⃖‘α: α is the domain of R; -/
theorem SimSigns.holds_ofDom (α : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) :
    M.holds (symDesc (symFn (symRelata 𝐃ₖ) (Arg.app K α)) fun μ => symMem (Arg.app L ρ) μ) ↔ IsDom ρ α :=
  have ⟨_, d⟩ := g.ofDom
  have ⟨φ, e⟩ := g.withDom α
  have at_ {θ} (h : Given (.cls L) (symRelCls 𝐃ₖ (Arg.app K α)) θ) : M.holds (symMem (Arg.app L ρ) (Arg.app (.cls L) θ)) ↔ IsDom ρ α :=
    ((mem_of_given (given_app (.cls L) θ) (given_app L ρ)).trans (h ρ).symm).trans (g.holds_dom α ρ)
  (holds_desc _ fun θ => (rel_of_given d (given_app (.cls L) θ) (given_app K α)).trans eq_app).trans
    ⟨fun h => (g.holds_dom α ρ).mp (M.stable _ fun c => h fun ⟨_, i, h⟩ => c ((g.holds_dom α ρ).mpr ((at_ i).mp h))), fun h c => c ⟨φ, e, (at_ e).mpr h⟩⟩
/-- R ∈ ᗡ⃖‘β: β is its converse domain. -/
theorem SimSigns.holds_ofCdom (β : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) :
    M.holds (symDesc (symFn (symRelata ᗡₖ) (Arg.app K β)) fun μ => symMem (Arg.app L ρ) μ) ↔ IsCdom ρ β :=
  have ⟨_, d⟩ := g.ofCdom
  have ⟨φ, e⟩ := g.withCdom β
  have at_ {θ} (h : Given (.cls L) (symRelCls ᗡₖ (Arg.app K β)) θ) : M.holds (symMem (Arg.app L ρ) (Arg.app (.cls L) θ)) ↔ IsCdom ρ β :=
    ((mem_of_given (given_app (.cls L) θ) (given_app L ρ)).trans (h ρ).symm).trans (g.holds_cdom β ρ)
  (holds_desc _ fun θ => (rel_of_given d (given_app (.cls L) θ) (given_app K β)).trans eq_app).trans
    ⟨fun h => (g.holds_cdom β ρ).mp (M.stable _ fun c => h fun ⟨_, i, h⟩ => c ((g.holds_cdom β ρ).mpr ((at_ i).mp h))), fun h c => c ⟨φ, e, (at_ e).mpr h⟩⟩
end

/-! ## sm -/
/-- The classes by which ✱73·01 defines α s̄m̄ β are given. -/
structure SimClasses (M : PStruct) : Prop where
  oneOne : ∃ φ, Given (.cls L) (𝟏ₖ ⟶ₖ 𝟏ₖ : Sym M.den (.cls L)) φ
  left : ∀ α : M.den (Ty.pred1 .ind), ∃ φ, Given (.cls L) (fun R : Sym M.den L => symDesc (symFn (symRelata 𝐃ₖ) (Arg.app K α)) fun μ => symMem R μ) φ
  right : ∀ β : M.den (Ty.pred1 .ind), ∃ φ, Given (.cls L) (fun R : Sym M.den L => symDesc (symFn (symRelata ᗡₖ) (Arg.app K β)) fun μ => symMem R μ) φ
  both : ∀ α : M.den (Ty.pred1 .ind), ∃ φ, Given (.cls L) (symInter (𝟏ₖ ⟶ₖ 𝟏ₖ) fun R : Sym M.den L => symDesc (symFn (symRelata 𝐃ₖ) (Arg.app K α)) fun μ => symMem R μ) φ
  corr : ∀ α β : M.den (Ty.pred1 .ind), ∃ φ, Given (.cls L) (Arg.app K α 𝐬𝐦̄ₖ Arg.app K β) φ
theorem Corr.oneOne {ρ : M.den (Ty.pred2 .ind .ind)} {α β : M.den (Ty.pred1 .ind)} (h : Corr ρ α β) :
    ((¬¬ ∃ γ, IsCdom ρ γ) ∧ OneL ρ) ∧ ((¬¬ ∃ γ, IsDom ρ γ) ∧ OneR ρ) := ⟨⟨fun c => c ⟨β, h.cdom⟩, h.left⟩, ⟨fun c => c ⟨α, h.dom⟩, h.right⟩⟩
/-- ρ correlates α' with β' if it correlates α with β, and these have the same members. -/
theorem Corr.of {ρ : M.den (Ty.pred2 .ind .ind)} {α α' β β' : M.den (Ty.pred1 .ind)} (h : ∀ x, Mem α x ↔ Mem α' x) (h' : ∀ x, Mem β x ↔ Mem β' x) (c : Corr ρ α β) : Corr ρ α' β' :=
  ⟨c.left, c.right, fun x => (h x).symm.trans (c.dom x), fun y => (h' y).symm.trans (c.cdom y)⟩
/-- R ∈ α s̄m̄ β -/
theorem mem_corr [M.Alike] (g : SimSigns M) (s : SimClasses M) (α β : M.den (Ty.pred1 .ind)) (ρ : M.den (Ty.pred2 .ind .ind)) :
    M.holds (symMem (Arg.app L ρ) (Arg.app K α 𝐬𝐦̄ₖ Arg.app K β)) ↔ Corr ρ α β :=
  have ⟨_, c⟩ := s.corr α β
  have ⟨_, b⟩ := s.both α
  have ⟨_, l⟩ := s.left α
  have ⟨_, r⟩ := s.right β
  have ⟨_, o⟩ := s.oneOne
  (mem_of_given c (given_app L ρ)).trans (M.holds_and.trans ((and_congr ((mem_of_given b (given_app L ρ)).trans (M.holds_and.trans (and_congr
      ((mem_of_given o (given_app L ρ)).trans (g.holds_oneOne ρ)) ((mem_of_given l (given_app L ρ)).trans (g.holds_ofDom α ρ)))))
      ((mem_of_given r (given_app L ρ)).trans (g.holds_ofCdom β ρ))).trans
    ⟨fun h => ⟨h.1.1.1.2, h.1.1.2.2, h.1.2, h.2⟩, fun h => ⟨⟨h.oneOne, h.dom⟩, h.cdom⟩⟩))
/-- α sm β, if sm is given: some predicative relation is one-one and has α for its domain and β for its converse domain. -/
theorem holds_sim [M.Alike] (g : SimSigns M) (s : SimClasses M) (d : ∃ φ, Given (.rel K K) (𝐬𝐦ₖ : Sym M.den (.rel K K)) φ) (α β : M.den (Ty.pred1 .ind)) :
    M.holds (symHolds (Arg.app K α) 𝐬𝐦ₖ (Arg.app K β)) ↔ ¬¬ ∃ ρ, Corr ρ α β :=
  have ⟨_, d⟩ := d
  (rel_of_given d (given_app K α) (given_app K β)).trans (M.holds_ex.trans (not_congr (not_congr (exists_congr fun ρ => mem_corr g s α β ρ))))
end PStruct
end WithoutRed
end PM
