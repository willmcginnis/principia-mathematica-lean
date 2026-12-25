import PM.WithoutRed.MatrixStatement
import PM.WithoutRed.AllTypesPrinted
/-!
  What matrices give of classes and relations, and what the five propositions add, without ✱12·1 and ✱12·11.

  From matrices (`Matrices`): the sum of two given classes or relations, the converse of a relation, the relation that joins every x of one class to every y
  of another, and the relation of a class to its members. For a class of individuals the complement too, ∼φ!x being a matrix; but not in that way for a class of classes or of
  relations: if φ!ẑ is replaced by another function with the same members, ∼(f!φ) need not keep its truth-value, so f ↦ ∼f does not carry the class that f gives to its complement.

  From the five (PM/WithoutRed/MatrixStatement.lean), each by the existence that it asserts:
    ✱32·11   the class x̂(xRy), and the relation of α to y if α = x̂(xRy)        `given_col`, `given_arrow`
    ✱33·11   the class D'R, and the relation of α to R if α = D'R              `given_dom`, `given_domOf`
    ✱33·111  the same for ᗡ'R                                                  `given_cdom`, `given_cdomOf`
    ✱34·1    the relation R | S                                                `given_prod`
    ✱42·12   the relation of R to λ if R = ṡ'λ                                 `given_sumOf`
  In the last, for each pair of kinds, λ is taken to be the class of all classes of relations between them. If there are any x and y of these kinds, ṡ's'λ holds between them; so
  ṡ''λ has a member, and that asserts that ṡ is given as a relation, ṡ''λ being an image by ✱37·01. If there is no such pair x, y, what is to be given holds of every R and λ, and the relation that always holds will do. PM uses ṡ as a relation though ✱41 defines only
  ṡ'λ: "the relation is always tacitly assumed to be also defined" (p. 318). For the others: a hat, or a description, that has a value exists (✱20·01, ✱21·01, ✱14·21).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-- x ∈ α, for letters, α!x: "x is an α" -/
abbrev memL (α : V (Arg.cls k).ty) (x : V k.ty) : QF V := Arg.app (.cls k) α (Arg.app k x)
/-- x r y, for letters, r!(x, y) -/
abbrev relL (r : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QF V := Arg.app (.rel k l) r (Arg.app k x) (Arg.app l y)

/-! ## f{X}, for X of any kind -/
theorem el_congr' (u : Arg) (X : Sym V u) {f g : V u.ty → QF V} (h : ∀ c, QThm S (iff (f c) (g c))) : QThm S (iff (Arg.el u X f) (Arg.el u X g)) :=
  QThm.mp (q10_11 h) (el_congr u X f g)
/-- f{X} is fx for a term x, and `(∃φ) . Nφ . fφ` otherwise. -/
theorem el_form : (u : Arg) → (X : Sym V u) → (∃ x, ∀ f, QThm S (iff (Arg.el u X f) (f x))) ∨
    ∃ N : V u.ty → QF V, ∀ f, QThm S (iff (Arg.el u X f) (ex fun c => QF.and (N c) (f c)))
  | .ind _, x => .inl ⟨x, fun _ => iff_refl' _⟩
  | .cls k, X => .inr ⟨fun φ => Coext X (Arg.app (.cls k) φ), Arg.isCls k X⟩
  | .rel k l, X => .inr ⟨fun φ => Coext2 X (Arg.app (.rel k l) φ), Arg.isRel k l X⟩
theorem el_or (u : Arg) (X : Sym V u) (f g : V u.ty → QF V) :
    QThm S (iff (Arg.el u X fun c => .or (f c) (g c)) (.or (Arg.el u X f) (Arg.el u X g))) := match el_form u X with
  | .inl ⟨_, h⟩ => qiffTrans (h _) (iff_or' (qiffSymm (h f)) (qiffSymm (h g)))
  | .inr ⟨N, h⟩ => qiffTrans (h _) (qiffTrans (log N f g) (iff_or' (qiffSymm (h f)) (qiffSymm (h g))))
where
  log {τ : Ty} (N f g : V τ → QF V) : QThm S (iff (ex fun c => QF.and (N c) (.or (f c) (g c))) (.or (ex fun c => QF.and (N c) (f c)) (ex fun c => QF.and (N c) (g c)))) :=
    byLogic% 20000
theorem iff_and {p q r s : QF V} (h : QThm S (iff p q)) (k : QThm S (iff r s)) : QThm S (iff (QF.and p r) (QF.and q s)) :=
  iff_neg' (iff_or' (iff_neg' h) (iff_neg' k))
theorem el_and (u : Arg) (X : Sym V u) (p : QF V) (f : V u.ty → QF V) :
    QThm S (iff (Arg.el u X fun c => QF.and p (f c)) (QF.and p (Arg.el u X f))) := match el_form u X with
  | .inl ⟨_, h⟩ => qiffTrans (h _) (iff_and (iff_refl' p) (qiffSymm (h f)))
  | .inr ⟨N, h⟩ => qiffTrans (h _) (qiffTrans (log N f) (iff_and (iff_refl' p) (qiffSymm (h f))))
where
  log {τ : Ty} (N f : V τ → QF V) : QThm S (iff (ex fun c => QF.and (N c) (QF.and p (f c))) (QF.and p (ex fun c => QF.and (N c) (f c)))) := byLogic% 20000
theorem el_and' (u : Arg) (X : Sym V u) (p : QF V) (f : V u.ty → QF V) :
    QThm S (iff (Arg.el u X fun c => QF.and (f c) p) (QF.and (Arg.el u X f) p)) :=
  qiffTrans (el_congr' u X fun _ => QL.t4_3 _ _) (qiffTrans (el_and u X p f) (QL.t4_3 _ _))
theorem el_swap (u v : Arg) (X : Sym V u) (Y : Sym V v) (F : V u.ty → V v.ty → QF V) :
    QThm S (iff (Arg.el u X fun c => Arg.el v Y (F c)) (Arg.el v Y fun d => Arg.el u X fun c => F c d)) := match el_form u X, el_form v Y with
  | .inl ⟨_, h⟩, _ => qiffTrans (h _) (el_congr' v Y fun _ => qiffSymm (h _))
  | .inr _, .inl ⟨_, k⟩ => qiffTrans (el_congr' u X fun _ => k _) (qiffSymm (k _))
  | .inr ⟨N, h⟩, .inr ⟨M, k⟩ =>
    qiffTrans (h _) (qiffTrans (q10_11_281 fun _ => iff_and (iff_refl' _) (k _)) (qiffTrans (log N M F)
      (qiffSymm (qiffTrans (k _) (q10_11_281 fun _ => iff_and (iff_refl' _) (h _))))))
where
  log {σ τ : Ty} (N : V σ → QF V) (M : V τ → QF V) (F : V σ → V τ → QF V) : QThm S (iff (ex fun c => QF.and (N c) (ex fun d => QF.and (M d) (F c d)))
    (ex fun d => QF.and (M d) (ex fun c => QF.and (N c) (F c d)))) := byLogic% 20000
theorem ex_const {τ : Ty} (p : QF V) : QThm S (imp (ex fun _ : V τ => p) p) := QThm.mp (q10_11 fun _ => QL.t2_08 p) (qiffMp (q10_23 _ _))
theorem el_const (u : Arg) (x : V u.ty) (p : QF V) : QThm S (iff (Arg.el u (Arg.app u x) fun _ => p) p) :=
  qiffI (qsyl (ex_of_el u _ _) (ex_const p)) (el_of_letter u x fun _ => p)

/-! ## Given by matrices -/
theorem Given1.congr {φ ψ : V k.ty → QF V} (h : Given1 S ψ) (e : ∀ x, QThm S (iff (φ x) (ψ x))) : Given1 S φ :=
  QThm.mp h (q10_11_28 fun _ => fiff_step e _)
theorem Given2.congr {φ ψ : V k.ty → V l.ty → QF V} (h : Given2 S ψ) (e : ∀ x y, QThm S (iff (φ x y) (ψ x y))) : Given2 S φ :=
  QThm.mp h (q10_11_28 fun _ => q10_11_27 fun x => fiff_step (e x) _)
/-- the same under e -/
theorem given1_under {e : QF V} {φ ψ : V k.ty → QF V} (h : ∀ x, QThm S (imp e (iff (φ x) (ψ x)))) (hψ : Given1 S ψ) :
    QThm S (imp e (ex fun α : V (Arg.cls k).ty => .all fun x => iff (φ x) (memL α x))) :=
  ex_use hψ fun a => QThm.mp (qimpImpTransR (qsyl (q10_11_21 h) (QThm.mp (q10_301 φ ψ fun x => memL a x) (QL.t3_3 _ _ _)))
    (q10_24 (fun α : V (Arg.cls k).ty => .all fun x => iff (φ x) (memL α x)) a)) (QL.t2_04 _ _ _)
theorem given2_under {e : QF V} {φ ψ : V k.ty → V l.ty → QF V} (h : ∀ x y, QThm S (imp e (iff (φ x y) (ψ x y)))) (hψ : Given2 S ψ) :
    QThm S (imp e (ex fun r : V (Arg.rel k l).ty => .all fun x => .all fun y => iff (φ x y) (relL r x y))) :=
  ex_use hψ fun r => QThm.mp (qimpImpTransR (qsyl (q10_11_21 fun x => q10_11_21 fun y => h x y) (QThm.mp (q11_371 φ ψ fun x y => relL r x y) (QL.t3_3 _ _ _)))
    (q10_24 (fun r : V (Arg.rel k l).ty => .all fun x => .all fun y => iff (φ x y) (relL r x y)) r)) (QL.t2_04 _ _ _)
theorem given1_letter (α : V (Arg.cls k).ty) : Given1 S fun x : V k.ty => memL α x :=
  QThm.mp (q10_11 fun _ => QL.t4_2 _) (q10_24 (fun β : V (Arg.cls k).ty => .all fun x => iff (memL α x) (memL β x)) α)
theorem given2_letter (r : V (Arg.rel k l).ty) : Given2 S fun (x : V k.ty) (y : V l.ty) => relL r x y :=
  QThm.mp (q11_11 fun _ _ => QL.t4_2 _) (q10_24 (fun s : V (Arg.rel k l).ty => .all fun x => .all fun y => iff (relL r x y) (relL s x y)) r)
theorem given1_raw {ψ : V k.ty → QF V} (h : Rep1 S ψ) : Given1 S fun x : V k.ty => Arg.el k (Arg.app k x) ψ :=
  QThm.mp h (q10_11_28 fun _ => q10_11_21 fun _ => el_congr k _ _ _)
theorem given2_raw {F : V k.ty → V l.ty → QF V} (h : Rep2 S F) :
    Given2 S fun (x : V k.ty) (y : V l.ty) => Arg.el k (Arg.app k x) fun u => Arg.el l (Arg.app l y) (F u) :=
  QThm.mp h (q10_11_28 fun _ => q10_11_21 fun _ => q10_11_21 fun _ => qsyl (q10_11_27 fun _ => el_congr l _ _ _) (el_congr k _ _ _))
theorem under1 {τ : Ty} {e : QF V} {φ ψ : V τ → QF V} (x : V τ) : QThm S (imp (QF.and (.all fun x => iff (φ x) (ψ x)) e) (iff (φ x) (ψ x))) :=
  qsyl (QL.t3_26 _ _) (q10_1 (fun x => iff (φ x) (ψ x)) x)
theorem under1' {τ : Ty} {e : QF V} {φ ψ : V τ → QF V} (x : V τ) : QThm S (imp (QF.and e (.all fun x => iff (φ x) (ψ x))) (iff (φ x) (ψ x))) :=
  qsyl (QL.t3_27 _ _) (q10_1 (fun x => iff (φ x) (ψ x)) x)
theorem under2 {σ τ : Ty} {e : QF V} {φ ψ : V σ → V τ → QF V} (x : V σ) (y : V τ) :
    QThm S (imp (QF.and (.all fun x => .all fun y => iff (φ x y) (ψ x y)) e) (iff (φ x y) (ψ x y))) :=
  qsyl (QL.t3_26 _ _) (q11_1 (fun x y => iff (φ x y) (ψ x y)) x y)
theorem under2' {σ τ : Ty} {e : QF V} {φ ψ : V σ → V τ → QF V} (x : V σ) (y : V τ) :
    QThm S (imp (QF.and e (.all fun x => .all fun y => iff (φ x y) (ψ x y))) (iff (φ x y) (ψ x y))) :=
  qsyl (QL.t3_27 _ _) (q11_1 (fun x y => iff (φ x y) (ψ x y)) x y)
/-- An operation on given classes: it is enough to have it on letters. -/
theorem Given1.or (hS : Matrices S) {φ ψ : V k.ty → QF V} (h : Given1 S φ) (h' : Given1 S ψ) : Given1 S fun x => .or (φ x) (ψ x) :=
  ex_use2 h h' fun a b => given1_under (fun x => impIff_or (under1 x) (under1' x))
    ((given1_raw (rep1_matrix hS _ (.or (.app1 a) (.app1 b)))).congr fun _ => qiffSymm (el_or k _ _ _))
theorem Given2.or (hS : Matrices S) {φ ψ : V k.ty → V l.ty → QF V} (h : Given2 S φ) (h' : Given2 S ψ) : Given2 S fun x y => .or (φ x y) (ψ x y) :=
  ex_use2 h h' fun a b => given2_under (fun x y => impIff_or (under2 x y) (under2' x y))
    ((given2_raw (rep2_matrix hS _ (.or (.app2 a) (.app2 b)))).congr fun _ _ => qiffSymm (qiffTrans (el_congr' k _ fun _ => el_or l _ _ _) (el_or k _ _ _)))
theorem Given2.conv (hS : Matrices S) {φ : V k.ty → V l.ty → QF V} (h : Given2 S φ) : Given2 (k := l) (l := k) S fun y x => φ x y :=
  ex_use h fun r => given2_under (fun y x => q11_1 (fun x y => iff (φ x y) (relL r x y)) x y)
    ((given2_raw (rep2_matrix hS _ (.swap r))).congr fun _ _ => el_swap k l _ _ _)
/-- x and y, if φx and ψy -/
theorem Given1.rect (hS : Matrices S) {φ : V k.ty → QF V} {ψ : V l.ty → QF V} (h : Given1 S φ) (h' : Given1 S ψ) : Given2 S fun x y => QF.and (φ x) (ψ y) :=
  ex_use2 h h' fun a b => given2_under (fun x y => and_congr' (under1 x) (under1' y))
    ((given2_raw (rep2_matrix hS _ (.neg (.or (.neg (.fst (.app1 a))) (.neg (.snd (.app1 b))))))).congr fun _ _ =>
      qiffSymm (qiffTrans (el_congr' k _ fun _ => el_and l _ _ _) (el_and' k _ _ _)))
theorem mat_T {a : Ty} : Written false fun _ : V a => T := .const fun _ => .or .atom (.neg .atom)
theorem given1_T (hS : Matrices S) : Given1 S fun _ : V k.ty => T :=
  (given1_raw (rep1_matrix hS _ mat_T)).congr fun x => qiffSymm (el_const k x _)
theorem given1_F (hS : Matrices S) : Given1 S fun _ : V k.ty => Fm :=
  (given1_raw (rep1_matrix hS _ (.neg mat_T))).congr fun x => qiffSymm (el_const k x _)
theorem and_T (p : QF V) : QThm S (iff p (QF.and p T)) := qiffI (qcomp (QL.t2_08 _) (QThm.mp T_thm (QL.t2_02 _ _))) (QL.t3_26 _ _)
theorem Given1.left (hS : Matrices S) {φ : V k.ty → QF V} (h : Given1 S φ) : Given2 S fun x (_ : V l.ty) => φ x :=
  (h.rect hS (given1_T hS)).congr fun _ _ => and_T _
theorem Given1.right (hS : Matrices S) {φ : V l.ty → QF V} (h : Given1 S φ) : Given2 S fun (_ : V k.ty) y => φ y :=
  ((given1_T hS).rect hS h).congr fun _ _ => qiffTrans (and_T _) (QL.t4_3 _ _)
theorem given2_T (hS : Matrices S) : Given2 S fun (_ : V k.ty) (_ : V l.ty) => T := (given1_T hS).left hS
theorem given2_F (hS : Matrices S) : Given2 S fun (_ : V k.ty) (_ : V l.ty) => Fm := (given1_F hS).left hS
/-- the relation of a class to its members, given by φ!x as a matrix in φ and x -/
theorem given_mem (hS : Matrices S) : Given2 S fun (α : V (Arg.cls k).ty) (x : V k.ty) => memL α x :=
  (given2_raw (rep2_matrix hS _ .on1)).congr fun α x =>
    qiffTrans (log (fun α β => Coext (Arg.app (.cls k) α) (Arg.app (.cls k) β)) (fun α => memL α x) α (fun _ => q10_1 _ x)
      (q10_11 fun _ => QL.t4_2 _)) (qiffSymm (Arg.isCls k (Arg.app (.cls k) α) fun α => memL α x))
where
  log {τ : Ty} (E : V τ → V τ → QF V) (f : V τ → QF V) (a : V τ) (h : ∀ b, QThm S (imp (E a b) (iff (f a) (f b)))) (r : QThm S (E a a)) :
      QThm S (iff (f a) (ex fun b => QF.and (E a b) (f b))) :=
    qiffI (qsyl (QThm.mp r (QL.t3_2 _ _)) (q10_24 (fun b => QF.and (E a b) (f b)) a))
      (QThm.mp (q10_11 fun b => QThm.mp (qsyl (h b) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))

/-! ## From one case to all -/
/-- what can be shown of any x and y, and follows if there are none -/
theorem of_points {σ τ : Ty} {G : QF V} (h : V σ → V τ → QThm S G) (k : QThm S (imp (.neg (ex fun _ : V σ => ex fun _ : V τ => T)) G)) : QThm S G :=
  QThm.mp (QThm.mp (q10_11 fun x => QThm.mp (q10_11 fun y => QThm.mp (h x y) (QL.t2_02 _ _)) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))) (QThm.mp k (QL.t2_6 _ _))
theorem no_points {σ τ : Ty} (x : V σ) (y : V τ) (p : QF V) : QThm S (imp (.neg (ex fun _ : V σ => ex fun _ : V τ => T)) p) :=
  QThm.mp (QThm.mp T_thm (qsyl (q10_24 (fun _ : V τ => T) y) (q10_24 (fun _ : V σ => ex fun _ : V τ => T) x))) (swapN _ _)
where
  swapN (p q : QF V) : QThm S (imp p (imp (.neg p) q)) := byLogic% 2000
/-- If a relation is given whenever it has a term x to a term y, it is given: if it holds between none, by a contradictory matrix. -/
theorem given2_of_hits (hS : Matrices S) {φ : V k.ty → V l.ty → QF V}
    (h : ∀ x y, QThm S (imp (φ x y) (ex fun r : V (Arg.rel k l).ty => .all fun x => .all fun y => iff (φ x y) (relL r x y)))) : Given2 S φ :=
  QThm.mp (QThm.mp (q10_11 fun x => QThm.mp (q10_11 fun y => h x y) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))
    (QThm.mp (given2_under (fun x y => log φ x y) (given2_F hS)) (QL.t2_6 _ _))
where
  log {σ τ : Ty} (φ : V σ → V τ → QF V) (x : V σ) (y : V τ) : QThm S (imp (.neg (ex fun x => ex fun y => φ x y)) (iff (φ x y) Fm)) := byLogic% 2000

/-! ## What a hat, an identity and a description assert -/
theorem holds_letters (X : V k.ty) (r : V (Arg.rel k l).ty) (Y : V l.ty) :
    QThm S (iff (symHolds (Arg.app k X) (Arg.app (.rel k l) r) (Arg.app l Y)) (relL r X Y)) :=
  qiffTrans (Arg.isRel k l _ _) (left_letter.holds_app (fun (r : V (Ty.pred2 k.ty l.ty)) x y => relL r x y) r X Y)
theorem mem_letters (x : V k.ty) (α : V (Arg.cls k).ty) : QThm S (iff (Arg.app k x ∈ₖ Arg.app (.cls k) α) (memL α x)) :=
  qiffTrans (Arg.isCls k _ _) (qiffSymm (given_mem.log (fun α β => Coext (Arg.app (.cls k) α) (Arg.app (.cls k) β)) (fun α => memL α x) α (fun _ => q10_1 _ x)
    (q10_11 fun _ => QL.t4_2 _)))
/-- XRY asserts that the hat R is given. -/
theorem given_of_holds (X : Sym V k) (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (imp (symHolds X R Y) (ex fun r : V (Arg.rel k l).ty => .all fun x => .all fun y => iff (R (Arg.app k x) (Arg.app l y)) (relL r x y))) :=
  qsyl (qiffMp (Arg.isRel k l R _)) (q10_11_28 fun _ => QL.t3_26 _ _)
/-- β = X asserts that the class β is given, -/
theorem given_of_eq_left (β X : Sym V (.cls k)) : QThm S (imp (β =ₖ X) (ex fun α : V (Arg.cls k).ty => .all fun x => iff (β (Arg.app k x)) (memL α x))) :=
  qsyl (qiffMp (Arg.isCls k β _)) (q10_11_28 fun _ => QL.t3_26 _ _)
/-- and so does X = β. -/
theorem given_of_eq (X β : Sym V (.cls k)) : QThm S (imp (X =ₖ β) (ex fun α : V (Arg.cls k).ty => .all fun x => iff (β (Arg.app k x)) (memL α x))) :=
  qsyl (ex_of_el (.cls k) X _) (qsyl (q10_11_28 fun _ => qsyl (qiffMp (Arg.isCls k β _)) (q10_11_28 fun _ => QL.t3_26 _ _)) (ex_const _))
theorem eq_letter (u : Arg) (φ : V u.ty) : QThm S (Arg.app u φ =ₖ Arg.app u φ) :=
  QThm.mp (QThm.mp (q13_15 φ) (el_of_letter u φ fun θ => ident φ θ)) (el_of_letter u φ fun φ' => Arg.el u (Arg.app u φ) fun θ => ident φ' θ)
/-- X = Y . ≡ . Y = X, from matrices alone (✱13·16) -/
theorem eq_turn (hS : Matrices S) (X Y : Sym V k) : QThm S (iff (X =ₖ Y) (Y =ₖ X)) :=
  qiffTrans (el_congr' k X fun _ => el_congr' k Y fun _ => spared_13_16 hS.low _ _) (el_swap k k X Y _)
theorem desc_mono (Φ : Sym V k → QF V) {G G' : Sym V k → QF V} (h : ∀ θ, QThm S (imp (G (Arg.app k θ)) (G' (Arg.app k θ)))) : QThm S (imp (symDesc Φ G) (symDesc Φ G')) :=
  q10_11_28 fun θ => QThm.mp (h θ) (tail _ _ _)
where
  tail (e p q : QF V) : QThm S (imp (imp p q) (imp (QF.and e p) (QF.and e q))) := byLogic% 20000
/-- A description with a value: something meets the condition, and the value has the property. -/
theorem desc_hit (Φ G : Sym V k → QF V) : QThm S (imp (symDesc Φ G) (ex fun χ => QF.and (Φ (Arg.app k χ)) (G (Arg.app k χ)))) :=
  q10_11_28 fun θ => QThm.mp (qsyl (q10_1 (fun χ => iff (Φ (Arg.app k χ)) (Arg.app k χ =ₖ Arg.app k θ)) θ) (qsyl (QL.t3_27 _ _) (QThm.mp (eq_letter k θ) (QL.t2_27 _ _)))) (QL.t3_45 _ _ _)
theorem eq_letter_cls (hS : Matrices S) (α : V (Arg.cls k).ty) (β : Sym V (.cls k)) :
    QThm S (iff (Arg.app (.cls k) α =ₖ β) (.all fun x => iff (memL α x) (β (Arg.app k x)))) :=
  eq_coext hS.low _ β (QThm.mp (q10_11 fun _ => QL.t4_2 _) (q10_24 (fun φ => Coext (Arg.app (.cls k) α) (Arg.app (.cls k) φ)) α))
theorem eq_letter_rel (hS : Matrices S) (r : V (Arg.rel k l).ty) (T : Sym V (.rel k l)) :
    QThm S (iff (Arg.app (.rel k l) r =ₖ T) (.all fun x => .all fun y => iff (relL r x y) (T (Arg.app k x) (Arg.app l y)))) :=
  eq_coext2 hS.low _ T (QThm.mp (q11_11 fun _ _ => QL.t4_2 _) (q10_24 (fun φ => Coext2 (Arg.app (.rel k l) r) (Arg.app (.rel k l) φ)) r))

/-! ## What the five propositions assert -/
section Five
variable [OfInd j] [OfInd k] [OfInd l] [OfInd m]
/-- ✱32·11: x̂(xRy) is given, -/
theorem given_col (h : Five32_11 S) (r : V (Arg.rel k l).ty) (y : V l.ty) : Given1 S fun x : V k.ty => relL r x y :=
  Given1.congr (QThm.mp (h k l r y) (qsyl (desc_hit _ _) (qsyl (q10_11_28 fun _ => qsyl (QL.t3_27 _ _) (given_of_eq_left _ _)) (ex_const _))))
    fun x => qiffSymm (holds_letters x r y)
/-- and so is R⃗, the relation of α to y if α = x̂(xRy). -/
theorem given_arrow (hS : Matrices S) (h : Five32_11 S) (r : V (Arg.rel k l).ty) :
    Given2 S fun (α : V (Arg.cls k).ty) (y : V l.ty) => .all fun x => iff (memL α x) (relL r x y) :=
  of_points (σ := l.ty) (τ := l.ty) (fun y _ => Given2.congr (QThm.mp (h k l r y) (qsyl (desc_hit _ _) (qsyl (q10_11_28 fun _ => qsyl (QL.t3_26 _ _) (given_of_holds _ _ _)) (ex_const _))))
      fun α y => qiffTrans (q10_11_271 fun x => qiffIffCongr (iff_refl' _) (qiffSymm (holds_letters x r y))) (qiffSymm (eq_letter_cls hS α _)))
    (given2_under (fun _ y => no_points y y _) (given2_T hS))
/-- ✱33·11: D'R is given, -/
theorem given_dom (h : Five33_11 S) (r : V (Arg.rel k l).ty) : Given1 S fun x : V k.ty => ex fun y => relL r x y :=
  Given1.congr (QThm.mp (h k l r) (qsyl (desc_hit _ _) (qsyl (q10_11_28 fun _ => qsyl (QL.t3_27 _ _) (given_of_eq _ _)) (ex_const _))))
    fun x => q10_11_281 fun y => qiffSymm (holds_letters x r y)
/-- and so is D. -/
theorem given_domOf (hS : Matrices S) (h : Five33_11 S) :
    Given2 S fun (α : V (Arg.cls k).ty) (r : V (Arg.rel k l).ty) => .all fun x => iff (memL α x) (ex fun y => relL r x y) :=
  of_points (σ := (Arg.rel k l).ty) (τ := (Arg.rel k l).ty) (fun r _ =>
      Given2.congr (QThm.mp (h k l r) (qsyl (desc_hit _ _) (qsyl (q10_11_28 fun _ => qsyl (QL.t3_26 _ _) (given_of_holds _ _ _)) (ex_const _))))
        fun α r => qiffTrans (q10_11_271 fun x => qiffIffCongr (iff_refl' _) (q10_11_281 fun y => qiffSymm (holds_letters x r y))) (qiffSymm (eq_letter_cls hS α _)))
    (given2_under (fun _ r => no_points r r _) (given2_T hS))
/-- ✱33·111 -/
theorem given_cdom (h : Five33_111 S) (r : V (Arg.rel k l).ty) : Given1 S fun y : V l.ty => ex fun x => relL r x y :=
  Given1.congr (QThm.mp (h k l r) (qsyl (desc_hit _ _) (qsyl (q10_11_28 fun _ => qsyl (QL.t3_27 _ _) (given_of_eq _ _)) (ex_const _))))
    fun y => q10_11_281 fun x => qiffSymm (holds_letters x r y)
theorem given_cdomOf (hS : Matrices S) (h : Five33_111 S) :
    Given2 S fun (α : V (Arg.cls l).ty) (r : V (Arg.rel k l).ty) => .all fun y => iff (memL α y) (ex fun x => relL r x y) :=
  of_points (σ := (Arg.rel k l).ty) (τ := (Arg.rel k l).ty) (fun r _ =>
      Given2.congr (QThm.mp (h k l r) (qsyl (desc_hit _ _) (qsyl (q10_11_28 fun _ => qsyl (QL.t3_26 _ _) (given_of_holds _ _ _)) (ex_const _))))
        fun α r => qiffTrans (q10_11_271 fun y => qiffIffCongr (iff_refl' _) (q10_11_281 fun x => qiffSymm (holds_letters x r y))) (qiffSymm (eq_letter_cls hS α _)))
    (given2_under (fun _ r => no_points r r _) (given2_T hS))
/-- ✱34·1: R | S is given. -/
theorem given_prod (hS : Matrices S) (h : Five34_1 S) (r : V (Arg.rel k l).ty) (r' : V (Arg.rel l m).ty) :
    Given2 S fun (x : V k.ty) (z : V m.ty) => ex fun y => QF.and (relL r x y) (relL r' y z) :=
  Given2.congr (φ := fun x z => ex fun y => QF.and (relL r x y) (relL r' y z))
    (given2_of_hits hS fun x z => qsyl (qiffMpr (h k l m r r' x z)) (given_of_holds _ _ _))
    fun x z => q10_11_281 fun y => qandIffCongr (qiffSymm (holds_letters x r y)) (qiffSymm (holds_letters y r' z))
omit [OfInd k] in
/-- X ∈ β for a class β that is given -/
theorem mem_given (β : Sym V (.cls k)) (hβ : Given1 S fun x : V k.ty => β (Arg.app k x)) (x : V k.ty) :
    QThm S (iff (Arg.app k x ∈ₖ β) (β (Arg.app k x))) :=
  qiffTrans (Arg.isCls k β _) (qiffSymm (ex_use hβ fun φ => log (fun φ => .all fun x => iff (β (Arg.app k x)) (memL φ x)) (β (Arg.app k x)) (fun φ => memL φ x) φ fun φ =>
    q10_1 (fun x => iff (β (Arg.app k x)) (memL φ x)) x))
where
  log {τ : Ty} (A : V τ → QF V) (p : QF V) (f : V τ → QF V) (a : V τ) (h : ∀ b, QThm S (imp (A b) (iff p (f b)))) :
      QThm S (imp (A a) (iff p (ex fun b => QF.and (A b) (f b)))) :=
    qcomp (QThm.mp (qsyl (qcomp (QL.t3_26 _ _) (QThm.mp (qsyl (h a) (QL.t3_26 _ _)) (QL.t3_31 _ _ _))) (q10_24 (fun b => QF.and (A b) (f b)) a)) (QL.t3_3 _ _ _))
      (QThm.mp (QThm.mp (q10_11 fun b => QThm.mp (qsyl (h b) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))) (QL.t2_02 _ _))
omit [OfInd k] [OfInd l] in
/-- R = T gives that R holds where T does, whether or not these are given. -/
theorem eq_gives (R T' : Sym V (.rel k l)) (x : V k.ty) (y : V l.ty) :
    Low false S → QThm S (imp (R =ₖ T') (iff (R (Arg.app k x) (Arg.app l y)) (T' (Arg.app k x) (Arg.app l y)))) := fun hS =>
  qsyl (qiffMp (Arg.isRel k l R _)) (QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (qandI
      (qsyl (qiffMp (Arg.isRel k l T' fun θ => ident φ θ)) (QThm.mp (q10_11 fun θ => through hS φ θ) (qiffMp (q10_23 _ _))))
      (q11_1 (fun x y => iff (R (Arg.app k x) (Arg.app l y)) (relL φ x y)) x y)) (last _ _ _ _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
where
  through (hS : Low false S) (φ θ) : QThm S (imp (QF.and (Coext2 T' (Arg.app (.rel k l) θ)) (ident φ θ)) (iff (relL φ x y) (T' (Arg.app k x) (Arg.app l y)))) :=
    QThm.mp (qandI (q11_1 (fun x y => iff (T' (Arg.app k x) (Arg.app l y)) (relL θ x y)) x y)
      (qsyl (fiff_of_leib2 hS φ θ) (qsyl (q10_11_27 fun _ => el_congr l (Arg.app l y) _ _) (el_congr k (Arg.app k x) _ _)))) (first _ _ _ _ _)
  first (e e' p q r : QF V) : QThm S (imp (QF.and (imp e (iff p q)) (imp e' (iff r q))) (imp (QF.and e e') (iff r p))) := byLogic% 2000
  last (a e p q r : QF V) : QThm S (imp (QF.and (imp a (iff q r)) (imp e (iff p q))) (imp e (imp a (iff p r)))) := byLogic% 2000
/-- ✱42·12: ṡ is given, the relation of R to λ if R = ṡ'λ. -/
theorem given_sumOf (hS : Matrices S) (h : Five42_12 S) : Given2 S fun (r : V (Arg.rel k l).ty) (c : V (Arg.cls (.rel k l)).ty) =>
    .all fun x => .all fun y => iff (relL r x y) (ex fun z => QF.and (memL c z) (relL z x y)) :=
  let G : QF V := ex fun g : V (Arg.rel (.rel k l) (.cls (.rel k l))).ty => .all fun r => .all fun c =>
    iff (𝐬̇ₖ (Arg.app (.rel k l) r) (Arg.app (.cls (.rel k l)) c)) (relL g r c)
  have body (r c) : QThm S (iff (𝐬̇ₖ (Arg.app (.rel k l) r) (Arg.app (.cls (.rel k l)) c))
      (.all fun x => .all fun y => iff (relL r x y) (ex fun z => QF.and (memL c z) (relL z x y)))) :=
    qiffTrans (eq_letter_rel hS r _) (q10_11_271 fun x => q10_11_271 fun y => qiffIffCongr (iff_refl' _)
      (q10_11_281 fun z => iff_and (mem_letters z c) (holds_letters x z y)))
  have main (x : V k.ty) (y : V l.ty) : QThm S G :=
    ex_use (given1_T (k := .cls (.rel k l)) hS) fun L => ex_use2 (given1_T (k := .rel k l) hS) (given2_T (k := k) (l := l) hS) fun C F =>
      let lam : Sym V (.cls (.cls (.rel k l))) := Arg.app (.cls (.cls (.rel k l))) L
      let e := QF.and (QF.and (.all fun P => iff T (memL C P)) (.all fun x => .all fun y => iff T (relL F x y))) (.all fun c => iff T (memL L c))
      have full {p : QF V} (h : QThm S (imp e (iff T p))) : QThm S (imp e p) := of_impIff h T_thm
      -- C is a member of L, every P one of C, and so of s'L; and F holds between x and y
      have a1 (P) : QThm S (imp e ((sʻlam) (Arg.app (.rel k l) P))) :=
        qsyl (qcomp (qsyl (full (under1' C)) (qiffMpr (mem_letters C L))) (qsyl (full (qsyl (QL.t3_26 _ _) (under1 P))) (qiffMpr (mem_letters P C))))
          (q10_24 (fun c => QF.and (Arg.app (.cls (.rel k l)) c ∈ₖ lam) (Arg.app (.rel k l) P ∈ₖ Arg.app (.cls (.rel k l)) c)) C)
      have a2 : QThm S (imp e (Arg.app (.rel k l) F ∈ₖ sʻlam)) :=
        qsyl (qsyl (qcomp (q10_11_21 fun P => qcomp (qsyl (full (qsyl (QL.t3_26 _ _) (under1 P))) (QL.t2_02 _ _)) (qsyl (a1 P) (QL.t2_02 _ _)))
            (full (qsyl (QL.t3_26 _ _) (under1 F))))
          (q10_24 (fun φ => QF.and (.all fun P => iff ((sʻlam) (Arg.app (.rel k l) P)) (memL φ P)) (memL φ F)) C)) (qiffMpr (Arg.isCls (.rel k l) (sʻlam) _))
      have a3 : QThm S (imp e ((ṡʻsʻlam) (Arg.app k x) (Arg.app l y))) :=
        qsyl (qcomp a2 (qsyl (full (qsyl (QL.t3_26 _ _) (under2' x y))) (qiffMpr (holds_letters x F y))))
          (q10_24 (fun P => QF.and (Arg.app (.rel k l) P ∈ₖ sʻlam) (symHolds (Arg.app k x) (Arg.app (.rel k l) P) (Arg.app l y))) F)
      have a4 : QThm S (imp e ((ṡʻ𝐬̇ₖ ʻʻₖ lam) (Arg.app k x) (Arg.app l y))) := qsyl a3 (qiffMpr (QThm.mp (h k l L) (eq_gives _ _ x y hS.low)))
      -- so ṡ''λ has a member, and that says that ṡ is given
      have a5 (P) : QThm S (imp (Arg.app (.rel k l) P ∈ₖ (𝐬̇ₖ ʻʻₖ lam)) G) :=
        qsyl (qiffMp (Arg.isCls (.rel k l) _ _)) (QThm.mp (q10_11 fun _ => qsyl (QThm.mp (qsyl (q10_1 _ P) (QL.t3_27 _ _)) (QL.t3_31 _ _ _))
          (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (given_of_holds _ _ _))
            (qiffMp (q10_23 (fun c : V (Arg.cls (.rel k l)).ty => QF.and (Arg.app (.cls (.rel k l)) c ∈ₖ lam)
              (symHolds (Arg.app (.rel k l) P) 𝐬̇ₖ (Arg.app (.cls (.rel k l)) c))) G)))) (qiffMp (q10_23 _ _)))
      have a6 : QThm S (imp e G) := qsyl a4 (QThm.mp (q10_11 fun P => qsyl (QL.t3_26 _ _) (a5 P)) (qiffMp (q10_23 _ _)))
      QThm.mp a6 (QL.t3_3 _ _ _)
  Given2.congr (of_points main (given2_under (ψ := fun _ _ => T) (fun r c =>
      qsyl (qsyl (q10_11_21 fun x => q10_11_21 fun y => no_points x y _) (qiffMpr (body r c))) (qiffMp (is_T _))) (given2_T hS))) fun r c => qiffSymm (body r c)
where
  is_T (p : QF V) : QThm S (iff p (iff p T)) := byLogic% 2000
end Five
end WithoutRed
end PM
