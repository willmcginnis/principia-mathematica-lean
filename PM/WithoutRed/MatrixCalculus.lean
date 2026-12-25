import PM.WithoutRed.MatrixOperations
/-!
  Complement, quantifier and pairs, from the five propositions and matrices, without ✱12·1 and ✱12·11.

  What PM/WithoutRed/MatrixOperations.lean has of the five propositions for letters is put here for any class or relation that is given (`Given1.…`,
  `Given2.…`), and the rest is had from it:
    the relation of y to z if xRy . ≡ₓ . xSz                     `given_colEq`    R⃗ and S⃗ : the product of the converse of the one and the other
    X = Y, in the sense of having the same given classes          `given_same`    the same, R and S being the converse of ∈
    the complement of a class                                      `Given1.not`    the x for which the column "φx, whatever u" is the empty one
    a relation with its domain limited to a class                  `Given2.limit`
    z ⊂ R, between relations                                       `given_sub`     z is a member of some λ with R = ṡ'λ
    pairs: the relations h that hold between one x and one y only  `PairOf h x y`    D'h is the unit class of x, and ᗡ'h that of y
    the complement of a relation                                   `Given2.not`    by the pairs that are not contained in it
  By pairs a class of relations gives a relation: x to y if the pair of x and y belongs to the class (`Given1.unpair`, `pair_pt`). So a function of two
  arguments is treated as one of one argument.

  The complement does not go through the matrix ∼(f!x): see PM/WithoutRed/MatrixOperations.lean.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## The operations, for whatever is given -/
section Given
variable [OfInd j] [OfInd k] [OfInd l] [OfInd m]
theorem Given2.prod (hS : Matrices S) (h : Five S) {ρ : V k.ty → V l.ty → QF V} {σ : V l.ty → V m.ty → QF V} (hρ : Given2 S ρ) (hσ : Given2 S σ) :
    Given2 S fun x z => ex fun y => QF.and (ρ x y) (σ y z) :=
  ex_use2 hρ hσ fun r s => given2_under (fun x z => ex_congr fun y => and_congr' (under2 x y) (under2' y z)) (given_prod hS h.prod r s)
theorem Given2.dom (h : Five S) {ρ : V k.ty → V l.ty → QF V} (hρ : Given2 S ρ) : Given1 S fun x => ex fun y => ρ x y :=
  ex_use hρ fun r => given1_under (fun x => ex_congr fun y => q11_1 (fun x y => iff (ρ x y) (relL r x y)) x y) (given_dom h.dom r)
theorem Given2.col (h : Five S) {ρ : V k.ty → V l.ty → QF V} (hρ : Given2 S ρ) (y : V l.ty) : Given1 S fun x => ρ x y :=
  ex_use hρ fun r => given1_under (fun x => q11_1 (fun x y => iff (ρ x y) (relL r x y)) x y) (given_col h.arrow r y)
theorem Given2.row (hS : Matrices S) (h : Five S) {ρ : V k.ty → V l.ty → QF V} (hρ : Given2 S ρ) (x : V k.ty) : Given1 S fun y => ρ x y :=
  (hρ.conv hS).col h x
theorem Given2.arrow (hS : Matrices S) (h : Five S) {ρ : V k.ty → V l.ty → QF V} (hρ : Given2 S ρ) :
    Given2 S fun (α : V (Arg.cls k).ty) y => .all fun x => iff (memL α x) (ρ x y) :=
  ex_use hρ fun r => given2_under (fun _ y => impIff_all fun x => iff_right_imp (q11_1 (fun x y => iff (ρ x y) (relL r x y)) x y)) (given_arrow hS h.arrow r)
where
  iff_right_imp {e p q r : QF V} (h : QThm S (imp e (iff q r))) : QThm S (imp e (iff (iff p q) (iff p r))) := QThm.mp h (byLogic% 20000)
end Given

/-! ## Columns -/
/-- two classes are the same if some α is both -/
theorem common {σ τ : Ty} (m : V σ → V τ → QF V) (p q : V τ → QF V) (hp : QThm S (ex fun α => .all fun x => iff (p x) (m α x))) :
    QThm S (iff (.all fun x => iff (p x) (q x)) (ex fun α => QF.and (.all fun x => iff (m α x) (p x)) (.all fun x => iff (m α x) (q x)))) :=
  qiffI (ex_use hp fun α => qimpImpTransR (one p q (m α)) (q10_24 (fun α => QF.and (.all fun x => iff (m α x) (p x)) (.all fun x => iff (m α x) (q x))) α))
    (QThm.mp (q10_11 fun α => two p q (m α)) (qiffMp (q10_23 _ _)))
where
  one {τ : Ty} (p q a : V τ → QF V) : QThm S (imp (.all fun x => iff (p x) (a x)) (imp (.all fun x => iff (p x) (q x))
    (QF.and (.all fun x => iff (a x) (p x)) (.all fun x => iff (a x) (q x))))) := byLogic% 20000
  two {τ : Ty} (p q a : V τ → QF V) : QThm S (imp (QF.and (.all fun x => iff (a x) (p x)) (.all fun x => iff (a x) (q x))) (.all fun x => iff (p x) (q x))) := byLogic% 20000
section Columns
variable [OfInd j] [OfInd k] [OfInd l]
/-- `xRy . ≡ₓ . xSz`, as a relation of y to z -/
theorem given_colEq (hS : Matrices S) (h : Five S) {ρ : V j.ty → V k.ty → QF V} {σ : V j.ty → V l.ty → QF V} (hρ : Given2 S ρ) (hσ : Given2 S σ) :
    Given2 S fun y z => .all fun x => iff (ρ x y) (σ x z) :=
  (((hρ.arrow hS h).conv hS).prod hS h (hσ.arrow hS h)).congr fun y _ => common (fun (α : V (Arg.cls j).ty) x => memL α x) _ _ (hρ.col h y)
end Columns

/-! ## Things that belong to the same given classes -/
/-- x and y belong to the same given classes. -/
abbrev SameCls (x y : V k.ty) : QF V := .all fun α : V (Arg.cls k).ty => iff (memL α x) (memL α y)
theorem sameCls_refl (x : V k.ty) : QThm S (SameCls x x) := q10_11 fun _ => QL.t4_2 _
theorem sameCls_symm (x y : V k.ty) : QThm S (imp (SameCls x y) (SameCls y x)) := q10_11_27 fun _ => qiffMp (QL.t4_21 _ _)
theorem sameCls_trans (x y z : V k.ty) : QThm S (imp (SameCls x y) (imp (SameCls y z) (SameCls x z))) :=
  QThm.mp (q10_11_21 fun α => qsyl (qcomp (qsyl (QL.t3_26 _ _) (q10_1 _ α)) (qsyl (QL.t3_27 _ _) (q10_1 _ α))) (QL.t4_22 _ _ _)) (QL.t3_3 _ _ _)
/-- What a given class says of x it says of y. -/
theorem Given1.same {φ : V k.ty → QF V} (hφ : Given1 S φ) (x y : V k.ty) : QThm S (imp (SameCls x y) (iff (φ x) (φ y))) :=
  ex_use hφ fun a => QThm.mp (qandI (qandI (q10_1 (fun x => iff (φ x) (memL a x)) x) (q10_1 (fun x => iff (φ x) (memL a x)) y)) (q10_1 (fun α => iff (memL α x) (memL α y)) a))
    (log _ _ _ _ _ _)
where
  log (e s p q a b : QF V) : QThm S (imp (QF.and (QF.and (imp e (iff p a)) (imp e (iff q b))) (imp s (iff a b))) (imp e (imp s (iff p q)))) := byLogic% 20000
/-- `(∃x) . x = c . φx . ≡ . φc` (✱13·195) -/
theorem ex_sameCls_iff {φ : V k.ty → QF V} (hφ : Given1 S φ) (c : V k.ty) : QThm S (iff (ex fun x => QF.and (SameCls x c) (φ x)) (φ c)) :=
  qiffI (QThm.mp (q10_11 fun x => QThm.mp (qsyl (hφ.same x c) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
    (qsyl (QThm.mp (sameCls_refl c) (QL.t3_2 _ _)) (q10_24 (fun x => QF.and (SameCls x c) (φ x)) c))
/-- the same under e, for a ρ that is identity with c there -/
theorem ex_sameCls {e : QF V} {φ ρ : V k.ty → QF V} (hφ : Given1 S φ) (c : V k.ty) (h : ∀ x, QThm S (imp e (iff (ρ x) (SameCls x c)))) :
    QThm S (imp e (iff (ex fun x => QF.and (ρ x) (φ x)) (φ c))) :=
  qimpIffTransR (ex_congr fun x => and_congr' (h x) (imp_refl' _ _)) (ex_sameCls_iff hφ c)

section Same
variable [OfInd k] [OfInd l]
theorem given_same (hS : Matrices S) (h : Five S) : Given2 S fun x y : V k.ty => SameCls x y := given_colEq (j := .cls k) hS h (given_mem hS) (given_mem hS)
/-! ## The complement of a class -/
/-- ∼φx, as the identity of two columns -/
theorem Given1.not (hS : Matrices S) (h : Five S) {φ : V k.ty → QF V} (hφ : Given1 S φ) : Given1 S fun x => .neg (φ x) :=
  ((given_colEq (j := .cls (.ind .ind)) (l := .cls (.ind .ind)) hS h (hφ.right hS) (given2_F hS)).dom h).congr fun x =>
    ex_use (ex_fn hS.low .ind) fun u => QThm.mp (log u (φ x)) (QL.t2_02 _ _)
where
  log {τ : Ty} (_ : V τ) (p : QF V) : QThm S (iff (.neg p) (ex fun _ : V τ => .all fun _ : V τ => iff p Fm)) := byLogic% 20000
theorem Given1.and (hS : Matrices S) (h : Five S) {φ ψ : V k.ty → QF V} (hφ : Given1 S φ) (hψ : Given1 S ψ) : Given1 S fun x => QF.and (φ x) (ψ x) :=
  ((hφ.not hS h).or hS (hψ.not hS h)).not hS h
/-- x = y, and φx -/
theorem given_sameIn (hS : Matrices S) (h : Five S) {φ : V k.ty → QF V} (hφ : Given1 S φ) : Given2 S fun x y => QF.and (φ x) (SameCls x y) :=
  (given_colEq (j := .cls k) hS h ((given_mem hS).or hS ((hφ.not hS h).right hS)) (given_mem hS)).congr fun x y =>
    ex_use (given1_F hS) fun o => qsyl (q10_1 (fun x => iff Fm (memL o x)) y) (log (fun α => memL α x) (fun α => memL α y) o (φ x))
where
  log {τ : Ty} (m n : V τ → QF V) (o : V τ) (p : QF V) :
      QThm S (imp (iff Fm (n o)) (iff (QF.and p (.all fun α => iff (m α) (n α))) (.all fun α => iff (.or (m α) (.neg p)) (n α)))) := byLogic% 20000
/-- xRy, and φx: ✱35·01 -/
theorem Given2.limit (hS : Matrices S) (h : Five S) {φ : V k.ty → QF V} {ρ : V k.ty → V l.ty → QF V} (hφ : Given1 S φ) (hρ : Given2 S ρ) :
    Given2 S fun x y => QF.and (φ x) (ρ x y) :=
  ((given_sameIn hS h hφ).prod hS h hρ).congr fun x y => qiffSymm (log (fun x' => SameCls x x') (φ x) (fun x' => ρ x' y) x (sameCls_refl x) fun x' => (hρ.col h y).same x x')
where
  log {τ : Ty} (E : V τ → QF V) (p : QF V) (f : V τ → QF V) (c : V τ) (r : QThm S (E c)) (s : ∀ x, QThm S (imp (E x) (iff (f c) (f x)))) :
      QThm S (iff (ex fun x => QF.and (QF.and p (E x)) (f x)) (QF.and p (f c))) :=
    qiffI (QThm.mp (q10_11 fun x => QThm.mp (s x) (one _ _ _ _)) (qiffMp (q10_23 _ _)))
      (qsyl (QThm.mp r (two _ _ _)) (q10_24 (fun x => QF.and (QF.and p (E x)) (f x)) c))
  one (e p q r : QF V) : QThm S (imp (imp e (iff q r)) (imp (QF.and (QF.and p e) r) (QF.and p q))) := byLogic% 20000
  two (e p q : QF V) : QThm S (imp e (imp (QF.and p q) (QF.and (QF.and p e) q))) := byLogic% 20000
end Same

/-! ## Relations that belong to the same given classes hold between the same things -/
/-- For r!(u, v) says that r! belongs to the class of the relations that hold between u and v, which a matrix gives. -/
theorem same_rel (hS : Matrices S) (r s : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QThm S (imp (SameCls r s) (iff (relL r x y) (relL s x y))) :=
  qcomp (half r s) (qsyl (sameCls_symm r s) (half s r))
where
  one (r s : V (Arg.rel k l).ty) (u : V k.ty) (v : V l.ty) : QThm S (imp (SameCls r s) (imp (.app2 r u v) (relL s u v))) :=
    ex_use (rep1_matrix hS (fun r : V (Arg.rel k l).ty => .app2 r u v) (.arg2 u v)) fun Φ =>
      let R : QF V := fiff (fun r : V (Arg.rel k l).ty => .app2 r u v) fun r => .app1 Φ r
      have at_ s : QThm S (imp R (iff (.app2 s u v) (.app1 Φ s))) := q10_1 (fun s => iff (.app2 s u v) (.app1 Φ s)) s
      have up s : QThm S (imp (.app2 s u v) (relL s u v)) := qsyl (el_of_letter l v fun v => .app2 s u v) (el_of_letter k u fun u => Arg.el l (Arg.app l v) fun v => .app2 s u v)
      have back : QThm S (imp R (imp (memL Φ s) (relL s u v))) :=
        sub_of_classes.qimpImpTransL (qiffMp (Arg.isRel k l (Arg.app (.rel k l) s) fun s => .app1 Φ s)) (logic.ex_under fun s' =>
          QThm.mp (qandI (at_ s') (qandI (up s') (q11_1 (fun x y => iff (relL s x y) (relL s' x y)) u v))) (sub_of_classes.down _ _ _ _ _ _))
      QThm.mp (qandI (qandI (at_ r) back) (qandI (el_of_letter (.rel k l) r fun r => .app1 Φ r) (qsyl (q10_1 (fun Φ => iff (memL Φ r) (memL Φ s)) Φ) (QL.t3_26 _ _))))
        (sub_of_classes.join _ _ _ _ _ _ _)
  half (r s : V (Arg.rel k l).ty) : QThm S (imp (SameCls r s) (imp (relL r x y) (relL s x y))) :=
    let g (u : V k.ty) : QF V := Arg.el l (Arg.app l y) fun v => .app2 s u v
    sub_of_classes.qimpImpTransL (el_witness k (Arg.app k x) (fun u => Arg.el l (Arg.app l y) fun v => .app2 r u v) g) (logic.ex_under fun u =>
      QThm.mp (sub_of_classes.qimpImpTransL (el_witness l (Arg.app l y) (fun v => .app2 r u v) fun v => Arg.el k (Arg.app k u) fun u' => .app2 s u' v)
        (logic.ex_under fun v => QThm.mp (qandI (one r s u v) (qandI (qiffMp (el_swap k l _ _ _)) (qiffMpr (el_swap k l _ _ _)))) (pass _ _ _ _ _ _))
          : QThm S (imp (SameCls r s) (imp (Arg.el l (Arg.app l y) fun v => .app2 r u v) (Arg.el k (Arg.app k u) g)))) (last _ _ _ _))
  pass (e a b b' c' c : QF V) : QThm S (imp (QF.and (imp e (imp a b)) (QF.and (imp b b') (imp c' c))) (imp e (imp (QF.and a (imp b' c')) c))) := byLogic% 20000
  last (e a b c : QF V) : QThm S (imp (imp e (imp a b)) (imp e (imp (QF.and a (imp b c)) c))) := byLogic% 20000

/-! ## z ⊂ R -/
section Pairs
variable [OfInd k] [OfInd l]
/-- z ⊂ R, for relations given by letters -/
abbrev SubL (z r : V (Arg.rel k l).ty) : QF V := .all fun x => .all fun y => imp (relL z x y) (relL r x y)
/-- z ⊂ R if and only if z belongs to a λ with R = ṡ'λ; the λ of z and R only will do. -/
theorem given_sub (hS : Matrices S) (h : Five S) : Given2 S fun z r : V (Arg.rel k l).ty => SubL z r :=
  (((given_mem (k := .rel k l) hS).conv hS).prod hS h ((given_sumOf hS h.sum).conv hS)).congr fun z r =>
    qiffI (ex_use (((given_same hS h).col h z).or hS ((given_same hS h).col h r)) fun c =>
        qimpImpTransR (into z r c) (q10_24 (fun c : V (Arg.cls (.rel k l)).ty => QF.and (memL c z) (.all fun x => .all fun y => iff (relL r x y) (ex fun z => QF.and (memL c z) (relL z x y)))) c))
      (QThm.mp (q10_11 fun c => out (memL c) (fun z x y => relL z x y) z r) (qiffMp (q10_23 _ _)))
where
  out {ρ σ τ : Ty} (m : V ρ → QF V) (R : V ρ → V σ → V τ → QF V) (z r : V ρ) :
      QThm S (imp (QF.and (m z) (.all fun x => .all fun y => iff (R r x y) (ex fun z => QF.and (m z) (R z x y)))) (.all fun x => .all fun y => imp (R z x y) (R r x y))) := byLogic% 20000
  into (z r : V (Arg.rel k l).ty) (c : V (Arg.cls (.rel k l)).ty) : QThm S (imp (.all fun z' => iff (.or (SameCls z' z) (SameCls z' r)) (memL c z'))
      (imp (SubL z r) (QF.and (memL c z) (.all fun x => .all fun y => iff (relL r x y) (ex fun z => QF.and (memL c z) (relL z x y)))))) :=
    let K : QF V := .all fun z' => iff (.or (SameCls z' z) (SameCls z' r)) (memL c z')
    have mz : QThm S (imp K (memL c z)) := QThm.mp (sameCls_refl z) (QThm.mp (q10_1 (fun z' => iff (.or (SameCls z' z) (SameCls z' r)) (memL c z')) z) (left _ _ _ _))
    have mr : QThm S (imp K (memL c r)) := QThm.mp (sameCls_refl r) (QThm.mp (q10_1 (fun z' => iff (.or (SameCls z' z) (SameCls z' r)) (memL c z')) r) (right _ _ _ _))
    have at_ x y : QThm S (imp (QF.and K (SubL z r)) (iff (relL r x y) (ex fun z => QF.and (memL c z) (relL z x y)))) :=
      qcomp (QThm.mp (qsyl (QThm.mp mr (weak _ _ _)) (q10_24 (fun z => QF.and (memL c z) (relL z x y)) r)) (QThm.mp (QL.t2_08 _) (curry _ _ _ _)))
        (logic.ex_under fun z' => QThm.mp (qandI (qandI (q10_1 (fun z' => iff (.or (SameCls z' z) (SameCls z' r)) (memL c z')) z') (q11_1 (fun x y => imp (relL z x y) (relL r x y)) x y))
          (qandI (same_rel hS z' z x y) (same_rel hS z' r x y))) (four _ _ _ _ _ _ _ _))
    QThm.mp (qcomp (qsyl (QL.t3_26 _ _) mz) (q10_11_21 fun x => q10_11_21 fun y => at_ x y)) (QL.t3_3 _ _ _)
  left (e a b m : QF V) : QThm S (imp (imp e (iff (.or a b) m)) (imp a (imp e m))) := byLogic% 20000
  right (e a b m : QF V) : QThm S (imp (imp e (iff (.or a b) m)) (imp b (imp e m))) := byLogic% 20000
  weak (e m p : QF V) : QThm S (imp (imp e m) (imp (QF.and e p) (QF.and m p))) := byLogic% 20000
  curry (e s p q : QF V) : QThm S (imp (imp q q) (imp (imp (QF.and e p) q) (imp (QF.and e s) (imp p q)))) := byLogic% 20000
  four (e a b m s p q t : QF V) : QThm S (imp (QF.and (QF.and (imp e (iff (.or a b) m)) (imp s (imp q t))) (QF.and (imp a (iff p q)) (imp b (iff p t))))
    (imp (QF.and e s) (imp (QF.and m p) t))) := byLogic% 40000

/-! ## Pairs -/
/-- D'h is the unit class of x. -/
abbrev Fst (h : V (Arg.rel k l).ty) (x : V k.ty) : QF V := .all fun u => iff (ex fun v => relL h u v) (SameCls u x)
/-- ᗡ'h is the unit class of y. -/
abbrev Snd (h : V (Arg.rel k l).ty) (y : V l.ty) : QF V := .all fun v => iff (ex fun u => relL h u v) (SameCls v y)
/-- h holds between x and y, and what is the same as these, only. -/
abbrev PairOf (h : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QF V := .all fun u => .all fun v => iff (relL h u v) (QF.and (SameCls u x) (SameCls v y))
theorem given_fst (hS : Matrices S) (h : Five S) : Given2 S fun (p : V (Arg.rel k l).ty) (x : V k.ty) => Fst p x :=
  (((given_domOf hS h.dom).conv hS).prod hS h ((given_same hS h).arrow hS h)).congr fun p _ => common (fun (α : V (Arg.cls k).ty) x => memL α x) _ _ (given_dom h.dom p)
theorem given_snd (hS : Matrices S) (h : Five S) : Given2 S fun (p : V (Arg.rel k l).ty) (y : V l.ty) => Snd p y :=
  (((given_cdomOf hS h.cdom).conv hS).prod hS h ((given_same hS h).arrow hS h)).congr fun p _ => common (fun (α : V (Arg.cls l).ty) x => memL α x) _ _ (given_cdom h.cdom p)
theorem ex_pair (hS : Matrices S) (h : Five S) (x : V k.ty) (y : V l.ty) : QThm S (ex fun p : V (Arg.rel k l).ty => PairOf p x y) :=
  QThm.mp (((given_same hS h).col h x).rect hS ((given_same hS h).col h y)) (q10_11_28 fun _ => qiffMp (qfiff2Symm _ _))
omit [OfInd k] [OfInd l] in
theorem pair_fst (p : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QThm S (imp (PairOf p x y) (Fst p x)) :=
  QThm.mp (sameCls_refl y) (log (fun u v => relL p u v) (fun u => SameCls u x) (fun v => SameCls v y) y)
where
  log {σ τ : Ty} (R : V σ → V τ → QF V) (E : V σ → QF V) (F : V τ → QF V) (y : V τ) :
      QThm S (imp (F y) (imp (.all fun u => .all fun v => iff (R u v) (QF.and (E u) (F v))) (.all fun u => iff (ex fun v => R u v) (E u)))) := byLogic% 20000
omit [OfInd k] [OfInd l] in
theorem pair_snd (p : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QThm S (imp (PairOf p x y) (Snd p y)) :=
  QThm.mp (sameCls_refl x) (log (fun u v => relL p u v) (fun u => SameCls u x) (fun v => SameCls v y) x)
where
  log {σ τ : Ty} (R : V σ → V τ → QF V) (E : V σ → QF V) (F : V τ → QF V) (x : V σ) :
      QThm S (imp (E x) (imp (.all fun u => .all fun v => iff (R u v) (QF.and (E u) (F v))) (.all fun v => iff (ex fun u => R u v) (F v)))) := byLogic% 20000
/-- D'h determines x. -/
theorem fst_same (hS : Matrices S) (h : Five S) (p : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) (w : V k.ty) :
    QThm S (imp (PairOf p x y) (iff (Fst p w) (SameCls w x))) :=
  qcomp (QThm.mp (QThm.mp (sameCls_refl w) (log (fun u => ex fun v => relL p u v) (fun u => SameCls u w) (fun u => SameCls u x) w)) (post (pair_fst p x y)))
    (QThm.mp (qandI (pair_fst p x y) ((given_fst hS h).row hS h p |>.same w x)) (swap _ _ _ _))
where
  log {σ : Ty} (D A B : V σ → QF V) (w : V σ) : QThm S (imp (A w) (imp (.all fun u => iff (D u) (B u)) (imp (.all fun u => iff (D u) (A u)) (B w)))) := byLogic% 20000
  post {a b c d : QF V} (h : QThm S (imp a b)) : QThm S (imp (imp b (imp c d)) (imp a (imp c d))) := QThm.mp h (QL.t2_06 _ _ _)
  swap (a b c d : QF V) : QThm S (imp (QF.and (imp a b) (imp d (iff c b))) (imp a (imp d c))) := byLogic% 20000
/-- h with D'h and ᗡ'h unit classes is a pair. -/
theorem pair_of (hS : Matrices S) (h : Five S) (p : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QThm S (imp (QF.and (Fst p x) (Snd p y)) (PairOf p x y)) :=
  let E : QF V := QF.and (Fst p x) (Snd p y)
  have f u : QThm S (imp E (iff (ex fun v => relL p u v) (SameCls u x))) := qsyl (QL.t3_26 _ _) (q10_1 (fun u => iff (ex fun v => relL p u v) (SameCls u x)) u)
  have g v : QThm S (imp E (iff (ex fun u => relL p u v) (SameCls v y))) := qsyl (QL.t3_27 _ _) (q10_1 (fun v => iff (ex fun u => relL p u v) (SameCls v y)) v)
  have hr := given2_letter (S := S) p
  -- p holds between x and some v, which is y
  have xy : QThm S (imp E (relL p x y)) :=
    QThm.mp (qandI (f x) (qandI (sameCls_refl x) (logic.ex_under fun v => QThm.mp (qandI (qandI (g v) (q10_24 (fun u => relL p u v) x)) ((hr.row hS h x).same v y)) (via _ _ _ _ _)
      : QThm S (imp E (imp (ex fun v => relL p x v) (relL p x y)))))) (fin _ _ _ _)
  q10_11_21 fun u => q10_11_21 fun v => QThm.mp (qandI (qandI (qandI (f u) (g v)) (qandI (q10_24 (fun v => relL p u v) v) (q10_24 (fun u => relL p u v) u)))
    (qandI xy (qandI ((hr.col h v).same u x) ((hr.row hS h x).same v y)))) (all_ _ _ _ _ _ _ _ _)
where
  via (e d s a b : QF V) : QThm S (imp (QF.and (QF.and (imp e (iff d s)) (imp a d)) (imp s (iff a b))) (imp e (imp a b))) := byLogic% 20000
  fin (e d s b : QF V) : QThm S (imp (QF.and (imp e (iff d s)) (QF.and s (imp e (imp d b)))) (imp e b)) := byLogic% 20000
  all_ (e d d' s s' a b c : QF V) : QThm S (imp (QF.and (QF.and (QF.and (imp e (iff d s)) (imp e (iff d' s'))) (QF.and (imp a d) (imp a d')))
    (QF.and (imp e c) (QF.and (imp s (iff a b)) (imp s' (iff b c))))) (imp e (iff a (QF.and s s')))) := byLogic% 40000
/-- A class of relations gives the relation of x to y if the pair of x and y belongs to it. -/
theorem Given1.unpair (hS : Matrices S) (h : Five S) {χ : V (Arg.rel k l).ty → QF V} (hχ : Given1 S χ) :
    Given2 S fun x y => ex fun p => QF.and (QF.and (χ p) (Fst p x)) (Snd p y) :=
  (((given_fst hS h).limit hS h hχ).conv hS).prod hS h (given_snd hS h)
theorem pair_pt (hS : Matrices S) (h : Five S) {e f : QF V} {χ : V (Arg.rel k l).ty → QF V} (x : V k.ty) (y : V l.ty)
    (hχ : ∀ p, QThm S (imp e (imp (PairOf p x y) (iff (χ p) f)))) : QThm S (imp e (iff (ex fun p => QF.and (QF.and (χ p) (Fst p x)) (Snd p y)) f)) :=
  qcomp (logic.ex_under fun p => QThm.mp (qandI (hχ p) (pair_of hS h p x y)) (one _ _ _ _ _ _))
    (ex_use (ex_pair hS h x y) fun p => QThm.mp (qimpImpTransR (QThm.mp (qandI (hχ p) (qandI (pair_fst p x y) (pair_snd p x y))) (two _ _ _ _ _ _))
      (q10_24 (fun p => QF.and (QF.and (χ p) (Fst p x)) (Snd p y)) p)) (QL.t3_3 _ _ _) |> fun k => QThm.mp k (QL.t2_04 _ _ _))
where
  one (e p c f a b : QF V) : QThm S (imp (QF.and (imp e (imp p (iff c f))) (imp (QF.and a b) p)) (imp e (imp (QF.and (QF.and c a) b) f))) := byLogic% 20000
  two (e p c f a b : QF V) : QThm S (imp (QF.and (imp e (imp p (iff c f))) (QF.and (imp p a) (imp p b))) (imp (QF.and e p) (imp f (QF.and (QF.and c a) b)))) := byLogic% 20000
/-- The pair of x and y is contained in R if xRy. -/
theorem pair_sub (hS : Matrices S) (h : Five S) (p r : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) : QThm S (imp (PairOf p x y) (iff (SubL p r) (relL r x y))) :=
  have hr := given2_letter (S := S) r
  qcomp (QThm.mp (qandI (sameCls_refl x) (sameCls_refl y)) (log (fun u v => relL p u v) (fun u v => relL r u v) (fun u => SameCls u x) (fun v => SameCls v y) x y))
    (QThm.mp (q10_11_21 fun u => q10_11_21 fun v => QThm.mp (qandI (q11_1 (fun u v => iff (relL p u v) (QF.and (SameCls u x) (SameCls v y))) u v)
      (qandI ((hr.col h v).same u x) ((hr.row hS h x).same v y))) (back _ _ _ _ _ _ _) : QThm S (imp (QF.and (PairOf p x y) (relL r x y)) (SubL p r))) (QL.t3_3 _ _ _))
where
  log {σ τ : Ty} (P R : V σ → V τ → QF V) (E : V σ → QF V) (F : V τ → QF V) (x : V σ) (y : V τ) : QThm S (imp (QF.and (E x) (F y))
    (imp (.all fun u => .all fun v => iff (P u v) (QF.and (E u) (F v))) (imp (.all fun u => .all fun v => imp (P u v) (R u v)) (R x y)))) := byLogic% 20000
  back (e p s s' a b c : QF V) : QThm S (imp (QF.and (imp e (iff p (QF.and s s'))) (QF.and (imp s (iff a b)) (imp s' (iff b c)))) (imp (QF.and e c) (imp p a))) := byLogic% 20000

/-! ## The complement of a relation -/
theorem Given2.not (hS : Matrices S) (h : Five S) {ρ : V k.ty → V l.ty → QF V} (hρ : Given2 S ρ) : Given2 S fun x y => .neg (ρ x y) :=
  ex_use hρ fun r => given2_under (fun x y => impIff_neg (q11_1 (fun x y => iff (ρ x y) (relL r x y)) x y))
    ((((given_sub hS h).col h r).not hS h |>.unpair hS h).congr fun x y =>
      qiffSymm (QThm.mp T_thm (pair_pt (e := T) hS h x y fun p => QThm.mp (impIff_neg (pair_sub hS h p r x y)) (QL.t2_02 _ _))))
theorem Given2.and (hS : Matrices S) (h : Five S) {ρ σ : V k.ty → V l.ty → QF V} (hρ : Given2 S ρ) (hσ : Given2 S σ) :
    Given2 S fun x y => QF.and (ρ x y) (σ x y) := ((hρ.not hS h).or hS (hσ.not hS h)).not hS h
end Pairs
end WithoutRed
end PM
