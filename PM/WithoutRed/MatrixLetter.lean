import PM.WithoutRed.MatrixConverse
import PM.WithoutRed.Selected
/-!
  What the five propositions of PM/WithoutRed/MatrixStatement.lean leave open: ✱12·1 for a letter that stands for a second-order function.

  They give the form of ✱12·1 and ✱12·11 for the formulas made from x ∈ α, xRy and X = Y (`krep_of_five`). A function of individuals that is not so made, but only
  named, by a letter g of the second order, is not reached. The system `sysFormulas` grants matrices and these formulas, and nothing else. In it all
  five hold (`five_formulas`), and
    (∃f) : gx . ≡ₓ . f!x
  is not a theorem for every g (`not_letter_five`). PM says that "non-predicative functions always result from such as are predicative by means of
  generalization" (p. 172). That is said of the functions in its hierarchy. Nothing in the rules says it of what the letter g may stand for.

  Two things have to be seen of a formula of ours. As a function of a class or a relation it depends on the members only, or on the terms between which the
  relation holds (`KFrm.same`); so the function that is granted gives the class that is wanted, and the five hold. As a function of an individual it is written
  with predicative letters (`KFrm.written`); so it has one value for both individuals of the structure `constS` (PM/WithoutRed/Constant.lean), in
  which every predicative function has, and a certain second-order function has not.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type}

/-- the same for every x of the kind m, or x itself -/
inductive ConstOrId {m : Arg} : {j : Arg} → (V m.ty → V j.ty) → Prop where
  | const {j : Arg} (c : V j.ty) : ConstOrId (j := j) fun _ => c
  | id : ConstOrId (j := m) fun x => x
/-- things for the places, each the same for every x, or x itself -/
inductive Follows {m : Arg} : {Γ : Cx} → (V m.ty → KValues V Γ) → Prop where
  | one {k : Arg} {h : OfInd k} (c : V k.ty) : Follows (Γ := .one k h) fun _ => c
  | one' {h : OfInd m} : Follows (Γ := .one m h) fun x => x
  | cons {k : Arg} {h : OfInd k} {Γ : Cx} {E : V m.ty → KValues V Γ} (c : V k.ty) : Follows E → Follows (Γ := .cons k h Γ) fun x => (c, E x)
  | cons' {h : OfInd m} {Γ : Cx} {E : V m.ty → KValues V Γ} : Follows E → Follows (Γ := .cons m h Γ) fun x => (x, E x)
theorem Follows.place {m : Arg} {Γ : Cx} {E : V m.ty → KValues V Γ} (hE : Follows E) : ∀ {j : Arg} (i : KPlace Γ j), ConstOrId fun x => i.get (E x) := by
  induction hE with
  | one c => intro _ i; cases i; exact .const c
  | one' => intro _ i; cases i; exact .id
  | cons c _ ih => intro _ i; cases i with
    | z => exact .const c
    | s i => exact ih i
  | cons' _ ih => intro _ i; cases i with
    | z => exact .id
    | s i => exact ih i
theorem Follows.term {m : Arg} {Γ : Cx} {E : V m.ty → KValues V Γ} (hE : Follows E) {j : Arg} : (t : KTerm V Γ j) → ConstOrId fun x => t.get (E x)
  | .place i => hE.place i
  | .letter c => .const c

/-! ## As a function of an individual -/
/-- A symbol without x may be eliminated from a function of x that is written (✱20·01, ✱20·08, ✱21·01, ✱21·08). -/
theorem written_el : (k : Arg) → (c : V k.ty) → (f : V .ind → V k.ty → QF V) → (∀ χ, Written true fun x => f x χ) →
    Written true fun x => Arg.el k (Arg.app k c) (f x)
  | .ind _, c, _, h => h c
  | .cls (.ind _), _, _, h => ex_and h
  | .cls (.cls _), _, _, h => ex_and h
  | .cls (.rel _ _), _, _, h => ex_and h
  | .rel (.ind _) (.ind _), _, _, h => ex_and h
  | .rel (.ind _) (.cls _), _, _, h => ex_and h
  | .rel (.ind _) (.rel _ _), _, _, h => ex_and h
  | .rel (.cls _) _, _, _, h => ex_and h
  | .rel (.rel _ _) _, _, _, h => ex_and h
where
  ex_and {τ : Ty} {G : V τ → QF V} {f : V .ind → V τ → QF V} (h : ∀ χ, Written true fun x => f x χ) :
      Written true fun x => ex fun φ => QF.and (G φ) (f x φ) :=
    .neg (.all rfl fun φ => .neg (.neg (.or (.neg (.const nofun)) (.neg (h φ)))))
theorem written_mem {k : Arg} {X : V (Arg.ind .ind).ty → V k.ty} {A : V (Arg.ind .ind).ty → V (Arg.cls k).ty} (hX : ConstOrId X) (hA : ConstOrId A) :
    Written true fun x => Arg.app k (X x) ∈ₖ Arg.app (.cls k) (A x) := by
  cases hA with
  | const α => cases hX with
    | const c => exact .const nofun
    | id => exact written_el (.cls (.ind .ind)) α _ fun φ => .app1 φ
theorem written_holds {k l : Arg} {X : V (Arg.ind .ind).ty → V k.ty} {R : V (Arg.ind .ind).ty → V (Arg.rel k l).ty} {Y : V (Arg.ind .ind).ty → V l.ty} (hX : ConstOrId X) (hR : ConstOrId R)
    (hY : ConstOrId Y) : Written true fun x => symHolds (Arg.app k (X x)) (Arg.app (.rel k l) (R x)) (Arg.app l (Y x)) := by
  cases hR with
  | const r => cases hX with
    | const c => cases hY with
      | const d => exact .const nofun
      | id => exact written_el (.rel k (.ind .ind)) r _ fun φ => written_el k c (fun y χ => .app2 φ χ y) fun χ => .right φ χ
    | id => cases hY with
      | const d => exact written_el (.rel (.ind .ind) l) r _ fun φ => written_el l d (fun x χ => .app2 φ x χ) fun χ => .left φ χ
      | id => exact written_el (.rel (.ind .ind) (.ind .ind)) r _ fun φ => .both φ
theorem written_eq {k : Arg} {X Y : V (Arg.ind .ind).ty → V k.ty} (hX : ConstOrId X) (hY : ConstOrId Y) :
    Written true fun x => Arg.app k (X x) =ₖ Arg.app k (Y x) := by
  cases hX with
  | const c => cases hY with
    | const d => exact .const nofun
    | id => exact .all rfl fun φ => .or (.const nofun) (.app1 φ)
  | id => cases hY with
    | const d => exact .all rfl fun φ => .or (.neg (.app1 φ)) (.const nofun)
    | id => exact .all rfl fun φ => .or (.neg (.app1 φ)) (.app1 φ)
/-- Such a formula, as a function of an individual, is written with predicative letters, quantifiers included. -/
theorem KFrm.written : {Γ : Cx} → (A : KFrm V Γ) → {E : V (Arg.ind .ind).ty → KValues V Γ} → Follows E → Written true fun x => A.den (E x)
  | _, .mem _ x α, _, h => written_mem (h.term x) (h.term α)
  | _, .holds _ _ x R y, _, h => written_holds (h.term x) (h.term R) (h.term y)
  | _, .eq _ x y, _, h => written_eq (h.term x) (h.term y)
  | _, .neg A, _, h => .neg (A.written h)
  | _, .or A B, _, h => .or (A.written h) (B.written h)
  | _, .all _ _ A, _, h => .all rfl fun z => A.written (.cons z h)

/-! ## As a function of a class or a relation: only its members, or the terms between which it holds, matter -/
section Same
variable {S : Sys V} {k l m : Arg}
/-- the classes, or the relations, that two letters give are the same; of terms this is not asked, and it is put false -/
def SameThing : (k : Arg) → V k.ty → V k.ty → QF V
  | .ind _, _, _ => Fm
  | .cls k, α, β => Coext (Arg.app (.cls k) α) (Arg.app (.cls k) β)
  | .rel k l, r, t => Coext2 (Arg.app (.rel k l) r) (Arg.app (.rel k l) t)
theorem same_el : (k : Arg) → (x x' : V k.ty) → (f : V k.ty → QF V) → QThm S (imp (SameThing k x x') (iff (Arg.el k (Arg.app k x) f) (Arg.el k (Arg.app k x') f)))
  | .ind _, _, _, _ => QThm.mp not_false (QL.t2_21 _ _)
  | .cls k, _, _, f => qimpIffTransL (Arg.isCls k _ f) (qimpIffTransR (head1 _ _ _ _) (qiffSymm (Arg.isCls k _ f)))
  | .rel k l, _, _, f => qimpIffTransL (Arg.isRel k l _ f) (qimpIffTransR (head2 _ _ _ _) (qiffSymm (Arg.isRel k l _ f)))
where
  not_false : QThm S (.neg (Fm (V := V))) := byLogic% 2000
  head1 {σ τ : Ty} (a b : V τ → QF V) (c : V σ → V τ → QF V) (f : V σ → QF V) : QThm S (imp (.all fun z => iff (a z) (b z))
      (iff (ex fun φ => QF.and (.all fun z => iff (a z) (c φ z)) (f φ)) (ex fun φ => QF.and (.all fun z => iff (b z) (c φ z)) (f φ)))) := byLogic% 40000
  head2 {σ τ υ : Ty} (a b : V τ → V υ → QF V) (c : V σ → V τ → V υ → QF V) (f : V σ → QF V) : QThm S (imp (.all fun z => .all fun w => iff (a z w) (b z w))
      (iff (ex fun φ => QF.and (.all fun z => .all fun w => iff (a z w) (c φ z w)) (f φ)) (ex fun φ => QF.and (.all fun z => .all fun w => iff (b z w) (c φ z w)) (f φ)))) :=
    byLogic% 40000
theorem el_under (u : Arg) (X : Sym V u) {e : QF V} {f g : V u.ty → QF V} (h : ∀ c, QThm S (imp e (iff (f c) (g c)))) :
    QThm S (imp e (iff (Arg.el u X f) (Arg.el u X g))) := qsyl (q10_11_21 h) (el_congr u X f g)
theorem under_refl (e p : QF V) : QThm S (imp e (iff p p)) := QThm.mp (iff_refl' p) (QL.t2_02 _ _)
/-- how deep the classes and relations of a kind are nested: so no kind is that of its own classes, nor of a relation in which it stands -/
def nesting : Arg → Nat
  | .ind _ => 0
  | .cls k => nesting k + 1
  | .rel k l => nesting k + nesting l + 1
theorem cls_ne : Arg.cls k = k → False := fun e => Nat.succ_ne_self _ (congrArg nesting e)
theorem rel_ne_left : Arg.rel k l = k → False := fun e => Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (congrArg nesting e)
theorem rel_ne_right : Arg.rel k l = l → False := fun e => Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_left _ _)) (congrArg nesting e)
theorem ConstOrId.of_ne {X : V m.ty → V k.ty} (h : ConstOrId X) (ne : m = k → False) (P : (V m.ty → V k.ty) → Prop) (hc : ∀ c, P fun _ => c) : P X := by
  cases h with
  | const c => exact hc c
  | id => exact (ne rfl).elim
theorem same_mem {X : V m.ty → V k.ty} {A : V m.ty → V (Arg.cls k).ty} (hX : ConstOrId X) (hA : ConstOrId A) (x x' : V m.ty) :
    QThm S (imp (SameThing m x x') (iff (Arg.app k (X x) ∈ₖ Arg.app (.cls k) (A x)) (Arg.app k (X x') ∈ₖ Arg.app (.cls k) (A x')))) := by
  cases hA with
  | const α => cases hX with
    | const c => exact under_refl _ _
    | id => exact el_under (.cls _) _ fun φ => same_el _ x x' _
  | id => exact hX.of_ne cls_ne (fun X => QThm S (imp (SameThing (.cls k) x x') (iff (Arg.app k (X x) ∈ₖ Arg.app (.cls k) x) (Arg.app k (X x') ∈ₖ Arg.app (.cls k) x')))) fun _ =>
      same_el (.cls k) x x' _
theorem same_holds {X : V m.ty → V k.ty} {R : V m.ty → V (Arg.rel k l).ty} {Y : V m.ty → V l.ty} (hX : ConstOrId X) (hR : ConstOrId R) (hY : ConstOrId Y)
    (x x' : V m.ty) : QThm S (imp (SameThing m x x') (iff (symHolds (Arg.app k (X x)) (Arg.app (.rel k l) (R x)) (Arg.app l (Y x)))
      (symHolds (Arg.app k (X x')) (Arg.app (.rel k l) (R x')) (Arg.app l (Y x'))))) := by
  cases hR with
  | const r => cases hX with
    | const c => cases hY with
      | const d => exact under_refl _ _
      | id => exact el_under (.rel k _) _ fun φ => el_under k _ fun χ => same_el _ x x' _
    | id => cases hY with
      | const d => exact el_under (.rel _ l) _ fun φ => same_el _ x x' _
      | id => exact el_under (.rel _ _) _ fun φ => under_trans (same_el _ x x' _) (el_under _ _ fun χ => same_el _ x x' _)
  | id => exact hX.of_ne rel_ne_left (fun X => QThm S (imp (SameThing (.rel k l) x x') (iff (symHolds (Arg.app k (X x)) (Arg.app (.rel k l) x) (Arg.app l (Y x)))
        (symHolds (Arg.app k (X x')) (Arg.app (.rel k l) x') (Arg.app l (Y x')))))) fun c =>
      hY.of_ne rel_ne_right (fun Y => QThm S (imp (SameThing (.rel k l) x x') (iff (symHolds (Arg.app k c) (Arg.app (.rel k l) x) (Arg.app l (Y x)))
        (symHolds (Arg.app k c) (Arg.app (.rel k l) x') (Arg.app l (Y x')))))) fun _ => same_el (.rel k l) x x' _
where
  under_trans {e p q r : QF V} (h : QThm S (imp e (iff p q))) (h' : QThm S (imp e (iff q r))) : QThm S (imp e (iff p r)) :=
    QThm.mp (qandI h h') (log e p q r)
  log (e p q r : QF V) : QThm S (imp (QF.and (imp e (iff p q)) (imp e (iff q r))) (imp e (iff p r))) := byLogic% 20000
theorem same_eq {X Y : V m.ty → V k.ty} (hX : ConstOrId X) (hY : ConstOrId Y) (x x' : V m.ty) :
    QThm S (imp (SameThing m x x') (iff (Arg.app k (X x) =ₖ Arg.app k (Y x)) (Arg.app k (X x') =ₖ Arg.app k (Y x')))) := by
  cases hX with
  | const c => cases hY with
    | const d => exact under_refl _ _
    | id => exact el_under _ _ fun χ => same_el _ x x' _
  | id => cases hY with
    | const d => exact same_el _ x x' _
    | id => exact same_holds.under_trans (same_el _ x x' _) (el_under _ _ fun χ => same_el _ x x' _)
theorem KFrm.same : {Γ : Cx} → (A : KFrm V Γ) → {E : V m.ty → KValues V Γ} → Follows E → (x x' : V m.ty) →
    QThm S (imp (SameThing m x x') (QF.iff (A.den (E x)) (A.den (E x'))))
  | _, .mem _ X α, _, h, x, x' => same_mem (h.term X) (h.term α) x x'
  | _, .holds _ _ X R Y, _, h, x, x' => same_holds (h.term X) (h.term R) (h.term Y) x x'
  | _, .eq _ X Y, _, h, x, x' => same_eq (h.term X) (h.term Y) x x'
  | _, .neg A, _, h, x, x' => impIff_neg (A.same h x x')
  | _, .or A B, _, h, x, x' => impIff_or (A.same h x x') (B.same h x x')
  | _, .all _ _ A, _, h, x, x' => impIff_all fun z => A.same (.cons z h) x x'
/-- So the symbol in place of the letter changes nothing. -/
theorem el_of_same : (k : Arg) → (f : V k.ty → QF V) → (∀ x x', QThm S (imp (SameThing k x x') (iff (f x) (f x')))) → (x : V k.ty) →
    QThm S (iff (Arg.el k (Arg.app k x) f) (f x))
  | .ind _, _, _, _ => iff_refl' _
  | .cls k, f, h, x => qiffI (qsyl (qiffMp (Arg.isCls k _ f)) (back (SameThing (.cls k) x) f (h x))) (el_of_letter (.cls k) x f)
  | .rel k l, f, h, x => qiffI (qsyl (qiffMp (Arg.isRel k l _ f)) (back (SameThing (.rel k l) x) f (h x))) (el_of_letter (.rel k l) x f)
where
  back {τ : Ty} {p : QF V} (N f : V τ → QF V) (h : ∀ c, QThm S (imp (N c) (iff p (f c)))) : QThm S (imp (ex fun c => QF.and (N c) (f c)) p) :=
    QThm.mp (q10_11 fun c => QThm.mp (h c) (log _ _ _)) (qiffMp (q10_23 _ _))
  log (n p q : QF V) : QThm S (imp (imp n (iff p q)) (imp (QF.and n q) p)) := byLogic% 20000
end Same

/-! ## The system -/
/-- the functions of one argument, and of two, that these formulas define -/
inductive ByFrm1 : {a : Ty} → (V a → QF V) → Prop where
  | mk {k : Arg} (h : OfInd k) (A : KFrm V (.one k h)) : ByFrm1 (a := k.ty) fun x => A.den x
inductive ByFrm2 : {a b : Ty} → (V a → V b → QF V) → Prop where
  | mk {k l : Arg} (h : OfInd k) (h' : OfInd l) (A : KFrm V (.cons l h' (.one k h))) : ByFrm2 (a := k.ty) (b := l.ty) fun x y => A.den (y, x)
/-- The system that grants matrices and these formulas, with neither ✱12·1 nor ✱12·11. -/
abbrev sysFormulas : Sys V := Sys.predicative
  ⟨fun k ψ => k = 0 ∧ (Written false ψ ∨ ByFrm1 ψ), fun k ψ => k = 0 ∧ (Written2 false ψ ∨ ByFrm2 ψ)⟩
theorem matrices_formulas : Matrices (sysFormulas (V := V)) := ⟨rfl, fun _ h => ⟨rfl, .inl h⟩, fun _ h => ⟨rfl, .inl h⟩⟩
theorem krep_formulas : KRep (sysFormulas (V := V)) where
  one k h A := (given1_raw (.compr1 (S := sysFormulas) (k := 0) rfl _ (And.intro rfl (.inr (.mk h A))))).congr fun x =>
    qiffSymm (el_of_same k _ (A.same .one') x)
  two k l h h' A := (given2_raw (.compr2 (S := sysFormulas) (k := 0) rfl _ (And.intro rfl (.inr (.mk h h' A))))).congr fun x y =>
    qiffSymm (qiffTrans (el_congr' k _ fun u => el_of_same l _ (A.same (.cons' (.one u))) y) (el_of_same k _ (A.same (.cons y .one')) x))
/-- The five propositions hold in it. -/
theorem five_formulas : Five (sysFormulas (V := V)) := five_of_krep matrices_formulas krep_formulas

theorem ByFrm1.written {a : Ty} {ψ : V a → QF V} (h : ByFrm1 ψ) : (e : a = .ind) → Written true fun x : V .ind => ψ (e ▸ x) := by
  cases h with
  | @mk k h A => cases h with
    | ind => intro _; exact A.written .one'
    | cls _ => intro e; cases e
    | rel _ _ => intro e; cases e
theorem ByFrm2.left {a b : Ty} {ψ : V a → V b → QF V} (h : ByFrm2 ψ) : (e : a = .ind) → ∀ y, Written true fun x : V .ind => ψ (e ▸ x) y := by
  cases h with
  | @mk k l h h' A => cases h with
    | ind => intro _ y; exact A.written (.cons y .one')
    | cls _ => intro e; cases e
    | rel _ _ => intro e; cases e
theorem ByFrm2.right {a b : Ty} {ψ : V a → V b → QF V} (h : ByFrm2 ψ) : (e : b = .ind) → ∀ x, Written true fun y : V .ind => ψ x (e ▸ y) := by
  cases h with
  | @mk k l h h' A => cases h' with
    | ind => intro _ x; exact A.written (.cons' (.one x))
    | cls _ => intro e; cases e
    | rel _ _ => intro e; cases e
theorem writtenOnly_formulas : WrittenOnly (sysFormulas (V := V)) :=
  ⟨rfl, fun _ _ h => h.2.elim Written.weaken fun h => h.written rfl,
    fun _ _ _ h y => h.2.elim (fun h => (h.sections.1 y).weaken) fun h => h.left rfl y,
    fun _ _ _ h x => h.2.elim (fun h => (h.sections.2 x).weaken) fun h => h.right rfl x⟩
/-- **The five leave ✱12·1 open for a letter of the second order**: in this system they hold, and the axiom, for a letter g, is not a theorem. -/
theorem not_letter_five : (∀ V : Ty → Type, Matrices (sysFormulas (V := V)) ∧ Five (sysFormulas (V := V))) ∧
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)), Rep1 (sysFormulas (V := V)) fun x => .app1 g x :=
  ⟨fun _ => ⟨matrices_formulas, five_formulas⟩, not_12_1_letter (fun _ => sysFormulas) fun _ => writtenOnly_formulas⟩
end WithoutRed
end PM
