import PM.WithoutRed.MatrixCalculus
/-!
  Five propositions of PM, asserted for all types, and what they give back of ✱12·1 and ✱12·11, "predicative" meaning a matrix: the theorem.

  The statement, the formulas and what is not among them are in PM/WithoutRed/MatrixStatement.lean. The theorem is `krep_of_five`: in a system that grants matrices, if
  ✱32·11, ✱33·11, ✱33·111, ✱34·1 and ✱42·12 hold for individuals and all classes and relations built from them, then every formula
  in one place or two, made from x ∈ α, xRy and X = Y by ∼, ∨ and quantifiers over given things, defines a class or a relation that is given. Neither ✱12·1 nor
  ✱12·11 is used. PM/WithoutRed/MatrixConverse.lean has the converse (`krep_iff_five`), and that matrices alone do not give the five.

  The proof. A formula may have more places than two under its quantifiers, and the matrices that are granted have two at most. So the things in several places are put into one: a pair of
  t and x is a relation that holds between t and x only (`PairOf`, PM/WithoutRed/MatrixCalculus.lean), and x₁, x₂, x₃ are put into the pair of x₃ with the pair of x₂ with
  x₁ (`Codes t e`: t holds the things e). Then for each formula A there is a given class ψ of such relations with
    Codes t e . ⊃ : ψt . ≡ . A(e)                                                  (`rep_frm`)
  by induction on A. Nothing is said of a t that holds no things; so no class of those that do is needed, not even for ∼. For (x) . A(x, e): the class ψ of pairs
  gives a relation of t to x (`Given1.unpair`), and the class wanted is had from its domain. For xRy with all three in places: the pair of x and y is contained in R. In one place and
  in two, A itself is had from ψ in the same way.

  In method this is the class theorem of von Neumann, Bernays and Gödel, by which a few operations give every class defined by a formula that quantifies over sets only. That finitely many
  such propositions are enough is not ours either: Hailperin (1944), for Quine's NF, and with extensionality at every type for the simple theory of types (Holmes and Wilshaw, "New Foundations is consistent", 2.4);
  Holmes, for NFU, with converse, relative product, domain, unit classes, union and projections. Things put together in pairs are also in Tarski and Givant (1987). What is particular here is which printed propositions of PM do it, and that each asserts that something exists.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l : Arg}

/-! ## Several things in one -/
/-- the kind of the relation that holds things for the places Γ -/
def Cx.code : Cx → Arg
  | .one k _ => k
  | .cons k _ Γ => .rel Γ.code k
theorem Cx.ofInd : (Γ : Cx) → OfInd Γ.code
  | .one _ h => h
  | .cons _ h Γ => .rel Γ.ofInd h
instance {Γ : Cx} : OfInd Γ.code := Γ.ofInd
/-- t holds the things e: for one place it is the thing, for more the pair of a t' that holds the others with the last. -/
def Codes : (Γ : Cx) → V Γ.code.ty → KValues V Γ → QF V
  | .one _ _, t, e => SameCls t e
  | .cons k _ Γ, t, e => ex fun t' : V Γ.code.ty => QF.and (PairOf (k := Γ.code) (l := k) t t' e.1) (Codes Γ t' e.2)

theorem sameCls_right (hS : Matrices S) (h : Five S) [OfInd k] (w x y : V k.ty) : QThm S (imp (SameCls x y) (iff (SameCls w x) (SameCls w y))) :=
  ((given_same hS h).row hS h w).same x y
theorem snd_same (hS : Matrices S) (h : Five S) [OfInd k] [OfInd l] (p : V (Arg.rel k l).ty) (x : V k.ty) (y : V l.ty) (w : V l.ty) :
    QThm S (imp (PairOf p x y) (iff (Snd p w) (SameCls w y))) :=
  qcomp (QThm.mp (QThm.mp (sameCls_refl w) (fst_same.log (fun v => ex fun u => relL p u v) (fun v => SameCls v w) (fun v => SameCls v y) w)) (fst_same.post (pair_snd p x y)))
    (QThm.mp (qandI (pair_snd p x y) ((given_snd hS h).row hS h p |>.same w y)) (fst_same.swap _ _ _ _))
/-- From t in place of the pair and t' of its first member: what is shown for each t' is shown for `Codes`. -/
theorem of_codes {Γ : Cx} {hk : OfInd k} {t : V (Cx.cons k hk Γ).code.ty} {e : KValues V (.cons k hk Γ)} {p : QF V}
    (h : ∀ t' : V Γ.code.ty, QThm S (imp (QF.and (PairOf (k := Γ.code) (l := k) t t' e.1) (Codes Γ t' e.2)) p)) : QThm S (imp (Codes (.cons k hk Γ) t e) p) :=
  QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))
/-- For each place the relation of t to the thing that it holds there is given. -/
theorem proj (hS : Matrices S) (h : Five S) : {Γ : Cx} → (i : KPlace Γ j) → [OfInd j] → ∃ ρ : V Γ.code.ty → V j.ty → QF V, Given2 S ρ ∧
    ∀ t e w, QThm S (imp (Codes Γ t e) (iff (ρ t w) (SameCls w (i.get e))))
  | _, @KPlace.one _ hk, _ => ⟨fun t w => SameCls w t, (given_same hS h).conv hS, fun t e w => sameCls_right hS h w t e⟩
  | _, @KPlace.z _ hk Γ, _ => ⟨fun t w => Snd (k := Γ.code) t w, given_snd hS h, fun t e w => of_codes fun t' => qsyl (QL.t3_26 _ _) (snd_same hS h t t' e.1 w)⟩
  | _, @KPlace.s k hk Γ _ i, _ =>
    have ⟨ρ, hρ, c⟩ := proj hS h i
    ⟨fun t w => ex fun t' => QF.and (Fst (l := k) t t') (ρ t' w), (given_fst hS h).prod hS h hρ, fun t e w => of_codes fun t' =>
      qimpIffTrans (qsyl (QL.t3_26 _ _) (ex_sameCls (hρ.col h w) t' fun u => fst_same hS h t t' e.1 u)) (qsyl (QL.t3_27 _ _) (c t' e.2 w))⟩
/-- and so for a letter assigned -/
theorem proj_term (hS : Matrices S) (h : Five S) {Γ : Cx} (hj : OfInd j) : (u : KTerm V Γ j) → ∃ ρ : V Γ.code.ty → V j.ty → QF V, Given2 S ρ ∧
    ∀ t e w, QThm S (imp (Codes Γ t e) (iff (ρ t w) (SameCls w (u.get e))))
  | .place i => proj hS h i
  | .letter c => ⟨fun _ w => SameCls w c, ((given_same hS h).col h c).right hS, fun _ _ _ => imp_refl' _ _⟩

/-! ## The three kinds of elementary formula -/
/-- X = Y, for given things: for individuals by the classes to which they belong, for classes and relations by what they are true of -/
theorem given_eq (hS : Matrices S) (h : Five S) : (k : Arg) → [OfInd k] → Given2 S fun x y : V k.ty => Arg.app k x =ₖ Arg.app k y
  | .ind a, _ => (given_same (k := .ind a) hS h).congr fun x y => qiffI
      (qcompAll fun φ => qcomp (q10_1 (fun φ => imp (.app1 φ x) (.app1 φ y)) φ) (mono_rep_neg _ (rep1_matrix hS _ (.neg (.app1 φ))) x y))
      (q10_11_27 fun _ => QL.t3_26 _ _)
  | .cls k, hk =>
    have : OfInd k := match hk with | .cls h => h
    (given_colEq hS h ((given_mem hS).conv hS) ((given_mem hS).conv hS)).congr fun α _ => eq_letter_cls hS α _
  | .rel k l, hk =>
    have : OfInd k := match hk with | .rel h _ => h
    have : OfInd l := match hk with | .rel _ h => h
    ((given_sub hS h).and hS h ((given_sub hS h).conv hS)).congr fun r s => qiffTrans (eq_letter_rel hS r _) (both (fun x y => relL r x y) fun x y => relL s x y)
where
  qcompAll {τ : Ty} {e : QF V} {φ : V τ → QF V} (h : ∀ x, QThm S (imp e (φ x))) : QThm S (imp e (.all φ)) := q10_11_21 h
  both {σ τ : Ty} (f g : V σ → V τ → QF V) : QThm S (iff (.all fun x => .all fun y => iff (f x y) (g x y))
    (QF.and (.all fun x => .all fun y => imp (f x y) (g x y)) (.all fun x => .all fun y => imp (g x y) (f x y)))) := byLogic% 40000
/-- A given relation between two of the things that t holds. -/
theorem rep_two (hS : Matrices S) (h : Five S) {Γ : Cx} [OfInd k] [OfInd l] {σ : V k.ty → V l.ty → QF V} (hσ : Given2 S σ) (x : KTerm V Γ k) (y : KTerm V Γ l) :
    ∃ ψ : V Γ.code.ty → QF V, Given1 S ψ ∧ ∀ t e, QThm S (imp (Codes Γ t e) (iff (ψ t) (σ (x.get e) (y.get e)))) :=
  have ⟨p, hp, cp⟩ := proj_term hS h inferInstance x
  have ⟨q, hq, cq⟩ := proj_term hS h inferInstance y
  ⟨fun t => ex fun u => QF.and (p t u) (ex fun v => QF.and (q t v) (σ u v)), (hp.and hS h (hq.prod hS h (hσ.conv hS))).dom h, fun t e =>
    qimpIffTrans (ex_congr fun u => and_congr' (imp_refl' _ _) (ex_sameCls (hσ.row hS h u) (y.get e) (cq t e))) (ex_sameCls (hσ.col h (y.get e)) (x.get e) (cp t e))⟩
/-- xRy, with all three among the things that t holds: the pair of x and y is contained in R. -/
theorem rep_three (hS : Matrices S) (h : Five S) {Γ : Cx} [OfInd k] [OfInd l] (x : KTerm V Γ k) (r : KTerm V Γ (.rel k l)) (y : KTerm V Γ l) :
    ∃ ψ : V Γ.code.ty → QF V, Given1 S ψ ∧ ∀ t e, QThm S (imp (Codes Γ t e) (iff (ψ t) (relL (r.get e) (x.get e) (y.get e)))) :=
  have ⟨p, hp, cp⟩ := proj_term hS h inferInstance x
  have ⟨q, hq, cq⟩ := proj_term hS h inferInstance y
  have ⟨o, ho, co⟩ := proj_term hS h (j := .rel k l) inferInstance r
  let A (t : V Γ.code.ty) (z : V (Arg.rel k l).ty) : QF V := ex fun u => QF.and (p t u) (Fst z u)
  let B (t : V Γ.code.ty) (z : V (Arg.rel k l).ty) : QF V := ex fun v => QF.and (q t v) (Snd z v)
  let C (t : V Γ.code.ty) (z : V (Arg.rel k l).ty) : QF V := ex fun s => QF.and (o t s) (SubL z s)
  ⟨fun t => ex fun z => QF.and (QF.and (C t z) (A t z)) (B t z),
    (((ho.prod hS h ((given_sub hS h).conv hS)).and hS h (hp.prod hS h ((given_fst hS h).conv hS))).and hS h (hq.prod hS h ((given_snd hS h).conv hS))).dom h,
    fun t e => qimpIffTrans
      (ex_congr fun z => and_congr' (and_congr' (ex_sameCls ((given_sub hS h).row hS h z) (r.get e) (co t e)) (ex_sameCls ((given_fst hS h).row hS h z) (x.get e) (cp t e)))
        (ex_sameCls ((given_snd hS h).row hS h z) (y.get e) (cq t e)))
      (pair_pt hS h (x.get e) (y.get e) fun z => qsyl (QThm.mp (pair_sub hS h z (r.get e) (x.get e) (y.get e)) (QL.t2_02 _ _)) (QL.t2_08 _))⟩

/-! ## The induction -/
theorem rep_frm (hS : Matrices S) (h : Five S) : {Γ : Cx} → (A : KFrm V Γ) → ∃ ψ : V Γ.code.ty → QF V, Given1 S ψ ∧
    ∀ t e, QThm S (imp (Codes Γ t e) (iff (ψ t) (A.den e)))
  | _, @KFrm.mem _ _ k _hk x α =>
    have ⟨ψ, hψ, c⟩ := rep_two (k := .cls k) hS h (given_mem hS) α x
    ⟨ψ, hψ, fun t e => qimpIffTransR (c t e) (qiffSymm (mem_letters _ _))⟩
  | _, @KFrm.holds _ _ _ _ _hk _hl x r y =>
    have ⟨ψ, hψ, c⟩ := rep_three hS h x r y
    ⟨ψ, hψ, fun t e => qimpIffTransR (c t e) (qiffSymm (holds_letters _ _ _))⟩
  | _, @KFrm.eq _ _ k _hk x y => rep_two hS h (given_eq hS h k) x y
  | _, .neg A =>
    have ⟨ψ, hψ, c⟩ := rep_frm hS h A
    ⟨fun t => .neg (ψ t), hψ.not hS h, fun t e => impIff_neg (c t e)⟩
  | _, .or A B =>
    have ⟨ψ, hψ, c⟩ := rep_frm hS h A
    have ⟨χ, hχ, d⟩ := rep_frm hS h B
    ⟨fun t => .or (ψ t) (χ t), hψ.or hS hχ, fun t e => impIff_or (c t e) (d t e)⟩
  | Γ, .all k _hk A =>
    have ⟨ψ, hψ, c⟩ := rep_frm hS h A
    -- t' to x if the pair of t' and x does not belong to ψ
    ⟨fun t' => .neg (ex fun x : V k.ty => ex fun p : V (Arg.rel Γ.code k).ty => QF.and (QF.and (.neg (ψ p)) (Fst p t')) (Snd p x)),
      (((hψ.not hS h).unpair (k := Γ.code) (l := k) hS h).dom h).not hS h, fun t' e =>
        qimpIffTransR (impIff_neg (ex_congr fun x => pair_pt (k := Γ.code) (l := k) hS h (f := .neg (A.den (x, e))) t' x fun p => QThm.mp
          (qsyl (q10_24 (fun t' : V Γ.code.ty => QF.and (PairOf (k := Γ.code) (l := k) p t' x) (Codes Γ t' e)) t') (impIff_neg (c p (x, e)))) (turn _ _ _)))
          (dual fun x : V k.ty => A.den (x, e))⟩
where
  turn (p e q : QF V) : QThm S (imp (imp (QF.and p e) q) (imp e (imp p q))) := byLogic% 20000
  dual {τ : Ty} (φ : V τ → QF V) : QThm S (iff (.neg (ex fun x => .neg (φ x))) (.all φ)) := byLogic% 20000

/-! ## The theorem -/
/-- **What five propositions give back of ✱12·1 and ✱12·11**: if ✱32·11, ✱33·11, ✱33·111, ✱34·1 and ✱42·12 hold for individuals and all classes and relations built
    from them, every formula made from x ∈ α, xRy and X = Y, in one place or two, defines a class or a relation that is given. Matrices are granted as predicative functions, and
    neither ✱12·1 nor ✱12·11 is assumed. -/
theorem krep_of_five (hS : Matrices S) (h : Five S) : KRep S where
  one _ _hk A :=
    have ⟨_ψ, hψ, c⟩ := rep_frm hS h A
    hψ.congr fun x => qiffSymm (QThm.mp (sameCls_refl x) (c x x))
  two k l _hk _hl A :=
    have ⟨_ψ, hψ, c⟩ := rep_frm hS h A
    (hψ.unpair (k := k) (l := l) hS h).congr fun x y => qiffSymm (QThm.mp T_thm (pair_pt (k := k) (l := l) hS h (e := T) (f := A.den (y, x)) x y fun p =>
      QThm.mp (qsyl (qsyl (QThm.mp (sameCls_refl x) (add_ _ _)) (q10_24 (fun x' : V k.ty => QF.and (PairOf (k := k) (l := l) p x' y) (SameCls x' x)) x)) (c p (y, x))) (QL.t2_02 _ _)))
where
  add_ (p q : QF V) : QThm S (imp q (imp p (QF.and p q))) := byLogic% 2000
/-- So for these functions, where the arguments are individuals: the printed form of ✱12·1 and ✱12·11. -/
theorem individuals_of_five (hS : Matrices S) (h : Five S) : (∀ A : KFrm V (.one (.ind .ind) .ind), Rep1 S fun x : V .ind => A.den x) ∧
    ∀ A : KFrm V (.cons (.ind .ind) .ind (.one (.ind .ind) .ind)), Rep2 S fun x y : V .ind => A.den (y, x) := (krep_of_five hS h).ind
end WithoutRed
end PM
