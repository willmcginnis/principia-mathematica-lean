import PM.WithoutRed.OneStep.Written
/-!
  R∗, R_st, R_ts, Pot‘R, Potid‘R and R_po from two relative products, `LAt a` and `LAt (Rl a)` (PM/WithoutRed/OneStep/Statement.lean).

  R is a predicative relation between members of a type a, and every μ is a predicative class: these are ✱90 and ✱91 for predicative
  letters. For individuals the two suppositions are `LU` and `LB`.

  1. `LAt a` gives R∗ (`star_given`). x does not reach y just when some relation D has the x with xDx closed under R, x among them and y
     not: one product, and no identity in it. With it induction by R∗ holds for every property that is given, and by
     PM/WithoutRed/OneStep/Written.lean for every property written there (`induction_fm`).
  2. ✱91·01 and ✱91·02 are ✱90·01 at (R|) and `(|R)`, relations between relations. These are given by the third reading, so 1 at the type
     `Rl a` gives R_st and R_ts, from `LAt (Rl a)` (`st_given`, `ts_given`).
  3. Pot‘R and Potid‘R are sections of R_ts (✱91·03·04). `pot_iff` is ✱91·13 as an equivalence between bodies, `pot_given` and
     `potid_given` say that they are given.
  4. R_po, the sum of the powers (✱91·05), is `(∃S) . S ∈ Pot‘R . xSy`. Pot‘R being given, this binds a relation and applies an assigned
     class of relations: `LAt a` gives it (`po_given`). It is R∗ | R (`po_iff`, the first equation of ✱91·52 for the bodies).

  What is written `ancOf N`, `pot R`, `potid R`, `po R` are the functions that define R∗, Pot‘R, Potid‘R and R_po, with the classes and
  relations that ✱20·01 and ✱21·01 would put before them left out. That a hat with such a body can be used needs that the body is
  given, and that is what is proved. The propositions of ✱90 and ✱91 themselves are not stated here.
-/
namespace PM
namespace WithoutRed
open QF
section defs
variable {V : Ty → Type} {a : Ty}
/-- R∗ by ✱90·01 and ✱90·111 for a relation given by its body N; `anc 0 R` for `xRy`. -/
abbrev ancOf (N : V a → V a → QF V) (x y : V a) : QF V :=
  QF.and (ex fun u => .or (N x u) (N u x))
    (.all (τ := Ty.pred1 a) fun μ => imp (QF.and (.all fun z => .all fun w => imp (QF.and (.app1 μ z) (N z w)) (.app1 μ w)) (.app1 μ x)) (.app1 μ y))
/-- `(∃z) . xSz . zRy`, the body of S | R -/
abbrev thenR (S R : V (Rl a)) (x y : V a) : QF V := ex fun z => QF.and (.app2 S x z) (.app2 R z y)
/-- `T (|R) S`, that is `T = S | R` (✱38·02): T has the values of S | R. -/
abbrev byRight (R T S : V (Rl a)) : QF V := fiff2 (fun x y => .app2 T x y) (thenR S R)
/-- `T (R|) S`, that is `T = R | S` -/
abbrev byLeft (R T S : V (Rl a)) : QF V := fiff2 (fun x y => .app2 T x y) (thenR R S)
/-- κ has S | R whenever it has S. -/
abbrev PowClosed (R : V (Rl a)) (κ : V (Rl a) → QF V) : QF V := .all fun S => .all fun T => imp (QF.and (κ S) (byRight R T S)) (κ T)
/-- P ∈ Pot‘R as ✱91·13 has it: `S ∈ μ . ⊃_S . S | R ∈ μ : R ∈ μ : ⊃_μ . P ∈ μ` -/
abbrev pot (R P : V (Rl a)) : QF V :=
  .all (τ := Ty.pred1 (Rl a)) fun κ => imp (QF.and (PowClosed R fun S => .app1 κ S) (.app1 κ R)) (.app1 κ P)
/-- E is I↾C‘R: `xEy . ≡ . x = y . y ∈ C‘R` (✱35·02, ✱50·01). Here I is put as x = y itself, whether or not a predicative function gives
    x = y. By the letter of ✱50·01 and ✱21·01 xIy holds only if one does: that is `isId'` (PM/WithoutRed/OneStep/Similar.lean). -/
abbrev isId (R E : V (Rl a)) : QF V := fiff2 (fun x y => .app2 E x y) fun x y => QF.and (ident x y) (fld R y)
/-- P ∈ Potid‘R, that is P R_ts (I↾C‘R) (✱91·04), with x = y for I, and I↾C‘R eliminated as a description is: some E is I↾C‘R and P R_ts E.
    If identity is not given, there may be no such E, and then nothing is in Potid‘R. By the letter I↾C‘R is then the empty relation: that is
    `potid'`. If identity is given, and so over `LAt a`, the two agree (`potid_iff`, `potid_lAt`, PM/WithoutRed/OneStep/Similar.lean). -/
abbrev potid (R P : V (Rl a)) : QF V := ex fun E => QF.and (isId R E) (ancOf (byRight R) P E)
/-- xR_po y (✱91·05): `(∃S) . S ∈ Pot‘R . xSy` -/
abbrev po (R : V (Rl a)) (x y : V a) : QF V := ex fun S => QF.and (pot R S) (.app2 S x y)
end defs

section
variable {V : Ty → Type}
abbrev Fml.imp {a : Ty} {Γ : List Kd} (A B : Fml V a Γ) : Fml V a Γ := .or (.neg A) B
abbrev Fml.and {a : Ty} {Γ : List Kd} (A B : Fml V a Γ) : Fml V a Γ := .neg (.or (.neg A) (.neg B))
abbrev Fml.ex {a : Ty} {Γ : List Kd} (κ : Kd) (A : Fml V a (κ :: Γ)) : Fml V a Γ := .neg (.all κ (.neg A))
end
variable {V : Ty → Type} {S : Sys V} {a : Ty}

/-! ## Types and orders -/
theorem brings_rl : brings (Rl a) a = true := by
  show (decide (Rl a = a) || (brings a a || brings a a)) = true
  rw [brings_self]; cases decide (Rl a = a) <;> rfl
/-- What a function of members of a may have as apparent variable, -/
theorem at_a : (Apparent.presupposed.at_ a a || Apparent.presupposed.at_ a a) = true := by rw [at_self]; rfl
/-- and a function of relations. -/
theorem atR_a : Apparent.presupposed.at_ (Rl a) a = true := by
  show (isInd a || brings (Rl a) a) = true
  rw [brings_rl]; cases isInd a <;> rfl
theorem atR_a' : (Apparent.presupposed.at_ (Rl a) a || Apparent.presupposed.at_ (Rl a) a) = true := by rw [atR_a]; rfl
theorem o1 : (Rl a).ord ≤ max a.ord a.ord + 1 := Nat.le_refl _
theorem o2 : (Rl a).ord ≤ (Rl a).ord + 1 := Nat.le_succ _
theorem o3 : (Rl a).ord ≤ max (Rl a).ord (Rl a).ord + 1 := Nat.le_succ_of_le (le_max_left' _ _)

/-! ## What needs no comprehension -/
/-- R∗ of a relation given by its body: with N ≡ n!, both have the same R∗. -/
theorem ancOf_iff {Γ : List (QF V)} {N : V a → V a → QF V} {n : V (Rl a)} (h : Under S Γ (fiff2 N fun x y => .app2 n x y)) (x y : V a) :
    Under S Γ (iff (ancOf N x y) (anc 0 n x y)) :=
  .iff (fun e => .and (e.left.take fun u f => .ex u (f.ofOr (fun f => .inl (((h.up.at_ x).at_ u).to f)) fun f => .inr (((h.up.at_ u).at_ x).to f)))
      (.all fun μ => .lam fun c => (e.up.right.at_ μ).mp (.and (.all fun z => .all fun w => .lam fun f =>
        ((c.up.left.at_ z).at_ w).mp (.and f.left (((h.up.at_ z).at_ w).to f.right))) c.right)))
    fun e => .and (e.left.take fun u f => .ex u (f.ofOr (fun f => .inl (((h.up.at_ x).at_ u).back f)) fun f => .inr (((h.up.at_ u).at_ x).back f)))
      (.all fun μ => .lam fun c => (e.up.right.at_ μ).mp (.and (.all fun z => .all fun w => .lam fun f =>
        ((c.up.left.at_ z).at_ w).mp (.and f.left (((h.up.at_ z).at_ w).back f.right))) c.right))
/-- ✱90·112 for a property that is given, -/
theorem induction_given (R : V (Rl a)) (ψ : V a → QF V) (h : QThm S (imp (LAt a) (ex fun f : V (Ty.pred1 a) => fiff ψ fun x => .app1 f x)))
    (x y : V a) :
    QThm S (imp (LAt a) (imp (anc 0 R x y) (Here R ψ x y))) := qsyl h (anc_rep_imp 0 R x y ψ)
theorem pot_self (R : V (Rl a)) : QThm S (pot R R) := Under.thm (.all fun _ => .lam fun c => c.right)
/-- `P ∈ Pot‘R . ⊃ . P | R ∈ Pot‘R` (✱91·282) -/
theorem pot_step (R P T : V (Rl a)) : QThm S (imp (pot R P) (imp (byRight R T P) (pot R T))) :=
  Under.two fun p t => .all fun κ => .lam fun c => ((c.left.at_ P).at_ T).mp (.and ((p.up.at_ κ).mp c) t.up)

section
variable (hS : Presupposes .presupposed S)
include hS

/-! ## 1. R∗ -/
/-- R∗ is given, by one product: `⊢ : LAt a . ⊃ : (∃r) : xR∗y . ≡ₓ,ᵧ . r!(x, y)`. -/
theorem star_given (R : V (Rl a)) : QThm S (imp (LAt a) (red2At (anc 0 R))) :=
  have o : (Ty.fn2 a a 0).ord ≤ a.ord + 1 + 1 := Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a))
  have hP := rep_mix hS (.and (.all a (.all a (.imp (.and (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place (.s .z)))
      (.app2 (.var R) (.place (.s .z)) (.place .z)))
    (.app2 (.place (.s (.s (.s .z)))) (.place .z) (.place .z))))) (.app2 (.place (.s .z)) (.place .z) (.place .z)))
    ⟨⟨mixP_a, mixP_a, ⟨⟨o, .inr rfl⟩, ⟨o, .inr rfl⟩⟩, ⟨o, .inr rfl⟩⟩, ⟨o, .inr rfl⟩⟩
  have hQ := rep_mix' (a := a) hS (.neg (.app2 (.place .z) (.place (.s .z)) (.place (.s .z)))) ⟨o, .inr rfl⟩
  have hF (r : V (Rl a)) := rep2_within hS (fun x y => QF.and (fld R x) (.neg (.app2 r x y)))
    ⟨.and (.ex a (.or (.app2 (.var R) (.place (.s .z)) (.place .z)) (.app2 (.var R) (.place .z) (.place (.s .z)))))
        (.neg (.app2 (.var r) (.place .z) (.place (.s .z)))),
      ⟨⟨at_a, ⟨o1, .inr rfl⟩, ⟨o1, .inr rfl⟩⟩, ⟨o1, .inr rfl⟩⟩, rfl⟩
  Under.one fun l => (Under.mp (.lift (product hP hQ)) l).take fun r h => (Under.lift (hF r)).take fun s k =>
    .ex s (.all fun x => .all fun y => .trans (.iff
      (fun e => .and e.left (.no fun c => (((h.up.at_ x).at_ y).back c).take fun D d => (Under.lift (diag hS D)).take fun μ m =>
        .absurd ((m.at_ y).back (.mp (e.up.right.at_ μ) (.and (.all fun z => .all fun w => .lam fun f =>
            (m.up.at_ w).to ((((d.up.left.left).at_ z).at_ w).mp (.and ((m.up.at_ z).back f.left) f.right)))
          ((m.at_ x).to d.up.left.right)))) d.up.right))
      fun e => .and e.left (.all fun μ => .lam fun c => .raa fun n => (Under.lift (square hS μ)).take fun D d =>
        .absurd (((h.up.at_ x).at_ y).to (.ex D (.and (.and (.all fun z => .all fun w => .lam fun f =>
            (d.up.at_ w).to (((c.up.left.at_ z).at_ w).mp (.and ((d.up.at_ z).back f.left) f.right)))
                ((d.at_ x).to c.up.right))
          (.no fun g => .absurd ((d.up.at_ y).back g) n.up)))) e.up.right))
      ((k.at_ x).at_ y))
theorem ancOf_given {N : V a → V a → QF V} (h : Rep2 S N) : QThm S (imp (LAt a) (red2At (ancOf N))) :=
  Under.one fun l => (Under.lift h).take fun n k => (Under.mp (.lift (star_given hS n)) l.up).take fun r f =>
    .ex r (.all fun x => .all fun y => (ancOf_iff k.up x y).trans ((f.at_ x).at_ y))
/-- so for every property of `Fml`: with apparent variables for members of a, classes and relations, and assigned functions of order a.ord + 2 at
    most. -/
theorem induction_fm (R : V (Rl a)) (A : Fml V a [.el]) (x y : V a) : QThm S
    (imp (LAt a) (imp (anc 0 R x y) (Here R (fun z => A.den (z, ())) x y))) :=
  induction_given R _ (fm_one hS A) x y

/-! ## 2. R_st and R_ts -/
/-- `(|R)` and `(R|)` are given by the third reading. -/
theorem byRight_given (R : V (Rl a)) : Rep2 S (byRight R) := rep2_within hS _
  ⟨.all a (.all a (.iff (.app2 (.place (.s (.s .z))) (.place (.s .z)) (.place .z))
    (.ex a (.and (.app2 (.place (.s (.s (.s (.s .z))))) (.place (.s (.s .z))) (.place .z)) (.app2 (.var R) (.place .z) (.place (.s .z))))))),
    ⟨atR_a', atR_a', ⟨⟨o3, .inr rfl⟩, atR_a', ⟨o3, .inr rfl⟩, ⟨o3, .inr rfl⟩⟩, ⟨atR_a', ⟨o3, .inr rfl⟩, ⟨o3, .inr rfl⟩⟩, ⟨o3, .inr rfl⟩⟩, rfl⟩
theorem byLeft_given (R : V (Rl a)) : Rep2 S (byLeft R) := rep2_within hS _
  ⟨.all a (.all a (.iff (.app2 (.place (.s (.s .z))) (.place (.s .z)) (.place .z))
    (.ex a (.and (.app2 (.var R) (.place (.s (.s .z))) (.place .z)) (.app2 (.place (.s (.s (.s (.s .z))))) (.place .z) (.place (.s .z))))))),
    ⟨atR_a', atR_a', ⟨⟨o3, .inr rfl⟩, atR_a', ⟨o3, .inr rfl⟩, ⟨o3, .inr rfl⟩⟩, ⟨atR_a', ⟨o3, .inr rfl⟩, ⟨o3, .inr rfl⟩⟩, ⟨o3, .inr rfl⟩⟩, rfl⟩
/-- R_ts = `(|R)∗` (✱91·02) is given, `LAt (Rl a)` being supposed; -/
theorem ts_given (R : V (Rl a)) : QThm S (imp (LAt (Rl a)) (red2At (ancOf (byRight R)))) := ancOf_given hS (byRight_given hS R)
/-- and R_st = `(R|)∗` (✱91·01). -/
theorem st_given (R : V (Rl a)) : QThm S (imp (LAt (Rl a)) (red2At (ancOf (byLeft R)))) := ancOf_given hS (byLeft_given hS R)

/-! ## 3. Pot‘R and Potid‘R -/
/-- S | R is given. -/
theorem thenR_given (P R : V (Rl a)) : QThm S (ex fun T => byRight R T P) :=
  Under.thm ((Under.lift (rep2_within hS (thenR P R)
    ⟨.ex a (.and (.app2 (.var P) (.place (.s .z)) (.place .z)) (.app2 (.var R) (.place .z) (.place (.s (.s .z))))),
        ⟨at_a, ⟨o1, .inr rfl⟩, ⟨o1, .inr rfl⟩⟩, rfl⟩)).take
      fun T t => .ex T (.all fun x => .all fun y => ((t.at_ x).at_ y).symm))
/-- ✱91·13 and the definition ✱91·03: P R_ts E just when P is in every class of relations that has E and is closed under S ↦ S | R. -/
theorem ts_iff (R P E : V (Rl a)) : QThm S (iff (ancOf (byRight R) P E)
    (.all (τ := Ty.pred1 (Rl a)) fun κ => imp (QF.and (PowClosed R fun S => .app1 κ S) (.app1 κ E)) (.app1 κ P))) :=
  have cp (κ : V (Ty.pred1 (Rl a))) : Rep1 S fun x => .neg (.app1 κ x) := rep1_built hS.low _ (.neg (.app1 κ))
  Under.thm (.iff
    (fun e => .all fun κ => .lam fun c => .raa fun n => (Under.lift (cp κ)).take fun ν h =>
      .absurd c.up.right ((h.at_ E).back ((e.up.right.at_ ν).mp (.and (.all fun z => .all fun w => .lam fun f =>
        (h.up.at_ w).to (.no fun g => .absurd (((c.up.left.at_ w).at_ z).mp (.and g f.up.right)) ((h.up.at_ z).back f.up.left)))
        ((h.at_ P).to n.up)))))
    fun e => .and ((Under.lift (thenR_given hS P R)).take fun T t => .ex T (.inr t))
        (.all fun κ => .lam fun c => .raa fun n => (Under.lift (cp κ)).take fun ν h =>
      .absurd c.up.right ((h.at_ P).back ((e.up.at_ ν).mp (.and (.all fun z => .all fun w => .lam fun f =>
        (h.up.at_ w).to (.no fun g => .absurd (((c.up.left.at_ w).at_ z).mp (.and g f.up.right)) ((h.up.at_ z).back f.up.left)))
        ((h.at_ E).to n.up))))))
theorem pot_iff (R P : V (Rl a)) : QThm S (iff (ancOf (byRight R) P R) (pot R P)) := ts_iff hS R P R
/-- Pot‘R is given: `⊢ : LAt (Rl a) . ⊃ : (∃κ) : P ∈ Pot‘R . ≡_P . κ!P`. -/
theorem pot_given (R : V (Rl a)) : QThm S (imp (LAt (Rl a)) (ex fun κ : V (Ty.pred1 (Rl a)) => fiff (pot R) fun P => .app1 κ P)) :=
  Under.one fun l => (Under.mp (.lift (ts_given hS R)) l).take fun r h => (Under.lift (rep1_built hS.low _ (.left r R (Nat.le_refl _)))).take fun
      κ k =>
    .ex κ (.all fun P => .trans (.trans (.symm (.lift (pot_iff hS R P))) ((h.up.at_ P).at_ R)) (k.at_ P))
/-- I↾C‘R is given by `LAt a`. -/
theorem id_given (R : V (Rl a)) : QThm S (imp (LAt a) (ex fun E => isId R E)) :=
  have hE (i : V (Rl a)) := rep2_within hS (fun x y => QF.and (.app2 i x y) (fld R y))
    ⟨.and (.app2 (.var i) (.place .z) (.place (.s .z))) (.ex a (.or (.app2 (.var R) (.place (.s (.s .z))) (.place .z))
        (.app2 (.var R) (.place .z) (.place (.s (.s .z)))))),
      ⟨⟨o1, .inr rfl⟩, ⟨at_a, ⟨o1, .inr rfl⟩, ⟨o1, .inr rfl⟩⟩⟩, rfl⟩
  Under.one fun l => (Under.mp (.lift (ident_given hS)) l).take fun i h => (Under.lift (hE i)).take fun E k => .ex E (.all fun x => .all fun y =>
    .iff (fun e => .and (((h.up.at_ x).at_ y).back (((k.up.at_ x).at_ y).back e).left) (((k.up.at_ x).at_ y).back e).right)
      fun e => ((k.up.at_ x).at_ y).to (.and (((h.up.at_ x).at_ y).to e.left) e.right))
/-- Potid‘R is given, if identity is and the second product is supposed. -/
theorem potid_of (R : V (Rl a)) :
    QThm S (imp (red2At (a := a) ident) (imp (LAt (Rl a)) (ex fun κ : V (Ty.pred1 (Rl a)) => fiff (potid R) fun P => .app1 κ P))) :=
  have hK (r : V (Rl (Rl a))) (i : V (Rl a)) := rep1_within hS (fun P => ex fun E => QF.and
      (fiff2 (fun x y => .app2 E x y) fun x y => QF.and (.app2 i x y) (fld R y)) (.app2 r P E))
    ⟨.ex (Rl a) (.and (.all a (.all a (.iff (.app2 (.place (.s (.s .z))) (.place (.s .z)) (.place .z))
        (.and (.app2 (.var i) (.place (.s .z)) (.place .z)) (.ex a (.or (.app2 (.var R) (.place (.s .z)) (.place .z))
            (.app2 (.var R) (.place .z) (.place (.s .z)))))))))
      (.app2 (.var r) (.place (.s .z)) (.place .z))),
      have g : Frm.Ok (V := V) (Apparent.presupposed.at_ (Rl a)) (Rl a).ord (Γ := [a, a, Rl a, Rl a])
        (.and (.app2 (.var i) (.place (.s .z)) (.place .z)) (.ex a (.or (.app2 (.var R) (.place (.s .z)) (.place .z))
            (.app2 (.var R) (.place .z) (.place (.s .z)))))) :=
          ⟨⟨o2, .inr rfl⟩, ⟨atR_a, ⟨o2, .inr rfl⟩, ⟨o2, .inr rfl⟩⟩⟩
      ⟨at_self _, ⟨atR_a, atR_a, ⟨⟨o2, .inr rfl⟩, g⟩, ⟨g, ⟨o2, .inr rfl⟩⟩⟩, ⟨Nat.le_of_eq (rl_ord _), .inr rfl⟩⟩, rfl⟩
  Under.two fun l m => l.take fun i h => (Under.mp (.lift (ts_given hS R)) m.up).take fun r k =>
    (Under.lift (hK r i)).take fun κ t => .ex κ (.all fun P => .trans (.iff
      (fun e => e.take fun E e => .ex E (.and (.all fun x => .all fun y => ((e.left.at_ x).at_ y).trans (.iff
          (fun f => .and (((h.up.at_ x).at_ y).to f.left) f.right) fun f => .and (((h.up.at_ x).at_ y).back f.left) f.right))
              (((k.up.at_ P).at_ E).to e.right)))
      fun e => e.take fun E e => .ex E (.and (.all fun x => .all fun y => ((e.left.at_ x).at_ y).trans (.iff
          (fun f => .and (((h.up.at_ x).at_ y).back f.left) f.right) fun f => .and (((h.up.at_ x).at_ y).to f.left) f.right))
              (((k.up.at_ P).at_ E).back e.right)))
      (t.at_ P))
/-- Potid‘R is given, both products being supposed. -/
theorem potid_given (R : V (Rl a)) :
    QThm S (imp (LAt a) (imp (LAt (Rl a)) (ex fun κ : V (Ty.pred1 (Rl a)) => fiff (potid R) fun P => .app1 κ P))) := qsyl (ident_given hS)
        (potid_of hS R)

/-! ## 4. The sum of the powers -/
/-- R_po is given: `⊢ : LAt a . LAt (Rl a) . ⊃ : (∃s) : xR_po y . ≡ₓ,ᵧ . s!(x, y)`. -/
theorem po_given (R : V (Rl a)) : QThm S (imp (LAt a) (imp (LAt (Rl a)) (red2At (po R)))) :=
  have oK : (Ty.fn1 (Rl a) 0).ord ≤ a.ord + 2 := Nat.le_of_eq (congrArg (· + 1) (rl_ord a))
  have h (κ : V (Ty.pred1 (Rl a))) := fm_two hS (.ex .rel (.and (.app1 κ (.rel .z) oK (.inr rfl)) (.rl .z (.el (.s .z)) (.el (.s (.s .z))))))
  Under.two fun l m => (Under.mp (.lift (pot_given hS R)) m).take fun κ k => (Under.mp (.lift (h κ)) l.up).take fun s f =>
    .ex s (.all fun x => .all fun y => .trans (.iff
      (fun e => e.take fun P e => .ex P (.and ((k.up.at_ P).to e.left) e.right))
      fun e => e.take fun P e => .ex P (.and ((k.up.at_ P).back e.left) e.right)) ((f.at_ x).at_ y))
/-- R_po = R∗ | R, the first equation of ✱91·52, for the bodies, if R∗ and R_po are given. -/
theorem po_iff_of (R : V (Rl a)) :
    QThm S (imp (red2At (anc 0 R)) (imp (red2At (po R)) (.all fun x => .all fun y => iff (po R x y)
        (ex fun z => QF.and (anc 0 R x z) (.app2 R z y))))) :=
  have hK (r : V (Rl a)) := rep1_within hS (fun P : V (Rl a) => .all fun x : V a => .all fun y => imp (.app2 P x y) (thenR r R x y))
    ⟨.all a (.all a (.imp (.app2 (.place (.s (.s .z))) (.place (.s .z)) (.place .z))
        (.ex a (.and (.app2 (.var r) (.place (.s (.s .z))) (.place .z)) (.app2 (.var R) (.place .z) (.place (.s .z))))))),
      ⟨atR_a, atR_a, ⟨o2, .inr rfl⟩, ⟨atR_a, ⟨o2, .inr rfl⟩, ⟨o2, .inr rfl⟩⟩⟩, rfl⟩
  have o1' : (Rl a).ord ≤ a.ord + 1 := Nat.le_of_eq (rl_ord a)
  have hD (s : V (Rl a)) (x : V a) := rep1_within hS (fun z => .all fun y => imp (.app2 R z y) (.app2 s x y))
    ⟨.all a (.imp (.app2 (.var R) (.place (.s .z)) (.place .z)) (.app2 (.var s) (.var x) (.place .z))),
        ⟨at_self a, ⟨o1', .inr rfl⟩, ⟨o1', .inr rfl⟩⟩, rfl⟩
  Under.two fun l m => l.take fun r k => m.up.take fun s t =>
    .all fun x => .all fun y => .iff
      (fun e => e.take fun P e => (Under.lift (hK r)).take fun κ q =>
        have c : Under S _ (.app1 κ P) := (e.up.left.at_ κ).mp (.and
          (.all fun P => .all fun T => .lam fun f => (q.up.at_ T).to (.all fun x => .all fun y => .lam fun g =>
            (((f.up.right.at_ x).at_ y).to g).take fun z g => ((((((q.up.at_ P).back f.up.left).at_ x).at_ z).mp g.left)).take fun w v =>
              .ex z (.and (((k.up.at_ x).at_ z).to (.mp (.lift (anc_step 0 R x w z)) (.and (((k.up.at_ x).at_ w).back v.left) v.right))) g.up.right)))
          ((q.at_ R).to (.all fun x => .all fun y => .lam fun g => .ex x
              (.and (((k.up.at_ x).at_ x).to (.mp (.lift (anc_self 0 R x)) (.ex y (.inl g)))) g))))
        ((((((q.at_ P).back c).at_ x).at_ y).mp e.up.right)).take fun z g => .ex z (.and (((k.up.at_ x).at_ z).back g.left) g.right))
      fun e => e.take fun z e => (Under.lift (hD s x)).take fun μ q =>
        have c : Under S _ (.app1 μ z) := (e.up.left.right.at_ μ).mp (.and
          (.all fun u => .all fun w => .lam fun f => (q.up.at_ w).to (.all fun y => .lam fun g =>
            (((t.up.at_ x).at_ w).back ((((q.up.at_ u).back f.up.left).at_ w).mp f.up.right)).take fun P p =>
                (Under.lift (thenR_given hS P R)).take fun T h =>
              ((t.up.at_ x).at_ y).to (.ex T (.and (.mp (.mp (.lift (pot_step R P T)) p.up.left) h)
                  (((h.at_ x).at_ y).back (.ex w (.and p.up.right g.up)))))))
          ((q.at_ x).to (.all fun y => .lam fun g => ((t.up.at_ x).at_ y).to (.ex R (.and (.lift (pot_self R)) g)))))
        ((t.up.at_ x).at_ y).back ((((q.at_ z).back c).at_ y).mp e.up.right)
/-- The same, both products being supposed. -/
theorem po_iff (R : V (Rl a)) :
    QThm S (imp (LAt a) (imp (LAt (Rl a)) (.all fun x => .all fun y => iff (po R x y) (ex fun z => QF.and (anc 0 R x z) (.app2 R z y))))) :=
  Under.two fun l m => .mp (.mp (.lift (po_iff_of hS R)) (.mp (.lift (star_given hS R)) l)) (.mp (.mp (.lift (po_given hS R)) l) m)
end
end WithoutRed
end PM
