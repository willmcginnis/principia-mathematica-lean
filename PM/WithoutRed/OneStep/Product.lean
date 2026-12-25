import PM.WithoutRed.OneStep.Statement
import PM.WithoutRed.FormulaSigns
/-!
  What follows from the relative products `LAt a` of PM/WithoutRed/OneStep/Statement.lean: identity, and every function of one or two
  members of a that is written with members of a, classes of them and relations between them.

  1. `x = y` is given (`ident_given`). Some relation S holds between x and itself and not between y and itself, just when some class
     contains x and not y. That is one product, with P!(x, S) for xSx and Q!(S, y) for ∼(ySy); `x = y` is its negation (✱13·01).
  2. A function ψx is given if `xDx . ≡ . ψx` is granted as a function of x and D (`one_given`). At y = x ψx is the product of that with yDy:
     if ψx, then x has to itself the relation D of identity, and that relation is the one asked for. No argument is idle in this.
  3. A function ψ(x, y) is given if besides `(t) : tDt . ⊃ . ψ(x, t)` is granted as a function of x and D (`two_given`). ψ(x, y) holds just when
     y belongs to a class contained in ŷψ(x, y): such a class is ι‘y, which is given by 1, and that ψ(x, ·) passes from y to what is identical
     with y is 2. This is one product too, a class being taken as the x with xDx.

  `Fml V a` is the syntax for which this gives a theorem about all formulas (`fm_one`, `fm_two`, PM/WithoutRed/OneStep/Written.lean). Its apparent
  variables are for members of a,
  classes of them and relations between them; the functions assigned in it are of the order of P! at most (2, if a is the type of
  individuals), and what an assigned function is applied to is a member of a, a relation, or itself assigned. An assigned function applied to a
  bound class is not in it: the third reading grants no function of x and S with a class as apparent variable, so a bound class is
  written as the x with xDx, and an assigned function of classes cannot be applied to that.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a : Ty}

/-! ## Orders and types, for the test of `Frm.Ok` -/
theorem max_succ (n : Nat) : max n (n + 1) = n + 1 := Nat.max_eq_right (Nat.le_succ n)
theorem max_self (n : Nat) : max n n = n := Nat.le_antisymm (max_le' (Nat.le_refl _) (Nat.le_refl _)) (le_max_left' _ _)
/-- `Nat.max_comm` of Lean core uses `propext`. -/
theorem max_swap (m n : Nat) : max m n = max n m := Nat.le_antisymm (max_le' (le_max_right' _ _) (le_max_left' _ _))
    (max_le' (le_max_right' _ _) (le_max_left' _ _))
theorem rl_ord (a : Ty) : (Rl a).ord = a.ord + 1 := congrArg (· + 1) (max_self a.ord)
theorem at_self (a : Ty) : Apparent.presupposed.at_ a a = true := by
  show (isInd a || brings a a) = true
  rw [brings_self]; cases isInd a <;> rfl
/-- What a function of a member of a and a relation may have as apparent variable -/
abbrev mixP (a : Ty) (τ : Ty) : Bool := Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ (Rl a) τ
theorem mixP_a : mixP a a = true := by show (Apparent.presupposed.at_ a a || _) = true; rw [at_self]; rfl
theorem mixP_rl : mixP a (Rl a) = true := by
  show (Apparent.presupposed.at_ a (Rl a) || Apparent.presupposed.at_ (Rl a) (Rl a)) = true
  rw [at_self]; cases Apparent.presupposed.at_ a (Rl a) <;> rfl
/-- Comprehension for a function of x and a relation -/
theorem rep_mix (hS : Presupposes .presupposed S) (A : Frm V [a, Rl a]) (h : A.Ok (mixP a) (a.ord + 1)) : Rep2 S fun x D => A.den (x, D, ()) :=
  rep2_within hS _ ⟨A, (show max a.ord (Rl a).ord = a.ord + 1 by rw [rl_ord]; exact max_succ _) ▸ h, rfl⟩
/-- The same with the relation first -/
theorem rep_mix' (hS : Presupposes .presupposed S) (A : Frm V [Rl a, a]) (h : A.Ok (mixP a) (a.ord + 1)) : Rep2 S fun D x => A.den (D, x, ()) :=
  rep2_within hS _ ⟨A, (show max (Rl a).ord a.ord = a.ord + 1 by rw [rl_ord, max_swap]; exact max_succ _) ▸
    h.mono fun τ k => by
      show (Apparent.presupposed.at_ (Rl a) τ || Apparent.presupposed.at_ a τ) = true
      have k : (Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ (Rl a) τ) = true := k
      revert k; cases Apparent.presupposed.at_ a τ <;> cases Apparent.presupposed.at_ (Rl a) τ <;> exact id, rfl⟩
theorem app_rl_ok {n : Nat} (h : a.ord ≤ n) : (Rl a).ord ≤ n + 1 := (rl_ord a) ▸ Nat.succ_le_succ h
/-- What is applied to x and a relation, or to a relation and x, is of order a.ord + 2. -/
theorem mix_ord : (Ty.pred2 a (Rl a)).ord = a.ord + 2 := congrArg (· + 1) ((congrArg (max a.ord) (rl_ord a)).trans (max_succ _))

/-! ## The product, used -/
/-- Suppose `LAt a`. If P(x, D) and Q(D, y) are granted, then some r! has the values of `(∃D) . P(x, D) . Q(D, y)`. -/
theorem product {P : V a → V (Rl a) → QF V} {Q : V (Rl a) → V a → QF V} (hP : Rep2 S P) (hQ : Rep2 S Q) :
    QThm S (imp (LAt a) (red2At fun x y => ex fun D => QF.and (P x D) (Q D y))) :=
  Under.one fun l => (Under.lift hP).take fun P' p => (Under.lift hQ).take fun Q' q => ((l.up.at_ P').at_ Q').take fun r h =>
    .ex r (.all fun x => .all fun y => .trans
      (.iff (fun e => e.take fun D e => .ex D (.and (((p.up.at_ x).at_ D).to e.left) (((q.up.at_ D).at_ y).to e.right)))
        fun e => e.take fun D e => .ex D (.and (((p.up.at_ x).at_ D).back e.left) (((q.up.at_ D).at_ y).back e.right)))
      ((h.at_ x).at_ y))
/-- A relation D such that tDt just when φ!t: `φ!x . φ!y`, in which both arguments occur -/
theorem square_low (hS : Low false S) (φ : V (Ty.pred1 a)) : QThm S (ex fun D : V (Rl a) => .all fun t => iff (.app1 φ t) (.app2 D t t)) :=
  Under.thm ((Under.lift (rep2_built hS (fun x y => QF.and (.app1 φ x) (.app1 φ y)) (.neg (.or (.neg (.fst φ)) (.neg (.snd φ)))))).take fun D h =>
    .ex D (.all fun t => .iff (fun e => ((h.up.at_ t).at_ t).to (.and e e)) fun e => (((h.up.at_ t).at_ t).back e).left))
section
variable (hS : Presupposes .presupposed S)
include hS
theorem square (φ : V (Ty.pred1 a)) : QThm S (ex fun D : V (Rl a) => .all fun t => iff (.app1 φ t) (.app2 D t t)) := square_low hS.low φ
theorem diag (D : V (Rl a)) : Rep1 S fun x => .app2 D x x := rep1_built hS.low _ (.both D)

/-! ## 1. Identity -/
/-- `x = y` is given: `⊢ : LAt a . ⊃ : (∃i) : x = y . ≡ₓ,ᵧ . i!(x, y)`. -/
theorem ident_given : QThm S (imp (LAt a) (red2At (a := a) ident)) :=
  have o : (Ty.fn2 a a 0).ord ≤ a.ord + 1 + 1 := Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a))
  have hP : Rep2 S fun (x : V a) (D : V (Rl a)) => .app2 D x x := rep_mix hS (.app2 (.place (.s .z)) (.place .z) (.place .z)) ⟨o, .inr rfl⟩
  have hQ : Rep2 S fun (D : V (Rl a)) (y : V a) => .neg (.app2 D y y) :=
    rep_mix' hS (.neg (.app2 (.place .z) (.place (.s .z)) (.place (.s .z)))) ⟨o, .inr rfl⟩
  Under.one fun l => (Under.mp (.lift (product hP hQ)) l).take fun r h =>
    (Under.lift (rep2_built hS.low _ (.neg (.app2 r)))).take fun i k => .ex i (.all fun x => .all fun y => .iff
      (fun e => ((k.up.at_ x).at_ y).to (.no fun c => (((h.up.at_ x).at_ y).back c).take fun D d =>
        (Under.lift (diag hS D)).take fun φ f => .absurd ((f.at_ y).back ((e.up.at_ φ).mp ((f.at_ x).to d.up.left))) d.up.right))
      fun e => .all fun φ => .lam fun c => .raa fun n => (Under.lift (square hS φ)).take fun D d =>
        .absurd (((h.up.at_ x).at_ y).to (.ex D (.and ((d.at_ x).to c.up) (.no fun m => .absurd ((d.up.at_ y).back m) n.up))))
          (((k.up.at_ x).at_ y).back e.up))

/-! ## 2 and 3. Functions of one and of two members of a -/
/-- `⊢ : LAt a . ⊃ : (∃f) : ψx . ≡ₓ . f!x`, if `xDx . ≡ . ψx` is granted as a function of x and D. ψx is the product of that with yDy, at y = x: if
    ψx, take for D the relation of identity. Both arguments occur in both factors. -/
theorem one_given (ψ : V a → QF V) (h : Rep2 S fun x (D : V (Rl a)) => iff (.app2 D x x) (ψ x)) :
    QThm S (imp (LAt a) (ex fun f : V (Ty.pred1 a) => fiff ψ fun x => .app1 f x)) :=
  have o : (Ty.fn2 a a 0).ord ≤ a.ord + 1 + 1 := Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a))
  have hQ : Rep2 S fun (D : V (Rl a)) (y : V a) => .app2 D y y := rep_mix' hS (.app2 (.place .z) (.place (.s .z)) (.place (.s .z))) ⟨o, .inr rfl⟩
  Under.one fun l => (Under.mp (.lift (product h hQ)) l).take fun r k => (Under.lift (diag hS r)).take fun f g =>
    (Under.mp (.lift (ident_given hS)) l.up).take fun i j => .ex f (.all fun x =>
      have ii : Under S _ (.app2 i x x) := ((j.at_ x).at_ x).to (.lift (q13_15 x))
      .trans (.iff (fun e => ((k.up.at_ x).at_ x).to (.ex i (.and (.iff (fun _ => e.up) fun _ => ii.up) ii.up)))
        fun e => (((k.up.at_ x).at_ x).back e).take fun _ e => e.left.to e.right)
      (g.up.at_ x))
/-- `⊢ : LAt a . ⊃ : (∃r) : ψ(x, y) . ≡ₓ,ᵧ . r!(x, y)`, if `(t) : tDt . ⊃ . ψ(x, t)` is granted as a function of x and D, and each ψ(x, ·) is
    given. -/
theorem two_given (ψ : V a → V a → QF V) (h : Rep2 S fun x (D : V (Rl a)) => .all fun t => imp (.app2 D t t) (ψ x t))
    (hc : ∀ x, QThm S (imp (LAt a) (ex fun f : V (Ty.pred1 a) => fiff (ψ x) fun y => .app1 f y))) : QThm S (imp (LAt a) (red2At ψ)) :=
  have o : (Ty.fn2 a a 0).ord ≤ a.ord + 1 + 1 := Nat.le_succ_of_le (Nat.le_of_eq (rl_ord a))
  have hQ : Rep2 S fun (D : V (Rl a)) (y : V a) => .app2 D y y := rep_mix' hS (.app2 (.place .z) (.place (.s .z)) (.place (.s .z))) ⟨o, .inr rfl⟩
  Under.one fun l => (Under.mp (.lift (ident_given hS)) l).take fun i id' => (Under.mp (.lift (product h hQ)) l.up).take fun r k =>
    .ex r (.all fun x => .all fun y => .iff
      (fun e => (Under.mp (.lift (hc x)) l.up).take fun f g =>
        (Under.lift (rep1_built hS.low _ (.right i y (Nat.le_refl _)))).take fun u hu => (Under.lift (square hS u)).take fun D d =>
          have yt (t : V a) : Under S _ (iff (ident y t) (.app2 D t t)) := (((id'.up.at_ y).at_ t).trans (hu.up.at_ t)).trans (d.at_ t)
          ((k.up.at_ x).at_ y).to (.ex D (.and
            (.all fun t => .lam fun m => (g.up.at_ t).back ((((yt t).up.back m).at_ f).mp ((g.up.at_ y).to e.up)))
            ((yt y).to (.lift (q13_15 y))))))
      fun e => (((k.up.at_ x).at_ y).back e).take fun _ d => (d.left.at_ y).mp d.right)
end

/-! ## `LAt a` is ✱12·11 one step down -/
theorem Wr.iff {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wr N M φ) (k : Wr N M χ) : Wr N M fun v => QF.iff (φ v) (χ v) :=
  (h.imp k).and (k.imp h)
/-- ✱12·11 for all functions of x and y of the order next above the lowest gives `LAt a`, with comprehension by orders: P | Q is such a function. -/
theorem lAt_of_step (hS : Orders S) (a : Ty) : QThm S (imp (red2For a a 1) (LAt a)) :=
  have e : (Ty.pred2 a (Rl a)).ord = (Ty.fn2 a a 1).ord := mix_ord.trans (congrArg (· + 2) (max_self a.ord)).symm
  Under.one fun h => .all fun P => .all fun Q =>
    (Under.lift (.compr2 hS.compr _ (hS.two (j := 1) _ (relProd_wr P Q (Nat.le_of_eq e)
      (Nat.le_of_eq ((congrArg (· + 1) (max_swap _ _)).trans e)) (Nat.le_of_eq (congrArg (· + 1) rfl)))))).take fun F f =>
      (h.up.at_ F).take fun r k => .ex r (.all fun x => .all fun y => ((f.up.at_ x).at_ y).trans ((k.at_ x).at_ y))
/-- And `LAt a` gives ✱12·11 for all of them. -/
theorem step_of_lAt (hS : Orders S) (a : Ty) : QThm S (imp (LAt a) (red2For a a 1)) :=
  have h3 := hS.presupposes .presupposed
  have o : (Ty.fn2 a a 1).ord ≤ (Ty.pred2 a (Rl a)).ord := Nat.le_of_eq (mix_ord.trans (congrArg (· + 2) (max_self a.ord)).symm).symm
  have o' : (Ty.fn2 a a 0).ord ≤ (Ty.pred2 a (Rl a)).ord := Nat.le_trans (Nat.le_succ _) o
  have oa : a.ord < (Ty.pred2 a (Rl a)).ord := by rw [mix_ord]; exact Nat.lt_succ_of_le (Nat.le_succ _)
  Under.one fun l => .all fun F => Under.mp (.lift (two_given h3 (fun x y => .app2 F x y)
    (.compr2 hS.compr _ (hS.two (j := 0) _ (.all oa (.or (.neg (.app2 (.plc (.s (.s .z))) (.plc .z) (.plc .z) o'))
        (.app2 (.con F) (.plc (.s .z)) (.plc .z) o)))))
    fun x => one_given h3 _ (.compr2 hS.compr _ (hS.two (j := 0) _
      (.iff (.app2 (.plc (.s .z)) (.plc .z) (.plc .z) o') (.app2 (.con F) (.con x) (.plc .z) o)))))) l
/-- With comprehension by orders `LAt a` is equivalent to ✱12·11 for the functions of two members of a whose order is one above the lowest. -/
theorem lAt_iff_step (hS : Orders S) (a : Ty) : QThm S (iff (LAt a) (red2For a a 1)) := qiffI (step_of_lAt hS a) (lAt_of_step hS a)
end WithoutRed
end PM
