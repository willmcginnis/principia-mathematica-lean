import PM.Types.TypeFinding
/-!
  True by shape (docs/SIGNIFICANCE_63_65.md; claim B17 of docs/PM_CLAIMS.md).

  PM says of a type τ that "'x ∈ τ' is true whenever it is significant" (p. 419). `Form.sure` is a test that looks at a
  formula and at nothing else. It passes x ∈ (α ∪ −α), an identity or an equivalence between two things of which this
  is so, and a few more. `everywhere_of_sure`: what passes is true wherever it can be read. The test is sufficient and
  not necessary: ✱65·2 is true wherever it can be read (`everywhere65_2`) and does not pass.

  - `Sign.full`: signs that stand for a class of which everything of the kind is a member, or for a relation that holds
    between any two things of the kinds. V is one, and α ∪ −α, and what is made of these by ∩, s, ↑, Cl, Rl and ṡ.
  - `Form.sure g t`: with t true, that p is true by its shape, and with t false that ∼p is. With g true it also passes
    ∃!α for a full α, and then it needs that there is something of every type (`ifSomething_of_sure`).

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif
variable {V : Ty → Type} {S : Sys V} {Γ : Kinds}

/-- Signs that stand for the universal class, or for the relation that always holds, wherever they can be read. -/
def Sign.full : Sign → Bool
  | .univ _ => true
  | .union α β => isCompl α β || (α.full || β.full)
  | .inter α β => α.full && β.full
  | .sum κ => κ.full
  | .arrow α β => α.full && β.full
  | .rsum lam => lam.full
  | .cl α => α.full
  | .rl P => P.full
  | .letter _ => false
  | .null _ => false
  | .one _ => false
  | .two _ => false
  | .compl _ => false
  | .unit _ => false
  | .dom _ => false
  | .cdom _ => false
  | .fld _ => false
  | .ref _ => false
  | .limDom _ _ => false
  | .limCdom _ _ => false
  | .limBoth _ _ _ => false
  | .pair _ _ => false
  | .img _ _ => false
  | .rinter _ _ => false
  | .iota _ => false
/-- Signs for classes that name a thing of the kind of their members. -/
def Sign.point : Sign → Bool
  | .unit _ => true
  | .compl α => α.point
  | .union α β => α.point || β.point
  | .inter α β => α.point || β.point
  | .letter _ => false
  | .univ _ => false
  | .null _ => false
  | .one _ => false
  | .two _ => false
  | .sum _ => false
  | .dom _ => false
  | .cdom _ => false
  | .fld _ => false
  | .ref _ => false
  | .limDom _ _ => false
  | .limCdom _ _ => false
  | .limBoth _ _ _ => false
  | .arrow _ _ => false
  | .pair _ _ => false
  | .img _ _ => false
  | .rinter _ _ => false
  | .rsum _ => false
  | .cl _ => false
  | .rl _ => false
  | .iota _ => false
/-- p is true by its shape (t = true), or ∼p is (t = false); g allows that something of every type is given. -/
def Form.sure (g t : Bool) : Form → Bool
  | .mem _ α => t && α.full
  | .eq α β => t && ((α.full && β.full) || decide (α = β))
  | .sub α β => t && (β.full || decide (α = β))
  | .ex α => t && (α.full && (g || α.point))
  | .holds _ R _ => t && R.full
  | .rsub R T => t && (T.full || decide (R = T))
  | .rex _ => false
  | .neg p => p.sure g (!t)
  | .or p q => cond t (p.sure g true || q.sure g true) (p.sure g false && q.sure g false)
  | .all _ p => t && p.sure g true

theorem or_true' {a b : Bool} : (a || b) = true → a = true ∨ b = true := by cases a <;> cases b <;> decide

section
variable [Reducibility S]
/-- Everything of the kind that a predicative function gives is a member, or everything is related to everything. -/
def Total (S : Sys V) : (k : Arg) → Sym V k → Prop
  | .ind _, _ => False
  | .cls k, α => ∀ X : Sym V k, QThm S (symGiven X) → QThm S (X ∈ₖ α)
  | .rel k l, R => ∀ (X : Sym V k) (Y : Sym V l), QThm S (symGiven X) → QThm S (symGiven Y) → QThm S (symHolds X R Y)
/-- What is a member wherever it is a value of an apparent variable is one wherever a predicative function gives it. -/
theorem total_cls {k : Arg} {α : Sym V (.cls k)} (h : ∀ φ, QThm S (Arg.app k φ ∈ₖ α)) : Total S (.cls k) α :=
  fun X hX => QThm.mp hX (qgivenImp (qextMem α) h X)
theorem full_total {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : {t : Sign} → {k : Arg} → (r : Reads Γ t k) →
    t.full = true → Total S k (r.den ρ)
  | _, _, .univ _ _, _ => fun _ hX => qsym24_104 hX
  | .union α β, _, .union a b, h => fun X hX => (or_true' h).elim
      (fun h => match β, b, h with
        | .compl γ, .compl b, h => by
          have e : α = γ := of_decide_eq_true h
          subst e; cases a.eq_of b; exact mem_type hX _)
      fun h => (or_true' h).elim
        (fun h => QThm.mp (QThm.mp (full_total hρ a h X hX) (QL.t2_2 _ _)) (qiffMpr (qsym22_34 _ _ _)))
        fun h => QThm.mp (QThm.mp (full_total hρ b h X hX) (.add _ _)) (qiffMpr (qsym22_34 _ _ _))
  | _, _, .inter a b, h => fun X hX => QThm.mp (qandI (full_total hρ a (and_true' h).1 X hX)
      (full_total hρ b (and_true' h).2 X hX)) (qiffMpr (qsym22_33 _ _ _))
  | _, _, .sum a, h => fun X hX => QThm.mp (qsym24_104 hX) (qiffMpr (QThm.mp
      (QThm.mp (full_total hρ a h symUniv qgivenUniv) (q40_221 _)) (qextMemCls X _ _)))
  | _, _, .arrow a b, h => fun X Y hX hY => QThm.mp (qandI (full_total hρ a (and_true' h).1 X hX)
      (full_total hρ b (and_true' h).2 Y hY)) (qiffMpr (qsym35_103 _ _ _ _))
  | _, _, .rsum a, h => fun X Y hX hY => QThm.mp (QThm.mp (qandI (full_total hρ a h symRUniv qgivenRUniv)
      (qsym25_104 hX hY)) (Kind.ex_at (Kind.ext_and (qextMem _) (qextHoldsAny X Y)) qgivenRUniv))
          (qiffMpr (q41_11 _ _ _))
  | _, _, .cl a, h => total_cls fun φ => QThm.mp
      (q10_11 fun θ => qput (full_total hρ a h _ ((Arg.isKind _).red_p θ))) (qiffMpr (qrelCl.partAt _ φ))
  | _, _, .rl a, h => total_cls fun φ => QThm.mp (q10_11 fun θ => q10_11 fun χ => qput
      (full_total hρ a h _ _ ((Arg.isKind _).red_p θ) ((Arg.isKind _).red_p χ))) (qiffMpr (qrelRl.partAt _ φ))
/-- Two such classes are identical, and two such relations. -/
theorem total_eq : {k : Arg} → {A B : Sym V k} → QThm S (symGiven A) → QThm S (symGiven B) → Total S k A →
    Total S k B → QThm S (A =ₖ B)
  | .ind _, _, _, _, _, h, _ => h.elim
  | .cls _, _, _, hA, hB, h, h' => qsymEqI hA hB fun φ =>
      qiffOf2 (h _ ((Arg.isKind _).red_p φ)) (h' _ ((Arg.isKind _).red_p φ))
  | .rel _ _, _, _, hA, hB, h, h' => qsymEqRI hA hB fun φ θ =>
      qiffOf2 (h _ _ ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ))
        (h' _ _ ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ))
theorem point_given {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : {α : Sign} → {k : Arg} →
    (r : Reads Γ α (.cls k)) → α.point = true → ∃ X : Sym V k, QThm S (symGiven X)
  | _, _, .unit a, _ => ⟨_, a.given hρ⟩
  | _, _, .compl a, h => point_given hρ a h
  | _, _, .union a b, h => (or_true' h).elim (point_given hρ a) (point_given hρ b)
  | _, _, .inter a b, h => (or_true' h).elim (point_given hρ a) (point_given hρ b)
/-- If there is something of every type, there is something of every kind. -/
theorem something_given (h : ∀ a, Nonempty (V a)) : (k : Arg) → ∃ X : Sym V k, QThm S (symGiven X)
  | .ind a => (h a).elim fun x => ⟨x, (Arg.isKind (.ind a)).red_p x⟩
  | .cls _ => ⟨symUniv, qgivenUniv⟩
  | .rel _ _ => ⟨symRUniv, qgivenRUniv⟩
/-- What is true by its shape is true. -/
theorem sure_den {g : Bool} (hg : g = true → ∀ k : Arg, ∃ X : Sym V k, QThm S (symGiven X)) :
    (t : Bool) → (p : Form) → p.sure g t = true → (r : PReads Γ p) → {ρ : Env V Γ} →
    (∀ n, QThm S (symGiven (ρ n))) → QThm S (cond t (r.den ρ) (.neg (r.den ρ)))
  | true, .mem _ _, h, .mem a b, _, hρ => full_total hρ b h _ (a.given hρ)
  | true, .eq α β, h, .eq a b, _, hρ => (or_true' h).elim
      (fun h => total_eq (a.given hρ) (b.given hρ) (full_total hρ a (and_true' h).1) (full_total hρ b (and_true' h).2))
      fun h => by
        have e : α = β := of_decide_eq_true h
        subst e; cases a.eq_of b; exact (Arg.isKind _).reflX (a.given hρ)
  | true, .sub α β, h, .sub a b, _, hρ => (or_true' h).elim
      (fun h => q10_11 fun φ => qput (full_total hρ b h _ ((Arg.isKind _).red_p φ)))
      fun h => by
        have e : α = β := of_decide_eq_true h
        subst e; cases a.eq_of b; exact q10_11 fun φ => QL.t2_08 _
  | true, .rsub R T, h, .rsub a b, _, hρ => (or_true' h).elim
      (fun h => q10_11 fun φ => q10_11 fun θ =>
        qput (full_total hρ b h _ _ ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ)))
      fun h => by
        have e : R = T := of_decide_eq_true h
        subst e
        cases congrArg fst (a.unique b); cases congrArg snd (a.unique b); cases a.eq_of b
        exact qsym23_42 _
  | true, .ex α, h, .ex a, _, hρ =>
      have h' : α.full = true ∧ (g || α.point) = true := and_true' h
      ((or_true' h'.2).elim (fun h => hg h _) (point_given hρ a)).elim fun _ hX =>
        QThm.mp (full_total hρ a h'.1 _ hX) (Kind.ex_at (qextMem _) hX)
  | true, .holds _ _ _, h, .holds a r b, _, hρ => full_total hρ r h _ _ (a.given hρ) (b.given hρ)
  | true, .neg p, h, .neg a, _, hρ => sure_den hg false p h a hρ
  | false, .neg p, h, .neg a, _, hρ => QThm.mp (sure_den hg true p h a hρ) (QL.t2_12 _)
  | true, .or p q, h, .or a b, _, hρ => (or_true' h).elim
      (fun h => QThm.mp (sure_den hg true p h a hρ) (QL.t2_2 _ _)) fun h => QThm.mp (sure_den hg true q h b hρ)
          (.add _ _)
  | false, .or p q, h, .or a b, _, hρ => QThm.mp (qandI (sure_den hg false p (and_true' h).1 a hρ)
      (sure_den hg false q (and_true' h).2 b hρ)) (qiffMp (QL.t4_56 _ _))
  | true, .all _ p, h, .all _ a, _, hρ => q10_11 fun φ => sure_den hg true p h a
      (Env.given_put hρ ((Arg.isKind _).red_p φ))
end
/-- **What is true by its shape is true wherever it can be read.** -/
theorem everywhere_of_sure {p : Form} (h : p.sure false true = true) : Everywhere p := fun _ _ _ _ r _ hρ =>
  sure_den (g := false) (fun h => nomatch h) true p h r hρ
/-- True wherever it can be read, if there is something of every type. -/
def EverywhereIfSomething (p : Form) : Prop := ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S], (∀ a, Nonempty (V a)) →
  ∀ (Γ : Kinds) (r : PReads Γ p) (ρ : Env V Γ), (∀ n, QThm S (symGiven (ρ n))) → QThm S (r.den ρ)
/-- What the wider test passes is so. -/
theorem ifSomething_of_sure {p : Form} (h : p.sure true true = true) : EverywhereIfSomething p :=
  fun _ _ _ hV _ r _ hρ => sure_den (fun _ => something_given hV) true p h r hρ
end Signif
end PM
