import PM.Types.TrueByShape
import PM.Types.KindConditions
/-!
  From "true" to "of the same type": the six propositions of ✱63 with a general φ or f (docs/SIGNIFICANCE_63_65.md;
  claim B17 of docs/PM_CLAIMS.md).

    ✱63·104  φx . ∼φy . ⊃ . y ∈ t'x                    ✱63·12  φx ∨ ∼φx . ⊃ : φy ∨ ∼φy . ≡_y . y ∈ t'x
    ✱63·107  (x) . φx : f(φy) : ⊃ . φy                 ✱63·13  φx . φy . ⊃ . y ∈ t'x
    ✱63·108  f(y ∈ t'x) . ⊃ . y ∈ t'x                  ✱63·109  f(y ∈ t₀'α) . ⊃ . y ∈ t₀'α

  A letter φ or f is not a sign of the fragment. What is proved here is about every φ and every f that the fragment can
  write, and it is about the signs: from which formulas that can be read it follows that another can.

  - φ is a formula p with one of its letters, z, marked. φx is p with x for z (`Form.at`).
  - f(q) is a formula in which q occurs (`Part q`, PM/Types/SignificancePilot.lean). That q occurs in it has to be said:
    a function of propositions that ignored its argument would give nothing.
  - *Names of letters.* z is free in φẑ. The apparent letters of φẑ have names of their own: none is z, none is free
    elsewhere in φẑ, and none occurs in what is written for z. So nothing is bound by writing x for z. In PM one letter
    may be both, but an assignment gives one kind to one name (`check_bound_names`).
  - PM's condition on ✱63·13 (pp. 420 and 421) is that, "if φẑ is a typically ambiguous function, it should receive the
    same typical determination for x and for y". An ambiguous φẑ may be used, then, once it has a determination. Here a
    `Determination` of φẑ settles the kind of ẑ, those of its apparent letters and those of its V, Λ, 1, 2 and ι; its
    other letters have the kinds they have outside. φx is a `Value` of φẑ under a determination if x is of the kind that
    this gives to ẑ, and what occurs in x keeps its kinds. φx can then be read under the determination
    (`Value.compat`, `value_iff`).
  - φẑ can be settled in three ways, of which each asks less than the one before.
    `Determinate`: it has one determination at most. When its free letters have their kinds, nothing in it is open. So
    we read PM's "typically determinate" (p. 421).
    `DeterminateArgument`: all its determinations give ẑ one kind. Another sign in it may be open.
    `FixesKind`: there is one kind at most of things z for which it can be read, when all its other letters, the
    apparent ones too, and the numbers of its V, Λ, 1, 2 and ι have the kinds that an assignment gives them. ẑ ∈ V fixes
    the kind of z in this sense, since V has a number here, and to the number belongs one kind.
    The three differ (`check_couples`, `check_ambiguous`), and are one if φẑ has no apparent letter and no V, Λ, 1, 2 or
    ι (`determinate_of_fixes`). None says that φẑ can be read (`check_unreadable`).

  What is then a theorem:

  - With PM's condition: if φx and φy are values of φẑ under one determination, then y ∈ t'x can be read and is true
    (`values_of_one`). Under two determinations it can be read just when they give ẑ one kind (`values_of_two`), and so
    whenever φẑ is determinate in its argument (`values_of_determinate`). If φx is a value under a given determination,
    and what occurs in y keeps its kinds under it, then φy is a value under it just when y ∈ t'x can be read
    (`range_of_one`).
  - ✱63·107 is about truth, and so the determination has to be one in all of φẑ, not in its argument only. If (z) . φz
    is a theorem under a determination, and φy is a value under the same, then φy is a theorem under it, for the same
    admissible values (`true_value`, `true_part_of_one`). In (ẑ = a) . ∃!2 the kind of ẑ is settled by a. Yet (z) . φz can be a theorem with 2 for couples
    of classes, and ∼φa with 2 for couples of individuals (`check_couples`).
  - For one formula in which φx and φy both occur. There all but the kind of ẑ has one determination already, since a
    letter and a number have one kind each throughout (`values_in_one_formula`). `same_type` (✱63·13; ✱63·104): if φẑ
    fixes the kind of z, and φx . φy can be read, or φx . ∼φy, then x and y are of one kind, and y ∈ t'x can be read and
    is true. Whether φx and φy are true plays no part. `same_type_iff`: and this holds of φẑ, with two letters x and y
    that it does not have, only if it fixes the kind of z. That is little more than the definition; what it adds is
    `compat_at`.
  - `range_is_type` (✱63·12): if φẑ fixes the kind of z and φx can be read, then φy can be read just when y ∈ t'x can.
    PM: "if 'φa' is significant, then the range of significance of the function φẑ is the type of a" (p. 420).
  - `true_part` (✱63·107): if φẑ fixes the kind of z, (z) . φz is a theorem and φy occurs in a formula that can be read,
    y being no apparent letter of φẑ, then φy is a theorem. `true_type_part` (✱63·108) and `true_member_part` (✱63·109)
    are had from it as PM has them, with ✱63·102 and ✱63·1 for (z) . φz; `use63_108` and `use63_109` have the same
    without the further letter z that these two ask for. `not_true_part`: if φẑ does not fix the kind of z it can fail,
    and the printed implication ✱63·107 is then not true wherever it can be read.
  - `fixesKind_iff`: given a checked list of the kinds at which φẑ can be read (`condIs`), it decides whether φẑ fixes
    the kind of z under every assignment. `determinate_of_settled`: a test for being typically determinate.
    `check_uses`: the functions φẑ to which PM applies ✱63·12, ✱63·13 and ✱63·108 in ✱63 to ✱65 pass it.

  Values of the letters are admissible throughout, in the sense of PM/Types/Significance.lean (Limits). What is not here:
  φ and f as letters, of which one could say (φ) or (f); and functions that the fragment cannot write.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif
variable {V : Ty → Type} {S : Sys V} {Γ Γ' : Kinds}

/-! ## φx, for a formula with a letter marked -/

/-- The sign t with u for the letter z. -/
def Sign.at : Sign → Nat → Sign → Sign
  | .letter n, z, u => if n = z then u else .letter n
  | .univ i, _, _ => .univ i
  | .null i, _, _ => .null i
  | .one i, _, _ => .one i
  | .two i, _, _ => .two i
  | .compl a, z, u => .compl (a.at z u)
  | .union a b, z, u => .union (a.at z u) (b.at z u)
  | .inter a b, z, u => .inter (a.at z u) (b.at z u)
  | .unit a, z, u => .unit (a.at z u)
  | .sum a, z, u => .sum (a.at z u)
  | .dom a, z, u => .dom (a.at z u)
  | .cdom a, z, u => .cdom (a.at z u)
  | .fld a, z, u => .fld (a.at z u)
  | .ref a, z, u => .ref (a.at z u)
  | .limDom a b, z, u => .limDom (a.at z u) (b.at z u)
  | .limCdom a b, z, u => .limCdom (a.at z u) (b.at z u)
  | .limBoth a b c, z, u => .limBoth (a.at z u) (b.at z u) (c.at z u)
  | .arrow a b, z, u => .arrow (a.at z u) (b.at z u)
  | .pair a b, z, u => .pair (a.at z u) (b.at z u)
  | .img a b, z, u => .img (a.at z u) (b.at z u)
  | .rinter a b, z, u => .rinter (a.at z u) (b.at z u)
  | .rsum a, z, u => .rsum (a.at z u)
  | .cl a, z, u => .cl (a.at z u)
  | .rl a, z, u => .rl (a.at z u)
  | .iota i, _, _ => .iota i
/-- φu: the formula p with the sign u for the letter z. It is meant for a z that is no apparent letter of p. -/
def Form.at : Form → Nat → Sign → Form
  | .mem a b, z, u => .mem (a.at z u) (b.at z u)
  | .eq a b, z, u => .eq (a.at z u) (b.at z u)
  | .sub a b, z, u => .sub (a.at z u) (b.at z u)
  | .ex a, z, u => .ex (a.at z u)
  | .holds a b c, z, u => .holds (a.at z u) (b.at z u) (c.at z u)
  | .rsub a b, z, u => .rsub (a.at z u) (b.at z u)
  | .rex a, z, u => .rex (a.at z u)
  | .neg p, z, u => .neg (p.at z u)
  | .or p q, z, u => .or (p.at z u) (q.at z u)
  | .all n p, z, u => .all n (p.at z u)
/-- n is no apparent letter of p. -/
def Form.real (n : Nat) : Form → Bool
  | .mem _ _ => true
  | .eq _ _ => true
  | .sub _ _ => true
  | .ex _ => true
  | .holds _ _ _ => true
  | .rsub _ _ => true
  | .rex _ => true
  | .neg p => p.real n
  | .or p q => p.real n && q.real n
  | .all m p => !decide (m = n) && p.real n
/-- The kinds Γ, but k for the letter z. -/
def Kinds.put (Γ : Kinds) (z : Nat) (k : Arg) : Kinds := ⟨fun n => if n = z then k else Γ.letter n, Γ.sign⟩
theorem Kinds.put_self (z : Nat) (k : Arg) : (Γ.put z k).letter z = k := ite_eq_left rfl
theorem Kinds.put_off {n z : Nat} (k : Arg) (h : n ≠ z) : (Γ.put z k).letter n = Γ.letter n := ite_eq_right h

/-- a reading of t, t being u -/
def Reads.to {t u : Sign} {j : Arg} (r : Reads Γ t j) (e : t = u) : Reads Γ u j := e ▸ r
/-- (x) . p, p being true wherever it can be read -/
theorem Everywhere.all (n : Nat) {p : Form} (h : Everywhere p) : Everywhere (.all n p) := fun _ S _ Γ r _ hρ =>
    match r with
  | .all _ q => q10_11 fun φ => h S Γ q _ (Env.given_put hρ ((Arg.isKind _).red_p φ))
section At
variable {z : Nat} {u : Sign} {k : Arg}
/-- If t with u for z can be read, so can t, z having the kind of u; -/
def Reads.ofAt (a : Reads Γ u k) (hz : Γ'.letter z = k) (hl : ∀ n, n ≠ z → Γ'.letter n = Γ.letter n)
    (hs : ∀ i, Γ'.sign i = Γ.sign i) : {t : Sign} → {j : Arg} → Reads Γ (t.at z u) j → Reads Γ' t j
  | .letter n, _, r => match decEq n z with
    | .isTrue h => .letter n ((congrArg Γ'.letter h).trans (hz.trans (a.unique (r.to (ite_eq_left h)))))
    | .isFalse h => .letter n ((hl n h).trans (r.to (u := .letter n) (ite_eq_right h)).kd_eq)
  | .univ _, _, .univ i h => .univ i ((hs i).trans h)
  | .null _, _, .null i h => .null i ((hs i).trans h)
  | .one _, _, .one i h => .one i ((hs i).trans h)
  | .two _, _, .two i h => .two i ((hs i).trans h)
  | .compl _, _, .compl r => .compl (ofAt a hz hl hs r)
  | .union _ _, _, .union r r1 => .union (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .inter _ _, _, .inter r r1 => .inter (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .unit _, _, .unit r => .unit (ofAt a hz hl hs r)
  | .sum _, _, .sum r => .sum (ofAt a hz hl hs r)
  | .dom _, _, .dom r => .dom (ofAt a hz hl hs r)
  | .cdom _, _, .cdom r => .cdom (ofAt a hz hl hs r)
  | .fld _, _, .fld r => .fld (ofAt a hz hl hs r)
  | .ref _, _, .ref r => .ref (ofAt a hz hl hs r)
  | .limDom _ _, _, .limDom r r1 => .limDom (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .limCdom _ _, _, .limCdom r r1 => .limCdom (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .limBoth _ _ _, _, .limBoth r r1 r2 => .limBoth (ofAt a hz hl hs r) (ofAt a hz hl hs r1) (ofAt a hz hl hs r2)
  | .arrow _ _, _, .arrow r r1 => .arrow (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .pair _ _, _, .pair r r1 => .pair (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .img _ _, _, .img r r1 => .img (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .rinter _ _, _, .rinter r r1 => .rinter (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .rsum _, _, .rsum r => .rsum (ofAt a hz hl hs r)
  | .cl _, _, .cl r => .cl (ofAt a hz hl hs r)
  | .rl _, _, .rl r => .rl (ofAt a hz hl hs r)
  | .iota _, _, .iota i h => .iota i ((hs i).trans h)
/-- and the other way round. -/
def Reads.toAt (a : Reads Γ u k) (hz : Γ'.letter z = k) (hl : ∀ n, n ≠ z → Γ'.letter n = Γ.letter n)
    (hs : ∀ i, Γ'.sign i = Γ.sign i) : {t : Sign} → {j : Arg} → Reads Γ' t j → Reads Γ (t.at z u) j
  | .letter n, _, .letter _ h' => match decEq n z with
    | .isTrue h => ((a.cast (hz.symm.trans ((congrArg Γ'.letter h).symm.trans h'))).to (ite_eq_left h).symm)
    | .isFalse h => (Reads.letter n ((hl n h).symm.trans h')).to (ite_eq_right h).symm
  | .univ _, _, .univ i h => .univ i (((hs i).symm).trans h)
  | .null _, _, .null i h => .null i (((hs i).symm).trans h)
  | .one _, _, .one i h => .one i (((hs i).symm).trans h)
  | .two _, _, .two i h => .two i (((hs i).symm).trans h)
  | .compl _, _, .compl r => .compl (toAt a hz hl hs r)
  | .union _ _, _, .union r r1 => .union (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .inter _ _, _, .inter r r1 => .inter (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .unit _, _, .unit r => .unit (toAt a hz hl hs r)
  | .sum _, _, .sum r => .sum (toAt a hz hl hs r)
  | .dom _, _, .dom r => .dom (toAt a hz hl hs r)
  | .cdom _, _, .cdom r => .cdom (toAt a hz hl hs r)
  | .fld _, _, .fld r => .fld (toAt a hz hl hs r)
  | .ref _, _, .ref r => .ref (toAt a hz hl hs r)
  | .limDom _ _, _, .limDom r r1 => .limDom (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .limCdom _ _, _, .limCdom r r1 => .limCdom (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .limBoth _ _ _, _, .limBoth r r1 r2 => .limBoth (toAt a hz hl hs r) (toAt a hz hl hs r1) (toAt a hz hl hs r2)
  | .arrow _ _, _, .arrow r r1 => .arrow (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .pair _ _, _, .pair r r1 => .pair (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .img _ _, _, .img r r1 => .img (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .rinter _ _, _, .rinter r r1 => .rinter (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .rsum _, _, .rsum r => .rsum (toAt a hz hl hs r)
  | .cl _, _, .cl r => .cl (toAt a hz hl hs r)
  | .rl _, _, .rl r => .rl (toAt a hz hl hs r)
  | .iota _, _, .iota i h => .iota i (((hs i).symm).trans h)
/-- So for a formula. -/
def PReads.ofAt (a : Reads Γ u k) (hz : Γ'.letter z = k) (hl : ∀ n, n ≠ z → Γ'.letter n = Γ.letter n)
    (hs : ∀ i, Γ'.sign i = Γ.sign i) : {p : Form} → PReads Γ (p.at z u) → PReads Γ' p
  | .mem _ _, .mem r r1 => .mem (Reads.ofAt a hz hl hs r) (Reads.ofAt a hz hl hs r1)
  | .eq _ _, .eq r r1 => .eq (Reads.ofAt a hz hl hs r) (Reads.ofAt a hz hl hs r1)
  | .sub _ _, .sub r r1 => .sub (Reads.ofAt a hz hl hs r) (Reads.ofAt a hz hl hs r1)
  | .ex _, .ex r => .ex (Reads.ofAt a hz hl hs r)
  | .holds _ _ _, .holds r r1 r2 => .holds (Reads.ofAt a hz hl hs r) (Reads.ofAt a hz hl hs r1)
      (Reads.ofAt a hz hl hs r2)
  | .rsub _ _, .rsub r r1 => .rsub (Reads.ofAt a hz hl hs r) (Reads.ofAt a hz hl hs r1)
  | .rex _, .rex r => .rex (Reads.ofAt a hz hl hs r)
  | .neg _, .neg r => .neg (ofAt a hz hl hs r)
  | .or _ _, .or r r1 => .or (ofAt a hz hl hs r) (ofAt a hz hl hs r1)
  | .all _ _, .all n r => .all n (ofAt a hz hl hs r)
@[inherit_doc PReads.ofAt] def PReads.toAt (a : Reads Γ u k) (hz : Γ'.letter z = k)
    (hl : ∀ n, n ≠ z → Γ'.letter n = Γ.letter n) (hs : ∀ i, Γ'.sign i = Γ.sign i) :
    {p : Form} → PReads Γ' p → PReads Γ (p.at z u)
  | .mem _ _, .mem r r1 => .mem (Reads.toAt a hz hl hs r) (Reads.toAt a hz hl hs r1)
  | .eq _ _, .eq r r1 => .eq (Reads.toAt a hz hl hs r) (Reads.toAt a hz hl hs r1)
  | .sub _ _, .sub r r1 => .sub (Reads.toAt a hz hl hs r) (Reads.toAt a hz hl hs r1)
  | .ex _, .ex r => .ex (Reads.toAt a hz hl hs r)
  | .holds _ _ _, .holds r r1 r2 => .holds (Reads.toAt a hz hl hs r) (Reads.toAt a hz hl hs r1)
      (Reads.toAt a hz hl hs r2)
  | .rsub _ _, .rsub r r1 => .rsub (Reads.toAt a hz hl hs r) (Reads.toAt a hz hl hs r1)
  | .rex _, .rex r => .rex (Reads.toAt a hz hl hs r)
  | .neg _, .neg r => .neg (toAt a hz hl hs r)
  | .or _ _, .or r r1 => .or (toAt a hz hl hs r) (toAt a hz hl hs r1)
  | .all _ _, .all n r => .all n (toAt a hz hl hs r)
/-- **φu can be read just when φẑ can be read of things of the kind of u**, its other letters and signs having the kinds
    that Γ gives them. -/
theorem compat_at {p : Form} (a : Reads Γ u k) : Compat Γ (p.at z u) ↔ Compat (Γ.put z k) p :=
  ⟨fun ⟨r⟩ => ⟨.ofAt a (Kinds.put_self z k) (fun _ h => Kinds.put_off k h) (fun _ => rfl) r⟩,
    fun ⟨r⟩ => ⟨.toAt a (Kinds.put_self z k) (fun _ h => Kinds.put_off k h) (fun _ => rfl) r⟩⟩
end At

/-! ## PM's condition: one typical determination for x and for y -/

/-- Γ and Γ' give the same kinds to all that occurs in the sign t: ls and ss are lists in which all its letters, and
    all the numbers of its V, Λ, 1, 2 and ι, occur. -/
def Sign.Same (t : Sign) (Γ Γ' : Kinds) : Prop := ∃ ls ss, t.within ls ss = true ∧
  (∀ n, inList n ls = true → Γ.letter n = Γ'.letter n) ∧ ∀ i, inList i ss = true → Γ.sign i = Γ'.sign i
/-- Then t can be read under both, and is of one kind. -/
theorem Sign.Same.reads {t : Sign} {k : Arg} (h : t.Same Γ Γ') (r : Reads Γ t k) : Nonempty (Reads Γ' t k) :=
  h.elim fun _ h => h.elim fun _ h => r.move h.2.1 h.2.2 h.1
/-- A letter that has one kind in both. -/
theorem same_letter {n : Nat} (h : Γ.letter n = Γ'.letter n) : (Sign.letter n).Same Γ Γ' :=
  ⟨[n], [], or_true.2 (.inl (decide_eq_true rfl)), fun _ hm => (or_true.1 hm).elim
    (fun e => by have o : n = _ := of_decide_eq_true e; subst o; exact h) fun e => (nomatch e), fun _ hi => (nomatch hi)⟩
theorem ne_of_not_in {m n : Nat} {L : List Nat} (h : inList m L = true) (h' : inList n L = false) : m ≠ n :=
  fun e => by subst e; exact nomatch h.symm.trans h'
/-- So for a formula. Its apparent letters are to have the same kinds as well, also one that stands only in "(x)". -/
def Form.Same (p : Form) (Γ Γ' : Kinds) : Prop := (∃ ls ss, p.within ls ss = true ∧
  (∀ n, inList n ls = true → Γ.letter n = Γ'.letter n) ∧ ∀ i, inList i ss = true → Γ.sign i = Γ'.sign i) ∧
  ∀ n, p.real n = false → Γ.letter n = Γ'.letter n

/-- D is a typical determination of φẑ under Γ. φẑ can be read at D, and the letters that are not apparent in it have in
    D the kinds that Γ gives them. What D settles is the kind of ẑ, those of the apparent letters, and those that belong
    to the numbers of V, Λ, 1, 2 and ι. PM does not define the word; this is our reading of pp. 420 and 421. It is right
    only if the apparent letters have names of their own (the head of the file; `check_bound_names`). -/
structure Determination (Γ : Kinds) (p : Form) (z : Nat) (D : Kinds) : Prop where
  /-- φẑ can be read with these kinds. -/
  reads : Compat D p
  /-- They are those of Γ for the letters that are not apparent. -/
  real : ∀ n, n ≠ z → p.real n = true → D.letter n = Γ.letter n
/-- φx is a value of φẑ under the determination D: x is of the kind that D gives to ẑ, and what occurs in x has in D the
    kinds that Γ gives it. So φx can itself be read with the kinds of D (`Value.compat`). -/
structure Value (Γ : Kinds) (p : Form) (z : Nat) (D : Kinds) (x : Sign) : Prop where
  /-- D is a determination of φẑ. -/
  determination : Determination Γ p z D
  /-- x is of the kind of ẑ. -/
  argument : Nonempty (Reads Γ x (D.letter z))
  /-- What occurs in x keeps its kinds. -/
  outside : x.Same Γ D
/-- φẑ is *typically determinate* under Γ: it has one determination at most. When its free letters other than ẑ have
    their kinds, nothing in it is left open: not the kind of ẑ, not those of its apparent letters, not those that belong
    to its V, Λ, 1, 2 and ι. This is how we read PM's words on ẑ = a: "here the presence of a renders the function
    typically determinate" (p. 421). -/
def Determinate (Γ : Kinds) (p : Form) (z : Nat) : Prop :=
  ∀ D D', Determination Γ p z D → Determination Γ p z D' → D.letter z = D'.letter z ∧ p.Same D D'
/-- φẑ is determinate *in its argument*: all its determinations give ẑ one kind. In the rest they may differ, and then
    φẑ stands for several functions (`check_couples`). -/
def DeterminateArgument (Γ : Kinds) (p : Form) (z : Nat) : Prop :=
  ∀ D D', Determination Γ p z D → Determination Γ p z D' → D.letter z = D'.letter z
theorem Determinate.argument {p : Form} {z : Nat} (h : Determinate Γ p z) : DeterminateArgument Γ p z :=
  fun D D' a b => (h D D' a b).1

/-- **φx can be read with the kinds of the determination**, if φx is a value under it. -/
theorem Value.compat {p : Form} {z : Nat} {D : Kinds} {x : Sign} (h : Value Γ p z D x) : Compat D (p.at z x) :=
  h.determination.reads.elim fun r => h.argument.elim fun a => (h.outside.reads a).elim fun a =>
    ⟨.toAt a rfl (fun _ _ => rfl) (fun _ => rfl) r⟩
/-- For a letter x that is not apparent in φẑ, it is enough that x is of the kind of ẑ. -/
theorem value_letter {p : Form} {z x : Nat} {D : Kinds} (hD : Determination Γ p z D) (hx : p.real x = true)
    (h : Γ.letter x = D.letter z) : Value Γ p z D (.letter x) :=
  ⟨hD, ⟨.letter x h⟩, same_letter (by
    by_cases e : x = z
    · subst e; exact h
    · exact (hD.real x e hx).symm)⟩
/-- **φx is a value of φẑ under some determination just when φx can be read**, the letters that are not apparent in φẑ
    having the kinds that Γ gives them; x is one of these letters and not z. -/
theorem value_iff {p : Form} {z x : Nat} (hz : x ≠ z) (hx : p.real x = true) :
    (∃ D, Value Γ p z D (.letter x)) ↔
      ∃ D, Compat D (p.at z (.letter x)) ∧ ∀ n, n ≠ z → p.real n = true → D.letter n = Γ.letter n :=
  ⟨fun ⟨D, h⟩ => ⟨D, h.compat, h.determination.real⟩, fun ⟨D, c, real⟩ => ⟨D.put z (Γ.letter x), value_letter
    ⟨(compat_at (.letter x (real x hz hx))).1 c, fun n hn hr => (Kinds.put_off _ hn).trans (real n hn hr)⟩ hx
      (Kinds.put_self z _).symm⟩⟩
/-- **✱63·13 and ✱63·104 with PM's condition.** If φx and φy are values of φẑ under one typical determination, then
    y ∈ t'x can be read, and it is a theorem, for admissible values of the letters. Nothing else is asked of φẑ, and
    whether φx or φy is true is not asked. -/
theorem values_of_one {p : Form} {z : Nat} {D : Kinds} {x y : Sign} (hx : Value Γ p z D x) (hy : Value Γ p z D y) :
    ∃ r : PReads Γ (.mem y x.t), ∀ {V : Ty → Type} {S : Sys V} [Reducibility S] {ρ : Env V Γ},
      (∀ n, QThm S (symGiven (ρ n))) → QThm S (r.den ρ) :=
  hx.argument.elim fun a => hy.argument.elim fun b =>
    ⟨.mem b a.t, fun hρ => everywhere_mem y (.unit x) _ Γ _ _ hρ⟩
/-- With two determinations, one for x and one for y, y ∈ t'x can be read just when the two give ẑ one kind. So it is
    for "x = x and y = y", which "we must not regard ... as values of one function ẑ = ẑ" (p. 421). -/
theorem values_of_two {p : Form} {z : Nat} {D D' : Kinds} {x y : Sign} (hx : Value Γ p z D x)
    (hy : Value Γ p z D' y) : Compat Γ (.mem y x.t) ↔ D.letter z = D'.letter z :=
  hx.argument.elim fun a => hy.argument.elim fun b => ⟨fun ⟨r⟩ => match r with
    | .mem c d => (congrArg mem1 (a.t.unique d)).trans (c.unique b), fun e => ⟨.mem (b.cast e.symm) a.t⟩⟩
/-- So nothing has to be asked about the determinations if φẑ is determinate in its argument, as ẑ = a is. -/
theorem values_of_determinate {p : Form} {z : Nat} {D D' : Kinds} {x y : Sign} (hd : DeterminateArgument Γ p z)
    (hx : Value Γ p z D x) (hy : Value Γ p z D' y) :
    ∃ r : PReads Γ (.mem y x.t), ∀ {V : Ty → Type} {S : Sys V} [Reducibility S] {ρ : Env V Γ},
      (∀ n, QThm S (symGiven (ρ n))) → QThm S (r.den ρ) :=
  ((values_of_two hx hy).2 (hd D D' hx.determination hy.determination)).elim fun r =>
    ⟨r, fun hρ => everywhere_mem y (.unit x) _ Γ r _ hρ⟩
/-- "If 'φa' is significant, then the range of significance of the function φẑ is the type of a" (p. 420). Let φx be a
    value under a given determination, and let what occurs in y have in it the kinds that Γ gives it. This holds of
    itself for a letter y other than z that is not apparent in φẑ. For other signs it is needed: with x a class, φx can
    be a value of ẑ ∈ V₀ and V₀ ∈ t'x can be read, while V₀ ∈ V₀ cannot. Then φy is a value just when y ∈ t'x can be
    read. -/
theorem range_of_one {p : Form} {z : Nat} {D : Kinds} {x y : Sign} (hx : Value Γ p z D x) (hy : y.Same Γ D) :
    Value Γ p z D y ↔ Compat Γ (.mem y x.t) :=
  hx.argument.elim fun a => ⟨fun h => (values_of_two hx h).2 rfl, fun ⟨r⟩ => match r with
    | .mem c d => ⟨hx.determination, ⟨c.cast (congrArg mem1 (a.t.unique d)).symm⟩, hy⟩⟩
/-- If φu can be read under Γ, u being of the kind k, then φu is a value under the determination that has k for ẑ and
    agrees with Γ in all else. (z does not occur in u: ls is a list in which the letters of u occur.) -/
theorem value_of_compat {p : Form} {z : Nat} {u : Sign} {k : Arg} {ls ss : List Nat} (w : u.within ls ss = true)
    (hz : inList z ls = false) (a : Reads Γ u k) (h : Compat Γ (p.at z u)) : Value Γ p z (Γ.put z k) u :=
  ⟨⟨(compat_at a).1 h, fun _ hn _ => Kinds.put_off k hn⟩, ⟨a.cast (Kinds.put_self z k).symm⟩,
    ls, ss, w, fun _ hn => (Kinds.put_off k (ne_of_not_in hn hz)).symm, fun _ _ => rfl⟩
/-- **What one formula builds in.** If φx . φy can be read under Γ, z occurring in neither x nor y, then φx and φy are
    values of φẑ under determinations that differ at most in the kind of ẑ: the apparent letters, and the numbers of V,
    Λ, 1, 2 and ι, have in both the kinds of Γ. -/
theorem values_in_one_formula {p : Form} {z : Nat} {x y : Sign} {k l : Arg} {ls ss ls' ss' : List Nat}
    (wx : x.within ls ss = true) (zx : inList z ls = false) (wy : y.within ls' ss' = true) (zy : inList z ls' = false)
    (a : Reads Γ x k) (b : Reads Γ y l) (h : Compat Γ (.and (p.at z x) (p.at z y))) :
    Value Γ p z (Γ.put z k) x ∧ Value Γ p z (Γ.put z l) y :=
  ⟨value_of_compat wx zx a (compat_and.1 h).1, value_of_compat wy zy b (compat_and.1 h).2⟩

/-! ## Functions that fix the kind of their argument, and ✱63·12, ·13 and ·104 -/

/-- φẑ fixes the kind of z under Γ: there is one kind at most of things z for which it can be read, all its other
    letters, and the numbers of its V, Λ, 1, 2 and ι, having the kinds that Γ gives them. This asks less than that φẑ
    be determinate in its argument (`DeterminateArgument.fixes`, `check_ambiguous`). -/
def FixesKind (Γ : Kinds) (p : Form) (z : Nat) : Prop :=
  ∀ k l, Compat (Γ.put z k) p → Compat (Γ.put z l) p → k = l
/-- What is determinate in its argument fixes the kind of z. -/
theorem DeterminateArgument.fixes {p : Form} {z : Nat} (h : DeterminateArgument Γ p z) : FixesKind Γ p z :=
  fun k l hk hl => (Kinds.put_self z k).symm.trans ((h _ _ ⟨hk, fun _ hn _ => Kinds.put_off k hn⟩
    ⟨hl, fun _ hn _ => Kinds.put_off l hn⟩).trans (Kinds.put_self z l))
/-- **✱63·13 and ✱63·104 in one formula.** Let φẑ fix the kind of z. If φx . φy can be
    read, or φx . ∼φy, then y ∈ t'x can be read; and it is a theorem, for admissible values of the letters.
    Whether φx or φy is true is not asked. PM's hint for ✱63·104, [✱63·101 . ✱13·14], does use their truth: if φx and
    ∼φy, then x ≠ y, and so y ∈ −ι'x. -/
theorem same_type {p : Form} {z : Nat} {x y : Sign} {k l : Arg} (hd : FixesKind Γ p z) (a : Reads Γ x k)
    (b : Reads Γ y l) (h : Compat Γ (.and (p.at z x) (p.at z y)) ∨ Compat Γ (.and (p.at z x) (.neg (p.at z y)))) :
    k = l ∧ ∃ r : PReads Γ (.mem y x.t), ∀ {V : Ty → Type} {S : Sys V} [Reducibility S] {ρ : Env V Γ},
      (∀ n, QThm S (symGiven (ρ n))) → QThm S (r.den ρ) := by
  have h : Compat Γ (p.at z x) ∧ Compat Γ (p.at z y) := h.elim compat_and.1 fun h =>
    ⟨(compat_and.1 h).1, compat_neg.1 (compat_and.1 h).2⟩
  have e := hd k l ((compat_at a).1 h.1) ((compat_at b).1 h.2)
  cases e
  exact ⟨rfl, .mem b a.t, fun hρ => everywhere_mem y (.unit x) _ Γ _ _ hρ⟩
/-- **✱63·12**, that the range of significance of φẑ is the type of x. Let φẑ fix the kind of z, and let φx be
    significant. Then φy can be read just when y ∈ t'x can. -/
theorem range_is_type {p : Form} {z : Nat} {x y : Sign} {k l : Arg} (hd : FixesKind Γ p z) (a : Reads Γ x k)
    (b : Reads Γ y l) (h : Compat Γ (.or (p.at z x) (.neg (p.at z x)))) :
    Compat Γ (.or (p.at z y) (.neg (p.at z y))) ↔ Compat Γ (.mem y x.t) := by
  have hx := (compat_at a).1 (compat_or.1 h).1
  refine ⟨fun h' => ?_, fun ⟨r⟩ => ?_⟩
  · cases hd k l hx ((compat_at b).1 (compat_or.1 h').1)
    exact ⟨.mem b a.t⟩
  · cases r with | mem c d =>
      cases b.unique c; cases congrArg mem1 (a.t.unique d)
      have hy := (compat_at (p := p) (z := z) b).2 hx
      exact compat_or.2 ⟨hy, compat_neg.2 hy⟩
/-- The printed ✱63·12, y being an apparent letter, for any φ of the fragment: it is true wherever it can be read.
    That is little, since both sides of the equivalence are; what PM uses it for is `range_is_type`. -/
theorem everywhere63_12 (p : Form) (z y : Nat) (x : Sign) : Everywhere (.imp (.or (p.at z x) (.neg (p.at z x)))
    (.all y (.iff (.or (p.at z (.letter y)) (.neg (p.at z (.letter y)))) (.mem (.letter y) x.t)))) :=
  have e : Everywhere (.or (p.at z (.letter y)) (.neg (p.at z (.letter y)))) := fun _ _ _ _ r _ _ => match r with
    | .or a (.neg b) => by cases a.eq_of b; exact QL.t2_11 _
  have i := e.iff (everywhere_mem (.letter y) (.unit x))
  (i.all y).imp
/-- Two assignments that agree on what occurs in p. -/
theorem compat_move {p : Form} {ls ss : List Nat} (w : p.within ls ss = true)
    (h1 : ∀ n, inList n ls = true → Γ.letter n = Γ'.letter n) (h2 : ∀ i, inList i ss = true → Γ.sign i = Γ'.sign i) :
    Compat Γ p ↔ Compat Γ' p :=
  ⟨fun ⟨r⟩ => r.move h1 h2 w, fun ⟨r⟩ => r.move (fun n h => (h1 n h).symm) (fun i h => (h2 i h).symm) w⟩
/-- Let x and y be two different letters that do not occur in φẑ. The step from φx . φy to y ∈ t'x, from one formula
    that can be read to the other, is right for all kinds of x and y if and only if φẑ fixes the kind of z. This is
    little more than the definition. What it adds is that φx can be read just when φẑ can be read of things of the kind
    of x (`compat_at`). (ls and ss are lists in which all letters and numbers of p occur. If x and y are one letter, the
    step is right whatever φẑ is: `check_one_letter`.) -/
theorem same_type_iff {p : Form} {z x y : Nat} {ls ss : List Nat} (w : p.within ls ss = true)
    (hx : inList x ls = false) (hy : inList y ls = false) (hxy : x ≠ y) :
    FixesKind Γ p z ↔ ∀ k l, Compat ((Γ.put x k).put y l) (.and (p.at z (.letter x)) (p.at z (.letter y))) →
      Compat ((Γ.put x k).put y l) (.mem (.letter y) (Sign.letter x).t) := by
  have ex : ∀ k l, ((Γ.put x k).put y l).letter x = k := fun k l =>
    (Kinds.put_off (Γ := Γ.put x k) l hxy).trans (Kinds.put_self x k)
  have ey : ∀ k l, ((Γ.put x k).put y l).letter y = l := fun k l => Kinds.put_self (Γ := Γ.put x k) y l
  have mv : ∀ k l j, Compat (((Γ.put x k).put y l).put z j) p ↔ Compat (Γ.put z j) p := fun k l j =>
    compat_move w (fun n hn => by
      show (if n = z then j else if n = y then l else if n = x then k else Γ.letter n) = if n = z then j else Γ.letter n
      rw [ite_eq_right (ne_of_not_in hn hy), ite_eq_right (ne_of_not_in hn hx)]) fun _ _ => rfl
  have c : ∀ k l, Compat ((Γ.put x k).put y l) (.and (p.at z (.letter x)) (p.at z (.letter y))) ↔
      Compat (Γ.put z k) p ∧ Compat (Γ.put z l) p := fun k l => compat_and.trans (and_congr
    ((compat_at (.letter x (ex k l))).trans (mv k l k)) ((compat_at (.letter y (ey k l))).trans (mv k l l)))
  refine ⟨fun hd k l h => ?_, fun h k l hk hl => ?_⟩
  · exact (compat63_16_members x y).2.1.2 ((ex k l).trans ((hd k l ((c k l).1 h).1 ((c k l).1 h).2).trans (ey k
      l).symm))
  · exact (ex k l).symm.trans (((compat63_16_members x y).2.1.1 (h k l ((c k l).2 ⟨hk, hl⟩))).trans (ey k l))

/-! ## Whether φẑ fixes the kind of z can be computed -/

/-- What `find` gives for φẑ settles the kind of z: its pattern has no unknown that does not occur in the pattern of
    another letter, or of the number of a sign. -/
def settles (q : Pat Nat) (ls ss : Cond) : Bool := (q.vars []).all fun i => ls.has i || ss.has i
theorem settles_has {q : Pat Nat} {ls ss : Cond} (h : settles q ls ss = true) {i : Nat} (hi : q.has i = true) :
    ls.has i = true ∨ ss.has i = true := or_true' (all_mem (f := fun i => ls.has i || ss.has i)
        h (mem_vars_of_has q [] hi))
theorem not_all_mem : {L : List Nat} → {f : Nat → Bool} → L.all f = false → ∃ i, i ∈ L ∧ f i = false
  | [], _, h => nomatch h
  | i :: L, f, h => match e : f i with
    | false => ⟨i, .head _, e⟩
    | true => by
      have h' : (f i && L.all f) = false := h
      rw [e] at h'
      exact (not_all_mem (L := L) h').elim fun j hj => ⟨j, .tail _ hj.1, hj.2⟩
theorem has_of_mem {i : Nat} : (p : Pat Nat) → (L : List Nat) → i ∈ p.vars L → p.has i = true ∨ i ∈ L
  | .unk _, _, .head _ => .inl (decide_eq_true rfl)
  | .unk _, _, .tail _ h => .inr h
  | .cls p, L, h => has_of_mem p L h
  | .rel p q, L, h => (has_of_mem p _ h).elim (fun h => .inl (or_true.2 (.inl h))) fun h =>
      (has_of_mem q L h).imp (fun h => or_true.2 (.inr h)) id
/-- **Whether φẑ fixes the kind of z can be computed.** Let the lists pass as the condition of φẑ, z having the
    pattern q (`condIs`). Then φẑ fixes the kind of z under every assignment if and only if q has no unknown of its own.
    -/
theorem fixesKind_iff {p : Form} {z : Nat} {q : Pat Nat} {ls ss : Cond} (h : condIs p ((z, q) :: ls) ss = true)
    (o : (Cond.once ((z, q) :: ls) && ss.once) = true) : (∀ Γ, FixesKind Γ p z) ↔ settles q ls ss = true := by
  have ⟨o, os⟩ := and_true' o
  have hz : inList z ls.keys = false := not_true (and_true' o).1
  have off : ∀ {Γ : Kinds} {k : Arg} {τ : Nat → Arg}, Fits (Γ.put z k).letter τ ls ↔ Fits Γ.letter τ ls := by
    intro Γ k τ
    have e : ∀ n, inList n ls.keys = true → (Γ.put z k).letter n = Γ.letter n := fun n hn =>
      Kinds.put_off k (ne_of_not_in hn hz)
    exact ⟨Fits.letters ls e, Fits.letters ls fun n hn => (e n hn).symm⟩
  have c : ∀ {Γ : Kinds} {k : Arg}, Compat (Γ.put z k) p ↔
      ∃ τ, k = q.val τ ∧ Fits Γ.letter τ ls ∧ Fits Γ.sign τ ss := fun {Γ k} => (condIs_iff h _).trans
    ⟨fun ⟨τ, a, b⟩ => ⟨τ, (Kinds.put_self z k).symm.trans a.1, off.1 a.2, b⟩,
      fun ⟨τ, a, b, d⟩ => ⟨τ, ⟨(Kinds.put_self z k).trans a, off.2 b⟩, d⟩⟩
  constructor
  · intro hd
    cases e : settles q ls ss with
    | true => rfl
    | false =>
      have ⟨i, hi, ho⟩ := not_all_mem e
      have hi : q.has i = true := (has_of_mem q [] hi).elim id fun h => nomatch h
      let τ : Nat → Arg := fun _ => .ind .ind
      let τ' : Nat → Arg := fun j => if j = i then .cls (.ind .ind) else .ind .ind
      have same : ∀ j, (ls.has j = true ∨ ss.has j = true) → τ j = τ' j := fun j hj => by
        show _ = if j = i then Arg.cls (.ind .ind) else .ind .ind
        rw [ite_eq_right fun e => by subst e; exact nomatch ho.symm.trans (or_true.2 hj)]
      let Γ : Kinds := ⟨ls.kinds τ fun _ => .ind .ind, ss.kinds τ fun _ => .ind .ind⟩
      have a := Cond.fits_kinds (τ := τ) (F := fun _ => .ind .ind) ls (and_true' o).2
      have b := Cond.fits_kinds (τ := τ) (F := fun _ => .ind .ind) ss os
      have e := hd Γ (q.val τ) (q.val τ') (c.2 ⟨τ, rfl, a, b⟩) (c.2 ⟨τ', rfl,
        Fits.unknowns ls (fun j hj => same j (.inl hj)) a, Fits.unknowns ss (fun j hj => same j (.inr hj)) b⟩)
      have e := Pat.val_inj q hi e
      have e' : τ' i = .cls (.ind .ind) := ite_eq_left rfl
      cases e.trans e'
  · intro hs Γ k l hk hl
    have ⟨σ, ek, a, b⟩ := c.1 hk
    have ⟨τ, el, a', b'⟩ := c.1 hl
    exact ek.trans ((Pat.val_on q fun i hi => (settles_has hs hi).elim (fun h => Fits.inj ls h a a')
      fun h => Fits.inj ss h b b').trans el.symm)
/-- PM's two examples on p. 421, a being the letter 1 and ẑ the letter 0. ẑ = a fixes the kind of z, and ẑ = ẑ does not,
    under any assignment. So x = x . y = y gives nothing about the types of x and y (`remark63_13`). -/
theorem check_fixesKind_examples : ∀ Γ, FixesKind Γ (.eq (.letter 0) (.letter 1)) 0 ∧
    ¬ FixesKind Γ (.eq (.letter 0) (.letter 0)) 0 := fun Γ =>
  ⟨(fixesKind_iff (q := .unk 0) (ls := [(1, .unk 0)]) (ss := []) rfl rfl).2 rfl Γ,
    fun h => nomatch h (.ind .ind) (.cls (.ind .ind)) ⟨.eq (.letter 0 rfl) (.letter 0 rfl)⟩
      ⟨.eq (.letter 0 rfl) (.letter 0 rfl)⟩⟩

/-! ## Typically determinate, determinate in its argument, fixing the kind of z -/

theorem mem_of_inList {n : Nat} : {L : List Nat} → inList n L = true → n ∈ L
  | [], h => nomatch h
  | m :: L, h => (or_true.1 h).elim (fun e => by have o : m = n := of_decide_eq_true e; subst o; exact .head L)
      fun h => .tail m (mem_of_inList h)
/-- the apparent letters of p -/
def Form.binds : Form → List Nat
  | .mem _ _ => []
  | .eq _ _ => []
  | .sub _ _ => []
  | .ex _ => []
  | .holds _ _ _ => []
  | .rsub _ _ => []
  | .rex _ => []
  | .neg p => p.binds
  | .or p q => p.binds ++ q.binds
  | .all n p => n :: p.binds
theorem inList_append {n : Nat} : (L M : List Nat) → inList n L = true ∨ inList n M = true → inList n (L ++ M) = true
  | [], _, h => h.elim (fun h => nomatch h) id
  | _ :: L, M, h => or_true.2 (h.elim (fun h => (or_true.1 h).imp id fun h => inList_append L M (.inl h))
      fun h => .inr (inList_append L M (.inr h)))
theorem in_binds {n : Nat} : (p : Form) → p.real n = false → inList n p.binds = true
  | .mem _ _, h => nomatch h
  | .eq _ _, h => nomatch h
  | .sub _ _, h => nomatch h
  | .ex _, h => nomatch h
  | .holds _ _ _, h => nomatch h
  | .rsub _ _, h => nomatch h
  | .rex _, h => nomatch h
  | .neg p, h => in_binds p h
  | .or p q, h => match e : p.real n with
    | false => inList_append _ _ (.inl (in_binds p e))
    | true => inList_append _ _ (.inr (in_binds q (by
        have h : (p.real n && q.real n) = false := h
        rw [e] at h; exact h)))
  | .all m p, h => match decEq m n with
    | .isTrue e => or_true.2 (.inl (decide_eq_true e))
    | .isFalse e => or_true.2 (.inr (in_binds p (by
        have h : (!decide (m = n) && p.real n) = false := h
        rw [decide_eq_false e] at h; exact h)))
theorem keys_append {n : Nat} : (L L' : Cond) → inList n (L ++ L').keys = true → inList n L.keys = true ∨
    inList n L'.keys = true
  | [], _, h => .inr h
  | (_, _) :: L, L', h => (or_true.1 h).elim (fun h => .inl (or_true.2 (.inl h))) fun h =>
      (keys_append L L' h).imp (fun h => or_true.2 (.inr h)) id
/-- **A test.** Let the lists pass as the condition of φẑ (`condIs`). Let ls have only free letters of it, ẑ excepted,
    ls' have ẑ and its apparent letters, and ss the numbers of its V, Λ, 1, 2 and ι. If ls' and ss bring in no unknown
    of their own, φẑ is typically determinate under every assignment. -/
theorem determinate_of_settled {p : Form} {z : Nat} {ls ls' ss : Cond} (h : condIs p (ls ++ ls') ss = true)
    (o : (ls.coversAll ls' && ls.coversAll ss) = true) (hz : inList z ls'.keys = true)
    (hb : (p.binds.all fun n => inList n ls'.keys) = true)
    (hr : (ls.keys.all fun n => p.real n && !decide (n = z)) = true) (Γ : Kinds) : Determinate Γ p z := by
  intro D D' hD hD'
  have agree : ∀ n, inList n ls.keys = true → D.letter n = D'.letter n := fun n hn =>
    have a := and_true' (all_mem hr (mem_of_inList hn))
    have nz : n ≠ z := of_decide_eq_false (not_true a.2)
    (hD.real n nz a.1).trans (hD'.real n nz a.1).symm
  have s := condIs_settled h (and_true' o) agree hD.reads hD'.reads
  exact ⟨s.1 z hz, ⟨_, _, (and_true' h).1, fun n hn => (keys_append ls ls' hn).elim (agree n) (s.1 n), s.2⟩,
    fun n hn => s.1 n (all_mem hb (mem_of_inList (in_binds p hn)))⟩
/-- **When the three are one.** If φẑ has no apparent letter, and no V, Λ, 1, 2 or ι, then it is typically determinate as
    soon as it fixes the kind of z. (ls is a list in which all its letters occur.) -/
theorem determinate_of_fixes {p : Form} {z : Nat} {ls : List Nat} (w : p.within ls [] = true)
    (hr : p.binds = []) (h : FixesKind Γ p z) : Determinate Γ p z := by
  have r : ∀ n, p.real n = true := fun n => by
    cases e : p.real n with
    | true => rfl
    | false => have m := in_binds p e; rw [hr] at m; exact nomatch m
  have mv : ∀ D, Determination Γ p z D → Compat (Γ.put z (D.letter z)) p := fun D hD =>
    (compat_move w (fun n _ => by
      show D.letter n = if n = z then D.letter z else Γ.letter n
      by_cases e : n = z
      · subst e; exact (ite_eq_left rfl).symm
      · exact (hD.real n e (r n)).trans (ite_eq_right e).symm)
      fun _ hi => nomatch hi).1 hD.reads
  intro D D' hD hD'
  have e : D.letter z = D'.letter z := h _ _ (mv D hD) (mv D' hD')
  refine ⟨e, ⟨ls, [], w, fun n _ => ?_, fun _ hi => nomatch hi⟩, fun n hn => nomatch (r n).symm.trans hn⟩
  by_cases o : n = z
  · subst o; exact e
  · exact (hD.real n o (r n)).trans (hD'.real n o (r n)).symm
/-- (∃y) . ẑRy, R being the letter 2 and y the letter 5 -/
def hasRelatum : Form := .neg (.all 5 (.neg (.holds (.letter 0) (.letter 2) (.letter 5))))
/-- **Typically determinate functions.** The first two are PM's: ẑ = a (p. 421); and ẑ = t'x ∩ 1, where "t'x ∩ 1 is
    typically definite when x is given, whereas 1 is typically ambiguous" (p. 435). In the third, (∃y) . ẑRy, the
    apparent y has its kind from R. a and x are the letter 1. -/
theorem check_determinate : ∀ Γ, Determinate Γ (.eq (.letter 0) (.letter 1)) 0 ∧
    Determinate Γ (.eq (.letter 0) (.inter (Sign.letter 1).t (.one 0))) 0 ∧ Determinate Γ hasRelatum 0 := fun Γ =>
  ⟨determinate_of_settled (ls := [(1, .unk 0)]) (ls' := [(0, .unk 0)]) (ss := []) rfl rfl rfl rfl rfl Γ,
    determinate_of_settled (ls := [(1, .cls (.unk 0))]) (ls' := [(0, .cls (.cls (.unk 0)))]) (ss := [(0, .unk 0)])
      rfl rfl rfl rfl rfl Γ,
    determinate_of_settled (ls := [(2, .rel (.unk 0) (.unk 1))]) (ls' := [(0, .unk 0), (5, .unk 1)]) (ss := [])
      rfl rfl rfl rfl rfl Γ⟩
/-- (∃w) . w = ẑ, "there is something identical with z", w being the letter 5 -/
def existsEq : Form := .neg (.all 5 (.neg (.eq (.letter 5) (.letter 0))))
/-- **Ambiguous functions that fix the kind of z.** ẑ ∈ V, ẑ = 1 and (∃w) . w = ẑ are not determinate in their argument,
    under any assignment. PM says of V that it is "ambiguous as to type" (p. 229), and of 1 that it "is typically
    ambiguous" (p. 435). But each of them fixes the kind of z: V and 1 have a number here, and w is a letter, and to each
    belongs one kind, so that a part of the determination is made already. -/
theorem check_ambiguous : ∀ Γ,
    (¬ DeterminateArgument Γ (.mem (.letter 0) (.univ 0)) 0 ∧ FixesKind Γ (.mem (.letter 0) (.univ 0)) 0) ∧
    (¬ DeterminateArgument Γ (.eq (.letter 0) (.one 0)) 0 ∧ FixesKind Γ (.eq (.letter 0) (.one 0)) 0) ∧
    ¬ DeterminateArgument Γ existsEq 0 ∧ FixesKind Γ existsEq 0 := by
  have at0 : ∀ (Γ : Kinds) (k : Arg), (Γ.put 0 k).letter 0 = k := fun Γ k => Γ.put_self 0 k
  have ne : (Arg.ind .ind) ≠ .cls (.ind .ind) := fun h => nomatch h
  refine fun Γ => ⟨⟨fun h => ne ?_, (fixesKind_iff (q := .unk 0) (ls := []) (ss := [(0, .unk 0)]) rfl rfl).2 rfl Γ⟩,
    ⟨fun h => ne ?_, (fixesKind_iff (q := .cls (.cls (.unk 0))) (ls := []) (ss := [(0, .unk 0)]) rfl rfl).2 rfl Γ⟩,
    fun h => ne ?_, (fixesKind_iff (q := .unk 0) (ls := [(5, .unk 0)]) (ss := []) rfl rfl).2 rfl Γ⟩
  · have d : ∀ k, Determination Γ (.mem (.letter 0) (.univ 0)) 0 ⟨(Γ.put 0 k).letter, fun _ => k⟩ := fun k =>
      ⟨⟨.mem (.letter 0 (at0 Γ k)) (.univ 0 rfl)⟩, fun _ hn _ => Kinds.put_off k hn⟩
    exact h _ _ (d (.ind .ind)) (d (.cls (.ind .ind)))
  · have d : ∀ k, Determination Γ (.eq (.letter 0) (.one 0)) 0 ⟨(Γ.put 0 (.cls (.cls k))).letter, fun _ => k⟩ := fun k =>
      ⟨⟨.eq (.letter 0 (at0 Γ _)) (.one 0 rfl)⟩, fun _ hn _ => Kinds.put_off _ hn⟩
    exact cls_iff.1 (cls_iff.1 (h _ _ (d (.ind .ind)) (d (.cls (.ind .ind)))))
  · have d : ∀ k, Determination Γ existsEq 0 ((Γ.put 0 k).put 5 k) := fun k =>
      ⟨⟨.neg (.all 5 (.neg (.eq (.letter 5 (k := k) rfl) (.letter 0 rfl))))⟩, fun n hn hr => by
        have h5 : n ≠ 5 := fun e => by subst e; exact nomatch hr
        exact (Kinds.put_off (Γ := Γ.put 0 k) k h5).trans (Kinds.put_off k hn)⟩
    exact h _ _ (d (.ind .ind)) (d (.cls (.ind .ind)))
/-- **Which occurrences have one type is decided first.** In ẑ ∈ V . a ∈ V let the two V's have one number, 0. Then a
    settles the kind of ẑ, and the function is typically determinate. With the numbers 0 and 1 it is not even
    determinate in its argument. PM does not in general require one type for both: "it must not be assumed, unless
    required by the conditions of significance, that it is to receive the same typical determination in each case"
    (Vol. II, p. 12). a is the letter 1. -/
theorem check_numbering : ∀ Γ,
    Determinate Γ (.and (.mem (.letter 0) (.univ 0)) (.mem (.letter 1) (.univ 0))) 0 ∧
    ¬ DeterminateArgument Γ (.and (.mem (.letter 0) (.univ 0)) (.mem (.letter 1) (.univ 1))) 0 := by
  refine fun Γ => ⟨determinate_of_settled (ls := [(1, .unk 0)]) (ls' := [(0, .unk 0)]) (ss := [(0, .unk 0)])
    rfl rfl rfl rfl rfl Γ, fun h => ?_⟩
  have d : ∀ k, Determination Γ (.and (.mem (.letter 0) (.univ 0)) (.mem (.letter 1) (.univ 1))) 0
      ⟨(Γ.put 0 k).letter, fun i => if i = 0 then k else Γ.letter 1⟩ := fun k =>
    ⟨compat_and.2 ⟨⟨.mem (.letter 0 (Γ.put_self 0 k)) (.univ 0 rfl)⟩, ⟨.mem (.letter 1 rfl) (.univ 1 rfl)⟩⟩,
      fun _ hn _ => Kinds.put_off k hn⟩
  exact nomatch (h _ _ (d (.ind .ind)) (d (.cls (.ind .ind))) : Arg.ind .ind = .cls (.ind .ind))
/-- **An argument with an ambiguous sign of its own.** V₀, that is V with the number 0, is no value of ẑ ∈ V₀ under any
    determination: the two V's would have one number, and "V₀ ∈ V₀" cannot be read. V₁ is a value of it under some. -/
theorem check_value_univ : (∀ Γ D, ¬ Value Γ (.mem (.letter 0) (.univ 0)) 0 D (.univ 0)) ∧
    ∃ Γ D, Value Γ (.mem (.letter 0) (.univ 0)) 0 D (.univ 1) :=
  let Γ : Kinds := ⟨fun _ => .cls (.ind .ind), fun i => match i with
    | 0 => .cls (.ind .ind)
    | _ => .ind .ind⟩
  ⟨fun _ _ h => not_compat_univ_self 0 h.compat, Γ, Γ, ⟨⟨.mem (.letter 0 rfl) (.univ 0 rfl)⟩, fun _ _ _ => rfl⟩,
    ⟨.univ 1 rfl⟩, [], [1], rfl, fun _ _ => rfl, fun _ _ => rfl⟩
/-- **Why the apparent letters have names of their own.** In (ẑ = a) . (b) . b = b the kind of ẑ is settled by a. PM
    could print a for b: "there is no logical necessity to use different letters" (p. 18). But then our definition
    takes a for an apparent letter throughout, and leaves its kind open and that of ẑ with it. -/
theorem check_bound_names : ∀ Γ,
    DeterminateArgument Γ (.and (.eq (.letter 0) (.letter 1)) (.all 5 (.eq (.letter 5) (.letter 5)))) 0 ∧
    ¬ DeterminateArgument Γ (.and (.eq (.letter 0) (.letter 1)) (.all 1 (.eq (.letter 1) (.letter 1)))) 0 := by
  refine fun Γ => ⟨fun D D' h h' => ?_, fun h => ?_⟩
  · have e : ∀ D, Determination Γ (.and (.eq (.letter 0) (.letter 1)) (.all 5 (.eq (.letter 5) (.letter 5)))) 0 D →
        D.letter 0 = Γ.letter 1 := fun D h => (match (compat_and.1 h.reads).1 with
      | ⟨.eq a b⟩ => a.kd_eq.trans b.kd_eq.symm : D.letter 0 = D.letter 1).trans (h.real 1 (by decide) rfl)
    exact (e D h).trans (e D' h').symm
  · have d : ∀ k, Determination Γ (.and (.eq (.letter 0) (.letter 1)) (.all 1 (.eq (.letter 1) (.letter 1)))) 0
        ((Γ.put 0 k).put 1 k) := fun k =>
      ⟨compat_and.2 ⟨⟨.eq (.letter 0 rfl) (.letter 1 rfl)⟩, ⟨.all 1 (.eq (.letter 1 rfl) (.letter 1 rfl))⟩⟩,
        fun n hn hr => by
          have h1 : n ≠ 1 := fun e => by subst e; exact nomatch hr
          exact (Kinds.put_off (Γ := Γ.put 0 k) k h1).trans (Kinds.put_off k hn)⟩
    exact nomatch (h _ _ (d (.ind .ind)) (d (.cls (.ind .ind))) : Arg.ind .ind = .cls (.ind .ind))
/-- **Why `same_type_iff` is about two letters.** With one letter for both, the step from φx . φx to x ∈ t'x is right
    under every assignment, though ẑ = ẑ does not fix the kind of z. -/
theorem check_one_letter : ∀ Γ, (Compat Γ (.and (Form.at (.eq (.letter 0) (.letter 0)) 0 (.letter 1))
      (Form.at (.eq (.letter 0) (.letter 0)) 0 (.letter 1))) → Compat Γ (.mem (.letter 1) (Sign.letter 1).t)) ∧
    ¬ FixesKind Γ (.eq (.letter 0) (.letter 0)) 0 := fun Γ =>
  ⟨fun _ => ⟨.mem (.letter 1 rfl) (Reads.letter 1 rfl).t⟩, (check_fixesKind_examples Γ).2⟩
/-- **None of the three says that φẑ can be read.** ẑ ∈ ẑ has no determination, and so passes each of these tests. The
    theorems that need a reading of φẑ, φx or (z) . φz ask for it. -/
theorem check_unreadable : ∀ Γ, (∀ D, ¬ Determination Γ (.mem (.letter 0) (.letter 0)) 0 D) ∧
    Determinate Γ (.mem (.letter 0) (.letter 0)) 0 := fun _ =>
  ⟨fun _ h => not_compat_self 0 h.reads, fun _ _ h => absurd h.reads (not_compat_self 0)⟩
/-- **Two determinations in one formula.** x ∈ V . y ∈ V with a number for each V, and (∃w) . w = x : (∃v) . v = y with
    a letter for each scope, can be read with x an individual and y a class, and y ∈ t'x cannot. -/
theorem check_two_determinations63_13 : ∃ Γ : Kinds, Compat Γ (.and (.mem (.letter 1) (.univ 0)) (.mem (.letter 2)
      (.univ 1))) ∧ Compat Γ (.and (.neg (.all 5 (.neg (.eq (.letter 5) (.letter 1)))))
        (.neg (.all 6 (.neg (.eq (.letter 6) (.letter 2)))))) ∧ ¬ Compat Γ (.mem (.letter 2) (Sign.letter 1).t) := by
  let Γ : Kinds := ⟨fun n => match n with
    | 1 => .ind .ind
    | 5 => .ind .ind
    | _ => .cls (.ind .ind), fun n => match n with
    | 0 => .ind .ind
    | _ => .cls (.ind .ind)⟩
  exact ⟨Γ, compat_and.2 ⟨⟨.mem (.letter 1 rfl) (.univ 0 rfl)⟩, ⟨.mem (.letter 2 rfl) (.univ 1 rfl)⟩⟩,
    compat_and.2 ⟨⟨.neg (.all 5 (.neg (.eq (.letter 5 rfl) (.letter 1 rfl))))⟩,
      ⟨.neg (.all 6 (.neg (.eq (.letter 6 rfl) (.letter 2 rfl))))⟩⟩,
    fun h => nomatch (compat63_16_members 1 2).2.1.1 h⟩

/-! ## Formulas do not distinguish identical things -/

section Extensional
variable [Reducibility S] {H : QF V} {ρ ρ' : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n)))
  (hρ' : ∀ n, QThm S (symGiven (ρ' n)))
include hρ hρ'
/-- If under H the values ρ and ρ' of the letters are identical, then so is what a sign stands for. -/
theorem Reads.eqUnder (h : ∀ n, QThm S (QF.imp H (ρ n =ₖ ρ' n))) : {t : Sign} → {k : Arg} → (r : Reads Γ t k) →
    QThm S (QF.imp H (r.den ρ =ₖ r.den ρ'))
  | _, _, .letter n e => by cases e; exact h n
  | _, _, .univ _ _ => qput ((Arg.isKind _).reflX qgivenUniv)
  | _, _, .null _ _ => qput ((Arg.isKind _).reflX qgivenNull)
  | _, _, .one _ _ => qput ((Arg.isKind _).reflX (Arg.given_of_ext qextOne))
  | _, _, .two _ _ => qput ((Arg.isKind _).reflX (Arg.given_of_ext qextTwo))
  | _, _, .iota _ _ => qput ((Arg.isKind _).reflX qgivenIota)
  | _, _, .compl a => qsymEqH (a.compl.given hρ) (a.compl.given hρ') fun φ => qimpIffTransL ((den_meaning hρ).compl a φ)
      (qimpIffTransR (qnegUnder (qsyl (Reads.eqUnder h a) (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ').compl a φ)))
  | _, _, .union a b => qsymEqH ((a.union b).given hρ) ((a.union b).given hρ') fun φ => qimpIffTransL
      ((den_meaning hρ).union a b φ) (qimpIffTransR (qorUnder (qsyl (Reads.eqUnder h a) (qextMemCls _ _ _))
          (qsyl (Reads.eqUnder h b) (qextMemCls _ _ _)))
        (qiffSymm ((den_meaning hρ').union a b φ)))
  | _, _, .inter a b => qsymEqH ((a.inter b).given hρ) ((a.inter b).given hρ') fun φ => qimpIffTransL
      ((den_meaning hρ).inter a b φ) (qimpIffTransR (Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h a)
          (qextMemCls _ _ _)) (qsyl (Reads.eqUnder h b) (qextMemCls _ _ _)))
        (qiffSymm ((den_meaning hρ').inter a b φ)))
  | _, _, .unit a => qsymEqH (a.unit.given hρ) (a.unit.given hρ') fun φ => qimpIffTransL ((den_meaning hρ).unit a φ)
      (qimpIffTransR (qsyl (Reads.eqUnder h a) ((Arg.isKind _).congrR _ _ _)) (qiffSymm ((den_meaning hρ').unit a φ)))
  | _, _, .sum a => qsyl (Reads.eqUnder h a) (qmapSum _ _)
  | _, _, .dom a => qsyl (Reads.eqUnder h a) (qkfunDom.2 _ _)
  | _, _, .cdom a => qsyl (Reads.eqUnder h a) (qkfunCdom.2 _ _)
  | _, _, .fld a => qsyl (Reads.eqUnder h a) (qkfunField.2 _ _)
  | _, _, .ref a => qsymEqRH (a.ref.given hρ) (a.ref.given hρ') fun φ θ => qimpIffTransL ((den_meaning hρ).ref a φ θ)
      (qimpIffTransR (Kind.qimpAll fun _ => qimpIffIffCongr (qput (QL.t4_2 _)) (qsyl (Reads.eqUnder h a)
          (qextHoldsAny _ _ _ _)))
        (qiffSymm ((den_meaning hρ').ref a φ θ)))
  | _, _, .limDom a b => qsymEqRH ((a.limDom b).given hρ) ((a.limDom b).given hρ') fun φ θ => qimpIffTransL
      ((den_meaning hρ).limDom a b φ θ) (qimpIffTransR (Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h a)
          (qextMemCls _ _ _))
        (qsyl (Reads.eqUnder h b) (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ').limDom a b φ θ)))
  | _, _, .limCdom a b => qsymEqRH ((a.limCdom b).given hρ) ((a.limCdom b).given hρ') fun φ θ => qimpIffTransL
      ((den_meaning hρ).limCdom a b φ θ) (qimpIffTransR (Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h a)
          (qextHoldsAny _ _ _ _))
        (qsyl (Reads.eqUnder h b) (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ').limCdom a b φ θ)))
  | _, _, .limBoth a b c => qsymEqRH ((a.limBoth b c).given hρ) ((a.limBoth b c).given hρ') fun φ θ =>
      qimpIffTransL ((den_meaning hρ).limBoth a b c φ θ) (qimpIffTransR (Kind.qimpAndIffCongr (Kind.qimpAndIffCongr
        (qsyl (Reads.eqUnder h a) (qextMemCls _ _ _)) (qsyl (Reads.eqUnder h b) (qextHoldsAny _ _ _ _)))
            (qsyl (Reads.eqUnder h c) (qextMemCls _ _ _)))
        (qiffSymm ((den_meaning hρ').limBoth a b c φ θ)))
  | _, _, .arrow a b => qsymEqRH ((a.arrow b).given hρ) ((a.arrow b).given hρ') fun φ θ => qimpIffTransL
      ((den_meaning hρ).arrow a b φ θ) (qimpIffTransR (Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h a)
          (qextMemCls _ _ _))
        (qsyl (Reads.eqUnder h b) (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ').arrow a b φ θ)))
  | _, _, .pair a b => qsymEqRH ((a.pair b).given hρ) ((a.pair b).given hρ') fun φ θ => qimpIffTransL
      ((den_meaning hρ).pair a b φ θ) (qimpIffTransR (Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h a)
          ((Arg.isKind _).congrR _ _ _))
        (qsyl (Reads.eqUnder h b) ((Arg.isKind _).congrR _ _ _))) (qiffSymm ((den_meaning hρ').pair a b φ θ)))
  | _, _, .img a b => qsymEqH ((a.img b).given hρ) ((a.img b).given hρ') fun φ =>
      qimpIffTransL ((den_meaning hρ).img a b φ)
      (qimpIffTransR (Kind.qimpEx fun _ => Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h b) (qextMemCls _ _ _))
        (qsyl (Reads.eqUnder h a) (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ').img a b φ)))
  | _, _, .rinter a b => qsymEqRH ((a.rinter b).given hρ) ((a.rinter b).given hρ') fun φ θ => qimpIffTransL
      ((den_meaning hρ).rinter a b φ θ) (qimpIffTransR (Kind.qimpAndIffCongr (qsyl (Reads.eqUnder h a)
          (qextHoldsAny _ _ _ _))
        (qsyl (Reads.eqUnder h b) (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ').rinter a b φ θ)))
  | _, _, .rsum a => qsyl (Reads.eqUnder h a) (qkfunRSum.2 _ _)
  | _, _, .cl a => qsyl (Reads.eqUnder h a) (qrelCl.1.2 _ _)
  | _, _, .rl a => qsyl (Reads.eqUnder h a) (qrelRl.1.2 _ _)
end Extensional
/-- And what a formula asserts of the one and of the other is equivalent. -/
theorem PReads.iffUnder [Reducibility S] {H : QF V} : {p : Form} → (r : PReads Γ p) → {ρ ρ' : Env V Γ} →
    (∀ n, QThm S (symGiven (ρ n))) → (∀ n, QThm S (symGiven (ρ' n))) → (∀ n, QThm S (QF.imp H (ρ n =ₖ ρ' n))) →
    QThm S (QF.imp H (QF.iff (r.den ρ) (r.den ρ')))
  | _, .mem a b, _, _, hρ, hρ', h => qimpIffTrans (qsyl (a.eqUnder hρ hρ' h) (qextMem _ _ _))
      (qsyl (b.eqUnder hρ hρ' h) (qextMemCls _ _ _))
  | _, .eq a b, _, _, hρ, hρ', h => qimpIffTrans (qsyl (a.eqUnder hρ hρ' h) ((Arg.isKind _).congrL _ _ _))
      (qsyl (b.eqUnder hρ hρ' h) ((Arg.isKind _).congrR _ _ _))
  | _, .sub a b, _, _, hρ, hρ', h => qimpIffTrans (qsyl (a.eqUnder hρ hρ' h) (qextSubL _ _ _))
      (qsyl (b.eqUnder hρ hρ' h) (qextSubR _ _ _))
  | _, .ex a, _, _, hρ, hρ', h => qsyl (a.eqUnder hρ hρ' h) (qextNonempty _ _)
  | _, .holds a r b, _, _, hρ, hρ', h => qimpIffTrans (qsyl (a.eqUnder hρ hρ' h) (qextHoldsL _ _ _ _))
      (qimpIffTrans (qsyl (r.eqUnder hρ hρ' h) (qextHoldsAny _ _ _ _)) (qsyl (b.eqUnder hρ hρ' h) (qextHoldsR _ _ _ _)))
  | _, .rsub a b, _, _, hρ, hρ', h => qimpIffTrans (qsyl (a.eqUnder hρ hρ' h) (qextRSubL _ _ _))
      (qsyl (b.eqUnder hρ hρ' h) (qextRSubR _ _ _))
  | _, .rex a, _, _, hρ, hρ', h => qsyl (a.eqUnder hρ hρ' h) (qextRNonempty _ _)
  | _, .neg a, _, _, hρ, hρ', h => qnegUnder (a.iffUnder hρ hρ' h)
  | _, .or a b, _, _, hρ, hρ', h => qorUnder (a.iffUnder hρ hρ' h) (b.iffUnder hρ hρ' h)
  | _, .all n a, ρ, ρ', hρ, hρ', h => Kind.qimpAll fun φ => by
    have g := (Arg.isKind (S := S) (Γ.letter n)).red_p φ
    refine a.iffUnder (Env.given_put hρ g) (Env.given_put hρ' g) fun m => ?_
    show QThm S (QF.imp H ((if h : n = m then h ▸ Arg.app _ φ else ρ m) =ₖ if h : n = m then h ▸ Arg.app _ φ else ρ' m))
    split
    · next e => cases e; exact qput ((Arg.isKind _).reflX g)
    · exact h m
/-- ✱10·1 for a formula of the fragment: (z) . φz . ⊃ . φX, for an X that a predicative function gives. -/
theorem all_instance [Reducibility S] {p : Form} (r : PReads Γ p) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n)))
    (z : Nat) {X : Sym V (Γ.letter z)} (hX : QThm S (symGiven X)) :
    QThm S (imp (symAll fun Y => r.den (ρ.put z Y)) (r.den (ρ.put z X))) :=
  QThm.mp hX (QThm.mp (q10_11 fun φ => qsyl (qsyl (r.iffUnder (Env.given_put hρ hX)
      (Env.given_put hρ ((Arg.isKind _).red_p φ)) (fun m => by
        show QThm S (imp (X =ₖ Arg.app _ φ) ((if h : z = m then h ▸ X else ρ m) =ₖ
          if h : z = m then h ▸ Arg.app _ φ else ρ m))
        split
        · next e => cases e; exact QL.t2_08 _
        · exact qput ((Arg.isKind _).reflX (hρ m)))) (QL.t3_27 _ _))
    (QThm.mp (q10_1 (fun φ => r.den (ρ.put z (Arg.app _ φ))) φ) (QL.t2_06 _ _ _))) (qiffMp (q10_23 _ _)))

/-! ## What φy says -/
section Value
/-- What a letter stands for. -/
theorem Reads.den_letter {n : Nat} {j : Arg} (r : Reads Γ (.letter n) j) (ρ : Env V Γ) (e : Γ.letter n = j) :
    r.den ρ = e ▸ ρ n := by cases r with | letter _ h => rfl
theorem Reads.den_eq {t u : Sign} (e : t = u) {j : Arg} (r : Reads Γ t j) (r' : Reads Γ u j) (ρ : Env V Γ) :
    r.den ρ = r'.den ρ := by subst e; rw [r.eq_of r']
theorem cast_twice {a b j : Arg} (h : a = b) (h1 : a = j) (h2 : b = j) (X : Sym V b) :
    (h1 ▸ (h ▸ X : Sym V a) : Sym V j) = h2 ▸ X := by cases h; cases h1; rfl
theorem Env.put_off (ρ : Env V Γ) {n m : Nat} (X : Sym V (Γ.letter n)) (h : n ≠ m) : ρ.put n X m = ρ m :=
    dite_eq_right h
theorem Env.put_self (ρ : Env V Γ) (n : Nat) (X : Sym V (Γ.letter n)) : ρ.put n X n = X := dite_eq_left rfl
variable {z y : Nat} (h : Γ.letter z = Γ.letter y)
/-- If φy can be read, so can φẑ, z being of the kind of y. -/
def Reads.unAt {t : Sign} {j : Arg} (r : Reads Γ (t.at z (.letter y)) j) : Reads Γ t j :=
  .ofAt (.letter y rfl) h (fun _ _ => rfl) (fun _ => rfl) r
@[inherit_doc Reads.unAt] def PReads.unAt {p : Form} (r : PReads Γ (p.at z (.letter y))) : PReads Γ p :=
  .ofAt (.letter y rfl) h (fun _ _ => rfl) (fun _ => rfl) r
/-- φy says of y what φẑ says of z when z has the value of y: for a sign, -/
theorem Reads.den_ofAt {ρ1 ρ2 : Env V Γ} (h1 : ∀ m, m ≠ z → ρ1 m = ρ2 m) (h2 : ρ2 z = h ▸ ρ1 y) :
    {t : Sign} → {j : Arg} → (r : Reads Γ (t.at z (.letter y)) j) → (Reads.unAt h r).den ρ2 = r.den ρ1
  | .letter n, j, r => by
    have k : Γ.letter n = j := (Reads.unAt h r).kd_eq
    refine ((Reads.unAt h r).den_letter ρ2 k).trans ?_
    by_cases e : n = z
    · subst e
      have k' : Γ.letter y = j := h.symm.trans k
      exact ((congrArg (fun X => (k ▸ X : Sym V j)) h2).trans (cast_twice h k k' _)).trans
        (r.den_eq (ite_eq_left rfl) (.letter y k') ρ1).symm
    · exact (congrArg (fun X => (k ▸ X : Sym V j)) (h1 n e)).symm.trans
        (r.den_eq (ite_eq_right e) (.letter n k) ρ1).symm
  | .univ _, _, .univ _ _ => rfl
  | .null _, _, .null _ _ => rfl
  | .one _, _, .one _ _ => rfl
  | .two _, _, .two _ _ => rfl
  | .compl _, _, .compl r => by
    show symCompl ((Reads.unAt h r).den ρ2) =
      symCompl (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .union _ _, _, .union r r1 => by
    show symUnion ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symUnion (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .inter _ _, _, .inter r r1 => by
    show symInter ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symInter (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .unit _, _, .unit r => by
    show symUnit ((Reads.unAt h r).den ρ2) =
      symUnit (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .sum _, _, .sum r => by
    show symSum ((Reads.unAt h r).den ρ2) =
      symSum (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .dom _, _, .dom r => by
    show symDomCls ((Reads.unAt h r).den ρ2) =
      symDomCls (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .cdom _, _, .cdom r => by
    show symCdomCls ((Reads.unAt h r).den ρ2) =
      symCdomCls (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .fld _, _, .fld r => by
    show symFldCls ((Reads.unAt h r).den ρ2) =
      symFldCls (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .ref _, _, .ref r => by
    show symReferents ((Reads.unAt h r).den ρ2) =
      symReferents (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .limDom _ _, _, .limDom r r1 => by
    show symLimDom ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symLimDom (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .limCdom _ _, _, .limCdom r r1 => by
    show symLimCdom ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symLimCdom (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .limBoth _ _ _, _, .limBoth r r1 r2 => by
    show symLimBoth ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) ((Reads.unAt h r2).den ρ2) =
      symLimBoth (r.den ρ1) (r1.den ρ1) (r2.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1, Reads.den_ofAt h1 h2 r2]
  | .arrow _ _, _, .arrow r r1 => by
    show symArrow ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symArrow (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .pair _ _, _, .pair r r1 => by
    show symPair ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symPair (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .img _ _, _, .img r r1 => by
    show symImg ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symImg (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .rinter _ _, _, .rinter r r1 => by
    show symRInter ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) =
      symRInter (r.den ρ1) (r1.den ρ1)
    rw [Reads.den_ofAt h1 h2 r, Reads.den_ofAt h1 h2 r1]
  | .rsum _, _, .rsum r => by
    show symRSum ((Reads.unAt h r).den ρ2) =
      symRSum (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .cl _, _, .cl r => by
    show symParts (fun β α => symSub β α) ((Reads.unAt h r).den ρ2) =
      symParts (fun β α => symSub β α) (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .rl _, _, .rl r => by
    show symParts (fun R P => symRSub R P) ((Reads.unAt h r).den ρ2) =
      symParts (fun R P => symRSub R P) (r.den ρ1)
    rw [Reads.den_ofAt h1 h2 r]
  | .iota _, _, .iota _ _ => rfl
/-- and for a formula of which neither letter is an apparent letter. -/
theorem PReads.den_at : {p : Form} → p.real z = true → p.real y = true → (r : PReads Γ (p.at z (.letter y))) →
    {ρ1 ρ2 : Env V Γ} → (∀ m, m ≠ z → ρ1 m = ρ2 m) → (ρ2 z = h ▸ ρ1 y) →
    QThm S (QF.iff (r.den ρ1) ((PReads.unAt h r).den ρ2))
  | .mem _ _, _, _, .mem r r1, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symMem (r.den ρ1) (r1.den ρ1))
      (symMem ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r, Reads.den_ofAt h h1 h2 r1]; exact QL.t4_2 _
  | .eq _ _, _, _, .eq r r1, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symEq (r.den ρ1) (r1.den ρ1))
      (symEq ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r, Reads.den_ofAt h h1 h2 r1]; exact QL.t4_2 _
  | .sub _ _, _, _, .sub r r1, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symSub (r.den ρ1) (r1.den ρ1))
      (symSub ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r, Reads.den_ofAt h h1 h2 r1]; exact QL.t4_2 _
  | .ex _, _, _, .ex r, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symNonempty (r.den ρ1))
      (symNonempty ((Reads.unAt h r).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r]; exact QL.t4_2 _
  | .holds _ _ _, _, _, .holds r r1 r2, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symHolds (r.den ρ1) (r1.den ρ1) (r2.den ρ1))
      (symHolds ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2) ((Reads.unAt h r2).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r, Reads.den_ofAt h h1 h2 r1, Reads.den_ofAt h h1 h2 r2]; exact QL.t4_2 _
  | .rsub _ _, _, _, .rsub r r1, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symRSub (r.den ρ1) (r1.den ρ1))
      (symRSub ((Reads.unAt h r).den ρ2) ((Reads.unAt h r1).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r, Reads.den_ofAt h h1 h2 r1]; exact QL.t4_2 _
  | .rex _, _, _, .rex r, ρ1, ρ2, h1, h2 => by
    show QThm S (QF.iff (symRNonempty (r.den ρ1))
      (symRNonempty ((Reads.unAt h r).den ρ2)))
    rw [Reads.den_ofAt h h1 h2 r]; exact QL.t4_2 _
  | .neg p, hz, hy, .neg r, _, _, h1, h2 => qiffNeg (PReads.den_at (p := p) hz hy r h1 h2)
  | .or _ _, hz, hy, .or r r1, _, _, h1, h2 => qorIffCongr (PReads.den_at (and_true' hz).1 (and_true' hy).1 r h1 h2)
      (PReads.den_at (and_true' hz).2 (and_true' hy).2 r1 h1 h2)
  | .all n _, hz, hy, .all _ r, ρ1, ρ2, h1, h2 => q10_11_271 fun φ =>
    have nz : n ≠ z := fun e => nomatch (decide_eq_true e).symm.trans (not_true (and_true' hz).1)
    have ny : n ≠ y := fun e => nomatch (decide_eq_true e).symm.trans (not_true (and_true' hy).1)
    PReads.den_at (and_true' hz).2 (and_true' hy).2 r (fun m hm => by
        show (if h : n = m then h ▸ Arg.app _ φ else ρ1 m) = if h : n = m then h ▸ Arg.app _ φ else ρ2 m
        split
        · rfl
        · exact h1 m hm)
      ((ρ2.put_off _ nz).trans (h2.trans (congrArg (fun X => (h ▸ X : Sym V _)) (ρ1.put_off _ ny).symm)))
end Value

/-! ## ✱63·107, ·108 and ·109 -/

/-- ✱10·1 at y: if φẑ can be read of things of the kind of y, then (z) . φz . ⊃ . φy, y being given. -/
theorem all_at_letter [Reducibility S] {p : Form} {z y : Nat} (hz : p.real z = true) (hy : p.real y = true)
    (h : Γ.letter z = Γ.letter y) (r : PReads Γ (.all z p)) (r' : PReads Γ (p.at z (.letter y))) {ρ : Env V Γ}
    (hρ : ∀ n, QThm S (symGiven (ρ n))) : QThm S (imp (r.den ρ) (r'.den ρ)) := match r with
  | .all _ q => by
    cases q.eq_of (PReads.unAt h r')
    have g : ∀ {a b : Arg} (e : a = b) (X : Sym V b), QThm S (symGiven X) → QThm S (symGiven (e ▸ X : Sym V a)) :=
      fun e _ hX => by cases e; exact hX
    exact qsyl (all_instance _ hρ z (g h (ρ y) (hρ y))) (qiffMpr (PReads.den_at h hz hy r'
      (fun _ hm => (ρ.put_off _ fun e => hm e.symm).symm) (ρ.put_self z _)))
/-- **✱63·107 with one determination throughout.** Γ gives one kind to every letter and number, and ρ one value to every
    letter, both in (z) . φz and in φy. If y is of the kind of z, neither being an apparent letter of φẑ, and (z) . φz is
    a theorem, then φy can be read and is a theorem. Nothing else is asked of φẑ, and no f(φy) is needed. That φẑ is
    determinate in its argument would not be enough, if the rest might change from the one to the other
    (`check_couples`). -/
theorem true_part_of_one [Reducibility S] {p : Form} {z y : Nat} (hz : p.real z = true) (hy : p.real y = true)
    (h : Γ.letter z = Γ.letter y) (r : PReads Γ (.all z p)) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n)))
    (ha : QThm S (r.den ρ)) : ∃ r' : PReads Γ (p.at z (.letter y)), QThm S (r'.den ρ) := match r with
  | .all _ a => let r' : PReads Γ (p.at z (.letter y)) := .toAt (.letter y rfl) h (fun _ _ => rfl) (fun _ => rfl) a
    ⟨r', QThm.mp ha (all_at_letter hz hy h (.all z a) r' hρ)⟩
/-- The same in the words of `values_of_one`: let φy be a value of φẑ under a determination. If (z) . φz is a theorem
    with the kinds of this determination, for some admissible values, then φy is one with these kinds and values. -/
theorem true_value [Reducibility S] {p : Form} {z y : Nat} {D : Kinds} (hz : p.real z = true) (hy : p.real y = true)
    (v : Value Γ p z D (.letter y)) (r : PReads D (.all z p)) {ρ : Env V D} (hρ : ∀ n, QThm S (symGiven (ρ n)))
    (ha : QThm S (r.den ρ)) : ∃ r' : PReads D (p.at z (.letter y)), QThm S (r'.den ρ) :=
  have ⟨a⟩ := v.argument
  have ⟨_, _, w, h, _⟩ := v.outside
  true_part_of_one hz hy (a.kd_eq.symm.trans (h y w)) r hρ ha
/-- **✱63·107.** Let φẑ fix the kind of z, y being no apparent letter of it. If (z) . φz is a theorem, and φy occurs in
    a formula q that can be read, then φy can be read and is a theorem. q itself need not be true: this is PM's f(φy).
    That φy can be read is what gives z and y one kind. -/
theorem true_part [Reducibility S] {p q : Form} {z y : Nat} (hz : p.real z = true) (hy : p.real y = true)
    (hd : FixesKind Γ p z) (r : PReads Γ (.all z p)) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n)))
    (ha : QThm S (r.den ρ)) (o : Part (p.at z (.letter y)) q) (c : Compat Γ q) :
    ∃ r' : PReads Γ (p.at z (.letter y)), QThm S (r'.den ρ) :=
  match r, o.compat c with
  | .all _ r, ⟨r'⟩ =>
    have same : Compat (Γ.put z (Γ.letter z)) p := (compat_at (.letter z rfl)).1
      ⟨.toAt (.letter z rfl) rfl (fun _ _ => rfl) (fun _ => rfl) r⟩
    ⟨r', QThm.mp ha (all_at_letter hz hy (hd _ _ same ((compat_at (.letter y rfl)).1 ⟨r'⟩)) (.all z r) r' hρ)⟩
/-- And the printed ✱63·107, (z) . φz : q : ⊃ . φy, whatever q is: for a φẑ that fixes the kind of z under every
    assignment it is true wherever it can be read. -/
theorem everywhere63_107 {p : Form} (q : Form) {z y : Nat} (hz : p.real z = true) (hy : p.real y = true)
    (hd : ∀ Γ, FixesKind Γ p z) : Everywhere (.imp (.and (.all z p) q) (p.at z (.letter y))) :=
  fun _ _ _ Γ r _ hρ => match compat_imp.1 ⟨r⟩ with
  | ⟨c, ⟨r'⟩⟩ => match compat_and.1 c with
    | ⟨⟨.all _ a⟩, ⟨b⟩⟩ => by
      cases r.eq_of ((PReads.and (.all z a) b).imp r')
      have same : Compat (Γ.put z (Γ.letter z)) p := (compat_at (.letter z rfl)).1
        ⟨.toAt (.letter z rfl) rfl (fun _ _ => rfl) (fun _ => rfl) a⟩
      exact qsyl (QL.t3_26 _ _) (all_at_letter hz hy (hd Γ _ _ same ((compat_at (.letter y rfl)).1 ⟨r'⟩)) (.all z a)
          r' hρ)
/-- **✱63·108**, from ✱63·107 and ✱63·102, "(z) . z ∈ t'x", as in PM's hint, φẑ being ẑ ∈ t'x: if y ∈ t'x occurs in a
    formula that can be read, it can be read and is a theorem. z is a letter of the kind of x, so that ✱63·102 can be
    read with it. (`use63_108` has the same without ✱63·107.) -/
theorem true_type_part [Reducibility S] {q : Form} {x y z : Nat} (hx : x ≠ z) (k : Γ.letter x = Γ.letter z)
    {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) (o : Part (.mem (.letter y) (Sign.letter x).t) q)
    (c : Compat Γ q) : ∃ r : PReads Γ (.mem (.letter y) (Sign.letter x).t), QThm S (r.den ρ) := by
  have e : (Form.mem (.letter z) (Sign.letter x).t).at z (.letter y) = .mem (.letter y) (Sign.letter x).t := by
    show Form.mem (if z = z then .letter y else .letter z) (Sign.t (if x = z then .letter y else .letter x)) = _
    rw [ite_eq_left rfl, ite_eq_right hx]
  have r : PReads Γ (.all z (.mem (.letter z) (Sign.letter x).t)) := .all z (.mem (.letter z k.symm)
      (Reads.letter x rfl).t)
  have hd : FixesKind Γ (.mem (.letter z) (Sign.letter x).t) z := fun k l hk hl => by
    have a := (compat63_16_members x z).2.1.1 hk; have b := (compat63_16_members x z).2.1.1 hl
    rw [Kinds.put_self, Kinds.put_off _ hx] at a b; exact a.symm.trans b
  have t := true_part (p := .mem (.letter z) (Sign.letter x).t) (y := y) rfl rfl hd r hρ
    (Everywhere.all z (everywhere_mem _ _) S Γ r ρ hρ) (e.symm ▸ o) c
  exact e ▸ t
/-- **✱63·109**, from ✱63·107 and ✱63·1, "(z) . z ∈ t₀'α", in the same way, φẑ being ẑ ∈ t₀'α. -/
theorem true_member_part [Reducibility S] {q : Form} {α y z : Nat} (hα : α ≠ z) (k : Γ.letter α = .cls (Γ.letter z))
    {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) (o : Part (.mem (.letter y) (Sign.letter α).t0) q)
    (c : Compat Γ q) : ∃ r : PReads Γ (.mem (.letter y) (Sign.letter α).t0), QThm S (r.den ρ) := by
  have e : (Form.mem (.letter z) (Sign.letter α).t0).at z (.letter y) = .mem (.letter y) (Sign.letter α).t0 := by
    show Form.mem (if z = z then .letter y else .letter z) (Sign.t0 (if α = z then .letter y else .letter α)) = _
    rw [ite_eq_left rfl, ite_eq_right hα]
  have r : PReads Γ (.all z (.mem (.letter z) (Sign.letter α).t0)) := .all z (.mem (.letter z rfl)
      (Reads.letter α k).t0)
  have hd : FixesKind Γ (.mem (.letter z) (Sign.letter α).t0) z := fun k l hk hl => by
    have a := (compat63_5_members z α).1.1 hk; have b := (compat63_5_members z α).1.1 hl
    rw [Kinds.put_self, Kinds.put_off _ hα] at a b; exact congrArg mem1 (a.symm.trans b)
  have t := true_part (p := .mem (.letter z) (Sign.letter α).t0) (y := y) rfl rfl hd r hρ
    (Everywhere.all z (everywhere_mem _ _) S Γ r ρ hρ) (e.symm ▸ o) c
  exact e ▸ t
/-- ✱63·109 as `use63_108` has ✱63·108, without a further letter: if y ∈ t₀'α occurs in a formula that can be read, it
    can be read and is a theorem. -/
theorem use63_109 (α y : Sign) {p : Form} (h : Part (.mem y α.t0) p) [Reducibility S] (hp : Compat Γ p)
    {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : ∃ r : PReads Γ (.mem y α.t0), QThm S (r.den ρ) :=
  (h.compat hp).elim fun r => ⟨r, everywhere_mem y α S Γ r ρ hρ⟩
/-- The printed ✱63·13, ✱63·104 and ✱63·108, q being φx . φy, or φx . ∼φy, or f(y ∈ t'x): they are true wherever they
    can be read, whatever q is, because y ∈ t'x is. -/
theorem everywhere63_13 (q : Form) (x y : Sign) : Everywhere (.imp q (.mem y x.t)) := (everywhere_mem y (.unit x)).imp
/-- The printed ✱63·109, q being f(y ∈ t₀'α), likewise. -/
theorem everywhere63_109 (q : Form) (α y : Sign) : Everywhere (.imp q (.mem y α.t0)) := (everywhere_mem y α).imp
/-- ∃!−ι'ẑ, "there is something besides z". Nothing in it says of what type z is. -/
def another : Form := .ex (.compl (.unit (.letter 0)))
/-- **If φẑ does not fix the kind of z, ✱63·107 can fail.** Take ∃!−ι'ẑ for φẑ and "φy ∨ ∼φy" for f(φy). The printed
    implication can be read with z a class and y an individual. Where there is only one individual, every class has
    another besides it, and the individual has not: so the implication is not true wherever it can be read. -/
theorem not_true_part : (¬ ∀ Γ, FixesKind Γ another 0) ∧ ¬ Everywhere (.imp (.and (.all 0 another)
    (.or (another.at 0 (.letter 1)) (.neg (another.at 0 (.letter 1))))) (another.at 0 (.letter 1))) := by
  refine ⟨fun h => (nomatch (fixesKind_iff (q := .unk 0) (ls := []) (ss := []) rfl rfl).1 h), fun h => ?_⟩
  let Γ : Kinds := ⟨fun n => match n with | 0 => .cls (.ind .ind) | _ + 1 => .ind .ind, fun _ => .ind .ind⟩
  let ρ : Env oneModel.den Γ := fun n => match n with
    | 0 => (symNull : Sym oneModel.den (.cls (.ind .ind)))
    | _ + 1 => (show oneModel.den .ind from ())
  let a : PReads Γ another := .ex (.compl (.unit (.letter 0 rfl)))
  let b : PReads Γ (another.at 0 (.letter 1)) := .ex (.compl (.unit (.letter 1 rfl)))
  exact not_qthm_of_countermodel oneModel (by decide +kernel) (h (redOnly oneModel.den)
      Γ (((PReads.all 0 a).and (.or b (.neg b))).imp b) ρ
    fun n => match n with
    | 0 => qgivenNull
    | _ + 1 => (Arg.isKind (S := redOnly oneModel.den) (.ind .ind)).red_p (show oneModel.den .ind from ()))

/-- If any two things of the type a are identical, there are no couples of them: ∼∃!2 (✱54·101). -/
theorem no_couples [Reducibility S] {a : Ty} (h : ∀ x y : V a, QThm S (ident x y)) : QThm S (.neg (twoOf V a)) :=
  have no : ∀ {b : Ty} {F : V b → QF V}, (∀ x, QThm S (.neg (F x))) → QThm S (.neg (ex F)) :=
    fun h => QThm.mp (q10_11 h) (qiffMpr (q10_252 _))
  have mt : ∀ {p q : QF V}, QThm S (.neg q) → QThm S (imp p q) → QThm S (.neg p) :=
    fun h i => QThm.mp h (QThm.mp i (QL.t2_16 _ _))
  no fun α => mt (no fun x => no fun y => mt (QThm.mp (h x y) (QL.t2_12 _)) (QL.t3_26 _ _))
    (qiffMp (q54_101 (Arg.app (.cls (.ind a)) α)))
/-- (ẑ = a) . ∃!2, "z is a, and there are couples": a is the letter 1, and 0 the number of 2 -/
def sameAndCouples : Form := .and (.eq (.letter 0) (.letter 1)) (.ex (.two 0))
/-- **To be determinate in its argument is not enough for ✱63·107.** In (ẑ = a) . ∃!2 the kind of ẑ is settled by a, and
    the type of 2 is open. So under every assignment it is determinate in its argument and not typically determinate.
    Let there be one individual, a. With 2 for the couples of classes of individuals (the determination D), (z) . φz and
    φa are theorems. With 2 for the couples of individuals (D'), ∼φa is one. φa is a value of φẑ under both, and both
    give every letter the same kind. The proof uses the variables of `oneModel`; the theorems are had in every system over
    these variables with ✱12·1 and ✱12·11, the first two for all admissible values, ∼φa for all values. PM would speak
    of two functions: "if a symbolic form contains symbols of ambiguous
    type it represents different propositional functions according as the types of its ambiguous symbols are differently
    adjusted" (Vol. II, p. xv). -/
theorem check_couples :
    (∀ Γ, DeterminateArgument Γ sameAndCouples 0 ∧ ¬ Determinate Γ sameAndCouples 0) ∧
    ∃ Γ D D' : Kinds, Value Γ sameAndCouples 0 D (.letter 1) ∧ Value Γ sameAndCouples 0 D' (.letter 1) ∧
      D.letter = D'.letter ∧
      ∃ (r : PReads D (.all 0 sameAndCouples)) (s : PReads D (sameAndCouples.at 0 (.letter 1)))
        (s' : PReads D' (sameAndCouples.at 0 (.letter 1))), ∀ (S : Sys oneModel.den) [Reducibility S],
        (∀ ρ : Env oneModel.den D, (∀ n, QThm S (symGiven (ρ n))) → QThm S (r.den ρ) ∧ QThm S (s.den ρ)) ∧
        ∀ ρ : Env oneModel.den D', QThm S (.neg (s'.den ρ)) := by
  refine ⟨fun Γ => ⟨fun D D' h h' => ?_, fun h => ?_⟩, ?_⟩
  · have e : ∀ D, Determination Γ sameAndCouples 0 D → D.letter 0 = Γ.letter 1 := fun D h =>
      (match (compat_and.1 h.reads).1 with
        | ⟨.eq a b⟩ => a.kd_eq.trans b.kd_eq.symm : D.letter 0 = D.letter 1).trans (h.real 1 (by decide) rfl)
    exact (e D h).trans (e D' h').symm
  · have d : ∀ k, Determination Γ sameAndCouples 0 ⟨(Γ.put 0 (Γ.letter 1)).letter, fun _ => k⟩ := fun k =>
      ⟨compat_and.2 ⟨⟨.eq (.letter 0 rfl) (.letter 1 rfl)⟩, ⟨.ex (.two 0 rfl)⟩⟩, fun _ hn _ => Kinds.put_off _ hn⟩
    have ⟨⟨_, _, w, _, hs⟩, _⟩ := (h _ _ (d (.ind .ind)) (d (.cls (.ind .ind)))).2
    exact nomatch (hs 0 (and_true' w).2 : Arg.ind .ind = .cls (.ind .ind))
  · let D : Kinds := ⟨fun _ => .ind .ind, fun i => match i with
      | 0 => .cls (.ind .ind)
      | _ => .ind .ind⟩
    let D' : Kinds := ⟨fun _ => .ind .ind, fun _ => .ind .ind⟩
    let e : PReads D (.ex (.two 0)) := .ex (.two 0 rfl)
    let e' : PReads D' (.ex (.two 0)) := .ex (.two 0 rfl)
    refine ⟨D', D, D', value_letter ⟨⟨PReads.and (.eq (.letter 0 rfl) (.letter 1 rfl)) e⟩, fun _ _ _ => rfl⟩ rfl rfl,
      value_letter ⟨⟨PReads.and (.eq (.letter 0 rfl) (.letter 1 rfl)) e'⟩, fun _ _ _ => rfl⟩ rfl rfl, rfl,
      .all 0 (PReads.and (.eq (.letter 0 rfl) (.letter 1 rfl)) e), PReads.and (.eq (.letter 1 rfl) (.letter 1 rfl)) e,
      PReads.and (.eq (.letter 1 rfl) (.letter 1 rfl)) e', fun S _ => ⟨fun ρ hρ => ⟨?_, ?_⟩, fun ρ => ?_⟩⟩
    · exact q10_11 fun φ => qandI (q13_15 (show oneModel.den .ind from ())) (couple_infers 1 0 1 rfl rfl e
        (Env.given_put hρ ((Arg.isKind _).red_p φ)))
    · exact qandI (q13_15 (show oneModel.den .ind from ())) (couple_infers 1 0 1 rfl rfl e hρ)
    · exact QThm.mp (no_couples (a := .ind) fun x _ => q13_15 x) (QThm.mp (QL.t3_27 _ _) (QL.t2_16 _ _))

/-! ## PM's uses of ✱63·12, ·13 and ·108 -/

set_option genInjectivity false in
/-- A function φẑ to which PM applies one of them. -/
structure Use where
  /-- where, and which -/
  place : String
  /-- φẑ, z being the letter 0 -/
  phi : Form
  /-- the pattern of z -/
  arg : Pat Nat
  /-- the patterns of the other letters -/
  rest : Cond
/-- The uses in ✱63 to ✱65. z is the letter 0, x, y and R are 1, 2 and 3, α, β and γ are 4, 5 and 6. In the first ẑ is
    in the place of the letter whose type is t'ẑ. -/
def uses : List Use := [
  ⟨"✱63·16 (2), by ✱63·13: w ∈ t'ẑ, at x and y", .mem (.letter 1) (Sign.letter 0).t, .unk 0, [(1, .unk 0)]⟩,
  ⟨"✱63·16 (6) and (7), by ✱63·13: ẑ ∈ t'x, at y and z", .mem (.letter 0) (Sign.letter 1).t, .unk 0, [(1, .unk 0)]⟩,
  ⟨"✱63·19, by ✱63·13: ẑ ⊂ t₀'α, at t₀'α and α", .sub (.letter 0) (Sign.letter 4).t0, .cls (.unk 0), [(4,
      .cls (.unk 0))]⟩,
  ⟨"✱64·2, by ✱63·13: xẑy, at R and S", .holds (.letter 1) (.letter 0) (.letter 2), .rel (.unk 0) (.unk 1),
    [(1, .unk 0), (2, .unk 1)]⟩,
  ⟨"✱64·231, by ✱63·12: xẑy, at Q and R", .holds (.letter 1) (.letter 0) (.letter 2), .rel (.unk 0) (.unk 1),
    [(1, .unk 0), (2, .unk 1)]⟩,
  ⟨"✱65·13 (4), by ✱63·13: α ⊂ ẑ, at t'x and β", .sub (.letter 4) (.letter 0), .cls (.unk 0), [(4, .cls (.unk 0))]⟩,
  ⟨"✱65·2 (2), by ✱63·108: ẑ ∈ t'y, at w", .mem (.letter 0) (Sign.letter 2).t, .unk 0, [(2, .unk 0)]⟩]
theorem uses_cases {F : Use → Prop} : (L : List Use) → {f : Use → Bool} → (∀ u, f u = true → F u) → L.all f = true →
    ∀ u, u ∈ L → F u
  | _ :: _, _, h, h', _, .head _ => h _ (and_true' h').1
  | _ :: L, _, h, h', _, .tail _ m => uses_cases L h (and_true' h').2 _ m
/-- **In every one of them φẑ is typically determinate**, under every assignment; and so it is determinate in its
    argument, and fixes the kind of z. -/
theorem check_uses : ∀ u, u ∈ uses → ∀ Γ, Determinate Γ u.phi 0 :=
  uses_cases uses (f := fun u => condIs u.phi (u.rest ++ [(0, u.arg)]) [] &&
    (((u.rest.coversAll [(0, u.arg)] && u.rest.coversAll []) && u.phi.binds.all fun n => inList n [0]) &&
      u.rest.keys.all fun n => u.phi.real n && !decide (n = 0)))
    (fun _ h Γ =>
      have a := and_true' h
      have b := and_true' a.2
      have c := and_true' b.1
      determinate_of_settled a.1 c.1 rfl c.2 b.2 Γ) (by decide +kernel)
end Signif
end PM
