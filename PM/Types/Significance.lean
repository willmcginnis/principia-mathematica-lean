import PM.Types.Examples
import PM.Star61
/-!
  Significance, a pilot: signs printed without types, and the kinds at which they can be read (docs/SIGNIFICANCE.md;
  claim B17 of docs/PM_CLAIMS.md).

  "Significance is a property of signs" (Vol. I, p. 50, note). Elsewhere in the library a formula comes with the types
  of its variables. x ∈ x is then no formula at all, and nothing can be said about it. Here the signs themselves are
  data, for the part of PM that the pilot needs, so that it can be said and proved at which kinds a formula can be read.

  - `Sign` and `Form`: signs and formulas as printed, without types. A letter is a number, and so is an occurrence of V,
    Λ, 1, 2 or ι: two occurrences with the same number get the same kind, as PM asks of a typically ambiguous symbol
    where it must "receive the same typical determination" (p. 421), and two with different numbers may get different
    ones.
  - `Kinds`: an assignment. It gives each letter and each number a kind: term of a type, class of things of a kind,
    relation of things of one kind to things of another (`Arg`).
  - `Reads Γ t k` and `PReads Γ p`: the ways to read the sign t as something of the kind k, and the formula p as a
    proposition, under the assignment Γ. Each operation asks of its parts what it asks in the library: x ∈ α that α is
    a class of things of the kind of x; C'R that R relates things of one kind ("the field is only significant when R is
    a homogeneous relation", p. 260); and so on.
  - `Compat Γ p`: **kind compatibility under a fixed assignment**. There is a reading of p under Γ. There is never more
    than one (`Reads.unique`, `Reads.eq_of`, `PReads.eq_of`), so a formula that can be read says one thing.
  - `Reads.den` and `PReads.den`: what a reading says in the library, sign by sign the library's own macro.
  - `Meaning.unique`: these are the right meanings of the signs for classes and relations. For each operation PM has a
    proposition that says what it is (✱24·104, ✱24·105, ✱52·11, ✱54·101, ✱22·33, ✱22·34, ✱22·35, ✱51·15, ✱40·11, ✱33·13,
    ✱33·131, ✱33·132, ✱35·1, ✱35·101, ✱35·102, ✱35·103, ✱55·13, ✱37·1, ✱23·33, ✱41·11, ✱60·2, ✱61·2, and for the
    relations R⃗ and ι ✱32·1 and ✱51·1 with ✱20·33). At values of the letters that predicative functions give, take any
    way T of giving each reading a value, such that T keeps the letters, that predicative functions give its values, and
    that these propositions are theorems of them (`Meaning`). Then T gives each sign something identical with what is
    given here; and if that is so at all such values of the letters, T gives each formula something equivalent
    (`Meaning.form`). So what is proved about the formulas does not depend on how the link between these signs and the
    library was written. ∈, =, ⊂, ∃!, xRy, ⪽, ∃̇!, ∼, ∨ and (x) are read by the library's macros throughout, and what each
    sign asks of its parts is taken for granted (`Reads`, `PReads`).

  Limits. The definitions are ours and not PM's. PM defines significance for a propositional function and an argument
  (p. 43), and leaves the types to be gathered from the signs. General function letters φx, classes ẑ(φz) and
  descriptions are not signs of the fragment. Nothing is said about orders: the kinds are those of the library, whose
  classes and relations are given by predicative functions. An apparent letter has its kind from the assignment, as a
  real one has. `Compat` says that the kinds fit, and nothing more.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif

/-! ## Signs -/

set_option genInjectivity false in
/-- Signs for terms, classes and relations, as printed. -/
inductive Sign where
  /-- a letter -/
  | letter (n : Nat)
  /-- V (✱24·01), with the number of its determination -/
  | univ (i : Nat)
  /-- Λ (✱24·02) -/
  | null (i : Nat)
  /-- 1 (✱52·01) -/
  | one (i : Nat)
  /-- 2 (✱54·02) -/
  | two (i : Nat)
  /-- −α (✱22·04) -/
  | compl (α : Sign)
  /-- α ∪ β (✱22·03) -/
  | union (α β : Sign)
  /-- α ∩ β (✱22·02) -/
  | inter (α β : Sign)
  /-- ι'x (✱51·01) -/
  | unit (x : Sign)
  /-- s'κ (✱40·02) -/
  | sum (κ : Sign)
  /-- D'R (✱33·01) -/
  | dom (R : Sign)
  /-- ᗡ'R (✱33·02) -/
  | cdom (R : Sign)
  /-- C'R (✱33·03) -/
  | fld (R : Sign)
  /-- R⃗ (✱32·01) -/
  | ref (R : Sign)
  /-- α ↿ R (✱35·01) -/
  | limDom (α R : Sign)
  /-- R ↾ β (✱35·02) -/
  | limCdom (R β : Sign)
  /-- α ↿ R ↾ β (✱35·03) -/
  | limBoth (α R β : Sign)
  /-- α ↑ β (✱35·04) -/
  | arrow (α β : Sign)
  /-- x ↓ y (✱55·01) -/
  | pair (x y : Sign)
  /-- R''β (✱37·01) -/
  | img (R β : Sign)
  /-- R ∩̇ S (✱23·02) -/
  | rinter (R T : Sign)
  /-- ṡ'λ (✱41·02) -/
  | rsum (lam : Sign)
  /-- Cl'α (✱60·01) -/
  | cl (α : Sign)
  /-- Rl'P (✱61·01) -/
  | rl (P : Sign)
  /-- ι, the relation of ι'x to x (✱51·01), with the number of its determination -/
  | iota (i : Nat)

set_option genInjectivity false in
/-- Formulas, as printed. -/
inductive Form where
  /-- x ∈ α -/
  | mem (x α : Sign)
  /-- x = y -/
  | eq (x y : Sign)
  /-- α ⊂ β -/
  | sub (α β : Sign)
  /-- ∃!α -/
  | ex (α : Sign)
  /-- xRy -/
  | holds (x R y : Sign)
  /-- R ⪽ S (✱23·01) -/
  | rsub (R T : Sign)
  /-- ∃̇!R (✱25·03) -/
  | rex (R : Sign)
  /-- ∼p -/
  | neg (p : Form)
  /-- p ∨ q -/
  | or (p q : Form)
  /-- (x) . p, x the letter with the number n -/
  | all (n : Nat) (p : Form)
/-- p . q (✱3·01) -/
abbrev Form.and (p q : Form) : Form := .neg (.or (.neg p) (.neg q))
/-- p ⊃ q (✱1·01) -/
abbrev Form.imp (p q : Form) : Form := .or (.neg p) q
/-- p ≡ q (✱4·01) -/
abbrev Form.iff (p q : Form) : Form := .and (.imp p q) (.imp q p)

/-! ## Readings under an assignment -/

set_option genInjectivity false in
/-- An assignment of kinds: one to each letter, and one to each number that V, Λ, 1, 2 and ι can carry. V and Λ with the
    number i are classes of things of the kind `sign i`; 1 and 2 are classes of such classes; ι relates such classes to
    such things. -/
structure Kinds where
  /-- the kind of the letter n -/
  letter : Nat → Arg
  /-- the kind belonging to the number i -/
  sign : Nat → Arg

set_option genInjectivity false in
/-- The sign t can be read, under Γ, as something of the kind k. -/
inductive Reads (Γ : Kinds) : Sign → Arg → Type where
  | letter (n : Nat) {k : Arg} (h : Γ.letter n = k) : Reads Γ (.letter n) k
  | univ (i : Nat) {k : Arg} (h : Γ.sign i = k) : Reads Γ (.univ i) (.cls k)
  | null (i : Nat) {k : Arg} (h : Γ.sign i = k) : Reads Γ (.null i) (.cls k)
  | one (i : Nat) {k : Arg} (h : Γ.sign i = k) : Reads Γ (.one i) (.cls (.cls k))
  | two (i : Nat) {k : Arg} (h : Γ.sign i = k) : Reads Γ (.two i) (.cls (.cls k))
  | compl {α : Sign} {k : Arg} : Reads Γ α (.cls k) → Reads Γ (.compl α) (.cls k)
  | union {α β : Sign} {k : Arg} : Reads Γ α (.cls k) → Reads Γ β (.cls k) → Reads Γ (.union α β) (.cls k)
  | inter {α β : Sign} {k : Arg} : Reads Γ α (.cls k) → Reads Γ β (.cls k) → Reads Γ (.inter α β) (.cls k)
  | unit {x : Sign} {k : Arg} : Reads Γ x k → Reads Γ (.unit x) (.cls k)
  | sum {κ : Sign} {k : Arg} : Reads Γ κ (.cls (.cls k)) → Reads Γ (.sum κ) (.cls k)
  | dom {R : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ (.dom R) (.cls k)
  | cdom {R : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ (.cdom R) (.cls l)
  | fld {R : Sign} {k : Arg} : Reads Γ R (.rel k k) → Reads Γ (.fld R) (.cls k)
  | ref {R : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ (.ref R) (.rel (.cls k) l)
  | limDom {α R : Sign} {k l : Arg} : Reads Γ α (.cls k) → Reads Γ R (.rel k l) →
      Reads Γ (.limDom α R) (.rel k l)
  | limCdom {R β : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ β (.cls l) →
      Reads Γ (.limCdom R β) (.rel k l)
  | limBoth {α R β : Sign} {k l : Arg} : Reads Γ α (.cls k) → Reads Γ R (.rel k l) → Reads Γ β (.cls l) →
      Reads Γ (.limBoth α R β) (.rel k l)
  | arrow {α β : Sign} {k l : Arg} : Reads Γ α (.cls k) → Reads Γ β (.cls l) → Reads Γ (.arrow α β) (.rel k l)
  | pair {x y : Sign} {k l : Arg} : Reads Γ x k → Reads Γ y l → Reads Γ (.pair x y) (.rel k l)
  | img {R β : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ β (.cls l) → Reads Γ (.img R β) (.cls k)
  | rinter {R T : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ T (.rel k l) → Reads Γ (.rinter R T) (.rel k l)
  | rsum {lam : Sign} {k l : Arg} : Reads Γ lam (.cls (.rel k l)) → Reads Γ (.rsum lam) (.rel k l)
  | cl {α : Sign} {k : Arg} : Reads Γ α (.cls k) → Reads Γ (.cl α) (.cls (.cls k))
  | rl {P : Sign} {k l : Arg} : Reads Γ P (.rel k l) → Reads Γ (.rl P) (.cls (.rel k l))
  | iota (i : Nat) {k : Arg} (h : Γ.sign i = k) : Reads Γ (.iota i) (.rel (.cls k) k)

set_option genInjectivity false in
/-- The formula p can be read as a proposition under Γ. -/
inductive PReads (Γ : Kinds) : Form → Type where
  | mem {x α : Sign} {k : Arg} : Reads Γ x k → Reads Γ α (.cls k) → PReads Γ (.mem x α)
  | eq {x y : Sign} {k : Arg} : Reads Γ x k → Reads Γ y k → PReads Γ (.eq x y)
  | sub {α β : Sign} {k : Arg} : Reads Γ α (.cls k) → Reads Γ β (.cls k) → PReads Γ (.sub α β)
  | ex {α : Sign} {k : Arg} : Reads Γ α (.cls k) → PReads Γ (.ex α)
  | holds {x R y : Sign} {k l : Arg} : Reads Γ x k → Reads Γ R (.rel k l) → Reads Γ y l → PReads Γ (.holds x R y)
  | rsub {R T : Sign} {k l : Arg} : Reads Γ R (.rel k l) → Reads Γ T (.rel k l) → PReads Γ (.rsub R T)
  | rex {R : Sign} {k l : Arg} : Reads Γ R (.rel k l) → PReads Γ (.rex R)
  | neg {p : Form} : PReads Γ p → PReads Γ (.neg p)
  | or {p q : Form} : PReads Γ p → PReads Γ q → PReads Γ (.or p q)
  | all (n : Nat) {p : Form} : PReads Γ p → PReads Γ (.all n p)

/-- **Kind compatibility under a fixed assignment**: with the kinds that Γ gives to the letters and to the ambiguous
    signs, the parts of p fit together. -/
def Compat (Γ : Kinds) (p : Form) : Prop := Nonempty (PReads Γ p)

variable {V : Ty → Type} {S : Sys V} {Γ : Kinds}

/-- p . q, read part by part -/
def PReads.and {p q : Form} (a : PReads Γ p) (b : PReads Γ q) : PReads Γ (.and p q) := .neg (.or (.neg a) (.neg b))
/-- p ⊃ q -/
def PReads.imp {p q : Form} (a : PReads Γ p) (b : PReads Γ q) : PReads Γ (.imp p q) := .or (.neg a) b
/-- p ≡ q -/
def PReads.iff {p q : Form} (a : PReads Γ p) (b : PReads Γ q) : PReads Γ (.iff p q) := (a.imp b).and (b.imp a)
/-- ∼p can be read where p can: "∼p" is significant when p is. -/
theorem compat_neg {p : Form} : Compat Γ (.neg p) ↔ Compat Γ p :=
  ⟨fun ⟨r⟩ => match r with | .neg a => ⟨a⟩, fun ⟨a⟩ => ⟨.neg a⟩⟩
/-- p ∨ q can be read where p and q both can. -/
theorem compat_or {p q : Form} : Compat Γ (.or p q) ↔ Compat Γ p ∧ Compat Γ q :=
  ⟨fun ⟨r⟩ => match r with | .or a b => ⟨⟨a⟩, ⟨b⟩⟩, fun ⟨⟨a⟩, ⟨b⟩⟩ => ⟨.or a b⟩⟩
/-- p . q likewise, -/
theorem compat_and {p q : Form} : Compat Γ (.and p q) ↔ Compat Γ p ∧ Compat Γ q :=
  compat_neg.trans (compat_or.trans (and_congr compat_neg compat_neg))
/-- p ⊃ q -/
theorem compat_imp {p q : Form} : Compat Γ (.imp p q) ↔ Compat Γ p ∧ Compat Γ q :=
  compat_or.trans (and_congr compat_neg Iff.rfl)
/-- and p ≡ q. -/
theorem compat_iff {p q : Form} : Compat Γ (.iff p q) ↔ Compat Γ p ∧ Compat Γ q :=
  compat_and.trans ⟨fun h => compat_imp.1 h.1, fun h => ⟨compat_imp.2 h, compat_imp.2 ⟨h.2, h.1⟩⟩⟩
/-- (x) . p can be read where p can, x having the kind that Γ gives it. -/
theorem compat_all {n : Nat} {p : Form} : Compat Γ (.all n p) ↔ Compat Γ p :=
  ⟨fun ⟨r⟩ => match r with | .all _ a => ⟨a⟩, fun ⟨a⟩ => ⟨.all n a⟩⟩

/-! ## One reading at most -/

/-- the kind of the members of a class of the kind given (for other kinds the value does not matter) -/
def mem1 : Arg → Arg
  | .cls j => j
  | .ind a => .ind a
  | .rel k l => .rel k l
/-- the kind of the referents of a relation of the kind given -/
def fst : Arg → Arg
  | .rel k _ => k
  | .ind a => .ind a
  | .cls k => .cls k
/-- the kind of its relata -/
def snd : Arg → Arg
  | .rel _ l => l
  | .ind a => .ind a
  | .cls k => .cls k
/-- The kind of a sign, found from its form alone. -/
def kd (Γ : Kinds) : Sign → Arg
  | .letter n => Γ.letter n
  | .univ i => .cls (Γ.sign i)
  | .null i => .cls (Γ.sign i)
  | .one i => .cls (.cls (Γ.sign i))
  | .two i => .cls (.cls (Γ.sign i))
  | .compl α => kd Γ α
  | .union α _ => kd Γ α
  | .inter α _ => kd Γ α
  | .unit x => .cls (kd Γ x)
  | .sum κ => mem1 (kd Γ κ)
  | .dom R => .cls (fst (kd Γ R))
  | .cdom R => .cls (snd (kd Γ R))
  | .fld R => .cls (fst (kd Γ R))
  | .ref R => .rel (.cls (fst (kd Γ R))) (snd (kd Γ R))
  | .limDom _ R => kd Γ R
  | .limCdom R _ => kd Γ R
  | .limBoth _ R _ => kd Γ R
  | .arrow α β => .rel (mem1 (kd Γ α)) (mem1 (kd Γ β))
  | .pair x y => .rel (kd Γ x) (kd Γ y)
  | .img R _ => .cls (fst (kd Γ R))
  | .rinter R _ => kd Γ R
  | .rsum lam => mem1 (kd Γ lam)
  | .cl α => .cls (kd Γ α)
  | .rl P => .cls (kd Γ P)
  | .iota i => .rel (.cls (Γ.sign i)) (Γ.sign i)
/-- the relation kind of two kinds that are equal to two others -/
theorem rel_congr {k k' l l' : Arg} (h : k = k') (h' : l = l') : Arg.rel k l = .rel k' l' := by cases h; cases h'; rfl
/-- If a sign can be read, its kind is that one. -/
theorem Reads.kd_eq : {t : Sign} → {k : Arg} → Reads Γ t k → kd Γ t = k
  | _, _, .letter _ h => h
  | _, _, .univ _ h => congrArg Arg.cls h
  | _, _, .null _ h => congrArg Arg.cls h
  | _, _, .one _ h => congrArg (fun k => Arg.cls (.cls k)) h
  | _, _, .two _ h => congrArg (fun k => Arg.cls (.cls k)) h
  | _, _, .compl a => a.kd_eq
  | _, _, .union a _ => a.kd_eq
  | _, _, .inter a _ => a.kd_eq
  | _, _, .unit a => congrArg Arg.cls a.kd_eq
  | _, _, .sum a => congrArg mem1 a.kd_eq
  | _, _, .dom a => congrArg (fun k => Arg.cls (fst k)) a.kd_eq
  | _, _, .cdom a => congrArg (fun k => Arg.cls (snd k)) a.kd_eq
  | _, _, .fld a => congrArg (fun k => Arg.cls (fst k)) a.kd_eq
  | _, _, .ref a => congrArg (fun k => Arg.rel (.cls (fst k)) (snd k)) a.kd_eq
  | _, _, .limDom _ b => b.kd_eq
  | _, _, .limCdom a _ => a.kd_eq
  | _, _, .limBoth _ b _ => b.kd_eq
  | _, _, .arrow a b => rel_congr (congrArg mem1 a.kd_eq) (congrArg mem1 b.kd_eq)
  | _, _, .pair a b => rel_congr a.kd_eq b.kd_eq
  | _, _, .img a _ => congrArg (fun k => Arg.cls (fst k)) a.kd_eq
  | _, _, .rinter a _ => a.kd_eq
  | _, _, .rsum a => congrArg mem1 a.kd_eq
  | _, _, .cl a => congrArg Arg.cls a.kd_eq
  | _, _, .rl a => congrArg Arg.cls a.kd_eq
  | _, _, .iota _ h => congrArg (fun k => Arg.rel (.cls k) k) h
/-- A sign has one kind at most under an assignment. -/
theorem Reads.unique {t : Sign} {k l : Arg} (a : Reads Γ t k) (b : Reads Γ t l) : k = l :=
  a.kd_eq.symm.trans b.kd_eq
/-- And it can be read there in one way at most. -/
theorem Reads.eq_of : {t : Sign} → {k : Arg} → (a b : Reads Γ t k) → a = b
  | _, _, .letter _ _, .letter _ _ => rfl
  | _, _, .univ _ _, .univ _ _ => rfl
  | _, _, .null _ _, .null _ _ => rfl
  | _, _, .one _ _, .one _ _ => rfl
  | _, _, .two _ _, .two _ _ => rfl
  | _, _, .compl a, .compl b => congrArg _ (a.eq_of b)
  | _, _, .union a a', .union b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .inter a a', .inter b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .unit a, .unit b => congrArg _ (a.eq_of b)
  | _, _, .sum a, .sum b => congrArg _ (a.eq_of b)
  | _, _, .dom a, .dom b => by
    have h := congrArg snd (a.unique b)
    cases h; rw [a.eq_of b]
  | _, _, .cdom a, .cdom b => by
    have h := congrArg fst (a.unique b)
    cases h; rw [a.eq_of b]
  | _, _, .fld a, .fld b => congrArg _ (a.eq_of b)
  | _, _, .ref a, .ref b => congrArg _ (a.eq_of b)
  | _, _, .limDom a a', .limDom b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .limCdom a a', .limCdom b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .limBoth a a' a'', .limBoth b b' b'' => by rw [a.eq_of b, a'.eq_of b', a''.eq_of b'']
  | _, _, .arrow a a', .arrow b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .pair a a', .pair b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .img a a', .img b b' => by
    have h := congrArg snd (a.unique b)
    cases h; rw [a.eq_of b, a'.eq_of b']
  | _, _, .rinter a a', .rinter b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, _, .rsum a, .rsum b => congrArg _ (a.eq_of b)
  | _, _, .cl a, .cl b => congrArg _ (a.eq_of b)
  | _, _, .rl a, .rl b => congrArg _ (a.eq_of b)
  | _, _, .iota _ _, .iota _ _ => rfl
/-- A formula can be read in one way at most under an assignment. -/
theorem PReads.eq_of : {p : Form} → (a b : PReads Γ p) → a = b
  | _, .mem a a', .mem b b' => by cases a.unique b; rw [a.eq_of b, a'.eq_of b']
  | _, .eq a a', .eq b b' => by cases a.unique b; rw [a.eq_of b, a'.eq_of b']
  | _, .sub a a', .sub b b' => by cases congrArg mem1 (a.unique b); rw [a.eq_of b, a'.eq_of b']
  | _, .ex a, .ex b => by cases congrArg mem1 (a.unique b); rw [a.eq_of b]
  | _, .holds a r a', .holds b q b' => by
    cases a.unique b; cases a'.unique b'; rw [a.eq_of b, a'.eq_of b', r.eq_of q]
  | _, .rsub a a', .rsub b b' => by
    cases congrArg fst (a.unique b); cases congrArg snd (a.unique b); rw [a.eq_of b, a'.eq_of b']
  | _, .rex a, .rex b => by cases congrArg fst (a.unique b); cases congrArg snd (a.unique b); rw [a.eq_of b]
  | _, .neg a, .neg b => congrArg _ (a.eq_of b)
  | _, .or a a', .or b b' => by rw [a.eq_of b, a'.eq_of b']
  | _, .all _ a, .all _ b => congrArg _ (a.eq_of b)

/-! ## What a reading says -/

/-- Values for the letters, each of the kind that Γ gives the letter. -/
abbrev Env (V : Ty → Type) (Γ : Kinds) : Type := (n : Nat) → Sym V (Γ.letter n)
/-- The values ρ, with X for the letter n. -/
def Env.put (ρ : Env V Γ) (n : Nat) (X : Sym V (Γ.letter n)) : Env V Γ := fun m => if h : n = m then h ▸ X else ρ m

/-- What a sign stands for when it is read: for each operation, the library's own macro for it. -/
def Reads.den (ρ : Env V Γ) : {t : Sign} → {k : Arg} → Reads Γ t k → Sym V k
  | _, _, .letter n h => h ▸ ρ n
  | _, _, .univ _ _ => symUniv
  | _, _, .null _ _ => symNull
  | _, _, .one _ _ => symOne
  | _, _, .two _ _ => symTwo
  | _, _, .compl a => symCompl (a.den ρ)
  | _, _, .union a b => symUnion (a.den ρ) (b.den ρ)
  | _, _, .inter a b => symInter (a.den ρ) (b.den ρ)
  | _, _, .unit a => symUnit (a.den ρ)
  | _, _, .sum a => symSum (a.den ρ)
  | _, _, .dom a => symDomCls (a.den ρ)
  | _, _, .cdom a => symCdomCls (a.den ρ)
  | _, _, .fld a => symFldCls (a.den ρ)
  | _, _, .ref a => symReferents (a.den ρ)
  | _, _, .limDom a b => symLimDom (a.den ρ) (b.den ρ)
  | _, _, .limCdom a b => symLimCdom (a.den ρ) (b.den ρ)
  | _, _, .limBoth a b c => symLimBoth (a.den ρ) (b.den ρ) (c.den ρ)
  | _, _, .arrow a b => symArrow (a.den ρ) (b.den ρ)
  | _, _, .pair a b => symPair (a.den ρ) (b.den ρ)
  | _, _, .img a b => symImg (a.den ρ) (b.den ρ)
  | _, _, .rinter a b => symRInter (a.den ρ) (b.den ρ)
  | _, _, .rsum a => symRSum (a.den ρ)
  | _, _, .cl a => symParts (fun β α => symSub β α) (a.den ρ)
  | _, _, .rl a => symParts (fun R P => symRSub R P) (a.den ρ)
  | _, _, .iota _ _ => symIota

/-- A way of giving a value to every reading of a sign, for all values of the letters. -/
abbrev Values (V : Ty → Type) (Γ : Kinds) : Type := Env V Γ → (t : Sign) → (k : Arg) → Reads Γ t k → Sym V k
/-- The proposition that a formula asserts when it is read with the values T. -/
def PReads.under (T : Values V Γ) : {p : Form} → PReads Γ p → Env V Γ → QF V
  | _, .mem a b, ρ => symMem (T ρ _ _ a) (T ρ _ _ b)
  | _, .eq a b, ρ => symEq (T ρ _ _ a) (T ρ _ _ b)
  | _, .sub a b, ρ => symSub (T ρ _ _ a) (T ρ _ _ b)
  | _, .ex a, ρ => symNonempty (T ρ _ _ a)
  | _, .holds a r b, ρ => symHolds (T ρ _ _ a) (T ρ _ _ r) (T ρ _ _ b)
  | _, .rsub a b, ρ => symRSub (T ρ _ _ a) (T ρ _ _ b)
  | _, .rex a, ρ => symRNonempty (T ρ _ _ a)
  | _, .neg p, ρ => .neg (p.under T ρ)
  | _, .or p q, ρ => .or (p.under T ρ) (q.under T ρ)
  | _, .all n p, ρ => symAll fun X => p.under T (ρ.put n X)
/-- The proposition that a formula asserts when it is read: with the library's macros throughout. -/
def PReads.den : {p : Form} → PReads Γ p → Env V Γ → QF V
  | _, .mem a b, ρ => symMem (a.den ρ) (b.den ρ)
  | _, .eq a b, ρ => symEq (a.den ρ) (b.den ρ)
  | _, .sub a b, ρ => symSub (a.den ρ) (b.den ρ)
  | _, .ex a, ρ => symNonempty (a.den ρ)
  | _, .holds a r b, ρ => symHolds (a.den ρ) (r.den ρ) (b.den ρ)
  | _, .rsub a b, ρ => symRSub (a.den ρ) (b.den ρ)
  | _, .rex a, ρ => symRNonempty (a.den ρ)
  | _, .neg p, ρ => .neg (p.den ρ)
  | _, .or p q, ρ => .or (p.den ρ) (q.den ρ)
  | _, .all n p, ρ => symAll fun X => p.den (ρ.put n X)

/-- p ≡ q, both being theorems -/
theorem qiffOf2 {p q : QF V} (hp : QThm S p) (hq : QThm S q) : QThm S (iff p q) := qiffI (qput hq) (qput hp)
/-- or both being refuted -/
theorem qiffOfNeg {p q : QF V} (hp : QThm S (.neg p)) (hq : QThm S (.neg q)) : QThm S (iff p q) :=
  qiffI (QThm.mp hp (QL.t2_21 _ _)) (QThm.mp hq (QL.t2_21 _ _))

/-- If predicative functions give X and the values ρ, they give the values ρ with X for the letter n. -/
theorem Env.given_put {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) {n : Nat} {X : Sym V (Γ.letter n)}
    (hX : QThm S (symGiven X)) (m : Nat) : QThm S (symGiven (ρ.put n X m)) := by
  show QThm S (symGiven (if h : n = m then h ▸ X else ρ m))
  split
  · next h => cases h; exact hX
  · exact hρ m

/-! ## The meanings are PM's -/
section Laws
variable [Reducibility S]

/-- What a sign stands for is given by a predicative function, if what its letters stand for is. -/
theorem Reads.given {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : {t : Sign} → {k : Arg} →
    (r : Reads Γ t k) → QThm S (symGiven (r.den ρ))
  | _, _, .letter n h => by cases h; exact hρ n
  | _, _, .univ _ _ => qgivenUniv
  | _, _, .null _ _ => qgivenNull
  | _, _, .one _ _ => Arg.given_of_ext qextOne
  | _, _, .two _ _ => Arg.given_of_ext qextTwo
  | _, _, .compl _ => Arg.given_of_ext (qextCompl _)
  | _, _, .union _ _ => qgivenUnion _ _
  | _, _, .inter _ _ => qgivenInter _ _
  | _, _, .unit _ => qkfunUnit.1 _
  | _, _, .sum _ => Arg.given_of_ext (qextSum _)
  | _, _, .dom _ => qkfunDom.1 _
  | _, _, .cdom _ => qkfunCdom.1 _
  | _, _, .fld _ => qkfunField.1 _
  | _, _, .ref _ => (qkfunReferents _).given
  | _, _, .limDom _ _ => qgivenLimDom _ _
  | _, _, .limCdom _ _ => qgivenLimCdom _ _
  | _, _, .limBoth _ _ _ => qgivenLimBoth _ _ _
  | _, _, .arrow _ _ => qgivenArrow _ _
  | _, _, .pair _ _ => qgivenPair _ _
  | _, _, .img _ _ => qsymGivenImg _ _
  | _, _, .rinter _ _ => qgivenRInter _ _
  | _, _, .rsum _ => qgivenRSum _
  | _, _, .cl _ => qrelCl.1.1 _
  | _, _, .rl _ => qrelRl.1.1 _
  | _, _, .iota _ _ => qgivenIota

/-- The values T, at the values ρ of the letters, are such as PM says: a letter stands for its value, and of each
    operation PM's proposition about it holds, whatever is put for its parts. -/
structure Meaning (S : Sys V) (ρ : Env V Γ) (T : (t : Sign) → (k : Arg) → Reads Γ t k → Sym V k) : Prop where
  /-- what each sign stands for is given by a predicative function -/
  given : ∀ {t k} (r : Reads Γ t k), QThm S (symGiven (T t k r))
  letter : ∀ n, QThm S (T _ _ (.letter n rfl) =ₖ ρ n)
  /-- ✱24·104: x ∈ V -/
  univ : ∀ {i k} (h : Γ.sign i = k) (φ : V k.ty), QThm S (Arg.app k φ ∈ₖ T _ _ (.univ i h))
  /-- ✱24·105: x ∼∈ Λ -/
  null : ∀ {i k} (h : Γ.sign i = k) (φ : V k.ty), QThm S (.neg (Arg.app k φ ∈ₖ T _ _ (.null i h)))
  /-- ✱52·11: α ∈ 1 . ≡ : (∃x) : y ∈ α . ≡_y . y = x -/
  one : ∀ {i k} (h : Γ.sign i = k) (φ : V (Arg.cls k).ty), QThm S (iff (Arg.app (.cls k) φ ∈ₖ T _ _ (.one i h))
    (symEx fun x => symAll fun y => iff (y ∈ₖ Arg.app (.cls k) φ) (y =ₖ x)))
  /-- ✱54·101: α ∈ 2 . ≡ . (∃x, y) . x ≠ y . α = ι'x ∪ ι'y -/
  two : ∀ {i k} (h : Γ.sign i = k) (φ : V (Arg.cls k).ty), QThm S (iff (Arg.app (.cls k) φ ∈ₖ T _ _ (.two i h))
    (symEx fun x => symEx fun y => QF.and (x ≠ₖ y)
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => Arg.app (.cls k) φ =ₖ β ∪ₖ γ)))
  /-- ✱22·35 -/
  compl : ∀ {α k} (a : Reads Γ α (.cls k)) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.compl a)) (.neg (Arg.app k φ ∈ₖ T _ _ a)))
  /-- ✱22·34 -/
  union : ∀ {α β k} (a : Reads Γ α (.cls k)) (b : Reads Γ β (.cls k)) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.union a b)) (.or (Arg.app k φ ∈ₖ T _ _ a) (Arg.app k φ ∈ₖ T _ _ b)))
  /-- ✱22·33 -/
  inter : ∀ {α β k} (a : Reads Γ α (.cls k)) (b : Reads Γ β (.cls k)) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.inter a b)) (QF.and (Arg.app k φ ∈ₖ T _ _ a) (Arg.app k φ ∈ₖ T _ _ b)))
  /-- ✱51·15: y ∈ ι'x . ≡ . y = x -/
  unit : ∀ {x k} (a : Reads Γ x k) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.unit a)) (Arg.app k φ =ₖ T _ _ a))
  /-- ✱40·11: x ∈ s'κ . ≡ . (∃α) . α ∈ κ . x ∈ α -/
  sum : ∀ {κ k} (a : Reads Γ κ (.cls (.cls k))) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.sum a)) (symEx fun α => QF.and (α ∈ₖ T _ _ a) (Arg.app k φ ∈ₖ α)))
  /-- ✱33·13: x ∈ D'R . ≡ . (∃y) . xRy -/
  dom : ∀ {R k l} (a : Reads Γ R (.rel k l)) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.dom a)) (symEx fun y => symHolds (Arg.app k φ) (T _ _ a) y))
  /-- ✱33·131 -/
  cdom : ∀ {R k l} (a : Reads Γ R (.rel k l)) (φ : V l.ty),
    QThm S (iff (Arg.app l φ ∈ₖ T _ _ (.cdom a)) (symEx fun x => symHolds x (T _ _ a) (Arg.app l φ)))
  /-- ✱33·132 -/
  fld : ∀ {R k} (a : Reads Γ R (.rel k k)) (φ : V k.ty), QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.fld a))
    (symEx fun y => .or (symHolds (Arg.app k φ) (T _ _ a) y) (symHolds y (T _ _ a) (Arg.app k φ))))
  /-- ✱32·1 with ✱20·33: αR⃗y . ≡ : x ∈ α . ≡ₓ . xRy -/
  ref : ∀ {R k l} (a : Reads Γ R (.rel k l)) (φ : V (Arg.cls k).ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app (.cls k) φ) (T _ _ (.ref a)) (Arg.app l θ))
      (symAll fun x => iff (x ∈ₖ Arg.app (.cls k) φ) (symHolds x (T _ _ a) (Arg.app l θ))))
  /-- ✱35·1 -/
  limDom : ∀ {α R k l} (a : Reads Γ α (.cls k)) (b : Reads Γ R (.rel k l)) (φ : V k.ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.limDom a b)) (Arg.app l θ))
      (QF.and (Arg.app k φ ∈ₖ T _ _ a) (symHolds (Arg.app k φ) (T _ _ b) (Arg.app l θ))))
  /-- ✱35·101 -/
  limCdom : ∀ {R β k l} (a : Reads Γ R (.rel k l)) (b : Reads Γ β (.cls l)) (φ : V k.ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.limCdom a b)) (Arg.app l θ))
      (QF.and (symHolds (Arg.app k φ) (T _ _ a) (Arg.app l θ)) (Arg.app l θ ∈ₖ T _ _ b)))
  /-- ✱35·102 -/
  limBoth : ∀ {α R β k l} (a : Reads Γ α (.cls k)) (b : Reads Γ R (.rel k l)) (c : Reads Γ β (.cls l)) (φ : V k.ty)
    (θ : V l.ty), QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.limBoth a b c)) (Arg.app l θ))
      (QF.and (QF.and (Arg.app k φ ∈ₖ T _ _ a) (symHolds (Arg.app k φ) (T _ _ b) (Arg.app l θ)))
        (Arg.app l θ ∈ₖ T _ _ c)))
  /-- ✱35·103: x(α ↑ β)y . ≡ . x ∈ α . y ∈ β -/
  arrow : ∀ {α β k l} (a : Reads Γ α (.cls k)) (b : Reads Γ β (.cls l)) (φ : V k.ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.arrow a b)) (Arg.app l θ))
      (QF.and (Arg.app k φ ∈ₖ T _ _ a) (Arg.app l θ ∈ₖ T _ _ b)))
  /-- ✱55·13: z(x ↓ y)w . ≡ . z = x . w = y -/
  pair : ∀ {x y k l} (a : Reads Γ x k) (b : Reads Γ y l) (φ : V k.ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.pair a b)) (Arg.app l θ))
      (QF.and (Arg.app k φ =ₖ T _ _ a) (Arg.app l θ =ₖ T _ _ b)))
  /-- ✱37·1: x ∈ R''β . ≡ . (∃y) . y ∈ β . xRy -/
  img : ∀ {R β k l} (a : Reads Γ R (.rel k l)) (b : Reads Γ β (.cls l)) (φ : V k.ty),
    QThm S (iff (Arg.app k φ ∈ₖ T _ _ (.img a b))
      (symEx fun y => QF.and (y ∈ₖ T _ _ b) (symHolds (Arg.app k φ) (T _ _ a) y)))
  /-- ✱23·33: x(R ∩̇ S)y . ≡ . xRy . xSy -/
  rinter : ∀ {R R' k l} (a : Reads Γ R (.rel k l)) (b : Reads Γ R' (.rel k l)) (φ : V k.ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.rinter a b)) (Arg.app l θ))
      (QF.and (symHolds (Arg.app k φ) (T _ _ a) (Arg.app l θ)) (symHolds (Arg.app k φ) (T _ _ b) (Arg.app l θ))))
  /-- ✱41·11: x(ṡ'λ)y . ≡ . (∃R) . R ∈ λ . xRy -/
  rsum : ∀ {lam k l} (a : Reads Γ lam (.cls (.rel k l))) (φ : V k.ty) (θ : V l.ty),
    QThm S (iff (symHolds (Arg.app k φ) (T _ _ (.rsum a)) (Arg.app l θ))
      (symEx fun R => QF.and (R ∈ₖ T _ _ a) (symHolds (Arg.app k φ) R (Arg.app l θ))))
  /-- ✱60·2: β ∈ Cl'α . ≡ . β ⊂ α -/
  cl : ∀ {α k} (a : Reads Γ α (.cls k)) (φ : V (Arg.cls k).ty),
    QThm S (iff (Arg.app (.cls k) φ ∈ₖ T _ _ (.cl a)) (Arg.app (.cls k) φ ⊂ₖ T _ _ a))
  /-- ✱61·2: R ∈ Rl'P . ≡ . R ⪽ P -/
  rl : ∀ {P k l} (a : Reads Γ P (.rel k l)) (φ : V (Arg.rel k l).ty),
    QThm S (iff (Arg.app (.rel k l) φ ∈ₖ T _ _ (.rl a)) (Arg.app (.rel k l) φ ⪽ₖ T _ _ a))
  /-- ✱51·1 with ✱20·33: αιx . ≡ : y ∈ α . ≡_y . y = x -/
  iota : ∀ {i k} (h : Γ.sign i = k) (φ : V (Arg.cls k).ty) (θ : V k.ty),
    QThm S (iff (symHolds (Arg.app (.cls k) φ) (T _ _ (.iota i h)) (Arg.app k θ))
      (symAll fun y => iff (y ∈ₖ Arg.app (.cls k) φ) (y =ₖ Arg.app k θ)))

/-- The library's macros are such values. -/
theorem den_meaning {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : Meaning S ρ fun _ _ r => r.den ρ where
  given r := r.given hρ
  letter n := (Arg.isKind _).reflX (hρ n)
  univ _ φ := qsym24_104 ((Arg.isKind _).red_p φ)
  null _ _ := qsym24_105 _
  one _ _ := q52_11 _
  two _ _ := q54_101 _
  compl _ φ := qsym22_35 _ ((Arg.isKind _).red_p φ)
  union _ _ _ := qsym22_34 _ _ _
  inter _ _ _ := qsym22_33 _ _ _
  unit _ _ := qmemUnit _ _
  sum _ _ := q40_11 _ _
  dom _ _ := qsym33_13 _ _
  cdom _ _ := qsym33_131 _ _
  fld _ _ := qsym33_132 _ _
  ref {_ _ _} a φ θ := qiffTrans ((qrelReferents (a.den ρ)).val _ ((Arg.isKind _).red_p θ))
    (qiffTrans (qsym20_43 ((Arg.isKind _).red_p φ) ((qkfunReferents _).1 _))
      (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qmemReferents (a.den ρ) _ _)))
  limDom _ _ _ _ := qsym35_1 _ _ _ _
  limCdom _ _ _ _ := qsym35_101 _ _ _ _
  limBoth _ _ _ _ _ := qsym35_102 _ _ _ _ _
  arrow _ _ _ _ := qsym35_103 _ _ _ _
  pair _ _ _ _ := qpairAt _ _ _ _
  img _ _ _ := qsym37_1 _ _ _
  rinter _ _ _ _ := qsym23_33 _ _ _ _
  rsum _ _ _ := q41_11 _ _ _
  cl _ φ := qrelCl.partAt _ φ
  rl _ φ := qrelRl.partAt _ φ
  iota _ φ θ := qiffTrans (qrelIota.val _ ((Arg.isKind _).red_p θ))
    (qiffTrans (qsym20_43 ((Arg.isKind _).red_p φ) (qkfunUnit.1 _))
      (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qmemUnit _ _)))

/-- **Correctness, sign by sign.** Where predicative functions give the values of the letters, any values of the signs
    as `Meaning` asks for them are identical with the ones given here. -/
theorem Meaning.unique {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n)))
    {T : (t : Sign) → (k : Arg) → Reads Γ t k → Sym V k} (hT : Meaning S ρ T) : {t : Sign} → {k : Arg} →
    (r : Reads Γ t k) → QThm S (T t k r =ₖ r.den ρ)
  | _, _, .letter n h => by cases h; exact hT.letter n
  | _, _, .univ _ h => qsymEqI (hT.given _) qgivenUniv fun φ =>
      qiffOf2 (hT.univ h φ) (qsym24_104 ((Arg.isKind _).red_p φ))
  | _, _, .null _ h => qsymEqI (hT.given _) qgivenNull fun φ => qiffOfNeg (hT.null h φ) (qsym24_105 _)
  | _, _, .one _ h => qsymEqI (hT.given _) (Arg.given_of_ext qextOne) fun φ =>
      qiffTrans (hT.one h φ) (qiffSymm (q52_11 _))
  | _, _, .two _ h => qsymEqI (hT.given _) (Arg.given_of_ext qextTwo) fun φ =>
      qiffTrans (hT.two h φ) (qiffSymm (q54_101 _))
  | _, _, .compl a => qsymEqI (hT.given _) (Arg.given_of_ext (qextCompl _)) fun φ =>
      qiffTrans (hT.compl a φ) (qiffTrans (qiffNeg (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _)))
        (qiffSymm (qsym22_35 _ ((Arg.isKind _).red_p φ))))
  | _, _, .union a b => qsymEqI (hT.given _) (qgivenUnion _ _) fun φ =>
      qiffTrans (hT.union a b φ) (qiffTrans (qorIffCongr (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _))
        (QThm.mp (hT.unique hρ b) (qextMemCls _ _ _))) (qiffSymm (qsym22_34 _ _ _)))
  | _, _, .inter a b => qsymEqI (hT.given _) (qgivenInter _ _) fun φ =>
      qiffTrans (hT.inter a b φ) (qiffTrans (qandIffCongr (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _))
        (QThm.mp (hT.unique hρ b) (qextMemCls _ _ _))) (qiffSymm (qsym22_33 _ _ _)))
  | _, _, .unit a => qsymEqI (hT.given _) (qkfunUnit.1 _) fun φ =>
      qiffTrans (hT.unit a φ) (qiffTrans (QThm.mp (hT.unique hρ a) ((Arg.isKind _).congrR _ _ _))
        (qiffSymm (qmemUnit _ _)))
  | _, _, .sum a => qsymEqI (hT.given _) (Arg.given_of_ext (qextSum _)) fun φ =>
      qiffTrans (hT.sum a φ) (qiffTrans (q10_11_281 fun _ => qandCongrL _
        (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _))) (qiffSymm (q40_11 _ _)))
  | _, _, .dom a => qsymEqI (hT.given _) (qkfunDom.1 _) fun φ =>
      qiffTrans (hT.dom a φ) (qiffTrans (q10_11_281 fun _ =>
        QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _)) (qiffSymm (qsym33_13 _ _)))
  | _, _, .cdom a => qsymEqI (hT.given _) (qkfunCdom.1 _) fun φ =>
      qiffTrans (hT.cdom a φ) (qiffTrans (q10_11_281 fun _ =>
        QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _)) (qiffSymm (qsym33_131 _ _)))
  | _, _, .fld a => qsymEqI (hT.given _) (qkfunField.1 _) fun φ =>
      qiffTrans (hT.fld a φ) (qiffTrans (q10_11_281 fun _ => qorIffCongr
        (QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _)) (QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _)))
        (qiffSymm (qsym33_132 _ _)))
  | _, _, .ref a => qsymEqRI (hT.given _) (qkfunReferents _).given fun φ θ =>
      qiffTrans (hT.ref a φ θ) (qiffTrans (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _)
        (QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ).ref a φ θ)))
  | _, _, .limDom a b => qsymEqRI (hT.given _) (qgivenLimDom _ _) fun φ θ =>
      qiffTrans (hT.limDom a b φ θ) (qiffTrans (qandIffCongr (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _))
        (QThm.mp (hT.unique hρ b) (qextHoldsAny _ _ _ _))) (qiffSymm (qsym35_1 _ _ _ _)))
  | _, _, .limCdom a b => qsymEqRI (hT.given _) (qgivenLimCdom _ _) fun φ θ =>
      qiffTrans (hT.limCdom a b φ θ) (qiffTrans (qandIffCongr (QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _))
        (QThm.mp (hT.unique hρ b) (qextMemCls _ _ _))) (qiffSymm (qsym35_101 _ _ _ _)))
  | _, _, .limBoth a b c => qsymEqRI (hT.given _) (qgivenLimBoth _ _ _) fun φ θ =>
      qiffTrans (hT.limBoth a b c φ θ) (qiffTrans (qandIffCongr (qandIffCongr (QThm.mp (hT.unique hρ a)
        (qextMemCls _ _ _)) (QThm.mp (hT.unique hρ b) (qextHoldsAny _ _ _ _)))
        (QThm.mp (hT.unique hρ c) (qextMemCls _ _ _))) (qiffSymm (qsym35_102 _ _ _ _ _)))
  | _, _, .arrow a b => qsymEqRI (hT.given _) (qgivenArrow _ _) fun φ θ =>
      qiffTrans (hT.arrow a b φ θ) (qiffTrans (qandIffCongr (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _))
        (QThm.mp (hT.unique hρ b) (qextMemCls _ _ _))) (qiffSymm (qsym35_103 _ _ _ _)))
  | _, _, .pair a b => qsymEqRI (hT.given _) (qgivenPair _ _) fun φ θ =>
      qiffTrans (hT.pair a b φ θ) (qiffTrans (qandIffCongr (QThm.mp (hT.unique hρ a) ((Arg.isKind _).congrR _ _ _))
        (QThm.mp (hT.unique hρ b) ((Arg.isKind _).congrR _ _ _))) (qiffSymm (qpairAt _ _ _ _)))
  | _, _, .img a b => qsymEqI (hT.given _) (qsymGivenImg _ _) fun φ =>
      qiffTrans (hT.img a b φ) (qiffTrans (q10_11_281 fun _ => qandIffCongr
        (QThm.mp (hT.unique hρ b) (qextMemCls _ _ _)) (QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _)))
        (qiffSymm (qsym37_1 _ _ _)))
  | _, _, .rinter a b => qsymEqRI (hT.given _) (qgivenRInter _ _) fun φ θ =>
      qiffTrans (hT.rinter a b φ θ) (qiffTrans (qandIffCongr (QThm.mp (hT.unique hρ a) (qextHoldsAny _ _ _ _))
        (QThm.mp (hT.unique hρ b) (qextHoldsAny _ _ _ _))) (qiffSymm (qsym23_33 _ _ _ _)))
  | _, _, .rsum a => qsymEqRI (hT.given _) (qgivenRSum _) fun φ θ =>
      qiffTrans (hT.rsum a φ θ) (qiffTrans (q10_11_281 fun _ => qandCongrL _
        (QThm.mp (hT.unique hρ a) (qextMemCls _ _ _))) (qiffSymm (q41_11 _ _ _)))
  | _, _, .cl a => qsymEqI (hT.given _) (qrelCl.1.1 _) fun φ =>
      qiffTrans (hT.cl a φ) (qiffTrans (QThm.mp (hT.unique hρ a) (qextSubR _ _ _)) (qiffSymm (qrelCl.partAt _ φ)))
  | _, _, .rl a => qsymEqI (hT.given _) (qrelRl.1.1 _) fun φ =>
      qiffTrans (hT.rl a φ) (qiffTrans (QThm.mp (hT.unique hρ a) (qextRSubR _ _ _)) (qiffSymm (qrelRl.partAt _ φ)))
  | _, _, .iota _ h => qsymEqRI (hT.given _) qgivenIota fun φ θ =>
      qiffTrans (hT.iota h φ θ) (qiffSymm ((den_meaning hρ).iota h φ θ))

/-- **Correctness, formula by formula.** Let T give values as `Meaning` asks for them wherever predicative functions
    give the values of the letters. Read with T, a formula then asserts something equivalent to what it asserts when it
    is read as here. ∈, =, ⊂, ∃!, xRy, ⪽, ∃̇!, ∼, ∨ and (x) are read as in the library on both sides (`PReads.under`),
    so nothing is tested about them. -/
theorem Meaning.form {T : Values V Γ} (hT : ∀ ρ, (∀ n, QThm S (symGiven (ρ n))) → Meaning S ρ (T ρ)) :
    {p : Form} → (r : PReads Γ p) → {ρ : Env V Γ} → (∀ n, QThm S (symGiven (ρ n))) →
    QThm S (iff (r.under T ρ) (r.den ρ))
  | _, .mem a b, _, hρ => qiffTrans (QThm.mp ((hT _ hρ).unique hρ a) (qextMem _ _ _))
      (QThm.mp ((hT _ hρ).unique hρ b) (qextMemCls _ _ _))
  | _, .eq a b, _, hρ => qiffTrans (QThm.mp ((hT _ hρ).unique hρ a) ((Arg.isKind _).congrL _ _ _))
      (QThm.mp ((hT _ hρ).unique hρ b) ((Arg.isKind _).congrR _ _ _))
  | _, .sub a b, _, hρ => qiffTrans (QThm.mp ((hT _ hρ).unique hρ a) (qextSubL _ _ _))
      (QThm.mp ((hT _ hρ).unique hρ b) (qextSubR _ _ _))
  | _, .ex a, _, hρ => q10_11_281 fun _ => QThm.mp ((hT _ hρ).unique hρ a) (qextMemCls _ _ _)
  | _, .holds a r b, _, hρ => qiffTrans (QThm.mp ((hT _ hρ).unique hρ a) (qextHoldsL _ _ _ _))
      (qiffTrans (QThm.mp ((hT _ hρ).unique hρ r) (qextHoldsAny _ _ _ _))
        (QThm.mp ((hT _ hρ).unique hρ b) (qextHoldsR _ _ _ _)))
  | _, .rsub a b, _, hρ => qiffTrans (QThm.mp ((hT _ hρ).unique hρ a) (qextRSubL _ _ _))
      (QThm.mp ((hT _ hρ).unique hρ b) (qextRSubR _ _ _))
  | _, .rex a, _, hρ => QThm.mp ((hT _ hρ).unique hρ a) (qextRNonempty _ _)
  | _, .neg p, _, hρ => qiffNeg (Meaning.form hT p hρ)
  | _, .or p q, _, hρ => qorIffCongr (Meaning.form hT p hρ) (Meaning.form hT q hρ)
  | _, .all _ p, _, hρ => q10_11_271 fun φ => Meaning.form hT p (Env.given_put hρ ((Arg.isKind _).red_p φ))
end Laws

/-! ## True whenever it is significant -/

/-- PM says of some propositions that they are true whenever they are significant (pp. 146, 208, 419, 435). In the form
    this takes here: under every assignment at which p can be read, what it asserts is a theorem, for all values of the
    letters of which the system proves that predicative functions give them, in every system with ✱12·1 and ✱12·11. A
    value is asked for every letter, also for one that does not occur in p; if there is none, nothing is asserted. -/
def Everywhere (p : Form) : Prop := ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (Γ : Kinds) (r : PReads Γ p)
  (ρ : Env V Γ), (∀ n, QThm S (symGiven (ρ n))) → QThm S (r.den ρ)
/-- ∼∼p -/
theorem Everywhere.not_not {p : Form} (h : Everywhere p) : Everywhere (.neg (.neg p)) := fun _ _ _ _ r _ hρ =>
  match r with | .neg (.neg a) => QThm.mp (h _ _ a _ hρ) (QL.t2_12 _)
/-- p . q, p and q being true wherever they can be read -/
theorem Everywhere.and {p q : Form} (h : Everywhere p) (h' : Everywhere q) : Everywhere (.and p q) :=
  fun _ _ _ _ r _ hρ => match r with | .neg (.or (.neg a) (.neg b)) => qandI (h _ _ a _ hρ) (h' _ _ b _ hρ)
/-- p ⊃ q, q being true wherever it can be read -/
theorem Everywhere.imp {p q : Form} (h : Everywhere q) : Everywhere (.imp p q) :=
  fun _ _ _ _ r _ hρ => match r with | .or (.neg _) b => qput (h _ _ b _ hρ)
/-- p ≡ q, both being so -/
theorem Everywhere.iff {p q : Form} (h : Everywhere p) (h' : Everywhere q) : Everywhere (.iff p q) :=
  (h'.imp).and (h.imp)

/-! ## Inference

  p. 146, on ✱10·14: it "is true whenever it is significant, but it is not always significant when its hypothesis is
  significant", so that "we must not argue from the hypothesis to the thesis unless" φ and ψ take arguments of the same
  type. Vol. II, p. 35: "Where typically ambiguous symbols occur in implications … the conditions of significance may be
  different for the hypothesis and the conclusion, so that fallacies may arise from the use of such implications in
  inference." What is sound is stated here. An example of the fallacy is in PM/Types/SignificancePilot.lean. -/

/-- ✱1·1 at one assignment: p, and p ⊃ q read with the same readings of p and q, give q. -/
theorem mp_at {p q : Form} (a : PReads Γ p) (b : PReads Γ q) {ρ : Env V Γ} (h : QThm S (a.den ρ))
    (h' : QThm S ((a.imp b).den ρ)) : QThm S (b.den ρ) := .mp h h'
/-- If p and p ⊃ q are true whenever they are significant, q is true under each assignment at which p, too, can be
    read. -/
theorem mp_where {p q : Form} (h : Everywhere p) (h' : Everywhere (.imp p q)) [Reducibility S] (hp : Compat Γ p)
    (b : PReads Γ q) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) : QThm S (b.den ρ) :=
  hp.elim fun a => mp_at a b (h S Γ a ρ hρ) (h' S Γ (a.imp b) ρ hρ)
/-- So q is true whenever it is significant, if p can be read wherever q can. -/
theorem mp_everywhere {p q : Form} (h : Everywhere p) (h' : Everywhere (.imp p q))
    (hq : ∀ Γ, Compat Γ q → Compat Γ p) : Everywhere q := fun _ _ _ Γ b _ hρ => mp_where h h' (hq Γ ⟨b⟩) b hρ

end Signif
end PM
