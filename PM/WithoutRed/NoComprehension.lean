import PM.WithoutRed.Constant
import PM.WithoutRed.Tableau
import PM.Star25
/-!
  Without comprehension: what ✱1 to ✱11 alone give of ✱12 to ✱25, for the last two columns of labels in
  docs/REDUCIBILITY_MAP.md.

  Proofs. One half of ✱20·3 needs nothing: `x ∈ ẑ(ψz) . ⊃ . ψx` (`of_mem`), since by ✱20·01 a member of the class
  satisfies a predicative function that has the values of ψ. From it come ✱22·43, `α ∩ β ⊂ α`, and others. The converse
  needs a predicative function with the values of ψ. PM/WithoutRed/Tableau.lean finds more proofs.

  Structures. `Few` has a small number of predicative functions, given by a table. Without comprehension any choice will do
  (`qsound_base`). So a class such as α ∩ β need not be determined by a predicative function where α and β are, and then it
  has no members: `x ∈ α ∩ β` fails where x ∈ α and x ∈ β (`not_22_33`).
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b : Ty}

/-! ## Proofs -/
/-- `x ∈ ẑ(ψz) . ⊃ . ψx`, for ψ of any order. -/
theorem of_mem (ψ : V a → QF V) (x : V a) : QThm S (imp (x ∈ ψ) (ψ x)) :=
  QThm.mp (q10_11 fun φ : V (Ty.pred1 a) => QThm.mp (qsyl (ext_atom1 φ ψ x) (QL.t3_26 _ _)) (QL.t3_31 _ _ _))
    (qiffMp (q10_23 _ _))
/-- `x{ẑŵψ(z, w)}y . ⊃ . ψ(x, y)` -/
theorem of_memRel (ψ : V a → V b → QF V) (x : V a) (y : V b) : QThm S (imp (rel ψ fun φ => .app2 φ x y) (ψ x y)) :=
  QThm.mp (q10_11 fun φ : V (Ty.pred2 a b) => QThm.mp (qsyl (ext_atom2 φ ψ x y) (QL.t3_26 _ _)) (QL.t3_31 _ _ _))
    (qiffMp (q10_23 _ _))
/-- ✱22·43 `α ∩ β ⊂ α`. The library's proof uses ✱22·33, which is not a theorem here (`not_22_33`). -/
theorem alt_22_43 (α β : V a → QF V) : QThm S (α ∩ β ⊂ α) := q10_11 fun x => qsyl (of_mem (α ∩ β) x) (QL.t3_26 _ _)
/-- ✱22·47 `α ⊂ γ . ⊃ . α ∩ β ⊂ γ`, by ✱22·43 and ✱22·44. -/
theorem alt_22_47 (α β γ : V a → QF V) : QThm S (imp (α ⊂ γ) (α ∩ β ⊂ γ)) :=
  qsyl (QThm.mp (alt_22_43 α β) (QL.t3_2 _ _)) (q22_44 (α ∩ β) α γ)
/-- ✱22·64 `α ⊂ γ . ∨ . β ⊂ γ : ⊃ . α ∩ β ⊂ γ`. -/
theorem alt_22_64 (α β γ : V a → QF V) : QThm S (imp (.or (α ⊂ γ) (β ⊂ γ)) (α ∩ β ⊂ γ)) :=
  have h : QThm S (α ∩ β ⊂ β) := q10_11 fun x => qsyl (of_mem (α ∩ β) x) (QL.t3_27 _ _)
  QThm.mp (qandI (alt_22_47 α β γ) (qsyl (QThm.mp h (QL.t3_2 _ _)) (q22_44 (α ∩ β) β γ))) (QL.t3_44 _ _ _)
/-- ✱22·89 `x ∼∈ (α − α)`. -/
theorem alt_22_89 (α : V a → QF V) : QThm S (.all fun x => nmem x (α − α)) :=
  q10_11 fun x => QThm.mp (QL.t3_24 (x ∈ α)) (QThm.mp
    (qsyl (of_mem (α ∩ −α) x) (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (of_mem (−α) x)))) (QL.t2_16 _ _))
/-- ✱23·43 `R ∩̇ S ⊂· R`. -/
theorem alt_23_43 (P Q : V a → V b → QF V) : QThm S (relSubset (P ∩̇ Q) P) :=
  q11_11 fun x y => qsyl (of_memRel (P ∩̇ Q) x y) (QL.t3_26 _ _)
/-- ✱24·105 `(x) . x ∼∈ Λ`. Λ is the class of what is no member of V. If some predicative function holds of everything, then
    every x is a member of V. If none does, V has no member, so that the function defining Λ holds of everything, and no
    predicative function has its values. In either case Λ has no member. -/
theorem bare_24_105 : QThm S (.all fun x : V a => nmem x clsEmpty) := byTableau% q24_105 any
/-- ✱24·12 `(α) . Λ ⊂ α`. -/
theorem alt_24_12 : QThm S (clsAll fun α : V a → QF V => clsSubset clsEmpty α) :=
  q10_11 fun _ => q10_11 fun x => QThm.mp (QThm.mp bare_24_105 (q10_1 _ x)) (QL.t2_21 _ _)
/-- ✱13·192 `(∃c) : x = b . ≡ₓ . x = c : ψc : ≡ . ψb` for predicative ψ: at c the equivalence gives c = b, from c = c. -/
theorem bare_13_192 (ψ : V (Ty.pred1 a)) (b : V a) :
    QThm S (iff (ex fun c => QF.and (fiff (fun x => ident x b) (fun x => ident x c)) (.app1 ψ c)) (.app1 ψ b)) :=
  (byTableau% q13_192 pred) ψ b

/-! ## Structures with few functions -/
-- No injectivity lemmas are generated for `Few`: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- The individuals; the functions of one individual, with their table, which serve as functions of two as well, the second
    being idle; the functions of such functions, with theirs. The same functions stand at every order. At every other type
    there is one function: false throughout, but for a function of an individual and a function, which has the value `mixed`. -/
structure Few where
  I : Sh
  P : Sh
  t : P.T → I.T → Bool
  F : Sh := .unit
  s : F.T → P.T → Bool := fun _ _ => false
  mixed : Bool := false
namespace Few
variable (D : Few)
def sh : Ty → Sh
  | .ind => D.I
  | .fn1 .ind _ => D.P
  | .fn1 (.fn1 .ind _) _ => D.F
  | .fn1 (.fn1 (.fn1 _ _) _) _ => .unit
  | .fn1 (.fn1 (.fn2 _ _ _) _) _ => .unit
  | .fn1 (.fn2 .ind .ind _) _ => D.F
  | .fn1 (.fn2 .ind (.fn1 _ _) _) _ => .unit
  | .fn1 (.fn2 .ind (.fn2 _ _ _) _) _ => .unit
  | .fn1 (.fn2 (.fn1 _ _) _ _) _ => .unit
  | .fn1 (.fn2 (.fn2 _ _ _) _ _) _ => .unit
  | .fn2 .ind .ind _ => D.P
  | .fn2 .ind (.fn1 _ _) _ => .unit
  | .fn2 .ind (.fn2 _ _ _) _ => .unit
  | .fn2 (.fn1 _ _) _ _ => .unit
  | .fn2 (.fn2 _ _ _) _ _ => .unit
def ap1 : {a : Ty} → {k : Nat} → (D.sh (.fn1 a k)).T → (D.sh a).T → Bool
  | .ind, _, f, x => D.t f x
  | .fn1 .ind _, _, f, x => D.s f x
  | .fn1 (.fn1 _ _) _, _, _, _ => false
  | .fn1 (.fn2 _ _ _) _, _, _, _ => false
  | .fn2 .ind .ind _, _, f, x => D.s f x
  | .fn2 .ind (.fn1 _ _) _, _, _, _ => false
  | .fn2 .ind (.fn2 _ _ _) _, _, _, _ => false
  | .fn2 (.fn1 _ _) _ _, _, _, _ => false
  | .fn2 (.fn2 _ _ _) _ _, _, _, _ => false
def ap2 : {a b : Ty} → {k : Nat} → (D.sh (.fn2 a b k)).T → (D.sh a).T → (D.sh b).T → Bool
  | .ind, .ind, _, f, x, _ => D.t f x
  | .ind, .fn1 _ _, _, _, _, _ => D.mixed
  | .ind, .fn2 _ _ _, _, _, _, _ => D.mixed
  | .fn1 _ _, _, _, _, _, _ => false
  | .fn2 _ _ _, _, _, _, _, _ => false
abbrev struct : QStruct where
  den τ := (D.sh τ).T
  R := fun _ _ => false
  ap1 := D.ap1
  ap2 := D.ap2
  A τ := Sh.all (D.sh τ)
  hA τ := Sh.all_spec (D.sh τ)
end Few
namespace Few
/-- A pair of truth values, the one or the other, or both: the individuals are the four pairs, and the predicative functions
    of them "never", "the first holds", "the second holds" and "always". So neither α ∩ β, α ∪ β nor −α is determined by one,
    where α and β are the classes given by the second and third. The one function of such functions is true of "always". -/
def pairs : Few where
  I := .prod .bool .bool
  P := .prod .bool .bool
  t | (a, b), (p, q) => a && b || b && p || a && q
  s | _, (a, b) => a && b
/-- Two individuals. The predicative functions: true of neither; true of one; and two that are true of both, which a function
    of functions tells apart. So functions that have the same values need not be identical. -/
def twins : Few where
  I := .bool
  P := .prod .bool .bool
  t | (a, b), x => a || b && x
  s | _, (a, b) => cond b a (!a)
/-- The individuals are the pairs. The predicative functions are p ⊃ q, q ⊃ p and "neither", and p ≡ q is not among them. -/
def implications : Few where
  I := .prod .bool .bool
  P := .prod .bool .bool
  t | (a, b), (p, q) => cond a (cond b (!q || p) (!p || q)) (!p && !q)
/-- One individual, with every function of it. A predicative function of these is true of "always", and may be of "never". -/
def single : Few where
  I := .unit
  P := .bool
  t b _ := b
  F := .bool
  s g φ := φ || g
/-- Two individuals, and the functions true of neither, of the one, and of the other: none is true of both. -/
def noUnion : Few where
  I := .bool
  P := .prod .bool .bool
  t | (a, b), x => a && cond b x (!x)
  s | _, (a, b) => a && !b
/-- One individual, with every function of it. Of the functions of an individual and a function, in one order there is only the
    one that is true throughout, in the other only the one that is false throughout. -/
def crossed : Few where
  I := .unit
  P := .bool
  t b _ := b
  mixed := true
end Few
theorem refute_few (D : Few) {S : Sys D.struct.den} (hS : S.compr = false ∧ S.red = false) {p : QF D.struct.den}
    (hv : p.evalS D.struct = false) : ¬ QThm S p := not_qthm_of_struct D.struct hS.1 hS.2 hv

section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, (Sf V).compr = false ∧ (Sf V).red = false)
include hS
/-- ✱22·33 `x ∈ α ∩ β . ≡ : x ∈ α . x ∈ β` fails for predicative α, β. -/
theorem not_22_33 : ¬ ∀ (V : Ty → Type) (α β : V (Ty.pred1 .ind)) (x : V .ind),
    QThm (Sf V) (iff (x ∈ pf α ∩ pf β) (QF.and (x ∈ pf α) (x ∈ pf β))) := fun h =>
  refute_few Few.pairs (hS _) (by exact rfl) (h Few.pairs.struct.den ((false, true) : Bool × Bool) ((true, false) : Bool × Bool)
    ((true, true) : Bool × Bool))
/-- ✱22·34 `x ∈ α ∪ β . ≡ : x ∈ α . ∨ . x ∈ β` fails too. -/
theorem not_22_34 : ¬ ∀ (V : Ty → Type) (α β : V (Ty.pred1 .ind)) (x : V .ind),
    QThm (Sf V) (iff (x ∈ pf α ∪ pf β) (.or (x ∈ pf α) (x ∈ pf β))) := fun h =>
  refute_few Few.pairs (hS _) (by exact rfl) (h Few.pairs.struct.den ((false, true) : Bool × Bool) ((true, false) : Bool × Bool)
    ((true, true) : Bool × Bool))
/-- ✱21·702 `(∃g) : f(x, R) . ≡_{R,x} . g!(R, x)` fails for predicative f. -/
theorem not_21_702 : ¬ ∀ (V : Ty → Type) (f : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))),
    QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) .ind) fun g =>
      fiff2 (fun φ x => rel (pf2 φ) fun χ => .app2 f x χ) (fun φ x => rel (pf2 φ) fun χ => .app2 g χ x)) := fun h =>
  refute_few Few.crossed (hS _) (by exact rfl) (h Few.crossed.struct.den ())
end
end WithoutRed
end PM
