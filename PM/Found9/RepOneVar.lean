import PM.Found9.SimulDrinker
import PM.Found9.FromStar10
/-!
  `Rep` (PM/Found9/FromStar10.lean) for letters with at most one apparent variable: ✱1·2–✱1·6 under a
  reading for every p, q, r each elementary, (x) . φx or (∃x) . φx with φ elementary (`RepOneVar`).
  `Rep` gives it (`Rep.toOneVar`). It holds, in every system, given a variable of every type, under the
  definitions as printed with any rule of the reading, so in A and in C without ✱8·13
  (`rep_oneVar_printed`), and in ✱9+ (`rep_oneVar_plus`): these theorems cover the 70 combinations
  of p. 142 counted in PM/Found9/SimulDrinker.lean and the five all-elementary cases. Whether `Rep`
  itself holds under A, C, L or B for propositions with more apparent variables, and under B even for
  these letters (three combinations of ✱1·6), is not settled here (docs/STAR9_FOUNDATION.md §6, §8).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V}

/-- `Rep` (PM/Found9/FromStar10.lean) for letters with at most one apparent variable: ✱1·2–✱1·6 under
    the reading R for every p, q, r each elementary, (x) . φx or (∃x) . φx with φ elementary
    (`OneVar`). -/
structure RepOneVar (S : Sys V) (R : Reading) : Prop where
  taut  : ∀ p : PF V, OneVar p → Thm9 S R (R.imp (R.or p p) p)                         -- ✱1·2
  add   : ∀ p q : PF V, OneVar p → OneVar q → Thm9 S R (R.imp q (R.or p q))           -- ✱1·3
  perm  : ∀ p q : PF V, OneVar p → OneVar q → Thm9 S R (R.imp (R.or p q) (R.or q p))  -- ✱1·4
  assoc : ∀ p q r : PF V, OneVar p → OneVar q → OneVar r →
    Thm9 S R (R.imp (R.or p (R.or q r)) (R.or q (R.or p r)))                          -- ✱1·5
  sum   : ∀ p q r : PF V, OneVar p → OneVar q → OneVar r →
    Thm9 S R (R.imp (R.imp q r) (R.imp (R.or p q) (R.or p r)))                        -- ✱1·6

/-- `Rep` gives `RepOneVar`. -/
theorem Rep.toOneVar {R : Reading} (h : Rep S R) : RepOneVar S R :=
  ⟨fun p _ => h.taut p, fun p q _ _ => h.add p q, fun p q _ _ => h.perm p q,
   fun p q r _ _ _ => h.assoc p q r, fun p q r _ _ _ => h.sum p q r⟩

/-- **`Rep` for one apparent variable per letter, under the definitions as printed**, with any rule
    of the reading (A, and C without ✱8·13), in every system, given a variable of every type. -/
theorem rep_oneVar_printed (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) :
    RepOneVar S ⟨.printed, sw⟩ :=
  ⟨fun p hp => PrintedDrinker.t1_2 sw p hp rfl,
   fun p q hp hq => PrintedDrinker.t1_3 sw hV p q hp hq rfl,
   fun p q hp hq => PrintedDrinker.t1_4 sw hV p q hp hq rfl,
   fun p q r hp hq hr => PrintedDrinker.t1_5 sw hV p q r hp hq hr rfl,
   fun p q r hp hq hr => PrintedDrinker.t1_6 sw hV p q r hp hq hr rfl⟩

/-- **`Rep` for one apparent variable per letter, in ✱9+** (reading L, with Switch), in every system,
    given a variable of every type. -/
theorem rep_oneVar_plus (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) : RepOneVar S ⟨.plus, pr⟩ :=
  ⟨fun p hp => WithSwitchDrinker.t1_2 pr p hp rfl,
   fun p q hp hq => WithSwitchDrinker.t1_3 pr hV p q hp hq rfl,
   fun p q hp hq => WithSwitchDrinker.t1_4 pr p q hp hq rfl,
   fun p q r hp hq hr => WithSwitchDrinker.t1_5 pr hV p q r hp hq hr rfl,
   fun p q r hp hq hr => WithSwitchDrinker.t1_6 pr hV p q r hp hq hr rfl⟩

end PM.F9
