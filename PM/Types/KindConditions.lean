import PM.Types.TypeFinding
/-!
  The condition of a formula as a list: for each letter, and for each number of V, Λ, 1, 2 and ι, a pattern in unknown
  kinds (docs/SIGNIFICANCE_63_65.md; claim B17 of docs/PM_CLAIMS.md).

  `find` names its unknowns by the signs in which they arise. Here they are numbered, so that a condition can be
  written down: ✱63·5 has [x ∶ 0, α ∶ class of 0]. `condIs p ls ss` compares such a list with what `find` gives, both
  ways, and also asks that every letter and number of p is in the list.

  - `condIs_iff`: if it says yes, p can be read under an assignment just when the kinds of the letters and numbers come
    from the list by putting kinds for the unknowns.
  - `condIs_shown`: some letters can be left out of sight, as the apparent ones. For the others the list then says
    under which of their kinds there are kinds for the letters left out at which p can be read.
  - `condIs_settled`: if the patterns of the letters left out have no unknown of their own, their kinds are determined
    by those of the letters shown.

  Every declaration here uses no axiom.
-/
namespace PM
namespace Signif
variable {Γ : Kinds}

/-! ## Patterns and their unknowns -/

namespace Pat
variable {U : Type} [DecidableEq U]
/-- What a pattern stands for depends on its own unknowns only, -/
theorem val_on {σ τ : U → Arg} : (p : Pat U) → (∀ u, p.has u = true → σ u = τ u) → p.val σ = p.val τ
  | .unk _, h => h _ (decide_eq_true rfl)
  | .cls p, h => congrArg Arg.cls (val_on p h)
  | .rel p q, h => rel_congr (val_on p fun u hu => h u (or_true.2 (.inl hu))) (val_on q fun u hu =>
      h u (or_true.2 (.inr hu)))
/-- and determines them. -/
theorem val_inj {σ τ : U → Arg} {u : U} : (p : Pat U) → p.has u = true → p.val σ = p.val τ → σ u = τ u
  | .unk v, h, e => by have o : v = u := of_decide_eq_true h; subst o; exact e
  | .cls p, h, e => val_inj p h (cls_iff.1 e)
  | .rel p q, h, e => (or_true.1 h).elim (fun h => val_inj p h (rel_iff.1 e).1) fun h => val_inj q h (rel_iff.1 e).2
end Pat

/-- A condition: letters, or the numbers of ambiguous signs, each with a pattern. -/
abbrev Cond := List (Nat × Pat Nat)
/-- The kinds F are had from the list by putting τ for the unknowns. -/
def Fits (F : Nat → Arg) (τ : Nat → Arg) : Cond → Prop
  | [] => True
  | (n, p) :: L => F n = p.val τ ∧ Fits F τ L
/-- the letters or numbers of the list -/
def Cond.keys : Cond → List Nat
  | [] => []
  | (n, _) :: L => n :: keys L
/-- its patterns -/
def Cond.pats : Cond → List (Pat Nat)
  | [] => []
  | (_, p) :: L => p :: pats L
/-- The unknown i occurs in it. -/
def Cond.has (i : Nat) : Cond → Bool
  | [] => false
  | (_, p) :: L => p.has i || has i L
/-- No letter is in it twice. -/
def Cond.once : Cond → Bool
  | [] => true
  | (n, _) :: L => !inList n (keys L) && once L
theorem not_true {b : Bool} : (!b) = true → b = false := by cases b <;> decide
theorem Fits.map {F : Nat → Arg} {τ : Nat → Arg} : (L : Cond) → Fits F τ L →
    L.keys.map F = L.pats.map fun p => p.val τ
  | [], _ => rfl
  | (n, p) :: L, h => by show F n :: _ = p.val τ :: _; rw [h.1, Fits.map L h.2]
theorem Fits.of_map {F : Nat → Arg} {τ : Nat → Arg} : (L : Cond) → (L.keys.map F = L.pats.map fun p => p.val τ) →
    Fits F τ L
  | [], _ => trivial
  | (_, _) :: L, h => ⟨(List.cons.inj h).1, Fits.of_map L (List.cons.inj h).2⟩
/-- It depends on the kinds of the letters in the list, -/
theorem Fits.letters {F G : Nat → Arg} {τ : Nat → Arg} : (L : Cond) → (∀ n, inList n L.keys = true → F n = G n) →
    Fits F τ L → Fits G τ L
  | [], _, _ => trivial
  | (n, _) :: L, h, h' => ⟨(h n (or_true.2 (.inl (decide_eq_true rfl)))).symm.trans h'.1,
      Fits.letters L (fun m hm => h m (or_true.2 (.inr hm))) h'.2⟩
/-- and on what is put for the unknowns in it. -/
theorem Fits.unknowns {F : Nat → Arg} {σ τ : Nat → Arg} : (L : Cond) → (∀ i, L.has i = true → σ i = τ i) →
    Fits F σ L → Fits F τ L
  | [], _, _ => trivial
  | (_, p) :: L, h, h' => ⟨h'.1.trans (Pat.val_on p fun i hi => h i (or_true.2 (.inl hi))),
      Fits.unknowns L (fun i hi => h i (or_true.2 (.inr hi))) h'.2⟩
/-- And it determines the unknowns in it. -/
theorem Fits.inj {F : Nat → Arg} {σ τ : Nat → Arg} {i : Nat} : (L : Cond) → L.has i = true → Fits F σ L → Fits F τ L →
    σ i = τ i
  | (_, p) :: L, h, a, b => (or_true.1 h).elim (fun h => Pat.val_inj p h (a.1.symm.trans b.1)) fun h =>
      Fits.inj L h a.2 b.2
/-- The kinds F, but those of the list for the letters in it. -/
def Cond.kinds (τ : Nat → Arg) (F : Nat → Arg) : Cond → Nat → Arg
  | [] => F
  | (m, p) :: L => fun n => if m = n then p.val τ else kinds τ F L n
theorem Cond.kinds_off {τ F : Nat → Arg} : (L : Cond) → {n : Nat} → inList n L.keys = false → L.kinds τ F n = F n
  | [], _, _ => rfl
  | (m, p) :: L, n, h => by
    have o : ∀ b, (decide (m = n) = b ∨ inList n (keys L) = b) → b = false := fun b hb => by
      cases b with
      | false => rfl
      | true => exact nomatch h.symm.trans (or_true.2 hb)
    show (if m = n then p.val τ else kinds τ F L n) = F n
    rw [ite_eq_right (of_decide_eq_false (o _ (.inl rfl)))]
    exact kinds_off L (o _ (.inr rfl))
theorem Cond.fits_kinds {τ F : Nat → Arg} : (L : Cond) → L.once = true → Fits (L.kinds τ F) τ L
  | [], _ => trivial
  | (m, p) :: L, h => by
    refine ⟨ite_eq_left rfl, Fits.letters L (fun n hn => ?_) (fits_kinds (F := F) L (and_true' h).2)⟩
    show _ = (if m = n then p.val τ else kinds τ F L n)
    rw [ite_eq_right fun e => by subst e; exact nomatch hn.symm.trans (not_true (and_true' h).1)]

/-! ## The check -/

/-- the unknown with the number i, us being the unknowns in order -/
def atIndex : List Unk → Nat → Pat Unk
  | [], _ => .unk (.letter 0)
  | u :: _, 0 => .unk u
  | _ :: us, i + 1 => atIndex us i
/-- the number of an unknown -/
def indexOf (u : Unk) : List Unk → Nat
  | [] => 0
  | v :: us => if v = u then 0 else indexOf u us + 1
/-- the unknowns of the patterns, each once, in the order in which they come, after those in L -/
def unknownsOf : List (Pat Unk) → List Unk → List Unk
  | [], L => L
  | p :: ps, L => unknownsOf ps ((p.vars []).foldl (fun L u => if L.contains u then L else L ++ [u]) L)
/-- The lists ls, for the letters, and ss, for the numbers of V, Λ, 1, 2 and ι, say what `find` gives for p. -/
def condIs (p : Form) (ls ss : Cond) : Bool :=
  p.within ls.keys ss.keys && match found p ls.keys ss.keys with
    | none => false
    | some (ps, qs) =>
      let us := unknownsOf qs (unknownsOf ps [])
      (decide (ps = ls.pats.map (Pat.bind (atIndex us))) && decide (qs = ss.pats.map (Pat.bind (atIndex us)))) &&
        (decide (ls.pats = ps.map (Pat.bind fun u => .unk (indexOf u us))) &&
          decide (ss.pats = qs.map (Pat.bind fun u => .unk (indexOf u us))))
theorem map_bind {U W : Type} (g : U → Pat W) (τ : W → Arg) : (L : List (Pat U)) →
    ((L.map (Pat.bind g)).map fun p => p.val τ) = L.map fun p => p.val fun u => (g u).val τ
  | [] => rfl
  | p :: L => by show (p.bind g).val τ :: _ = _ :: _; rw [Pat.val_bind, map_bind g τ L]
/-- **The condition for p**, if the lists pass: p can be read under Γ just when the kinds of its letters and numbers
    come from the lists by putting kinds for the unknowns. -/
theorem condIs_iff {p : Form} {ls ss : Cond} (h : condIs p ls ss = true) (Γ : Kinds) :
    Compat Γ p ↔ ∃ τ : Nat → Arg, Fits Γ.letter τ ls ∧ Fits Γ.sign τ ss := by
  have ⟨w, h⟩ := and_true' h
  cases e : found p ls.keys ss.keys with
  | none => rw [e] at h; cases h
  | some r =>
    obtain ⟨ps, qs⟩ := r
    rw [e] at h
    have ⟨h1, h2⟩ := and_true' h
    have a := of_decide_eq_true (and_true' h1).1; have b := of_decide_eq_true (and_true' h1).2
    have c := of_decide_eq_true (and_true' h2).1; have d := of_decide_eq_true (and_true' h2).2
    let us := unknownsOf qs (unknownsOf ps [])
    have m : ∀ {F : Nat → Arg} {τ : Unk → Arg} {r : List (Pat Unk)} (L : Cond), r = L.pats.map (Pat.bind (atIndex us)) →
        (L.keys.map F = r.map fun p => p.val τ) → Fits F (fun i => (atIndex us i).val τ) L := fun {F τ r} L e h =>
      Fits.of_map L (h.trans ((congrArg (List.map fun p => p.val τ) e).trans (map_bind _ τ _)))
    have n : ∀ {F τ : Nat → Arg} {r : List (Pat Unk)} (L : Cond),
        L.pats = r.map (Pat.bind fun u => .unk (indexOf u us)) → Fits F τ L →
        L.keys.map F = r.map fun p => p.val fun u => τ (indexOf u us) := fun {F τ r} L e h =>
      (Fits.map L h).trans ((congrArg (List.map fun p => p.val τ) e).trans (map_bind _ τ _))
    exact (found_iff w e Γ).trans ⟨fun ⟨τ, h, h'⟩ => ⟨fun i => (atIndex us i).val τ, m ls a h, m ss b h'⟩,
      fun ⟨τ, h, h'⟩ => ⟨fun u => τ (indexOf u us), n ls c h, n ss d h'⟩⟩

/-! ## Letters left out of sight -/

theorem Fits.append {F τ : Nat → Arg} : (L L' : Cond) → (Fits F τ (L ++ L') ↔ Fits F τ L ∧ Fits F τ L')
  | [], _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | (_, _) :: L, L' => (and_congr Iff.rfl (Fits.append L L')).trans and_assoc.symm
/-- No letter of L is in L'. -/
def Cond.apart : Cond → Cond → Bool
  | [], _ => true
  | (n, _) :: L, L' => !inList n L'.keys && apart L L'
theorem Cond.apart_off {L' : Cond} : (L : Cond) → L.apart L' = true → ∀ n, inList n L.keys = true →
    inList n L'.keys = false
  | [], _, _, h => nomatch h
  | (m, _) :: L, h, n, h' => (or_true.1 h').elim
      (fun e => by have o : m = n := of_decide_eq_true e; subst o; exact not_true (and_true' h).1)
      (apart_off L (and_true' h).2 n)
/-- **The condition for the letters shown.** ls are the letters shown and ls' those left out; the numbers of V, Λ, 1, 2
    and ι are left out as well. There are kinds for what is left out at which p can be read, just when the kinds of the
    letters shown come from their patterns. -/
theorem condIs_shown {p : Form} {ls ls' ss : Cond} (h : condIs p (ls ++ ls') ss = true)
    (o : ls.apart ls' = true ∧ ls'.once = true ∧ ss.once = true) (Γ : Kinds) :
    (∃ Γ' : Kinds, (∀ n, inList n ls.keys = true → Γ'.letter n = Γ.letter n) ∧ Compat Γ' p) ↔
      ∃ τ : Nat → Arg, Fits Γ.letter τ ls := by
  refine ⟨fun ⟨Γ', e, c⟩ => ((condIs_iff h Γ').1 c).elim fun τ hτ =>
      ⟨τ, Fits.letters ls e ((Fits.append ls ls').1 hτ.1).1⟩,
    fun ⟨τ, hτ⟩ => ⟨⟨ls'.kinds τ Γ.letter, ss.kinds τ Γ.sign⟩, fun n hn =>
        Cond.kinds_off ls' (Cond.apart_off ls o.1 n hn),
      (condIs_iff h _).2 ⟨τ, (Fits.append ls ls').2 ⟨Fits.letters ls (fun n hn =>
        (Cond.kinds_off ls' (Cond.apart_off ls o.1 n hn)).symm) hτ, Cond.fits_kinds ls' o.2.1⟩,
        Cond.fits_kinds ss o.2.2⟩⟩⟩
/-- Every unknown of the pattern is in the list. -/
def Cond.covers (L : Cond) (p : Pat Nat) : Bool := (p.vars []).all fun i => L.has i
theorem all_mem {L : List Nat} {f : Nat → Bool} (h : L.all f = true) : ∀ {i : Nat}, i ∈ L → f i = true := by
  induction L with
  | nil => exact fun h => nomatch h
  | cons a L ih => intro i hi; cases hi with
    | head => exact (and_true' h).1
    | tail _ hi => exact ih (and_true' h).2 hi
theorem Cond.covers_has {L : Cond} {p : Pat Nat} (h : L.covers p = true) {i : Nat} (hi : p.has i = true) :
    L.has i = true := all_mem h (mem_vars_of_has p [] hi)
/-- Every unknown of L' is in L. -/
def Cond.coversAll (L : Cond) (L' : Cond) : Bool := L'.pats.all L.covers
theorem Cond.coversAll_has {L : Cond} : (L' : Cond) → L.coversAll L' = true → ∀ i, L'.has i = true → L.has i = true
  | [], _, _, h => nomatch h
  | (_, _) :: L', h, i, h' => (or_true.1 h').elim (covers_has (and_true' h).1) (coversAll_has L' (and_true' h).2 i)
/-- **The kinds left out are determined**, if they bring in no unknown of their own: two assignments that agree on the
    letters shown, and at both of which p can be read, agree on the others and on the numbers. -/
theorem condIs_settled {p : Form} {ls ls' ss : Cond} (h : condIs p (ls ++ ls') ss = true)
    (o : ls.coversAll ls' = true ∧ ls.coversAll ss = true) {Γ Γ' : Kinds}
    (e : ∀ n, inList n ls.keys = true → Γ.letter n = Γ'.letter n) (c : Compat Γ p) (c' : Compat Γ' p) :
    (∀ n, inList n ls'.keys = true → Γ.letter n = Γ'.letter n) ∧
      ∀ n, inList n ss.keys = true → Γ.sign n = Γ'.sign n := by
  have eq : ∀ {F G τ : Nat → Arg}, (L : Cond) → Fits F τ L → Fits G τ L → ∀ n, inList n L.keys = true → F n = G n := by
    intro F G τ L
    induction L with
    | nil => exact fun _ _ _ h => nomatch h
    | cons a L ih =>
      intro h h' n hn
      refine (or_true.1 hn).elim (fun e => ?_) (ih h.2 h'.2 n)
      have o : a.1 = n := of_decide_eq_true e
      subst o; exact h.1.trans h'.1.symm
  have ⟨σ, s1, s2⟩ := (condIs_iff h Γ).1 c
  have ⟨τ, t1, t2⟩ := (condIs_iff h Γ').1 c'
  have ⟨s1, s3⟩ := (Fits.append ls ls').1 s1
  have ⟨t1, t3⟩ := (Fits.append ls ls').1 t1
  have k : ∀ i, ls.has i = true → σ i = τ i := fun i hi => Fits.inj ls hi (Fits.letters ls e s1) t1
  exact ⟨eq ls' (Fits.unknowns ls' (fun i hi => k i (Cond.coversAll_has ls' o.1 i hi)) s3) t3,
    eq ss (Fits.unknowns ss (fun i hi => k i (Cond.coversAll_has ss o.2 i hi)) s2) t2⟩
end Signif
end PM
