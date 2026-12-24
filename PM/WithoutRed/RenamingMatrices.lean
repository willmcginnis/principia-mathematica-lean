import PM.WithoutRed.Constant
import PM.WithoutRed.Renaming
import PM.WithoutRed.WithContexts
/-!
  ✱38·2 for individuals where matrices are granted, and ✱38·2·22·23·3 in larger systems (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The propositions of ✱38 are about every ♀ that meets a condition (`Double`, PM/Star38.lean): `E!(℩u)(u = x ♀ y)` and `x = x′ . ⊃ . x ♀ y = x′ ♀ y` are to be theorems, and the like of
  the second for y. Of which system? Of the one that is spoken of; and a larger system may prove this of more ♀. So what is proved for every ♀ of the kind in one system need not hold
  for every ♀ of the kind in a larger. The proofs in PM/WithoutRed/Renaming.lean ask that the system prove with other letters for the individuals what it proves, unless the letters are
  all in a list. Here this is shown

  - for the system of the first reading, in which the predicative functions are the matrices (`carriesAll_matrices`), and for the one that grants a restricted collection of them,
    `Built`, and no more (`carriesAll_built`),
  - and for a system to which the statements about classes of PM/WithoutRed/Contexts.lean are added, if it is so without them (`CarriesAll.withContexts`,
    `CarriesAll.withStatements`).

  `matrices_38_2`: ✱38·2 for individuals is a theorem of every system that grants matrices and meets `Relettered`, for each ♀ that meets the condition in that system. There are two
  cases. If the letters for individuals are all in a list, `(∃x) . φx` comes to a finite disjunction (`ex_sumOf`), and if ♀y is given, by P!, P‘‘α is given by a matrix. Otherwise the
  system proves with other letters what it proves, of two letters it can be said whether they are the same, and there is a change of letters, taking on each letter as a value, that puts
  one letter for just two. Then x ♀ y = x is a theorem for all letters x and y, or x ♀ y = y is, or x ♀ y = c is, c being one letter (`shape_thm`); and ♀y‘‘α is given by a matrix if
  ♀y is given. If ♀y is not given, in either case, nothing has the relation ♀y to anything, and ♀y‘‘α is Λ.

  PM asks nothing of ♀ for ✱38·2, since α ♀,, y stands for ♀y‘‘α by definition (✱38·03). For a ♀ that does not meet the condition the proposition fails with matrices alone
  (`not_38_2_individuals`, PM/WithoutRed/EveryReading.lean).

  With a class for x, an individual for y, and x ♀ y = c, a ♀ that meets the condition, ✱38·2 is a theorem of every system that grants matrices, and F!(x, φ!ẑ) and its negation as functions
  of x, F and φ being assigned (`const_38_2_class`). The system of the first reading is one (`matrices_38_2_class`), and so are those of the first and of the second reading with the statements about
  classes of PM/WithoutRed/Classes.lean (`classes_38_2_class`, PM/WithoutRed/RenamingClasses.lean). In the systems of the second and of the third reading themselves the proposition fails
  for this ♀ (`fails_38_2_class_double`, PM/WithoutRed/EveryReading.lean). Where that function is granted, it has not been asked for other ♀ of classes or relations.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}

/-! ## A matrix with other letters -/
theorem isMatrix_ren (σ : V .ind → V .ind) {p : QF V} (h : IsMatrix p) : IsMatrix (ren σ p) := by
  induction h with
  | atom => exact .atom
  | app1 => exact .app1
  | app2 => exact .app2
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
theorem getD_ren (σ : V .ind → V .ind) (x : V .ind) : (xs : List (Option (V .ind))) →
    (xs.map fun o => o.getD x).map σ = (xs.map (Option.map σ)).map fun o => o.getD (σ x)
  | [] => rfl
  | none :: xs => congrArg (List.cons (σ x)) (getD_ren σ x xs)
  | some c :: xs => congrArg (List.cons (σ c)) (getD_ren σ x xs)
theorem or_eq_or {p p' q q' : QF V} (h : p = p') (k : q = q') : QF.or p q = QF.or p' q' := by rw [h, k]
theorem cons_same {X : Type} {x x' : X} {l l' : List X} (h : x = x') (k : l = l') : x :: l = x' :: l' := by rw [h, k]
/-- A matrix as a function of x, with σx for each letter x, is a matrix as a function of σx. -/
theorem Written.ren (σ : V .ind → V .ind) {a : Ty} {ψ : V a → QF V} (h : Written false ψ) :
    ∃ ψ' : V a → QF V, Written false ψ' ∧ ∀ x, PM.WithoutRed.ren σ (ψ x) = ψ' (ren1 σ x) := by
  induction h with
  | const hm => exact ⟨_, .const fun h => isMatrix_ren σ (hm h), fun _ => rfl⟩
  | atom P xs => exact ⟨_, .atom P (xs.map (Option.map σ)), fun x => congrArg (QF.atom P) (getD_ren σ x xs)⟩
  | app1 f => exact ⟨_, .app1 f, fun _ => rfl⟩
  | left f z => exact ⟨_, .left f (ren1 σ z), fun _ => rfl⟩
  | right f z => exact ⟨_, .right f (ren1 σ z), fun _ => rfl⟩
  | both f => exact ⟨_, .both f, fun _ => rfl⟩
  | arg1 z => exact ⟨_, .arg1 (ren1 σ z), fun _ => rfl⟩
  | arg2 z w => exact ⟨_, .arg2 (ren1 σ z) (ren1 σ w), fun _ => rfl⟩
  | neg _ ih => obtain ⟨_, h, e⟩ := ih; exact ⟨_, .neg h, fun x => congrArg QF.neg (e x)⟩
  | or _ _ ih1 ih2 =>
    obtain ⟨_, h, e⟩ := ih1; obtain ⟨_, h', e'⟩ := ih2
    exact ⟨_, .or h h', fun x => or_eq_or (e x) (e' x)⟩
  | all hq => cases hq

/-! ### Places for k individuals -/
/-- k individuals, with other letters -/
def renV (σ : V .ind → V .ind) : {k : Nat} → Vec V k → Vec V k
  | 0, v => v
  | _ + 1, v => (σ v.1, renV σ v.2)
theorem get_renV (σ : V .ind → V .ind) : {k : Nat} → (i : Pos k) → (v : Vec V k) → i.get (renV σ v) = σ (i.get v)
  | _ + 1, none, _ => rfl
  | _ + 1, some i, v => get_renV σ i v.2
theorem view_renV (σ : V .ind → V .ind) {k : Nat} {X : Vec V k → V .ind} (h : ViewV V k X) : ∃ X' : Vec V k → V .ind, ViewV V k X' ∧ ∀ v, σ (X v) = X' (renV σ v) := by
  cases h with
  | const c => exact ⟨_, .const (σ c), fun _ => rfl⟩
  | pos i => exact ⟨_, .pos i, fun v => (get_renV σ i v).symm⟩
theorem terms_renV (σ : V .ind → V .ind) {k : Nat} {xs : Vec V k → List (V .ind)} (h : Terms V k xs) :
    ∃ xs' : Vec V k → List (V .ind), Terms V k xs' ∧ ∀ v, (xs v).map σ = xs' (renV σ v) := by
  induction h with
  | nil => exact ⟨_, .nil, fun _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨X', hX, e⟩ := view_renV σ h
    obtain ⟨xs', hx, e'⟩ := ih
    exact ⟨_, .cons hX hx, fun v => cons_same (e v) (e' v)⟩

/-! ### Elementary propositions of two individuals

  `Written2` takes every elementary proposition P(…) as a matrix in x and y that is one in x for each y and one in y for each x. If there are three letters, then what stands in each
  place of P is x, or y, or one letter for all x and y (`shape_eq`). -/
/-- the letters for individuals in an elementary proposition -/
def args : QF V → List (V .ind)
  | .atom _ xs => xs
  | .app1 _ _ => []
  | .app2 _ _ _ => []
  | .neg _ => []
  | .or _ _ => []
  | .all _ => []
theorem map_some_getD (x : V .ind) : (xs : List (V .ind)) → xs = (xs.map some).map fun o => o.getD x
  | [] => rfl
  | c :: xs => congrArg (List.cons c) (map_some_getD x xs)
/-- Each of them is x, or is the same for all x, if the proposition is a matrix as a function of x. -/
theorem Written.args {a : Ty} {ψ : V a → QF V} (h : Written false ψ) : (ha : a = .ind) →
    ∃ L : List (Option (V .ind)), ∀ x : V .ind, PM.WithoutRed.args (ψ (ha ▸ x)) = L.map fun o => o.getD x := by
  cases h with
  | @const _ p _ => intro _; exact ⟨(PM.WithoutRed.args p).map some, fun x => map_some_getD x _⟩
  | atom P xs => intro _; exact ⟨xs, fun _ => rfl⟩
  | app1 _ => intro _; exact ⟨[], fun _ => rfl⟩
  | left _ _ => intro _; exact ⟨[], fun _ => rfl⟩
  | right _ _ => intro _; exact ⟨[], fun _ => rfl⟩
  | both _ => intro _; exact ⟨[], fun _ => rfl⟩
  | arg1 _ => intro _; exact ⟨[], fun _ => rfl⟩
  | arg2 _ _ => intro _; exact ⟨[], fun _ => rfl⟩
  | neg _ => intro _; exact ⟨[], fun _ => rfl⟩
  | or _ _ => intro _; exact ⟨[], fun _ => rfl⟩
  | all hq => cases hq
theorem terms_two [DecidableEq (V .ind)] {p q r : V .ind} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : (L : List (Option (V .ind))) → (xs : V .ind → V .ind → List (V .ind)) →
    (∀ x, xs x p = L.map fun o => o.getD x) → (∀ y, ∃ L : List (Option (V .ind)), ∀ x, xs x y = L.map fun o => o.getD x) →
    (∀ x, ∃ L : List (Option (V .ind)), ∀ y, xs x y = L.map fun o => o.getD y) → ∃ ys : Vec V 2 → List (V .ind), Terms V 2 ys ∧ ∀ x y, xs x y = ys (x, y, ())
  | [], xs, h, _, h2 => ⟨_, .nil, fun x y => by
      obtain ⟨M, hM⟩ := h2 x
      cases M with
      | nil => exact hM y
      | cons m M => exact nomatch (show (m.getD p :: M.map fun o => o.getD p) = [] from (hM p).symm.trans (h x))⟩
  | o :: L, xs, h, h1, h2 => by
    -- what stands first, and the rest
    let hd (x y : V .ind) : V .ind := (xs x y).headD p
    let tl (x y : V .ind) : List (V .ind) := (xs x y).tail
    have row (x : V .ind) : ∃ (m : Option (V .ind)) (M : List (Option (V .ind))), ∀ y, xs x y = m.getD y :: M.map fun o => o.getD y := by
      obtain ⟨M, hM⟩ := h2 x
      cases M with
      | nil => exact nomatch (show [] = o.getD x :: L.map fun o => o.getD x from (hM p).symm.trans (h x))
      | cons m M => exact ⟨m, M, hM⟩
    have both (x y : V .ind) : xs x y = hd x y :: tl x y := by
      obtain ⟨m, M, hM⟩ := row x
      show xs x y = (xs x y).headD p :: (xs x y).tail
      rw [hM y]; rfl
    have col (y : V .ind) : ∃ (m : Option (V .ind)) (M : List (Option (V .ind))), ∀ x, xs x y = m.getD x :: M.map fun o => o.getD x := by
      obtain ⟨M, hM⟩ := h1 y
      cases M with
      | nil => exact nomatch (show [] = hd p y :: tl p y from (hM p).symm.trans (both p y))
      | cons m M => exact ⟨m, M, hM⟩
    have pair {f : V .ind → V .ind} (m : Option (V .ind)) (k : ∀ x, f x = m.getD x) (x x' : V .ind) : Pair f x x' := by
      cases m with
      | none => exact .inr (.inr (.inl ⟨k x, k x'⟩))
      | some c => exact .inr (.inl ((k x).trans (k x').symm))
    have c1 (y x x' : V .ind) : Pair (fun x => hd x y) x x' := by
      obtain ⟨m, M, hM⟩ := col y
      exact pair m (fun x => by show (xs x y).headD p = _; rw [hM x]; rfl) x x'
    have c2 (x y y' : V .ind) : Pair (hd x) y y' := by
      obtain ⟨m, M, hM⟩ := row x
      exact pair m (fun y => by show (xs x y).headD p = _; rw [hM y]; rfl) y y'
    have e (x y : V .ind) : hd x y = shape hd p q x y := shape_eq (F := [p, q, r, x, y]) (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) pq pr qr
      (fun y _ x _ x' _ => c1 y x x') (fun x _ y _ y' _ => c2 x y y') (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨X, hX, kX⟩ : ∃ X : Vec V 2 → V .ind, ViewV V 2 X ∧ ∀ x y, hd x y = X (x, y, ()) := by
      unfold shape at e
      by_cases t1 : hd p p = p ∧ hd q p = q
      · exact ⟨_, .pos .z, fun x y => (e x y).trans (ite_eq_left t1)⟩
      · by_cases t2 : hd p p = p ∧ hd p q = q
        · exact ⟨_, .pos (.s .z), fun x y => (e x y).trans ((ite_eq_right t1).trans (ite_eq_left t2))⟩
        · exact ⟨_, .const (hd p p), fun x y => (e x y).trans ((ite_eq_right t1).trans (ite_eq_right t2))⟩
    obtain ⟨ys, hys, k⟩ := terms_two pq pr qr L tl (fun x => by show (xs x p).tail = _; rw [h x]; rfl)
      (fun y => by obtain ⟨m, M, hM⟩ := col y; exact ⟨M, fun x => by show (xs x y).tail = _; rw [hM x]; rfl⟩)
      fun x => by obtain ⟨m, M, hM⟩ := row x; exact ⟨M, fun y => by show (xs x y).tail = _; rw [hM y]; rfl⟩
    exact ⟨_, .cons hX hys, fun x y => (both x y).trans (cons_same (kX x y) (k x y))⟩
/-- An elementary proposition with x, y and given letters in its places is a matrix in x for each y, and one in y for each x. -/
theorem Terms.sections {ys : Vec V 2 → List (V .ind)} (h : Terms V 2 ys) :
    (∀ y : V .ind, ∃ L : List (Option (V .ind)), (fun x : V .ind => ys (x, y, ())) = fun x => L.map fun o => o.getD x) ∧
      ∀ x : V .ind, ∃ L : List (Option (V .ind)), (fun y : V .ind => ys (x, y, ())) = fun y => L.map fun o => o.getD y := by
  induction h with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => ⟨[], rfl⟩⟩
  | cons h _ ih => cases h with
    | const c =>
      exact ⟨fun y => by obtain ⟨L, k⟩ := ih.1 y; exact ⟨some c :: L, congrArg (fun (f : V .ind → List (V .ind)) x => c :: f x) k⟩,
        fun x => by obtain ⟨L, k⟩ := ih.2 x; exact ⟨some c :: L, congrArg (fun (f : V .ind → List (V .ind)) y => c :: f y) k⟩⟩
    | pos i => match i with
      | none =>
        exact ⟨fun y => by obtain ⟨L, k⟩ := ih.1 y; exact ⟨none :: L, congrArg (fun (f : V .ind → List (V .ind)) x => x :: f x) k⟩,
          fun x => by obtain ⟨L, k⟩ := ih.2 x; exact ⟨some x :: L, congrArg (fun (f : V .ind → List (V .ind)) y => x :: f y) k⟩⟩
      | some none =>
        exact ⟨fun y => by obtain ⟨L, k⟩ := ih.1 y; exact ⟨some y :: L, congrArg (fun (f : V .ind → List (V .ind)) x => y :: f x) k⟩,
          fun x => by obtain ⟨L, k⟩ := ih.2 x; exact ⟨none :: L, congrArg (fun (f : V .ind → List (V .ind)) y => y :: f y) k⟩⟩
theorem Terms.written {ys : Vec V 2 → List (V .ind)} (P : String) (h : Terms V 2 ys) : Written2 false fun x y : V .ind => .atom P (ys (x, y, ())) :=
  .atom P (fun x y => ys (x, y, ()))
    (fun y => by obtain ⟨L, k⟩ := h.sections.1 y; exact (congrArg (fun f : V .ind → List (V .ind) => Written false fun x => .atom P (f x)) k).mpr (.atom P L))
    fun x => by obtain ⟨L, k⟩ := h.sections.2 x; exact (congrArg (fun f : V .ind → List (V .ind) => Written false fun y => .atom P (f y)) k).mpr (.atom P L)

/-- The same for a matrix as a function of x and y, if there are three letters. -/
theorem Written2.ren [DecidableEq (V .ind)] {p q r : V .ind} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (σ : V .ind → V .ind) {a b : Ty} {ψ : V a → V b → QF V}
    (h : Written2 false ψ) : ∃ ψ' : V a → V b → QF V, Written2 false ψ' ∧ ∀ x y, PM.WithoutRed.ren σ (ψ x y) = ψ' (ren1 σ x) (ren1 σ y) := by
  induction h with
  | fst h => obtain ⟨_, h, e⟩ := h.ren σ; exact ⟨_, .fst h, fun x _ => e x⟩
  | snd h => obtain ⟨_, h, e⟩ := h.ren σ; exact ⟨_, .snd h, fun _ y => e y⟩
  | atom P xs h1 h2 =>
    have k1 (y : V .ind) : ∃ L : List (Option (V .ind)), ∀ x, xs x y = L.map fun o => o.getD x := (h1 y).args rfl
    have k2 (x : V .ind) : ∃ L : List (Option (V .ind)), ∀ y, xs x y = L.map fun o => o.getD y := (h2 x).args rfl
    obtain ⟨L, hL⟩ := k1 p
    obtain ⟨ys, hys, e⟩ := terms_two pq pr qr L xs hL k1 k2
    obtain ⟨zs, hzs, e'⟩ := terms_renV σ hys
    exact ⟨_, hzs.written P, fun x y => congrArg (QF.atom P) ((congrArg (List.map σ) (e x y)).trans (e' (x, y, ())))⟩
  | app2 f => exact ⟨_, .app2 f, fun _ _ => rfl⟩
  | swap f => exact ⟨_, .swap f, fun _ _ => rfl⟩
  | on1 => exact ⟨_, .on1, fun _ _ => rfl⟩
  | on1' => exact ⟨_, .on1', fun _ _ => rfl⟩
  | onL w => exact ⟨_, .onL (ren1 σ w), fun _ _ => rfl⟩
  | onR w => exact ⟨_, .onR (ren1 σ w), fun _ _ => rfl⟩
  | onB => exact ⟨_, .onB, fun _ _ => rfl⟩
  | onL' w => exact ⟨_, .onL' (ren1 σ w), fun _ _ => rfl⟩
  | onR' w => exact ⟨_, .onR' (ren1 σ w), fun _ _ => rfl⟩
  | onB' => exact ⟨_, .onB', fun _ _ => rfl⟩
  | neg _ ih => obtain ⟨_, h, e⟩ := ih; exact ⟨_, .neg h, fun x y => congrArg QF.neg (e x y)⟩
  | or _ _ ih1 ih2 =>
    obtain ⟨_, h, e⟩ := ih1; obtain ⟨_, h', e'⟩ := ih2
    exact ⟨_, .or h h', fun x y => or_eq_or (e x y) (e' x y)⟩
  | all hq => cases hq
/-- The system in which the predicative functions are the matrices grants with other letters what it grants. -/
theorem carriesAll_matrices : CarriesAll (sysMatrices (V := V)) := fun _ _ _ _ pq pr qr σ _ =>
  ⟨rfl, fun ψ h => by obtain ⟨ψ', k, e⟩ := h.2.ren σ; exact ⟨h.1, ψ', ⟨rfl, k⟩, fun x => e x ▸ iff_refl' _⟩,
    fun ψ h => by obtain ⟨ψ', k, e⟩ := h.2.ren pq pr qr σ; exact ⟨h.1, ψ', ⟨rfl, k⟩, fun x y => e x y ▸ iff_refl' _⟩⟩

/-! ### The restricted collection of matrices, `Built` and `Built2` (PM/WithoutRed/Basic.lean) -/
theorem lvl_ren (σ : V .ind → V .ind) {n : Nat} {p : QF V} (h : Lvl p n) : Lvl (ren σ p) n := by
  induction h with
  | atom h => exact .atom h
  | app1 h => exact .app1 h
  | app2 h => exact .app2 h
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all h ih
theorem Built.ren (σ : V .ind → V .ind) {a : Ty} {ψ : V a → QF V} (h : Built false ψ) :
    ∃ ψ' : V a → QF V, Built false ψ' ∧ ∀ x, PM.WithoutRed.ren σ (ψ x) = ψ' (ren1 σ x) := by
  induction h with
  | const h hm => exact ⟨_, .const (lvl_ren σ h) fun e => isMatrix_ren σ (hm e), fun _ => rfl⟩
  | atom P xs => exact ⟨_, .atom P (xs.map (Option.map σ)), fun x => congrArg (QF.atom P) (getD_ren σ x xs)⟩
  | app1 f => exact ⟨_, .app1 f, fun _ => rfl⟩
  | left f z h => exact ⟨_, .left f (ren1 σ z) h, fun _ => rfl⟩
  | right f z h => exact ⟨_, .right f (ren1 σ z) h, fun _ => rfl⟩
  | both f => exact ⟨_, .both f, fun _ => rfl⟩
  | arg1 z => exact ⟨_, .arg1 (ren1 σ z), fun _ => rfl⟩
  | arg2 z w => exact ⟨_, .arg2 (ren1 σ z) (ren1 σ w), fun _ => rfl⟩
  | neg _ ih => obtain ⟨_, h, e⟩ := ih; exact ⟨_, .neg h, fun x => congrArg QF.neg (e x)⟩
  | or _ _ ih1 ih2 =>
    obtain ⟨_, h, e⟩ := ih1; obtain ⟨_, h', e'⟩ := ih2
    exact ⟨_, .or h h', fun x => or_eq_or (e x) (e' x)⟩
  | all hq => cases hq
theorem Built2.ren (σ : V .ind → V .ind) {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 false ψ) :
    ∃ ψ' : V a → V b → QF V, Built2 false ψ' ∧ ∀ x y, PM.WithoutRed.ren σ (ψ x y) = ψ' (ren1 σ x) (ren1 σ y) := by
  induction h with
  | const h hm => exact ⟨_, .const (lvl_ren σ h) fun e => isMatrix_ren σ (hm e), fun _ _ => rfl⟩
  | app2 f => exact ⟨_, .app2 f, fun _ _ => rfl⟩
  | swap f => exact ⟨_, .swap f, fun _ _ => rfl⟩
  | fst f => exact ⟨_, .fst f, fun _ _ => rfl⟩
  | snd f => exact ⟨_, .snd f, fun _ _ => rfl⟩
  | neg _ ih => obtain ⟨_, h, e⟩ := ih; exact ⟨_, .neg h, fun x y => congrArg QF.neg (e x y)⟩
  | or _ _ ih1 ih2 =>
    obtain ⟨_, h, e⟩ := ih1; obtain ⟨_, h', e'⟩ := ih2
    exact ⟨_, .or h h', fun x y => or_eq_or (e x y) (e' x y)⟩
  | all hq => cases hq
/-- The system that grants these matrices and no more grants with other letters what it grants. -/
theorem carriesAll_built : CarriesAll (sysBuilt (V := V) false) := fun _ _ _ _ _ _ _ σ _ =>
  ⟨rfl, fun ψ h => by obtain ⟨ψ', k, e⟩ := h.2.ren σ; exact ⟨h.1, ψ', ⟨rfl, k⟩, fun x => e x ▸ iff_refl' _⟩,
    fun ψ h => by obtain ⟨ψ', k, e⟩ := h.2.ren σ; exact ⟨h.1, ψ', ⟨rfl, k⟩, fun x y => e x y ▸ iff_refl' _⟩⟩

/-! ## Statements about classes with other letters -/
section
variable {σ : V .ind → V .ind} (hσ : Onto σ)
include hσ
/-- F!{x̂(xRy)} as a function of y, with σy for y -/
theorem Context.ren : {a : Ty} → {ψ : V a → QF V} → Context ψ → ∃ ψ' : V a → QF V, Context ψ' ∧ ∀ x, QThm S (iff (PM.WithoutRed.ren σ (ψ x)) (ψ' (ren1 σ x)))
  | _, _, .referents R F => ⟨_, .referents R F, fun y => q10_11_281 fun θ : V (Ty.pred1 .ind) =>
      iff_neg' (iff_or' (iff_neg' (all_onto hσ (a := .ind) fun z => iff (.app1 θ z) (.app2 R z (σ y)))) (iff_refl' (.neg (.app1 F θ))))⟩
  | _, _, .relata R F => ⟨_, .relata R F, fun x => q10_11_281 fun θ : V (Ty.pred1 .ind) =>
      iff_neg' (iff_or' (iff_neg' (all_onto hσ (a := .ind) fun z => iff (.app1 θ z) (.app2 R (σ x) z))) (iff_refl' (.neg (.app1 F θ))))⟩
/-- a formula of `St`, with σx for each letter x -/
theorem St.ren {k : Nat} {φ : Vec V k → QF V} (h : St k φ) : ∃ φ' : Vec V k → QF V, St k φ' ∧ ∀ v, QThm S (iff (PM.WithoutRed.ren σ (φ v)) (φ' (renV σ v))) := by
  induction h with
  | atom P h => obtain ⟨xs', h', e⟩ := terms_renV σ h; exact ⟨_, .atom P h', fun v => congrArg (QF.atom P) (e v) ▸ iff_refl' _⟩
  | app1 f h => obtain ⟨X', h', e⟩ := view_renV σ h; exact ⟨_, .app1 f h', fun v => congrArg (QF.app1 f) (e v) ▸ iff_refl' _⟩
  | app2 f h k =>
    obtain ⟨X', h', e⟩ := view_renV σ h; obtain ⟨Y', k', e'⟩ := view_renV σ k
    exact ⟨_, .app2 f h' k', fun v => congr (congrArg (QF.app2 f) (e v)) (e' v) ▸ iff_refl' _⟩
  | neg _ ih => obtain ⟨_, h, e⟩ := ih; exact ⟨_, .neg h, fun v => iff_neg' (e v)⟩
  | or _ _ ih1 ih2 => obtain ⟨_, h, e⟩ := ih1; obtain ⟨_, h', e'⟩ := ih2; exact ⟨_, .or h h', fun v => iff_or' (e v) (e' v)⟩
  | @cls k φ F _ ih =>
    obtain ⟨φ', h, e⟩ := ih
    exact ⟨_, .cls F h, fun v => q10_11_281 fun θ => iff_neg' (iff_or' (iff_neg' (qiffTrans (iff_all' _ _ fun z => iff_right_congr (e (z, v)))
      (all_onto hσ (a := .ind) fun z => iff (.app1 θ z) (φ' (z, renV σ v))))) (iff_refl' _))⟩
theorem Carries.withContexts (h : Carries S σ) : Carries (withContexts S) σ :=
  ⟨h.red, fun ψ k => k.elim (fun k => by obtain ⟨k0, ψ', h', e⟩ := h.one ψ k; exact ⟨k0, ψ', .inl h', fun x => withContexts_of (e x)⟩)
      fun k => by obtain ⟨ψ', h', e⟩ := Context.ren hσ k.2; exact ⟨k.1, ψ', .inr ⟨rfl, h'⟩, e⟩,
    fun ψ k => by obtain ⟨k0, ψ', h', e⟩ := h.two ψ k; exact ⟨k0, ψ', h', fun x y => withContexts_of (e x y)⟩⟩
theorem Carries.withStatements (h : Carries S σ) : Carries (withStatements S) σ :=
  ⟨h.red, fun ψ k => k.elim (fun k => by obtain ⟨k0, ψ', h', e⟩ := h.one ψ k; exact ⟨k0, ψ', .inl h', fun x => withStatements_of (e x)⟩)
      fun ⟨k0, k⟩ => match k with | .mk k => by obtain ⟨φ', h', e⟩ := St.ren hσ k; exact ⟨k0, _, .inr ⟨rfl, .mk h'⟩, fun x => e (x, ())⟩,
    fun ψ k => k.elim (fun k => by obtain ⟨k0, ψ', h', e⟩ := h.two ψ k; exact ⟨k0, ψ', .inl h', fun x y => withStatements_of (e x y)⟩)
      fun ⟨k0, k⟩ => match k with | .mk k => by obtain ⟨φ', h', e⟩ := St.ren hσ k; exact ⟨k0, _, .inr ⟨rfl, .mk h'⟩, fun x y => e (x, y, ())⟩⟩
end
theorem CarriesAll.withContexts (h : CarriesAll S) : CarriesAll (withContexts S) := fun i p q r pq pr qr σ hσ => (h i p q r pq pr qr σ hσ).withContexts hσ
theorem CarriesAll.withStatements (h : CarriesAll S) : CarriesAll (withStatements S) := fun i p q r pq pr qr σ hσ => (h i p q r pq pr qr σ hσ).withStatements hσ
/-! ✱38·22, ✱38·23 and ✱38·3 on the third reading hold where these statements are granted besides (`pred_38_22` and the two others, PM/WithoutRed/Renaming.lean). -/
theorem lettered_contexts (V : Ty → Type) (hV : Letters (V .ind)) : Lettered (withContexts (sysWithin (V := V) .presupposed)) :=
  ⟨(presupposes_within _).withContexts, (carriesAll_within _).withContexts.relettered hV⟩
theorem lettered_statements (V : Ty → Type) (hV : Letters (V .ind)) : Lettered (withStatements (sysWithin (V := V) .presupposed)) :=
  ⟨(presupposes_within _).withStatements, (carriesAll_within _).withStatements.relettered hV⟩

/-! ## ✱38·2 where matrices are granted -/
section
open Arg (Sym)
open Exchange (I K)
/-- What ✱38·2 is proved from: S grants matrices, and the letters for individuals are all in a list, or S proves with other letters what it proves. -/
structure LetteredLow (S : Sys V) : Prop where
  low : Low false S
  letters : Relettered S
theorem letteredLow_matrices (V : Ty → Type) (hV : Letters (V .ind)) : LetteredLow (sysMatrices (V := V)) := ⟨matrices_sys.low, carriesAll_matrices.relettered hV⟩
theorem letteredLow_built (V : Ty → Type) (hV : Letters (V .ind)) : LetteredLow (sysBuilt (V := V) false) := ⟨low_built false, carriesAll_built.relettered hV⟩
theorem letteredLow_contexts (V : Ty → Type) (hV : Letters (V .ind)) : LetteredLow (withContexts (sysMatrices (V := V))) :=
  ⟨matrices_sys.low.withContexts, carriesAll_matrices.withContexts.relettered hV⟩
theorem letteredLow_statements (V : Ty → Type) (hV : Letters (V .ind)) : LetteredLow (withStatements (sysMatrices (V := V))) :=
  ⟨matrices_sys.low.withStatements, carriesAll_matrices.withStatements.relettered hV⟩
/-- `φc` for some c of the list -/
def sumOf (φ : V .ind → QF V) : List (V .ind) → QF V
  | [] => .neg T
  | c :: l => .or (φ c) (sumOf φ l)
/-- If all the letters are in a list, `(∃x) . φx` comes to that sum. -/
theorem ex_sumOf {l : List (V .ind)} (hl : ∀ x, x ∈ l) (φ : V .ind → QF V) : QThm S (iff (ex φ) (sumOf φ l)) :=
  have h1 : (l : List (V .ind)) → QThm S (imp (sumOf φ l) (ex φ)) := fun l => l.rec (QThm.mp T_thm (byLogic% 100 : QThm S (imp T (imp (.neg T) (ex φ)))))
    fun c l ih => QThm.mp ih (QThm.mp (q10_24 φ c) (byLogic% 1000 : QThm S (imp (imp (φ c) (ex φ)) (imp (imp (sumOf φ l) (ex φ)) (imp (.or (φ c) (sumOf φ l)) (ex φ))))))
  have h2 (x : V .ind) : (l : List (V .ind)) → x ∈ l → QThm S (imp (φ x) (sumOf φ l)) := fun l h => by
    induction h with
    | head l => exact QL.t2_2 _ _
    | tail c _ ih => exact qsyl ih (QThm.add _ _)
  qiffI (QThm.mp (q10_11 fun x => h2 x l (hl x)) (qiffMp (q10_23 _ _))) (h1 l)
/-- ♀y‘‘α is given if `u = x ♀ y` comes to the same for every x, or to `u = x`. -/
theorem rep_img_shape (hS : Low false S) (α : V (Ty.pred1 .ind)) (J : V .ind → V .ind → QF V)
    (h : (∃ E : V .ind → QF V, ∀ u x, QThm S (iff (J u x) (E u))) ∨ ∀ u x, QThm S (iff (J u x) (ident u x))) :
    Rep1 S fun u => ex fun x => QF.and (.app1 α x) (relHolds u J x) := by
  have hno : QThm S (ex fun f : V (Ty.pred1 .ind) => .all fun u => .neg (.app1 f u)) := null1_given hS
  rcases h with ⟨E, h⟩ | h
  · have hsec : QThm S (.all fun P : V (Ty.pred2 .ind .ind) => .all fun x => ex fun f : V (Ty.pred1 .ind) => fiff (fun u => .app2 P u x) fun u => .app1 f u) :=
      q10_11 fun P => q10_11 fun x => rep1_built hS _ (.left P x (Nat.le_refl _))
    have l : QThm S (imp (.all fun u => .all fun x => iff (J u x) (E u)) (imp (.all fun P : V (Ty.pred2 .ind .ind) => .all fun x => ex fun f : V (Ty.pred1 .ind) =>
        fiff (fun u => .app2 P u x) fun u => .app1 f u) (imp (ex fun f : V (Ty.pred1 .ind) => .all fun u => .neg (.app1 f u))
          (ex fun f : V (Ty.pred1 .ind) => fiff (fun u => ex fun x => QF.and (.app1 α x) (relHolds u J x)) fun u => .app1 f u)))) := byLogic% 1000000
    exact QThm.mp hno (QThm.mp hsec (QThm.mp (q11_11 h) l))
  · have hs (u x : V .ind) : QThm S (imp (ident u x) (imp (.app1 α x) (.app1 α u))) := mono_rep_neg (fun x => .app1 α x) (rep1_built hS _ (.neg (.app1 α))) u x
    have l (D : V .ind → V .ind → QF V) : QThm S (imp (.all fun u => .all fun x => iff (J u x) (D u x)) (imp (.all fun u => .all fun x => imp (D u x) (imp (.app1 α x) (.app1 α u)))
        (imp (.all fun u => D u u) (imp (ex fun f : V (Ty.pred1 .ind) => .all fun u => .neg (.app1 f u))
          (ex fun f : V (Ty.pred1 .ind) => fiff (fun u => ex fun x => QF.and (.app1 α x) (relHolds u J x)) fun u => .app1 f u))))) := byLogic% 1000000
    exact QThm.mp hno (QThm.mp (q10_11 fun u => q13_15 u) (QThm.mp (q11_11 hs) (QThm.mp (q11_11 h) (l fun u v => ident u v))))
/-- If ✱38·2 holds for every predicative α, it holds for a function α of any order: if no predicative function has its values, then it has no member, and ♀y‘‘α is Λ. -/
theorem img_any (hS : Low false S) (op : Sym V I → Sym V I → Sym V I) (y : Sym V I)
    (h : ∀ φ : V (Ty.pred1 .ind), QThm S (symEq (opImg op (Arg.app K φ) y) (symImg (opRight op y) (Arg.app K φ)))) (α : Sym V K) :
    QThm S (symEq (opImg op α y) (symImg (opRight op y) α)) :=
  let J (u x : V .ind) : QF V := ident u (op x y)
  have r (φ : V (Ty.pred1 .ind)) : Rep1 S (J ʻʻ pf φ) :=
    have l (E : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (X : V .ind → QF V) : QThm S (imp (cls X fun φ => cls X fun θ => E φ θ) (ex fun f : V (Ty.pred1 .ind) => fiff X fun x => .app1 f x)) := byLogic% 1000
    QThm.mp (h φ) (l (fun φ θ => ident φ θ) _)
  have l1 (N : V .ind → V .ind → QF V) (φ : V (Ty.pred1 .ind)) (u : V .ind) : QThm S (imp (fiff (fun x => .app1 φ x) α)
      (iff (ex fun x => QF.and (x ∈ α) (N u x)) (ex fun x => QF.and (x ∈ pf φ) (N u x)))) := byLogic% 10000
  have l2 (N : V .ind → V .ind → QF V) (u : V .ind) : QThm S (imp (.neg (ex fun φ : V (Ty.pred1 .ind) => fiff (fun x => .app1 φ x) α)) (iff (ex fun x => QF.and (x ∈ α) (N u x)) (.neg T))) :=
    byLogic% 10000
  have r' : Rep1 S (J ʻʻ α) := by_rep (fun φ : V (Ty.pred1 .ind) => fiff (fun x => .app1 φ x) α) _ (fun φ => rep1_under (fun u => l1 (fun u x => relHolds u J x) φ u) (r φ))
    (rep1_under (fun u => l2 (fun u x => relHolds u J x) u) (rep1_built hS _ (.neg T_built)))
  QThm.mp (q10_11 fun _ => iff_refl' _) (qiffMpr (clsEq_rep hS _ _ r'))
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` for individuals, for any function α, where apparent variables for individuals are granted. Nothing is asked of ♀. -/
theorem any_38_2 (hS : Presupposes .individuals S) (op : Sym V I → Sym V I → Sym V I) (α : Sym V K) (y : Sym V I) :
    QThm S (symEq (opImg op α y) (symImg (opRight op y) α)) := img_any hS.low op y (fun φ => pred_38_2 hS op φ y) α
/-- ✱38·2 for individuals and any function α, in every system that grants matrices and meets `Relettered`, for each ♀ that meets the condition of ✱38 in that system -/
theorem matrices_38_2 (hS : LetteredLow S) (op : Sym V I → Sym V I → Sym V I) (h : Double S op) (α : Sym V K) (y : Sym V I) :
    QThm S (symEq (opImg op α y) (symImg (opRight op y) α)) := by
  refine img_any hS.low op y (fun α => ?_) α
  rcases hS.letters with ⟨l, hl⟩ | ⟨hR, ⟨_⟩, σ, p, q, pq, hσ⟩
  · -- P‘‘α is a finite sum
    have b (P : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) : (l : List (V .ind)) → Built false fun u => sumOf (fun x => QF.and (.app1 α x) (.app2 P u x)) l := fun l =>
      l.rec (.neg T_built) fun c _ ih => .or (.neg (.or (.neg (.const (.app1 (Nat.le_refl _)) fun _ => .app1)) (.neg (.left P c (Nat.le_refl _))))) ih
    exact star38_2 hS.low (fun P α => rep1_congr _ _ (fun _ => ex_sumOf hl _) (rep1_built hS.low _ (b P α l))) op α y
  · have e (x y : V .ind) : QThm S (ident (op x y) (shape op p q x y)) := shape_thm hR hσ pq h.2.1 h.2.2 x y
    have r : Rep1 S fun u => ex fun x => QF.and (.app1 α x) (relHolds u (fun u x => ident u (op x y)) x) := rep_img_shape hS.low α _ (by
      unfold shape at e
      by_cases t1 : op p p = p ∧ op q p = q
      · exact .inr fun u x => ident_put hS.low (ite_eq_left t1 ▸ e x y :) u
      · have e x := (ite_eq_right t1 ▸ e x y :)
        by_cases t2 : op p p = p ∧ op p q = q
        · exact .inl ⟨fun u => ident u y, fun u x => ident_put hS.low (ite_eq_left t2 ▸ e x :) u⟩
        · exact .inl ⟨fun u => ident u (op p p), fun u x => ident_put hS.low (ite_eq_right t2 ▸ e x :) u⟩)
    have r' : Rep1 S ((fun u x => ident u (op x y)) ʻʻ pf α) := rep1_congr _ _ (fun u => q10_11_281 fun x => qandIffCongr (spared_20_3 α x) (iff_refl' _)) r
    exact QThm.mp (q10_11 fun u => iff_refl' _) (qiffMpr (clsEq_rep hS.low _ _ r'))
/-- ✱38·2 for individuals wherever apparent variables for individuals are granted in functions of individuals, as on the second reading. Nothing is asked of ♀. -/
theorem individuals_38_2 (hS : ForIndividuals S) (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I) :
    QThm S (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) :=
  star38_2 hS.low (fun P α => rep1_ind hS (.neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.var α) (.place .z))) (.neg (.app2 (.var P) (.place (.s .z)) (.place .z)))))))) rfl) op α y
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` for a class x and an individual y, where x ♀ y is one individual c for all x and y, if F!(x, φ!ẑ) and its negation are granted as functions of x, F and φ being assigned. For
    let α have a member, and let ♀y be given, by P!. Then P!(c, φ!ẑ) for some φ, and P!(u, φ!ẑ) comes to u = c, so that û(P!(u, φ!ẑ)) is ♀y‘‘α. And otherwise ♀y‘‘α is Λ. -/
theorem const_38_2_class (hS : Low false S)
    (hP : ∀ (P : V (Ty.pred2 .ind (Ty.pred1 .ind))) (φ : V (Ty.pred1 .ind)), Rep1 S (fun u => .app2 P u φ) ∧ Rep1 S fun u => .neg (.app2 P u φ))
    (c : Sym V I) (α : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I) :
    QThm S (symEq (opImg (fun _ _ => c : Sym V K → Sym V I → Sym V I) (Arg.app (.cls K) α) y) (symImg (opRight (fun _ _ => c : Sym V K → Sym V I → Sym V I) y) (Arg.app (.cls K) α))) :=
  let sub (P : V (Ty.pred2 .ind (Ty.pred1 .ind))) (u : V .ind) (θ : V (Ty.pred1 .ind)) : QF V :=
    ex fun φ : V (Ty.pred1 .ind) => QF.and (.all fun x => iff (.app1 φ x) (.app1 θ x)) (.app2 P u φ)
  let given (E : V .ind → QF V) (P : V (Ty.pred2 .ind (Ty.pred1 .ind))) : QF V := .all fun u => .all fun θ => iff (E u) (sub P u θ)
  let img (M : V (Ty.pred1 .ind) → QF V) (E : V .ind → QF V) (u : V .ind) : QF V :=
    ex fun θ : V (Ty.pred1 .ind) => QF.and (M θ) (ex fun P => QF.and (given E P) (sub P u θ))
  let H (M : V (Ty.pred1 .ind) → QF V) (E : V .ind → QF V) (P : V (Ty.pred2 .ind (Ty.pred1 .ind))) (φ : V (Ty.pred1 .ind)) : QF V :=
    QF.and (QF.and (given E P) (ex M)) (.app2 P c φ)
  have i1 (E : V .ind → QF V) (u) : QThm S (.all fun P => .all fun θ => imp (given E P) (iff (E u) (sub P u θ))) := byLogic% 10000
  have i2 (P) (φ) (u) : QThm S (imp (.app2 P u φ) (sub P u φ)) := byLogic% 10000
  have i3 : QThm S (.all fun P => .all fun θ => imp (sub P c θ) (ex fun φ : V (Ty.pred1 .ind) => .app2 P c φ)) := byLogic% 10000
  have k1 (M : V (Ty.pred1 .ind) → QF V) (e : QF V) (G : V (Ty.pred2 .ind (Ty.pred1 .ind)) → QF V) (B : V (Ty.pred2 .ind (Ty.pred1 .ind)) → V (Ty.pred1 .ind) → QF V)
      (P) (φ) (p q : QF V) :
      QThm S (imp (.all fun P => .all fun θ => imp (G P) (iff e (B P θ))) (imp (imp q (B P φ)) (imp (imp e (imp p q)) (imp (QF.and (QF.and (G P) (ex M)) p)
        (iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (M θ) (ex fun P => QF.and (G P) (B P θ))) q))))) := byLogic% 100000
  have k2 (M : V (Ty.pred1 .ind) → QF V) (e : QF V) (G : V (Ty.pred2 .ind (Ty.pred1 .ind)) → QF V) (B B' Q : V (Ty.pred2 .ind (Ty.pred1 .ind)) → V (Ty.pred1 .ind) → QF V) :
      QThm S (imp e (imp (.all fun P => .all fun θ => imp (G P) (iff e (B P θ))) (imp (.all fun P => .all fun θ => imp (B P θ) (ex fun φ => Q P φ))
        (imp (.neg (ex fun P => ex fun φ => QF.and (QF.and (G P) (ex M)) (Q P φ)))
          (iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (M θ) (ex fun P => QF.and (G P) (B' P θ))) (.neg T)))))) := byLogic% 100000
  have r (M : V (Ty.pred1 .ind) → QF V) : Rep1 S (img M fun u => ident u c) :=
    by_rep (fun P => ex fun φ => H M (fun u => ident u c) P φ) _
      (fun P => QThm.mp (q10_11 fun φ => rep1_under (fun u => QThm.mp (mono_rep_neg (fun u => .app2 P u φ) (hP P φ).2 u c)
        (QThm.mp (i2 P φ u) (QThm.mp (i1 (fun u => ident u c) u) (k1 M _ _ (fun P θ => sub P u θ) P φ _ _)))) (hP P φ).1) (qiffMp (q10_23 _ _)))
      (rep1_under (fun u => QThm.mp i3 (QThm.mp (i1 (fun u => ident u c) c) (QThm.mp (q13_15 c) (k2 M _ _ (fun P θ => sub P c θ) (fun P θ => sub P u θ) fun P φ => .app2 P c φ))))
        (rep1_built hS _ (.neg T_built)))
  QThm.mp (q10_11 fun _ => iff_refl' _) (qiffMpr (clsEq_rep hS _ _ (r fun φ => symMem (Arg.app K φ) (Arg.app (.cls K) α))))
/-- So it is a theorem of the system of the first reading. In those of the other two ✱38·2 fails for this ♀ (`fails_38_2_class_double`, PM/WithoutRed/EveryReading.lean). -/
theorem matrices_38_2_class (c : Sym V I) (α : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I) : QThm sysMatrices
    (symEq (opImg (fun _ _ => c : Sym V K → Sym V I → Sym V I) (Arg.app (.cls K) α) y) (symImg (opRight (fun _ _ => c : Sym V K → Sym V I → Sym V I) y) (Arg.app (.cls K) α))) :=
  const_38_2_class low_matrices (fun P φ => ⟨.compr1 rfl _ ⟨rfl, .left P φ⟩, .compr1 rfl _ ⟨rfl, .neg (.left P φ)⟩⟩) c α y
/-- one function of an individual, true throughout, and one of two individuals, false throughout -/
def noPairs : SmData where
  P1 := .unit
  t1 _ _ := true
  P2 := .unit
  t2 _ _ _ := false
  full := false
  mixed := false
/-- With no comprehension ✱38·2 fails for individuals even where ♀ meets the condition of ✱38, at x ♀ y = c. In a structure in which every individual is identical with every other,
    and no function gives the relation `u = c` of u to x, ♀y‘‘α has no member, and no function is false throughout. -/
theorem not_38_2_bare (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, (Sf V).compr = false ∧ (Sf V).red = false) :
    ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (α : V (Ty.pred1 .ind)) (y : Sym V I),
      QThm (Sf V) (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) := fun h =>
  refute_base noPairs (hS _) (by exact rfl) (h noPairs.struct.den (fun _ _ => true) (double_const _) () true)
end
end WithoutRed
end PM
