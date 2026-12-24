import PM.WithoutRed.NotGiven
import PM.WithoutRed.EveryReading
/-!
  Propositions of ✱33, ✱35 and ✱37 that are no theorems when comprehension is granted for matrices only, the last of three files.

  In structure C classes of relations are far out: the class of the null relation alone, and those of it and the relation of m to m. D, ᗡ and C are
  given there; D⃖, the relation to α of the class of all relations with the domain α, is not, since for Λ that class is the class of the null relation
  alone, and none of the others. In structure D classes and relations are far out together, the relations of 2m to 2m + 1 and one class for each m:
  the field of that relation, its domain, or its converse domain. Then `α = x̂{(∃y) : xRy . ∨ . yRx}`, by which ✱33·03 defines C, is true for a far
  relation and its field, and not for it and another far class; so C is not given, and D and ᗡ are, since no far class is the domain or the converse
  domain of a far relation. The other two choices do the same for D and for ᗡ.
-/
namespace PM
namespace WithoutRed
open QF Far PStruct
open Arg (Sym)
namespace Far
variable {F : Out}

/-! ## C. Classes of relations that go far out: D is given, and D⃖ is not -/
/-- the same relation of individuals -/
def Is2 (ρ ρ' : Nat → Nat → Prop) : Prop := ∀ x y, Eqv (ρ x y) (ρ' x y)
theorem Is2.of_same {R R' : den F (Ty.pred2 .ind .ind)} (h : Same R R') : Is2 R.1 R'.1 := fun x y => h (num x) (num y)
theorem Is2.symm {ρ ρ' : Nat → Nat → Prop} (h : Is2 ρ ρ') : Is2 ρ' ρ := fun x y => (h x y).symm
theorem Is2.trans {ρ ρ' ζ : Nat → Nat → Prop} (h : Is2 ρ ρ') (k : Is2 ρ' ζ) : Is2 ρ ζ := fun x y => (h x y).trans (k x y)
theorem Is2.stable {ρ ρ' : Nat → Nat → Prop} (h : ¬¬ Is2 ρ ρ') : Is2 ρ ρ' := fun x y => ⟨fun c k => h fun e => (e x y).mp c k, fun c k => h fun e => (e x y).mpr c k⟩
/-- the class of the null relation alone, and that of it and the relation of m to m -/
def onlyNo2 : (Nat → Nat → Prop) → Prop := fun ρ => Is2 ρ no2
def no2OrPair (m : Nat) : (Nat → Nat → Prop) → Prop := fun ρ => Is2 ρ no2 ∨ Is2 ρ (pair m m)
def C : Out := out nil nil (Tail (· = onlyNo2) no2OrPair)
theorem fitC : Fit C := out_fit nil_down nil_down (tail_down _ _) (fun _ => nil_same) (fun _ _ => nil_same)
  (fun ρ => Tail.same (P := fun κ : (Nat → Nat → Prop) → Prop => κ ρ) (Is2 ρ no2) (fun _ e => e ▸ Eqv.refl _) fun c =>
    rare (P := fun m => Is2 ρ (pair m m)) (fun m _ h k => Decidable.of_not_not fun n => ((h.symm.trans k) m m).mpr (fun e => n e.1) ⟨rfl, rfl⟩)
      fun ⟨n, h⟩ => c ⟨n, fun m hm => Eqv.of ⟨fun k => k.elim id fun k => (h m hm k).elim, .inl⟩⟩) fun _ _ _ _ h => h
/-- α = Φ‘R as a function of α and R, for Φ the domain, the converse domain or the field -/
def graphC (Φ : (Nat → Nat → Prop) → Nat → Prop) (e : ∀ {R R' : den C (Ty.pred2 .ind .ind)}, Same R R' → Is (Φ R.1) (Φ R'.1)) :
    den C (Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) := ⟨fun α R => Is (Φ R) α, fun _ => still (fun _ _ h => h) (fun _ _ h => h) fun h k =>
      Eqv.of (Is.congr (e k) (Is.of_same h))⟩
theorem C_given {Ψ : Sym (den C) (.rel K L)} (Φ : (Nat → Nat → Prop) → Nat → Prop) (e : ∀ {R R' : den C (Ty.pred2 .ind .ind)}, Same R R' → Is (Φ R.1) (Φ R'.1))
    (h : ∀ α R, holds (Ψ (Arg.app K α) (Arg.app L R)) ↔ Is (Φ R.1) α.1) : Given (M := struct C) (.rel K L) Ψ (graphC Φ e) :=
  given2.mpr fun α R => (h α R).trans ⟨fun h c => c h, Is.stable⟩
/-- `λ = R̂(α = Φ‘R)` is true of the class of the null relation alone and Λ, and not of the classes near it and Λ. -/
theorem C_not {Ψ : Sym (den C) (.rel K L)} (Φ : (Nat → Nat → Prop) → Nat → Prop) (e : ∀ {R R' : den C (Ty.pred2 .ind .ind)}, Same R R' → Is (Φ R.1) (Φ R'.1))
    (h : ∀ α R, holds (Ψ (Arg.app K α) (Arg.app L R)) ↔ Is (Φ R.1) α.1) (h0 : ∀ ρ, Is (Φ ρ) no1 ↔ Is2 ρ no2) :
    ¬ holds (relKC (relRelataCR Ψ) fun _ => T) := fun k => by
  have g := C_given Φ e h
  have v (κ : den C (Ty.pred1 L.ty)) (α : den C K.ty) : holds (relRelataCR Ψ (Arg.app (.cls L) κ) (Arg.app K α)) ↔ ∀ R : den C L.ty, Is (Φ R.1) α.1 ↔ ¬¬ κ.1 R.1 :=
    (eq1 (k := L) fitC κ fun R => relCRHolds (Arg.app K α) Ψ R).trans (forall_congr' fun R => iff_both
      ((rel_of_given g (given_app K α) (given_app L R)).trans (h α R)) Iff.rfl)
  refine (there2.mp ((el_T fitC (k := .rel (.cls L) K) (relRelataCR Ψ)).mp k)) (not_left (cl fitC no1) fun n => ?_)
  have lim : Local1 (Same (F := C)) (Beyond (a := L.ty)) fun R => onlyNo2 R.1 :=
    ⟨fun h => Eqv.of ⟨fun k => (Is2.of_same h).symm.trans k, fun k => (Is2.of_same h).trans k⟩, fun c => c ⟨0, fun _ _ h => h.elim⟩⟩
  have near : Local1 (Same (F := C)) (Beyond (a := L.ty)) fun R => no2OrPair n R.1 :=
    ⟨fun h => Eqv.of ⟨fun k => k.imp (Is2.of_same h).symm.trans (Is2.of_same h).symm.trans, fun k => k.imp (Is2.of_same h).trans (Is2.of_same h).trans⟩,
      fun c => c ⟨0, fun _ _ h => h.elim⟩⟩
  refine ⟨⟨onlyNo2, fun _ => lim⟩, ⟨no2OrPair n, fun _ => near⟩, .inl rfl, .inr ⟨n, Nat.le_refl n, rfl⟩, (v _ _).mpr fun R => (h0 R.1).trans ⟨fun h c => c h, Is2.stable⟩, fun k => ?_⟩
  exact ((h0 _).mp (((v _ _).mp k (re fitC (pair n n))).mpr fun c => c (.inr fun _ _ => Eqv.refl _)) n n).mpr id ⟨rfl, rfl⟩
/-- Every class D‘R is given there, with the relation D; and so for ᗡ and C. -/
theorem C_local (Φ : (Nat → Nat → Prop) → Nat → Prop) (e : ∀ {R R' : den C (Ty.pred2 .ind .ind)}, Same R R' → Is (Φ R.1) (Φ R'.1)) :
    ¬¬ Local2 (Same (F := C)) (Beyond (a := K.ty)) (Same (F := C)) (Beyond (a := L.ty)) fun α R => Is (Φ R.1) α.1 :=
  fun c => c (still (fun _ _ h => h) (fun _ _ h => h) fun h k => Eqv.of (Is.congr (e k) (Is.of_same h)))
theorem C_dm : holds (.neg (relKC (𝐃⃖ : ((den C .ind → den C .ind → QF (den C)) → QF (den C)) → (den C .ind → QF (den C)) → QF (den C)) fun _ => T)) :=
  C_not dm dm_same (fun α R => cls_is fitC α (holds_dm R)) fun _ => ⟨fun h x y => ⟨fun _ => id, fun _ k => (h x).mpr id ⟨y, k⟩⟩, fun h x => ⟨fun _ => id, fun _ ⟨y, k⟩ => (h x y).mpr id k⟩⟩
theorem C_cd : holds (.neg (relKC (ᗡ⃖ : ((den C .ind → den C .ind → QF (den C)) → QF (den C)) → (den C .ind → QF (den C)) → QF (den C)) fun _ => T)) :=
  C_not cd cd_same (fun α R => cls_is fitC α (holds_cd R)) fun _ => ⟨fun h x y => ⟨fun _ => id, fun _ k => (h y).mpr id ⟨x, k⟩⟩, fun h y => ⟨fun _ => id, fun _ ⟨x, k⟩ => (h x y).mpr id k⟩⟩
theorem C_fd : holds (.neg (relKC (𝐂⃖ : ((den C .ind → den C .ind → QF (den C)) → QF (den C)) → (den C .ind → QF (den C)) → QF (den C)) fun _ => T)) :=
  C_not fd fd_same (fun α R => cls_is fitC α (holds_fd R)) fun _ => ⟨fun h x y => ⟨fun _ => id, fun _ k => (h x).mpr id ⟨y, .inl k⟩⟩,
    fun h x => ⟨fun _ => id, fun _ ⟨y, k⟩ => k.elim ((h x y).mpr id) ((h y x).mpr id)⟩⟩
abbrev O1 : den C (Ty.pred1 .ind) := cl fitC no1
abbrev O2 : den C (Ty.pred2 .ind .ind) := re fitC no2
theorem O_none : holds (QF.and (none1 O1) (none2 O2)) := hand (fun _ n => n id) fun _ _ n => n id
end Far
/-- ✱33·6 `R ∈ D⃖‘α . ≡ . α = D‘R` -/
theorem not_33_6_functions : notTheorem% q33_6 MatricesOnly := fails% q33_6 fitC [O1, O2]
  (fun V α R => QF.and (QF.and (GivenD V .ind .ind) (.neg (relKC (𝐃⃖ : ((V .ind → V .ind → QF V) → QF V) → (V .ind → QF V) → QF V) fun _ => T))) (QF.and (none1 α) (none2 R)))
  (hand (hand ((givenD fitC).mpr (C_local dm dm_same)) C_dm) O_none)
/-- ✱33·61 `R ∈ ᗡ⃖‘α . ≡ . α = ᗡ‘R` -/
theorem not_33_61_functions : notTheorem% q33_61 MatricesOnly := fails% q33_61 fitC [O1, O2]
  (fun V α R => QF.and (QF.and (GivenConvD V .ind .ind) (.neg (relKC (ᗡ⃖ : ((V .ind → V .ind → QF V) → QF V) → (V .ind → QF V) → QF V) fun _ => T))) (QF.and (none1 α) (none2 R)))
  (hand (hand ((givenConvD fitC).mpr (C_local cd cd_same)) C_cd) O_none)
/-- ✱33·62 `R ∈ C⃖‘α . ≡ . α = C‘R` -/
theorem not_33_62_functions : notTheorem% q33_62 MatricesOnly := fails% q33_62 fitC [O1, O2]
  (fun V α R => QF.and (QF.and (GivenC V .ind) (.neg (relKC (𝐂⃖ : ((V .ind → V .ind → QF V) → QF V) → (V .ind → QF V) → QF V) fun _ => T))) (QF.and (none1 α) (none2 R)))
  (hand (hand ((givenC fitC).mpr (C_local fd fd_same)) C_fd) O_none)

namespace Far
/-! ## D. Classes and relations that go far out together: two of D, ᗡ and C are given, and the third is not -/
/-- the relation of 2m to 2m + 1 alone, for each m; and its domain, converse domain and field -/
def step (m : Nat) : Nat → Nat → Prop := pair (2 * m) (2 * m + 1)
def left (m : Nat) : Nat → Prop := one (2 * m)
def right (m : Nat) : Nat → Prop := one (2 * m + 1)
def ends (m : Nat) : Nat → Prop := two (2 * m) (2 * m + 1)
theorem half {m n : Nat} (h : 2 * m = 2 * n) : m = n := Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h
theorem odd {m n : Nat} : 2 * m ≠ 2 * n + 1 := Exchange.even_ne_odd m n
/-- Classes, one for each number, none empty and no two with a common member -/
structure Apart (s : Nat → Nat → Prop) : Prop where
  one : ∀ {m n x : Nat}, s m x → s n x → m = n
  some : ∀ m, ∃ x, s m x
theorem left_apart : Apart left := ⟨fun h k => half (h.symm.trans k), fun _ => ⟨_, rfl⟩⟩
theorem right_apart : Apart right := ⟨fun h k => half (Nat.succ.inj (h.symm.trans k)), fun _ => ⟨_, rfl⟩⟩
theorem ends_apart : Apart ends where
  one := fun
    | .inl h, .inl k => half (h.symm.trans k)
    | .inr h, .inr k => half (Nat.succ.inj (h.symm.trans k))
    | .inl h, .inr k => (odd (h.symm.trans k)).elim
    | .inr h, .inl k => (odd (k.symm.trans h)).elim
  some := fun _ => ⟨_, .inl rfl⟩
/-- the classes s m and the relations of 2m to 2m + 1, with no limit -/
def D (s : Nat → Nat → Prop) : Out := out (Tail (fun _ => False) s) (Tail (fun _ => False) step) nil
section
variable {s f : Nat → Nat → Prop} (hs : Apart s) (hf : Apart f) {Φ : (Nat → Nat → Prop) → Nat → Prop} (hΦ : ∀ m, Is (Φ (step m)) (f m))
include hs
theorem fitD : Fit (D s) := out_fit (tail_down _ _) (tail_down _ _) nil_down (fun x => Tail.none (P := fun χ : Nat → Prop => χ x) (fun _ h => h.elim) fun _ _ => hs.one)
  (fun x y => Tail.none (P := fun ρ : Nat → Nat → Prop => ρ x y) (fun _ h => h.elim) fun _ _ h k => half (h.1.symm.trans k.1)) (fun _ => nil_same) fun _ _ _ h => h.elim
include hf hΦ
/-- If no far class is the Φ‘R of a far R, `α = Φ‘R` is given: -/
theorem D_given (e : ∀ {R R' : den (D s) L.ty}, Same R R' → Is (Φ R.1) (Φ R'.1)) (ne : ∀ m n, ¬ Is (f m) (s n)) :
    ¬¬ Local2 (Same (F := D s)) (Beyond (a := K.ty)) (Same (F := D s)) (Beyond (a := L.ty)) fun α R => Is (Φ R.1) α.1 := fun c => c
  ⟨fun h k => Eqv.of (Is.congr (e k) (Is.of_same h)),
   fun R => Beyond.of (F := D s) (a := K.ty) (P := fun α => Is (Φ R.1) α) (Tail.none (fun _ h => h.elim) fun m _ h k => Decidable.of_not_not fun c =>
     have ⟨_, hx⟩ := hs.some m; (h.symm.trans k).at_ hx fun h => c (hs.one hx h)),
   fun α => Beyond.of (F := D s) (a := L.ty) (P := fun ρ => Is (Φ ρ) α.1) (Tail.none (fun _ h => h.elim) fun m n h k => Decidable.of_not_not fun c =>
     have ⟨_, hx⟩ := hf.some m; ((hΦ m).symm.trans (h.trans (k.symm.trans (hΦ n)))).at_ hx fun h => c (hf.one hx h)),
   fun c => c ⟨0, fun α α' R R' h h' k k' => ⟨fun _ e => no α' R' h' k' e, fun _ e => no α R h k e⟩⟩⟩
where no (α : den (D s) K.ty) (R : den (D s) L.ty) (h : Beyond 0 α) (k : Beyond 0 R) (e : Is (Φ R.1) α.1) : False :=
  h.elim id fun ⟨n, _, h⟩ => k.elim id fun ⟨m, _, k⟩ => ne m n ((hΦ m).symm.trans (by rw [← h, ← k]; exact e))
end
/-- and if the far classes are the Φ‘R of the far R, it is not. -/
theorem D_not {s : Nat → Nat → Prop} (hs : Apart s) {Φ : (Nat → Nat → Prop) → Nat → Prop} (hΦ : ∀ m, Is (Φ (step m)) (s m)) :
    ¬ Local2 (Same (F := D s)) (Beyond (a := K.ty)) (Same (F := D s)) (Beyond (a := L.ty)) fun α R => Is (Φ R.1) α.1 :=
  not_both fun n => ⟨cl (fitD hs) (s n), cl (fitD hs) (s n), re (fitD hs) (step n), re (fitD hs) (step (n + 1)), .inr ⟨n, Nat.le_refl n, rfl⟩, .inr ⟨n, Nat.le_refl n, rfl⟩,
    .inr ⟨n, Nat.le_refl n, rfl⟩, .inr ⟨n + 1, Nat.le_succ n, rfl⟩, hΦ n, fun h => have ⟨_, hx⟩ := hs.some n; ((hΦ (n + 1)).symm.trans h).back hx fun h => Nat.succ_ne_self n (hs.one h hx)⟩
theorem step_dm (m : Nat) : Is (dm (step m)) (left m) := fun _ => Eqv.of ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
theorem step_cd (m : Nat) : Is (cd (step m)) (right m) := fun _ => Eqv.of ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
theorem step_fd (m : Nat) : Is (fd (step m)) (ends m) := fun _ => Eqv.of
  ⟨fun ⟨_, h⟩ => h.imp (·.1) (·.2), fun h => h.elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨rfl, h⟩⟩⟩
/-! The far classes are the fields of the far relations, or their domains, or their converse domains. -/
theorem ends_D : holds (GivenD (den (D ends)) .ind .ind) := (givenD (fitD ends_apart)).mpr
  (D_given ends_apart left_apart step_dm dm_same fun _ n h => h.back (x := 2 * n + 1) (.inr rfl) fun e => odd e.symm)
theorem ends_convD : holds (GivenConvD (den (D ends)) .ind .ind) := (givenConvD (fitD ends_apart)).mpr
  (D_given ends_apart right_apart step_cd cd_same fun _ n h => h.back (x := 2 * n) (.inl rfl) fun e => odd e)
theorem ends_C : holds (.neg (GivenC (den (D ends)) .ind)) := fun h => (givenC (fitD ends_apart)).mp h (D_not ends_apart step_fd)
theorem left_convD : holds (GivenConvD (den (D left)) .ind .ind) := (givenConvD (fitD left_apart)).mpr
  (D_given left_apart right_apart step_cd cd_same fun _ n h => h.back (x := 2 * n) rfl fun e => odd e)
theorem left_D : holds (.neg (GivenD (den (D left)) .ind .ind)) := fun h => (givenD (fitD left_apart)).mp h (D_not left_apart step_dm)
theorem right_D : holds (GivenD (den (D right)) .ind .ind) := (givenD (fitD right_apart)).mpr
  (D_given right_apart left_apart step_dm dm_same fun _ n h => h.back (x := 2 * n + 1) rfl fun e => odd e.symm)
theorem right_convD : holds (.neg (GivenConvD (den (D right)) .ind .ind)) := fun h => (givenConvD (fitD right_apart)).mp h (D_not right_apart step_cd)
section
variable {s : Nat → Nat → Prop} (hs : Apart s)
/-- the universal class and the universal relation -/
abbrev U1 : den (D s) (Ty.pred1 .ind) := cl (fitD hs) all1'
abbrev U2 : den (D s) (Ty.pred2 .ind .ind) := re (fitD hs) all2'
theorem U_all : holds (QF.and (all2 (U2 hs)) (all1 (U1 hs))) := hand (fun _ _ n => n trivial) fun _ n => n trivial
end
theorem ends_facts : holds (QF.and (QF.and (GivenD (den (D ends)) .ind .ind) (GivenConvD (den (D ends)) .ind .ind))
    (QF.and (.neg (GivenC (den (D ends)) .ind)) (QF.and (all2 (U2 ends_apart)) (hasAll1 (den (D ends)) .ind)))) :=
  hand (hand ends_D ends_convD) (hand ends_C (hand (fun _ _ n => n trivial) (hex (U1 ends_apart) fun _ n => n trivial)))
end Far
/-- ✱33·18 `D‘R = ᗡ‘R . ⊃ . D‘R = C‘R` -/
theorem not_33_18_functions : notTheorem% q33_18 MatricesOnly := fails% q33_18 (fitD ends_apart) [U2 ends_apart]
  (fun V R => QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (QF.and (.neg (GivenC V .ind)) (QF.and (all2 R) (hasAll1 V .ind)))) ends_facts
/-- ✱33·181 `ᗡ‘R ⊂ D‘R . ≡ . D‘R = C‘R` -/
theorem not_33_181_functions : notTheorem% q33_181 MatricesOnly := fails% q33_181 (fitD ends_apart) [U2 ends_apart]
  (fun V R => QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (QF.and (.neg (GivenC V .ind)) (QF.and (all2 R) (hasAll1 V .ind)))) ends_facts
/-- ✱33·182 `D‘R ⊂ ᗡ‘R . ≡ . ᗡ‘R = C‘R` -/
theorem not_33_182_functions : notTheorem% q33_182 MatricesOnly := fails% q33_182 (fitD ends_apart) [U2 ends_apart]
  (fun V R => QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (QF.and (.neg (GivenC V .ind)) (QF.and (all2 R) (hasAll1 V .ind)))) ends_facts
/-- ✱35·881 `ᗡ‘R ⊂ α . ⊃ . R | (α ↑ β) = D‘R ↑ β` -/
theorem not_35_881_functions : notTheorem% q35_881 MatricesOnly := fails% q35_881 (fitD left_apart) [U2 left_apart, U1 left_apart, U1 left_apart]
  (fun V R α _ => QF.and (QF.and (GivenConvD V .ind .ind) (.neg (GivenD V .ind .ind))) (QF.and (all2 R) (all1 α))) (hand (hand left_convD left_D) (U_all left_apart))
/-- ✱35·882 `D‘R ⊂ β . ⊃ . (α ↑ β) | R = α ↑ ᗡ‘R` -/
theorem not_35_882_functions : notTheorem% q35_882 MatricesOnly := fails% q35_882 (fitD right_apart) [U1 right_apart, U1 right_apart, U2 right_apart]
  (fun V _ β R => QF.and (QF.and (GivenD V .ind .ind) (.neg (GivenConvD V .ind .ind))) (QF.and (all2 R) (all1 β))) (hand (hand right_D right_convD) (U_all right_apart))
/-- ✱37·27 `ᗡ‘R ⊂ β . ⊃ . D‘R = R‘‘β` -/
theorem not_37_27_functions : notTheorem% q37_27 MatricesOnly := fails% q37_27 (fitD left_apart) [U2 left_apart, U1 left_apart]
  (fun V R β => QF.and (QF.and (GivenConvD V .ind .ind) (.neg (GivenD V .ind .ind))) (QF.and (all2 R) (all1 β))) (hand (hand left_convD left_D) (U_all left_apart))
/-- ✱37·271 `D‘R ⊂ α . ⊃ . ᗡ‘R = R̆‘‘α` -/
theorem not_37_271_functions : notTheorem% q37_271 MatricesOnly := fails% q37_271 (fitD right_apart) [U2 right_apart, U1 right_apart]
  (fun V R α => QF.and (QF.and (GivenD V .ind .ind) (.neg (GivenConvD V .ind .ind))) (QF.and (all2 R) (all1 α))) (hand (hand right_D right_convD) (U_all right_apart))
end WithoutRed
end PM
