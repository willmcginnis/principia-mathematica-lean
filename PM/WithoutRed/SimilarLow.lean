import PM.WithoutRed.Principles
/-!
  Similarity, `sm` without a bar (✱73·02), between a class of classes and a class of relations, as ✱81·21 has it: that the relation itself is given, on the third reading.

  A κ, a class of classes, is similar to a λ, a class of relations, if some correlation T has them for its domain and its converse domain. The correlation is a relation of classes to relations, and no
  argument κ or λ presupposes the totality of these, so the clause of p. 57 of the Introduction does not grant this function of κ and λ as it stands. (By p. 56, which goes by order alone, it does.) A function
  of one class ζ may bind a T, since it is what a function of ζ and of T is for a fixed T (`idle1` in PM/WithoutRed/ReadTables.lean). So κ and λ are put into one class ζ of relations, from which both can be
  read: a class a is there as the relation of its members to everything, a relation as itself. That the two be told apart, the relations are taken to be true of (o, o) for a fixed individual o if they stand for
  a member of λ, and false if for a member of κ, by taking complements where needed; and κ and λ are first divided into two each, by whether o is a member of the class, and whether o has the relation to o.
  So T falls into four pieces, and there are four ζ. These ζ are classes of relations, as λ is, and a function of κ and λ may bind them.
-/
namespace PM
namespace WithoutRed
namespace Sem
set_option pm.readTables true
variable {M : PStruct}
local notation "𝒰" => Arg.ind Ty.ind
local notation "𝒞" => Arg.cls (Arg.ind Ty.ind)
local notation "ℬ" => Arg.rel (Arg.ind Ty.ind) (Arg.ind Ty.ind)
/-- T is a one-one relation of classes to relations -/
macro "one_one% " T:ident : term => `((∀ (z : M.den (ℬ).ty) (x y : M.den (𝒞).ty), Ho 𝒞 ℬ $T x z → Ho 𝒞 ℬ $T y z → ∀ u : M.den .ind, u ε x ↔ u ε y) ∧
  ∀ (z : M.den (𝒞).ty) (x y : M.den (ℬ).ty), Ho 𝒞 ℬ $T z x → Ho 𝒞 ℬ $T z y → ∀ u v : M.den .ind, x⟪u, v⟫ ↔ y⟪u, v⟫)
/-- a stands in ζ, being of the sort k -/
macro "cls_in% " o:ident k:ident ζ:ident a:ident : term => `((($o ε $a) ↔ $o ε $k) ∧ ∃ S : M.den (ℬ).ty, (∀ u v : M.den .ind, S⟪u, v⟫ ↔ (u ε $a ↔ ¬ $o ε $k)) ∧ In ℬ $ζ S)
/-- R stands in ζ, being of the sort l -/
macro "rel_in% " o:ident l:ident ζ:ident R:ident : term => `(($R⟪$o, $o⟫ ↔ $o ε $l) ∧ ∃ S : M.den (ℬ).ty, (∀ u v : M.den .ind, S⟪u, v⟫ ↔ ($R⟪u, v⟫ ↔ $o ε $l)) ∧ In ℬ $ζ S)
theorem sm_piece (g : Good M) (o : M.den .ind) (k l : M.den (𝒞).ty) : ∃ φ : M.den (Arg.cls (.cls ℬ)).ty, ∀ ζ : M.den (Arg.cls ℬ).ty, In (.cls ℬ) φ ζ ↔
    ∃ T : M.den (Arg.rel 𝒞 ℬ).ty, ((one_one% T) ∧ ∀ a : M.den (𝒞).ty, (cls_in% o k ζ a) ↔ ∃ R, Ho 𝒞 ℬ T a R) ∧ ∀ R : M.den (ℬ).ty, (rel_in% o l ζ R) ↔ ∃ a, Ho 𝒞 ℬ T a R :=
  tab% (.cls (.cls ℬ)) fun ζ => ∃ T : M.den (Arg.rel 𝒞 ℬ).ty, ((one_one% T) ∧ ∀ a : M.den (𝒞).ty, (cls_in% o k ζ a) ↔ ∃ R, Ho 𝒞 ℬ T a R) ∧ ∀ R : M.den (ℬ).ty, (rel_in% o l ζ R) ↔ ∃ a, Ho 𝒞 ℬ T a R
/-- the condition of ✱73·02, that T correlates κ with lam -/
macro "corr% " T:ident κ:ident lam:ident : term => `(((one_one% $T) ∧ ∀ a : M.den (𝒞).ty, In 𝒞 $κ a ↔ ∃ R, Ho 𝒞 ℬ $T a R) ∧ ∀ R : M.den (ℬ).ty, In ℬ $lam R ↔ ∃ a, Ho 𝒞 ℬ $T a R)
section
variable (g : Good M) (o : M.den .ind) (T : M.den (Arg.rel 𝒞 ℬ).ty) (k l : M.den (𝒞).ty) (ζ : M.den (Arg.cls ℬ).ty)
  (hζ : ∀ S, In ℬ ζ S ↔ ∃ (a : M.den (𝒞).ty) (R : M.den (ℬ).ty), Ho 𝒞 ℬ T a R ∧ ((o ε a) ↔ o ε k) ∧ (R⟪o, o⟫ ↔ o ε l) ∧ ((∀ u v : M.den .ind, S⟪u, v⟫ ↔ (u ε a ↔ ¬ o ε k)) ∨ ∀ u v : M.den .ind, S⟪u, v⟫ ↔ (R⟪u, v⟫ ↔ o ε l)))
include g hζ
theorem cls_piece (a : M.den (𝒞).ty) : (cls_in% o k ζ a) ↔ ∃ R : M.den (ℬ).ty, Ho 𝒞 ℬ T a R ∧ ((o ε a) ↔ o ε k) ∧ (R⟪o, o⟫ ↔ o ε l) := by
  constructor
  · intro ⟨ba, S, hS, m⟩
    obtain ⟨a', R, p, ba', br, h | h⟩ := (hζ S).1 m
    · have e : Same 𝒞 a' a := fun u => by have h := h u o; have hS := hS u o; change u ε a' ↔ u ε a; grind
      exact ⟨R, (ho_l g (k := 𝒞) (l := ℬ) trivial T R e).1 p, ba, br⟩
    · have h := h o o; have hS := hS o o; grind
  · intro ⟨R, p, ba, br⟩
    obtain ⟨S, hS⟩ := tab% ℬ fun u _ => (u ε a ↔ ¬ o ε k)
    exact ⟨ba, S, hS, (hζ S).2 ⟨a, R, p, ba, br, .inl hS⟩⟩
theorem rel_piece (R : M.den (ℬ).ty) : (rel_in% o l ζ R) ↔ ∃ a : M.den (𝒞).ty, Ho 𝒞 ℬ T a R ∧ ((o ε a) ↔ o ε k) ∧ (R⟪o, o⟫ ↔ o ε l) := by
  constructor
  · intro ⟨br, S, hS, m⟩
    obtain ⟨a, R', p, ba, br', h | h⟩ := (hζ S).1 m
    · have h := h o o; have hS := hS o o; grind
    · have e : Same ℬ R' R := fun u v => by have h := h u v; have hS := hS u v; change R'⟪u, v⟫ ↔ R⟪u, v⟫; grind
      exact ⟨a, (ho_r g (k := 𝒞) (l := ℬ) trivial T a e).1 p, ba, br⟩
  · intro ⟨a, p, ba, br⟩
    obtain ⟨S, hS⟩ := tab% ℬ fun u v => (R⟪u, v⟫ ↔ o ε l)
    exact ⟨br, S, hS, (hζ S).2 ⟨a, R, p, ba, br, .inr hS⟩⟩
theorem piece (h1 : one_one% T) : ∃ T : M.den (Arg.rel 𝒞 ℬ).ty, ((one_one% T) ∧ ∀ a : M.den (𝒞).ty, (cls_in% o k ζ a) ↔ ∃ R, Ho 𝒞 ℬ T a R) ∧ ∀ R : M.den (ℬ).ty, (rel_in% o l ζ R) ↔ ∃ a, Ho 𝒞 ℬ T a R := by
  obtain ⟨T', h⟩ := tab% (.rel 𝒞 ℬ) fun a R => Ho 𝒞 ℬ T a R ∧ ((o ε a) ↔ o ε k) ∧ (R⟪o, o⟫ ↔ o ε l)
  exact ⟨T', ⟨⟨fun z x y p q => h1.1 z x y ((h x z).1 p).1 ((h y z).1 q).1, fun z x y p q => h1.2 z x y ((h z x).1 p).1 ((h z y).1 q).1⟩,
    fun a => (cls_piece g o T k l ζ hζ a).trans (exists_congr fun R => (h a R).symm)⟩, fun R => (rel_piece g o T k l ζ hζ R).trans (exists_congr fun a => (h a R).symm)⟩
end
/-- Similarity between classes of classes and classes of relations is given. -/
theorem sm_low (g : Good M) : ∃ s : M.den (Arg.rel (.cls 𝒞) (.cls ℬ)).ty, ∀ (κ : M.den (Arg.cls 𝒞).ty) (lam : M.den (Arg.cls ℬ).ty), Ho (.cls 𝒞) (.cls ℬ) s κ lam ↔ ∃ T : M.den (Arg.rel 𝒞 ℬ).ty, corr% T κ lam := by
  by_cases hU : ∃ _ : M.den .ind, True
  · obtain ⟨o, _⟩ := hU
    obtain ⟨N, hN⟩ := class% fun _ => False
    obtain ⟨W, hW⟩ := class% fun _ => True
    have zk := fun (T : M.den (Arg.rel 𝒞 ℬ).ty) (k l : M.den (𝒞).ty) => tab% (.cls ℬ) fun S => ∃ (a : M.den (𝒞).ty) (R : M.den (ℬ).ty), Ho 𝒞 ℬ T a R ∧ ((o ε a) ↔ o ε k) ∧ (R⟪o, o⟫ ↔ o ε l) ∧ ((∀ u v : M.den .ind, S⟪u, v⟫ ↔ (u ε a ↔ ¬ o ε k)) ∨ ∀ u v : M.den .ind, S⟪u, v⟫ ↔ (R⟪u, v⟫ ↔ o ε l))
    obtain ⟨φ1, h1⟩ := sm_piece g o N N
    obtain ⟨φ2, h2⟩ := sm_piece g o N W
    obtain ⟨φ3, h3⟩ := sm_piece g o W N
    obtain ⟨φ4, h4⟩ := sm_piece g o W W
    obtain ⟨s, hs⟩ := tab% (.rel (.cls 𝒞) (.cls ℬ)) fun κ lam => ∃ ζ1 ζ2 ζ3 ζ4 : M.den (Arg.cls ℬ).ty, (In (.cls ℬ) φ1 ζ1 ∧ In (.cls ℬ) φ2 ζ2 ∧ In (.cls ℬ) φ3 ζ3 ∧ In (.cls ℬ) φ4 ζ4) ∧
      (∀ a : M.den (𝒞).ty, In 𝒞 κ a ↔ (cls_in% o N ζ1 a) ∨ (cls_in% o N ζ2 a) ∨ (cls_in% o W ζ3 a) ∨ cls_in% o W ζ4 a) ∧
      (∀ R : M.den (ℬ).ty, In ℬ lam R ↔ (rel_in% o N ζ1 R) ∨ (rel_in% o W ζ2 R) ∨ (rel_in% o N ζ3 R) ∨ rel_in% o W ζ4 R) ∧
      (∀ a : M.den (𝒞).ty, ¬ ((cls_in% o N ζ1 a) ∧ cls_in% o N ζ2 a) ∧ ¬ ((cls_in% o W ζ3 a) ∧ cls_in% o W ζ4 a)) ∧
      ∀ R : M.den (ℬ).ty, ¬ ((rel_in% o N ζ1 R) ∧ rel_in% o N ζ3 R) ∧ ¬ ((rel_in% o W ζ2 R) ∧ rel_in% o W ζ4 R)
    have n := (hN o).1
    have w := (hW o).2 trivial
    refine ⟨s, fun κ lam => (hs κ lam).trans ⟨?_, ?_⟩⟩
    · intro ⟨ζ1, ζ2, ζ3, ζ4, ⟨m1, m2, m3, m4⟩, hk, hl, da, dr⟩
      obtain ⟨T1, ⟨⟨f1, g1⟩, a1⟩, r1⟩ := (h1 ζ1).1 m1
      obtain ⟨T2, ⟨⟨f2, g2⟩, a2⟩, r2⟩ := (h2 ζ2).1 m2
      obtain ⟨T3, ⟨⟨f3, g3⟩, a3⟩, r3⟩ := (h3 ζ3).1 m3
      obtain ⟨T4, ⟨⟨f4, g4⟩, a4⟩, r4⟩ := (h4 ζ4).1 m4
      obtain ⟨T, hT⟩ := tab% (.rel 𝒞 ℬ) fun a R => Ho 𝒞 ℬ T1 a R ∨ Ho 𝒞 ℬ T2 a R ∨ Ho 𝒞 ℬ T3 a R ∨ Ho 𝒞 ℬ T4 a R
      have A1 := fun a R p => (a1 a).2 ⟨R, p⟩
      have A2 := fun a R p => (a2 a).2 ⟨R, p⟩
      have A3 := fun a R p => (a3 a).2 ⟨R, p⟩
      have A4 := fun a R p => (a4 a).2 ⟨R, p⟩
      have R1 := fun R a p => (r1 R).2 ⟨a, p⟩
      have R2 := fun R a p => (r2 R).2 ⟨a, p⟩
      have R3 := fun R a p => (r3 R).2 ⟨a, p⟩
      have R4 := fun R a p => (r4 R).2 ⟨a, p⟩
      refine ⟨T, ⟨⟨fun z x y p q => ?_, fun z x y p q => ?_⟩, fun a => ?_⟩, fun R => ?_⟩
      · rcases (hT x z).1 p with p | p | p | p <;> rcases (hT y z).1 q with q | q | q | q
        · exact f1 z x y p q
        · exact (n ((R1 z x p).1.1 ((R2 z y q).1.2 w))).elim
        · exact ((dr z).1 ⟨R1 z x p, R3 z y q⟩).elim
        · exact (n ((R1 z x p).1.1 ((R4 z y q).1.2 w))).elim
        · exact (n ((R1 z y q).1.1 ((R2 z x p).1.2 w))).elim
        · exact f2 z x y p q
        · exact (n ((R3 z y q).1.1 ((R2 z x p).1.2 w))).elim
        · exact ((dr z).2 ⟨R2 z x p, R4 z y q⟩).elim
        · exact ((dr z).1 ⟨R1 z y q, R3 z x p⟩).elim
        · exact (n ((R3 z x p).1.1 ((R2 z y q).1.2 w))).elim
        · exact f3 z x y p q
        · exact (n ((R3 z x p).1.1 ((R4 z y q).1.2 w))).elim
        · exact (n ((R1 z y q).1.1 ((R4 z x p).1.2 w))).elim
        · exact ((dr z).2 ⟨R2 z y q, R4 z x p⟩).elim
        · exact (n ((R3 z y q).1.1 ((R4 z x p).1.2 w))).elim
        · exact f4 z x y p q
      · rcases (hT z x).1 p with p | p | p | p <;> rcases (hT z y).1 q with q | q | q | q
        · exact g1 z x y p q
        · exact ((da z).1 ⟨A1 z x p, A2 z y q⟩).elim
        · exact (n ((A1 z x p).1.1 ((A3 z y q).1.2 w))).elim
        · exact (n ((A1 z x p).1.1 ((A4 z y q).1.2 w))).elim
        · exact ((da z).1 ⟨A1 z y q, A2 z x p⟩).elim
        · exact g2 z x y p q
        · exact (n ((A2 z x p).1.1 ((A3 z y q).1.2 w))).elim
        · exact (n ((A2 z x p).1.1 ((A4 z y q).1.2 w))).elim
        · exact (n ((A1 z y q).1.1 ((A3 z x p).1.2 w))).elim
        · exact (n ((A2 z y q).1.1 ((A3 z x p).1.2 w))).elim
        · exact g3 z x y p q
        · exact ((da z).2 ⟨A3 z x p, A4 z y q⟩).elim
        · exact (n ((A1 z y q).1.1 ((A4 z x p).1.2 w))).elim
        · exact (n ((A2 z y q).1.1 ((A4 z x p).1.2 w))).elim
        · exact ((da z).2 ⟨A3 z y q, A4 z x p⟩).elim
        · exact g4 z x y p q
      · refine (hk a).trans ⟨fun h => ?_, fun ⟨R, p⟩ => ((hT a R).1 p).imp (A1 a R) (.imp (A2 a R) (.imp (A3 a R) (A4 a R)))⟩
        rcases h with h | h | h | h
        · have ⟨R, p⟩ := (a1 a).1 h; exact ⟨R, (hT a R).2 (.inl p)⟩
        · have ⟨R, p⟩ := (a2 a).1 h; exact ⟨R, (hT a R).2 (.inr (.inl p))⟩
        · have ⟨R, p⟩ := (a3 a).1 h; exact ⟨R, (hT a R).2 (.inr (.inr (.inl p)))⟩
        · have ⟨R, p⟩ := (a4 a).1 h; exact ⟨R, (hT a R).2 (.inr (.inr (.inr p)))⟩
      · refine (hl R).trans ⟨fun h => ?_, fun ⟨a, p⟩ => ((hT a R).1 p).imp (R1 R a) (.imp (R2 R a) (.imp (R3 R a) (R4 R a)))⟩
        rcases h with h | h | h | h
        · have ⟨a, p⟩ := (r1 R).1 h; exact ⟨a, (hT a R).2 (.inl p)⟩
        · have ⟨a, p⟩ := (r2 R).1 h; exact ⟨a, (hT a R).2 (.inr (.inl p))⟩
        · have ⟨a, p⟩ := (r3 R).1 h; exact ⟨a, (hT a R).2 (.inr (.inr (.inl p)))⟩
        · have ⟨a, p⟩ := (r4 R).1 h; exact ⟨a, (hT a R).2 (.inr (.inr (.inr p)))⟩
    · intro ⟨T, ⟨one, hk⟩, hl⟩
      obtain ⟨ζ1, z1⟩ := zk T N N
      obtain ⟨ζ2, z2⟩ := zk T N W
      obtain ⟨ζ3, z3⟩ := zk T W N
      obtain ⟨ζ4, z4⟩ := zk T W W
      have c1 := cls_piece g o T N N ζ1 z1
      have c2 := cls_piece g o T N W ζ2 z2
      have c3 := cls_piece g o T W N ζ3 z3
      have c4 := cls_piece g o T W W ζ4 z4
      have r1 := rel_piece g o T N N ζ1 z1
      have r2 := rel_piece g o T N W ζ2 z2
      have r3 := rel_piece g o T W N ζ3 z3
      have r4 := rel_piece g o T W W ζ4 z4
      refine ⟨ζ1, ζ2, ζ3, ζ4, ⟨(h1 ζ1).2 (piece g o T N N ζ1 z1 one), (h2 ζ2).2 (piece g o T N W ζ2 z2 one), (h3 ζ3).2 (piece g o T W N ζ3 z3 one), (h4 ζ4).2 (piece g o T W W ζ4 z4 one)⟩, fun a => ?_, fun R => ?_, fun a => ⟨fun ⟨p, q⟩ => ?_, fun ⟨p, q⟩ => ?_⟩, fun R => ⟨fun ⟨p, q⟩ => ?_, fun ⟨p, q⟩ => ?_⟩⟩
      · refine (hk a).trans ⟨fun ⟨R, p⟩ => ?_, fun h => ?_⟩
        · by_cases ba : o ε a <;> by_cases br : R⟪o, o⟫
          · exact .inr (.inr (.inr ((c4 a).2 ⟨R, p, ⟨fun _ => w, fun _ => ba⟩, fun _ => w, fun _ => br⟩)))
          · exact .inr (.inr (.inl ((c3 a).2 ⟨R, p, ⟨fun _ => w, fun _ => ba⟩, fun h => (br h).elim, fun h => (n h).elim⟩)))
          · exact .inr (.inl ((c2 a).2 ⟨R, p, ⟨fun h => (ba h).elim, fun h => (n h).elim⟩, fun _ => w, fun _ => br⟩))
          · exact .inl ((c1 a).2 ⟨R, p, ⟨fun h => (ba h).elim, fun h => (n h).elim⟩, fun h => (br h).elim, fun h => (n h).elim⟩)
        · rcases h with h | h | h | h
          · have ⟨R, p, _⟩ := (c1 a).1 h; exact ⟨R, p⟩
          · have ⟨R, p, _⟩ := (c2 a).1 h; exact ⟨R, p⟩
          · have ⟨R, p, _⟩ := (c3 a).1 h; exact ⟨R, p⟩
          · have ⟨R, p, _⟩ := (c4 a).1 h; exact ⟨R, p⟩
      · refine (hl R).trans ⟨fun ⟨a, p⟩ => ?_, fun h => ?_⟩
        · by_cases ba : o ε a <;> by_cases br : R⟪o, o⟫
          · exact .inr (.inr (.inr ((r4 R).2 ⟨a, p, ⟨fun _ => w, fun _ => ba⟩, fun _ => w, fun _ => br⟩)))
          · exact .inr (.inr (.inl ((r3 R).2 ⟨a, p, ⟨fun _ => w, fun _ => ba⟩, fun h => (br h).elim, fun h => (n h).elim⟩)))
          · exact .inr (.inl ((r2 R).2 ⟨a, p, ⟨fun h => (ba h).elim, fun h => (n h).elim⟩, fun _ => w, fun _ => br⟩))
          · exact .inl ((r1 R).2 ⟨a, p, ⟨fun h => (ba h).elim, fun h => (n h).elim⟩, fun h => (br h).elim, fun h => (n h).elim⟩)
        · rcases h with h | h | h | h
          · have ⟨a, p, _⟩ := (r1 R).1 h; exact ⟨a, p⟩
          · have ⟨a, p, _⟩ := (r2 R).1 h; exact ⟨a, p⟩
          · have ⟨a, p, _⟩ := (r3 R).1 h; exact ⟨a, p⟩
          · have ⟨a, p, _⟩ := (r4 R).1 h; exact ⟨a, p⟩
      · have ⟨R, i, _, b⟩ := (c1 a).1 p; have ⟨R', j, _, b'⟩ := (c2 a).1 q; exact n (b.1 ((one.2 a R R' i j o o).2 (b'.2 w)))
      · have ⟨R, i, _, b⟩ := (c3 a).1 p; have ⟨R', j, _, b'⟩ := (c4 a).1 q; exact n (b.1 ((one.2 a R R' i j o o).2 (b'.2 w)))
      · have ⟨a, i, b, _⟩ := (r1 R).1 p; have ⟨a', j, b', _⟩ := (r3 R).1 q; exact n (b.1 ((one.1 R a a' i j o).2 (b'.2 w)))
      · have ⟨a, i, b, _⟩ := (r2 R).1 p; have ⟨a', j, b', _⟩ := (r4 R).1 q; exact n (b.1 ((one.1 R a a' i j o).2 (b'.2 w)))
  · obtain ⟨s, hs⟩ := tab% (.rel (.cls 𝒞) (.cls ℬ)) fun κ lam => ((∃ a : M.den (𝒞).ty, In 𝒞 κ a) ↔ ∃ R : M.den (ℬ).ty, In ℬ lam R)
    refine ⟨s, fun κ lam => (hs κ lam).trans ⟨fun h => ?_, fun ⟨T, ⟨_, hk⟩, hl⟩ => ⟨fun ⟨a, m⟩ => have ⟨R, p⟩ := (hk a).1 m; ⟨R, (hl R).2 ⟨a, p⟩⟩, fun ⟨R, m⟩ => have ⟨a, p⟩ := (hl R).1 m; ⟨a, (hk a).2 ⟨R, p⟩⟩⟩⟩⟩
    obtain ⟨T, hT⟩ := tab% (.rel 𝒞 ℬ) fun a R => In 𝒞 κ a ∧ In ℬ lam R
    exact ⟨T, ⟨⟨fun _ _ _ _ _ u => (hU ⟨u, trivial⟩).elim, fun _ _ _ _ _ u => (hU ⟨u, trivial⟩).elim⟩, fun a => ⟨fun m => have ⟨R, m'⟩ := h.1 ⟨a, m⟩; ⟨R, (hT a R).2 ⟨m, m'⟩⟩, fun ⟨R, p⟩ => ((hT a R).1 p).1⟩⟩,
      fun R => ⟨fun m => have ⟨a, m'⟩ := h.2 ⟨R, m⟩; ⟨a, (hT a R).2 ⟨m', m⟩⟩, fun ⟨a, p⟩ => ((hT a R).1 p).2⟩⟩
end Sem
end WithoutRed
end PM
