import PM.WithoutRed.AppendixB.Deduction
/-!
  Extensionality in Landini's form gives the axiom of reducibility, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean.

  The theorem is ascribed to Hazen and Davoren (2000), and Linsky gives their argument (2011, p. 167), in a form near to Landini's own of
  2007. Let P hold of φ! if some predicative ψ! has the values of φ!, and let Q hold of every φ!. P and Q agree for all predicative
  φ!, so by the principle they agree for a function χ of any order; Q holds of χ, so P does, and that is ✱12·1.

  `red1_of_ext`, `red2_of_ext`: ✱12·1 and ✱12·11, for arguments of every type. "Predicative" is of the first order here, since in this grammar
  the order of a function does not depend on the orders of its arguments. What the proof uses:
  - that one function takes arguments of two orders, φ! and χ;
  - comprehension for apparent variables of lower order, and for arguments of one order at a time (`ComprOne`). It is not needed that the
    function P that comprehension gives has its defining values at arguments of both orders at once: the principle carries them over;
  - the principle twice: once for functions of the arguments x, and once for functions of functions, P and Q.
  Of the principle only cases with ψ(P) an application of P are used.

  `ind_of_extFirst`: for induction much less is enough. `ExtFirst` is the principle for functions P, Q of the first order alone, whose
  apparent variables are individuals: if they agree for every predicative function of individuals, then they agree for those of every
  order. With it, induction by R∗₁ holds for properties of every order: "if φ! is hereditary and holds of x, it holds of y" is of the
  first order as a function of φ!. Whether `ExtFirst` gives ✱12·1 is not settled here.

  `red_of_uncounted`: if λx . G(χ, x) counted as a function of the first order for every G of the first order, whatever the order of the given
  χ, ✱12·1 would follow at once. So a system of this grammar without the axiom has to count the orders of the given variables that
  stand as arguments, and `Compr` does.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {A : BF V → Prop}

/-- "Some predicative function has the values of φ, for the arguments of order o." -/
abbrev Pred1 {a : STy} (o : Ord a) (φ : Any V (.fn1 a)) : BF V :=
  ex fun ψ : V (.fn1 a) 0 => .all fun x : V a o => iff (ap1 φ ⟨o, x⟩) (.app1 ψ x)
abbrev Pred2 {a b : STy} (o : Ord a) (u : Ord b) (φ : Any V (.fn2 a b)) : BF V :=
  ex fun ψ : V (.fn2 a b) 0 => .all fun x : V a o => .all fun y : V b u => iff (ap2 φ ⟨o, x⟩ ⟨u, y⟩) (.app2 ψ x y)
theorem wr_pred1 {a : STy} (o : Ord a) {M : Nat} (h : lev o + 1 < M) : Wr M fun v : Env V [.fn1 a] => Pred1 o v.1 :=
  .ex (a := .fn1 a) 0 (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) h)
    (.all o (Nat.lt_of_succ_lt h) ((Wr.app1 (.s (.s .z)) .z).iff (Wr.app1 (.s .z) .z)))
theorem wr_pred2 {a b : STy} (o : Ord a) (u : Ord b) {M : Nat} (h : lev o + lev u + 1 < M) :
    Wr M fun v : Env V [.fn2 a b] => Pred2 o u v.1 :=
  have h1 := Nat.lt_of_succ_lt h
  .ex (a := .fn2 a b) 0 (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) h)
    (.all o (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1) (.all u (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h1)
      ((Wr.app2 (.s (.s (.s .z))) (.s .z) .z).iff (Wr.app2 (.s (.s .z)) (.s .z) .z))))

/-- The step from predicative arguments to one of any order: P has the values of D and Q holds of everything, both for arguments of the
    order of χ. Each φ! has the values of a φ' of that order, for which D holds. -/
theorem carry {t : STy} (up : Nat → Ord t) (hE : ∀ {p}, ExtLandini p → BThm A p) (D : Any V t → BF V) {K n : Nat} (χ : V t (up n))
    (P Q : V (.fn1 t) K) (hP : BThm A (.all fun x : V t (up n) => iff (D ⟨up n, x⟩) (.app1 P x)))
    (hQ : BThm A (.all fun x : V t (up n) => iff (imp (D ⟨up n, x⟩) (D ⟨up n, x⟩)) (.app1 Q x)))
    (h0 : ∀ φ : V t (up 0), BThm A (ex fun φ' : V t (up n) => and (D ⟨_, φ'⟩)
      (.all fun F : V (.fn1 t) K => imp (.app1 F φ') (.app1 F φ)))) : BThm A (D ⟨_, χ⟩) :=
  have agree : BThm A (.all fun φ : V t (up 0) => iff (.app1 Q φ) (.app1 P φ)) := .gen fun φ =>
    iffI (wk (exE (h0 φ) fun φ' => .mp (iffL (allE (wk hP) φ') (andL hyp)) (allE (φ := fun F : V (.fn1 t) K => imp (.app1 F φ') (.app1 F φ)) (andR hyp) P)))
      (wk (exE (h0 φ) fun φ' => .mp (iffL (allE (wk hQ) φ') (impI hyp)) (allE (φ := fun F : V (.fn1 t) K => imp (.app1 F φ') (.app1 F φ)) (andR hyp) Q)))
  have e : BThm A (imp (.app1 Q χ) (.app1 P χ)) := .mp agree
    (hE (.one (up 0) Q P (Γ := [t]) (M := 0) (fun v => ap1 v.1 v.2.1) (⟨up n, χ⟩, ()) (.app1 .z (.s .z))))
  iffR (allE hP χ) (.mp (iffL (allE hQ χ) (impI hyp)) e)
/-- The argument, for functions φ of a type t: if D is written out and each φ! has the values of a φ' of the order of χ for which D
    holds, then D holds of χ. -/
theorem collapse {t : STy} (up : Nat → Ord t) (hC : ∀ {p}, ComprOne p → A p) (hE : ∀ {p}, ExtLandini p → A p)
    (D : Any V t → BF V) (K : Nat) (hD : Wr (K + 1) fun v : Env V [t] => D v.1) (n : Nat) (χ : V t (up n))
    (h0 : ∀ φ : V t (up 0), BThm A (ex fun φ' : V t (up n) => and (D ⟨_, φ'⟩)
      (.all fun F : V (.fn1 t) K => imp (.app1 F φ') (.app1 F φ)))) : BThm A (D ⟨_, χ⟩) :=
  exE (.ax (hC (.one K (fun v : Env V [t] => D v.1) () (up n) hD trivial))) fun P =>
  exE (wk (.ax (hC (.one K (fun v : Env V [t] => imp (D v.1) (D v.1)) () (up n) (hD.imp hD) trivial)))) fun Q =>
  carry up (fun h => wk (wk (.ax (hE h)))) D χ P Q (wk hyp) hyp fun φ => wk (wk (h0 φ))

/-- ✱12·1 for a function χ of any order n + 1, at arguments of any one type and order: with extensionality in Landini's form some
    predicative function has its values. A theorem of this system. -/
theorem red1_of_ext (hC : ∀ {p}, ComprOne p → A p) (hE : ∀ {p}, ExtLandini p → A p) {a : STy} (o : Ord a) {n : Nat}
    (χ : V (.fn1 a) n) : BThm A (ex fun ψ : V (.fn1 a) 0 => .all fun x : V a o => iff (.app1 χ x) (.app1 ψ x)) :=
  collapse (t := .fn1 a) id hC hE (Pred1 o) (lev o + 1) (wr_pred1 o (Nat.lt_succ_self _)) n χ fun φ =>
    exE (.ax (hC (.one n (Γ := [.fn1 a]) (fun v => ap1 v.2.1 v.1) (⟨0, φ⟩, ()) o (.app1 (.s .z) .z)
      ⟨Nat.succ_le_succ (Nat.zero_le _), trivial⟩))) fun φ' =>
    exI φ' (andI (exI φ (.gen fun x => iffSymm (allE hyp x))) (.gen fun F =>
      .mp (.gen fun x => iffSymm (allE hyp x)) (wk (.ax (hE (.one o φ' φ (Γ := [.fn1 (.fn1 a)]) (M := 0) (fun v => ap1 v.2.1 v.1)
        (⟨_, F⟩, ()) (.app1 (.s .z) .z)))))))
/-- ✱12·11 likewise, for a function of two arguments. A theorem of this system. -/
theorem red2_of_ext (hC : ∀ {p}, ComprOne p → A p) (hE : ∀ {p}, ExtLandini p → A p) {a b : STy} (o : Ord a) (u : Ord b) {n : Nat}
    (χ : V (.fn2 a b) n) :
    BThm A (ex fun ψ : V (.fn2 a b) 0 => .all fun x : V a o => .all fun y : V b u => iff (.app2 χ x y) (.app2 ψ x y)) :=
  collapse (t := .fn2 a b) id hC hE (Pred2 o u) (lev o + lev u + 1) (wr_pred2 o u (Nat.lt_succ_self _)) n χ fun φ =>
    exE (.ax (hC (.two n (Γ := [.fn2 a b]) (fun v => ap2 v.2.2.1 v.1 v.2.1) (⟨0, φ⟩, ()) o u (.app2 (.s (.s .z)) .z (.s .z))
      ⟨Nat.succ_le_succ (Nat.zero_le _), trivial⟩))) fun φ' =>
    exI φ' (andI (exI φ (.gen fun x => .gen fun y => iffSymm (all2E hyp x y))) (.gen fun F =>
      .mp (.gen fun x => .gen fun y => iffSymm (all2E hyp x y)) (wk (.ax (hE (.two o u φ' φ (Γ := [.fn1 (.fn2 a b)]) (M := 0)
        (fun v => ap1 v.2.1 v.1) (⟨_, F⟩, ()) (.app1 (.s .z) .z)))))))
/-- ✱12·1 for every formula written out, whatever the orders of its variables. A theorem of this system. -/
theorem red1_written (hC : ∀ {p}, ComprOne p → A p) (hE : ∀ {p}, ExtLandini p → A p) {a : STy} (o : Ord a) {M : Nat} {Γ : List STy}
    {φ : Env V (a :: Γ) → BF V} (h : Wr M φ) (v : Env V Γ) :
    BThm A (ex fun ψ : V (.fn1 a) 0 => .all fun x : V a o => iff (φ (⟨o, x⟩, v)) (.app1 ψ x)) :=
  exE (.ax (hC (.one (M + v.top) φ v o (h.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
    (Env.le_mono (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) v.le_top)))) fun χ =>
  exE (wk (red1_of_ext hC hE o χ)) fun ψ => exI ψ (.gen fun x => iffTrans (allE (wk hyp) x) (allE hyp x))

/-- A function χ of any order is λx . G(χ, x) for a G of the first order, `G(φ, x) . ≡ . φx`. So if G(χ, x) always has a predicative
    equivalent as a function of x, ✱12·1 is a theorem. -/
theorem red_of_uncounted (hC : ∀ {p}, Compr 0 p → A p) {a : STy} (o : Ord a) {n : Nat} (χ : V (.fn1 a) n)
    (h : ∀ G : V (.fn2 (.fn1 a) a) 0, BThm A (ex fun ψ : V (.fn1 a) 0 => .all fun x : V a o => iff (.app2 G χ x) (.app1 ψ x))) :
    BThm A (ex fun ψ : V (.fn1 a) 0 => .all fun x : V a o => iff (.app1 χ x) (.app1 ψ x)) :=
  exE (.ax (hC (.two 0 (a := .fn1 a) (Γ := []) (fun v => ap1 v.1 v.2.1) () n [] o [] (.app1 .z (.s .z)) trivial))) fun G =>
  exE (wk (h G)) fun ψ => exI ψ (.gen fun x => iffTrans (all2E (wk hyp) χ x) (allE hyp x))
end AppendixB
end PM
