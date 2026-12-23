import PM.WithoutRed.AppendixB.Extensionality
/-!
  R∗ and the inductive classes of Appendix B, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean, and what is a theorem there.

  - `anc_step`, `anc_same`, `anc_mono`: xR∗ₘy (✱89·01) gives induction for the properties of its own order, and a higher order reaches
    no more.
  - `p89_12`: ✱89·12, "ρ ∈ Cls induct₃ . ⊃ . (∃μ₂) . ρ = μ₂" (1925, p. 653), with "has the same members" for "=". ρ is a class of
    any order, as the grammar allows, and for 3 any higher order may stand. The proof is Russell's of the manuscript that Linsky prints
    (p. 162): the null class is given by a function of the second order, and so is η ∪ ι‘y if η is; hence "(∃μ₂) . ρ = μ₂" is an inductive
    property, and it is of the third order. Extensionality is not used. Hazen names the
    general form of ✱89·12 as an example of what this grammar proves and the older one does not (message to the FOM list, 2004).
  - `InferA`: `(α) . fα . ⊃ . fβ` for α of the first order, β of any and f of the first order, the implication (A) of p. xl, which the
    Introduction says one cannot assume of a hypothesis. It is the same as extensionality for functions of functions of the first
    order (`inferA_of_extFirst`, `extFirst_of_inferA`), so `ExtLandini` has it. With it induction by R∗₁ holds for properties of every order
    (`ind_of_inferA`), and so do ✱89·29, ✱89·33 and ✱89·34 (`p89_34_of_inferA`).
  - `idn_functions`: ✱13·101 holds for functions of individuals and formulas of every order. For functions of functions it would bring
    back (A) (`extFirst_of_idnFunctions`).
  - `p_kappa_mem`: `p‘κ ∈ κ`, the example of p. xl.

  R is a relation of the first order between individuals, and k in a name stands for the order k + 1, as in PM/WithoutRed/Induction/.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {A : BF V → Prop}

/-! ## R∗ with classes of one order -/
/-- Induction from x to y for the property ψ: if ψ passes from z to w whenever zRw, and holds of x, it holds of y. -/
abbrev Closed (R : V (.fn2 .ind .ind) 0) (ψ : V .ind () → BF V) : BF V :=
  .all fun z : V .ind () => .all fun w : V .ind () => imp (and (ψ z) (.app2 R z w)) (ψ w)
abbrev Here (R : V (.fn2 .ind .ind) 0) (ψ : V .ind () → BF V) (x y : V .ind ()) : BF V := imp (and (Closed R ψ) (ψ x)) (ψ y)
/-- x ∈ C‘R, written out (✱33·132). -/
abbrev fld (R : V (.fn2 .ind .ind) 0) (x : V .ind ()) : BF V := ex fun u : V .ind () => .or (.app2 R x u) (.app2 R u x)
/-- xR∗ₘy with classes of the order m = k + 1 (✱89·01, 1925, p. 650). -/
abbrev anc (k : Nat) (R : V (.fn2 .ind .ind) 0) (x y : V .ind ()) : BF V :=
  and (fld R x) (.all fun μ : V (.fn1 .ind) k => Here R (fun z => .app1 μ z) x y)
/-- R ∈ 1 → Cls and R ∈ Cls → 1 (✱71·17, ✱71·171). -/
abbrev oneMany (R : V (.fn2 .ind .ind) 0) : BF V := .all fun x : V .ind () => .all fun y : V .ind () => .all fun z : V .ind () =>
  imp (and (.app2 R x z) (.app2 R y z)) (ident x y)
abbrev manyOne (R : V (.fn2 .ind .ind) 0) : BF V := .all fun x : V .ind () => .all fun y : V .ind () => .all fun z : V .ind () =>
  imp (and (.app2 R x y) (.app2 R x z)) (ident y z)
/-- The converse induction, from x down to y, as ✱89·34 has it: `yR∗x . x ∈ λ . R“λ ⊂ λ . ⊃ . y ∈ λ`. -/
abbrev Down (k : Nat) (R : V (.fn2 .ind .ind) 0) (ψ : V .ind () → BF V) (y x : V .ind ()) : BF V :=
  imp (and (anc k R y x) (and (ψ x) (.all fun z : V .ind () => .all fun w : V .ind () => imp (and (ψ w) (.app2 R z w)) (ψ z)))) (ψ y)
/-- ✱89·34 (1925, p. 658), λ of the order i + 1, and k + 1 for Russell's 5; all variables are bound. -/
abbrev p89_34 (k i : Nat) : BF V := .all fun R : V (.fn2 .ind .ind) 0 => .all fun μ : V (.fn1 .ind) i => .all fun y : V .ind () =>
  .all fun x : V .ind () => Down k R (fun z => .app1 μ z) y x
/-- ✱89·29 and ✱89·33 (pp. 657, 658), k + 1 for Russell's 3 and 5, with "reaches the same terms" for the equation of relations. -/
abbrev p89_29 (k m : Nat) : BF V := .all fun R : V (.fn2 .ind .ind) 0 => imp (.or (oneMany R) (manyOne R))
  (.all fun x : V .ind () => .all fun y : V .ind () => iff (anc (k + m) R x y) (anc k R x y))
abbrev p89_33 (k m : Nat) : BF V := .all fun R : V (.fn2 .ind .ind) 0 =>
  .all fun x : V .ind () => .all fun y : V .ind () => iff (anc (k + m) R x y) (anc k R x y)

variable {R : V (.fn2 .ind .ind) 0} {x y z : V .ind ()}
theorem anc_same {k : Nat} (h : BThm A (anc k R x y)) (μ : V (.fn1 .ind) k) : BThm A (Here R (fun z => .app1 μ z) x y) := allE (andR h) μ
theorem closedE {ψ : V .ind () → BF V} (h : BThm A (Closed R ψ)) {z w : V .ind ()} (k : BThm A (ψ z)) (l : BThm A (.app2 R z w)) :
    BThm A (ψ w) := .mp (andI k l) (all2E (φ := fun z w => imp (and (ψ z) (.app2 R z w)) (ψ w)) h z w)
/-- One step more. A theorem of every system of the kind `BThm A`: it uses no rule beyond ✱1 and ✱10. -/
theorem anc_step {k : Nat} (h : BThm A (anc k R x y)) (hz : BThm A (.app2 R y z)) : BThm A (anc k R x z) :=
  andI (andL h) (.gen fun μ => impI (closedE (ψ := fun z => .app1 μ z) (andL hyp) (.mp hyp (anc_same (wk h) μ)) (wk hz)))
theorem anc_self {k : Nat} (h : BThm A (fld R x)) : BThm A (anc k R x x) := andI h (.gen fun _ => impI (andR hyp))
theorem here_congr {ψ χ : V .ind () → BF V} (h : BThm A (.all fun z : V .ind () => iff (ψ z) (χ z))) (k : BThm A (Here R χ x y)) :
    BThm A (Here R ψ x y) :=
  have e (z : V .ind ()) : BThm A (iff (ψ z) (χ z)) := allE (φ := fun z => iff (ψ z) (χ z)) h z
  impI (iffR (wk (e y)) (.mp (andI (.gen fun z => .gen fun w => impI
    (iffL (wk (wk (e w))) (closedE (andL (wk hyp)) (iffR (wk (wk (e z))) (andL hyp)) (andR hyp))))
      (iffL (wk (e x)) (andR hyp))) (wk k)))
/-- Induction by R∗ₘ holds for a property that has the values of a function of order m. -/
theorem anc_rep {k : Nat} {ψ : V .ind () → BF V} (h : BThm A (anc k R x y))
    (hψ : BThm A (ex fun μ : V (.fn1 .ind) k => .all fun z : V .ind () => iff (ψ z) (.app1 μ z))) : BThm A (Here R ψ x y) :=
  exE hψ fun μ => here_congr hyp (anc_same (wk h) μ)
/-- "Every class of a lower order is equal to some class of any given higher order" (1925, p. 650). -/
theorem raise (hC : ∀ {p}, ComprOne p → BThm A p) {i k : Nat} (h : i ≤ k) (μ : V (.fn1 .ind) i) :
    BThm A (ex fun ν : V (.fn1 .ind) k => .all fun z : V .ind () => iff (.app1 μ z) (.app1 ν z)) :=
  hC (.one k (Γ := [.fn1 .ind]) (fun v => ap1 v.2.1 v.1) (⟨i, μ⟩, ()) () (.app1 (.s .z) .z) ⟨Nat.succ_le_succ h, trivial⟩)
/-- R∗ₘ ⪽ R∗ₙ if m > n (the remark under ✱89·01). A theorem of every system that has `ComprOne`. -/
theorem anc_mono (hC : ∀ {p}, ComprOne p → BThm A p) {i k : Nat} (h : i ≤ k) (hx : BThm A (anc k R x y)) : BThm A (anc i R x y) :=
  andI (andL hx) (.gen fun μ => anc_rep hx (raise hC h μ))

/-- ✱89·34 follows if induction by R∗ₘ holds for the properties of the order of λ: it is used for the complement of λ. -/
theorem p89_34_of (hC : ∀ {p}, Compr 0 p → BThm A p) (k i : Nat) (h : ∀ (R : V (.fn2 .ind .ind) 0) (x y : V .ind ()) (ν : V (.fn1 .ind) i),
    BThm A (imp (anc k R x y) (Here R (fun z => .app1 ν z) x y))) : BThm A (p89_34 k i) :=
  .gen fun R => .gen fun μ => .gen fun y => .gen fun x => impI (.mp (p := .neg (.neg (.app1 μ y)))
    (exE (wk (hC (.one i (Γ := [.fn1 .ind]) (fun v => .neg (ap1 v.2.1 v.1)) (⟨i, μ⟩, ()) () [] (Wr.app1 (.s .z) .z).neg
      ⟨Nat.le_refl _, trivial⟩))) fun ν =>
      have e (z : V .ind ()) : BThm (Add (Add A _) _) (iff (.neg (.app1 μ z)) (.app1 ν z)) :=
        allE (φ := fun z => iff (.neg (.app1 μ z)) (.app1 ν z)) hyp z
      have hc : BThm (Add (Add A _) _) (.all fun z : V .ind () => .all fun w : V .ind () => imp (and (.app1 μ w) (.app2 R z w)) (.app1 μ z)) :=
        andR (andR (wk hyp))
      negI (absurd' (andL (andR (wk (wk hyp)))) (iffR (wk (e x)) (.mp (andI
        (.gen fun z => .gen fun w => impI (iffL (wk (wk (e w))) (negI (absurd'
          (.mp (andI hyp (andR (wk hyp))) (all2E (φ := fun z w => imp (and (.app1 μ w) (.app2 R z w)) (.app1 μ z)) (wk (wk (wk hc))) z w))
          (iffR (wk (wk (wk (e z)))) (andL (wk hyp)))))))
        (iffL (wk (e y)) hyp)) (.mp (andL (wk (wk hyp))) (wk (wk (wk (h R y x ν)))))))))
    (tau (F.imp (.neg (.neg (.var "p"))) (.var "p")) rfl (.app1 μ y) (.app1 μ y) (.app1 μ y) (.app1 μ y)))

/-! ## Inductive classes -/
/-- ζ = Λ, and ζ = η ∪ ι‘y, for classes of any orders: they have those members. -/
abbrev Null {q : Nat} (ζ : V (.fn1 .ind) q) : BF V := .all fun x : V .ind () => .neg (.app1 ζ x)
abbrev Adj {p q : Nat} (ζ : V (.fn1 .ind) q) (η : V (.fn1 .ind) p) (y : V .ind ()) : BF V :=
  .all fun x : V .ind () => iff (.app1 ζ x) (.or (.app1 η x) (ident x y))
/-- "Λ ∈ μ : η ∈ μ . ⊃_{η,y} . η ∪ ι‘y ∈ μ", for η of the order p + 1, and Λ and η ∪ ι‘y of the order q + 1. -/
abbrev Her (p q : Nat) {j : Nat} (μ : V (.fn1 (.fn1 .ind)) j) : BF V :=
  and (.all fun ζ : V (.fn1 .ind) q => imp (Null ζ) (.app1 μ ζ))
    (.all fun η : V (.fn1 .ind) p => .all fun y : V .ind () => .all fun ζ : V (.fn1 .ind) q =>
      imp (Adj ζ η y) (imp (.app1 μ η) (.app1 μ ζ)))
/-- ρ ∈ Cls inductₘ, m = j + 1 (1925, p. 653): ρ belongs to every μ of order m that contains the null class and with every η every
    η ∪ ι‘y. ρ may be of any order. The text does not give the orders of η and of η ∪ ι‘y; here they are p + 1 and q + 1. -/
abbrev Induct (j p q : Nat) {n : Nat} (ρ : V (.fn1 .ind) n) : BF V := .all fun μ : V (.fn1 (.fn1 .ind)) j => imp (Her p q μ) (.app1 μ ρ)

/-- "Some class of the second order has the members of ρ": `(∃μ₂) . ρ = μ₂`. -/
abbrev Second (ρ : Any V (.fn1 .ind)) : BF V :=
  ex fun μ : V (.fn1 .ind) 1 => .all fun x : V .ind () => iff (ap1 ρ ⟨(), x⟩) (.app1 μ x)
/-- x = y, for variables given with their order. -/
abbrev identA (x y : Any V .ind) : BF V := .all fun φ : V (.fn1 .ind) 0 => imp (ap1 ⟨0, φ⟩ x) (ap1 ⟨0, φ⟩ y)
theorem wr_identA {Γ : List STy} (x y : Plc Γ .ind) {M : Nat} (h : 1 < M) : Wr M fun v : Env V Γ => identA (x.get v) (y.get v) :=
  .all (a := .fn1 .ind) 0 h ((Wr.app1 .z (.s x)).imp (.app1 .z (.s y)))
theorem second_null (hC : ∀ {p}, Compr 0 p → BThm A p) {q : Nat} (ζ : V (.fn1 .ind) q) (h : BThm A (Null ζ)) :
    BThm A (Second ⟨q, ζ⟩) :=
  exE (hC (.one 1 (Γ := []) (fun v => .neg (identA v.1 v.1)) () () [] (wr_identA .z .z (Nat.lt_succ_self 1)).neg trivial)) fun Λ =>
  exI Λ (.gen fun x => iffI (absurd' hyp (allE (φ := fun x => .neg (.app1 ζ x)) (wk (wk h)) x))
    (absurd' (p := ident x x) (.gen fun _ => impI hyp) (iffR (allE (φ := fun x => iff (.neg (ident x x)) (.app1 Λ x)) (wk hyp) x) hyp)))
theorem second_adj (hC : ∀ {p}, Compr 0 p → BThm A p) {p q : Nat} {ζ : V (.fn1 .ind) q} {η : V (.fn1 .ind) p} {y : V .ind ()}
    (h : BThm A (Adj ζ η y)) (k : BThm A (Second ⟨p, η⟩)) : BThm A (Second ⟨q, ζ⟩) :=
  exE k fun μ => exE (wk (hC (.one 1 (Γ := [.fn1 .ind, .ind]) (fun v => .or (ap1 v.2.1 v.1) (identA v.1 v.2.2.1)) (⟨1, μ⟩, ⟨(), y⟩, ()) () []
      (Wr.or (.app1 (.s .z) .z) (wr_identA .z (.s (.s .z)) (Nat.lt_succ_self 1))) ⟨Nat.le_refl 2, Nat.zero_le _, trivial⟩))) fun ν =>
    have e (x : V .ind ()) : BThm (Add A _) (iff (.app1 η x) (.app1 μ x)) := allE (φ := fun x => iff (.app1 η x) (.app1 μ x)) hyp x
    have f (x : V .ind ()) : BThm A (iff (.app1 ζ x) (.or (.app1 η x) (ident x y))) :=
      allE (φ := fun x => iff (.app1 ζ x) (.or (.app1 η x) (ident x y))) h x
    exI ν (.gen fun x => iffTrans (wk (wk (f x))) (iffTrans (q := .or (.app1 μ x) (ident x y))
      (iffI (orE hyp (orL (iffL (wk (wk (wk (e x)))) hyp)) (orR hyp)) (orE hyp (orL (iffR (wk (wk (wk (e x)))) hyp)) (orR hyp)))
      (allE (φ := fun x => iff (.or (.app1 μ x) (ident x y)) (.app1 ν x)) hyp x)))
/-- ✱89·12: a class ρ of any order that is inductive of the order j + 1, 3 at least, has the members of a class of the second order.
    A theorem of every system that has `Compr 0`, for all orders of η and η ∪ ι‘y. No extensionality is used. -/
theorem p89_12 (hC : ∀ {p}, Compr 0 p → A p) {j : Nat} (hj : 2 ≤ j) (p q : Nat) {n : Nat} (ρ : V (.fn1 .ind) n)
    (h : BThm A (Induct j p q ρ)) : BThm A (ex fun μ : V (.fn1 .ind) 1 => .all fun x : V .ind () => iff (.app1 ρ x) (.app1 μ x)) :=
  have hj' {m : Nat} (h : m ≤ 2) : m < j + 1 := Nat.lt_succ_of_le (Nat.le_trans h hj)
  -- `Second` is a property of the order j + 1
  exE (.ax (hC (.one j (Γ := []) (fun v => Second v.1) () n [p, q] (.ex (a := .fn1 .ind) 1 (hj' (Nat.le_refl 2))
    (.all (a := .ind) () (hj' (Nat.zero_le _)) ((Wr.app1 (.s (.s .z)) .z).iff (.app1 (.s .z) .z)))) trivial))) fun P =>
  have hP : BThm (Add A _) (allL n [p, q] fun ρ : Any V (.fn1 .ind) => iff (Second ρ) (ap1 ⟨j, P⟩ ρ)) := hyp
  have hn (ρ : V (.fn1 .ind) n) := allL_at (.here _) hP ρ
  have hp (ρ : V (.fn1 .ind) p) := allL_at (.there (.here _)) hP ρ
  have hq (ρ : V (.fn1 .ind) q) := allL_at (.there (.there (.here _))) hP ρ
  iffR (hn ρ) (.mp (andI
    (.gen fun ζ => impI (iffL (wk (hq ζ)) (second_null (fun h => .ax (.inl (.inl (hC h)))) ζ hyp)))
    (.gen fun η => .gen fun _ => .gen fun ζ => impI (impI (iffL (wk (wk (hq ζ)))
      (second_adj (fun h => .ax (.inl (.inl (.inl (hC h))))) (wk hyp) (iffR (wk (wk (hp η))) hyp))))))
    (allE (φ := fun μ => imp (Her p q μ) (.app1 μ ρ)) (wk h) P))

/-! ## The inference (A) of the Introduction, with which induction holds -/
/-- `(α) . fα . ⊃ . fβ`, where α is a class of the first order and β of any order, for functions f of the first order: the implication
    (A) of the Introduction (1925, p. xl), which has R∗‘a for β. The page says that "if we have a hypothesis (α) . fα, where α is a first-order
    class, we cannot assume" it. -/
inductive InferA : BF V → Prop where
  | mk {n : Nat} (f : V (.fn1 (.fn1 .ind)) 0) (β : V (.fn1 .ind) n) :
      InferA (imp (.all fun α : V (.fn1 .ind) 0 => .app1 f α) (.app1 f β))
/-- `ExtLandini` for functions P, Q of the first order alone, whose arguments are functions of individuals: if they have the same
    values for every predicative argument, P(χ) gives Q(χ) for χ of every order. -/
inductive ExtFirst : BF V → Prop where
  | mk {n : Nat} (P Q : V (.fn1 (.fn1 .ind)) 0) (χ : V (.fn1 .ind) n) :
      ExtFirst (imp (.all fun φ : V (.fn1 .ind) 0 => iff (.app1 P φ) (.app1 Q φ)) (imp (.app1 P χ) (.app1 Q χ)))
theorem ExtFirst.landini {p : BF V} : ExtFirst p → ExtLandini p
  | .mk (n := n) P Q χ => .one (0 : Nat) P Q (Γ := [.fn1 .ind]) (M := 0) (fun v => ap1 v.1 v.2.1) (⟨n, χ⟩, ()) (.app1 .z (.s .z))
/-- Extensionality for functions of functions of the first order gives (A): f agrees with a function that holds of everything. -/
theorem inferA_of_extFirst (hC : ∀ {p}, Compr 0 p → BThm A p) (hE : ∀ {p}, ExtFirst p → BThm A p) {p : BF V} : InferA p → BThm A p
  | .mk (n := n) f β => impI (exE (wk (hC (.one 0 (Γ := []) (fun v => .all fun x : V .ind () => imp (ap1 v.1 ⟨(), x⟩) (ap1 v.1 ⟨(), x⟩)) () 0 [n]
      (.all (a := .ind) () Nat.one_pos ((Wr.app1 (.s .z) .z).imp (.app1 (.s .z) .z))) trivial))) fun Q =>
    have hQ : BThm (Add (Add A _) _) (allL 0 [n] fun φ : Any V (.fn1 .ind) =>
      iff (.all fun x : V .ind () => imp (ap1 φ ⟨(), x⟩) (ap1 φ ⟨(), x⟩)) (ap1 ⟨0, Q⟩ φ)) := hyp
    .mp (iffL (allL_at (.there (.here _)) hQ β) (.gen fun _ => impI hyp)) (.mp (.gen fun φ : V (.fn1 .ind) 0 =>
      iffI (allE (φ := fun α => .app1 f α) (wk (wk hyp)) φ) (iffL (allL_at (.here _) (wk hQ) φ) (.gen fun _ => impI hyp)))
        (wk (wk (hE (.mk Q f β))))))
/-- And (A) gives it back. -/
theorem extFirst_of_inferA (hC : ∀ {p}, Compr 0 p → BThm A p) (hA : ∀ {p}, InferA p → BThm A p) {p : BF V} : ExtFirst p → BThm A p
  | .mk (n := n) P Q χ => impI (exE (wk (hC (.one 0 (Γ := [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind)])
      (fun v => imp (ap1 v.2.1 v.1) (ap1 v.2.2.1 v.1)) (⟨0, P⟩, ⟨0, Q⟩, ()) 0 [n] ((Wr.app1 (.s .z) .z).imp (.app1 (.s (.s .z)) .z))
      ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩))) fun F =>
    have hF : BThm (Add (Add A _) _) (allL 0 [n] fun φ : Any V (.fn1 .ind) => iff (imp (ap1 ⟨0, P⟩ φ) (ap1 ⟨0, Q⟩ φ)) (ap1 ⟨0, F⟩ φ)) := hyp
    iffR (allL_at (.there (.here _)) hF χ) (.mp (.gen fun φ : V (.fn1 .ind) 0 => iffL (allL_at (.here _) hF φ)
      (impI (iffL (allE (φ := fun φ => iff (.app1 P φ) (.app1 Q φ)) (wk (wk hyp)) φ) hyp))) (wk (wk (hA (.mk F χ))))))

/-- "If φ is hereditary and holds of x, it holds of y", as a function of φ. -/
abbrev HereA (R : Any V (.fn2 .ind .ind)) (φ : Any V (.fn1 .ind)) (x y : Any V .ind) : BF V :=
  imp (and (.all fun z : V .ind () => .all fun w : V .ind () => imp (and (ap1 φ ⟨(), z⟩) (ap2 R ⟨(), z⟩ ⟨(), w⟩)) (ap1 φ ⟨(), w⟩)) (ap1 φ x))
    (ap1 φ y)
/-- Its apparent variables are individuals. -/
theorem wr_hereA : Wr 1 fun v : Env V [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] => HereA v.2.1 v.1 v.2.2.1 v.2.2.2.1 :=
  ((Wr.all (a := .ind) () Nat.one_pos (.all (a := .ind) () Nat.one_pos (((Wr.app1 (.s (.s .z)) (.s .z)).and
    (.app2 (.s (.s (.s .z))) (.s .z) .z)).imp (.app1 (.s (.s .z)) .z)))).and (.app1 .z (.s (.s .z)))).imp (.app1 .z (.s (.s (.s .z))))
/-- With (A), induction by R∗ₘ, for any m, holds for the properties χ of every order. A theorem of every system that has `Compr 0` and
    (A). "If φ is hereditary and holds of x, it holds of y" is of the first order as a function of φ. If xR∗y, every φ of the first order has it, and so χ has it. -/
theorem ind_of_inferA (hC : ∀ {p}, Compr 0 p → BThm A p) (hA : ∀ {p}, InferA p → BThm A p) {k n : Nat} (χ : V (.fn1 .ind) n)
    (h : BThm A (anc k R x y)) : BThm A (Here R (fun z => .app1 χ z) x y) :=
  exE (hC (.one 0 (Γ := [.fn2 .ind .ind, .ind, .ind]) (fun v => HereA v.2.1 v.1 v.2.2.1 v.2.2.2.1)
    (⟨0, R⟩, ⟨(), x⟩, ⟨(), y⟩, ()) 0 [n] wr_hereA ⟨Nat.le_refl 1, Nat.zero_le _, Nat.zero_le _, trivial⟩)) fun f =>
  have hf : BThm (Add A _) (allL 0 [n] fun φ : Any V (.fn1 .ind) => iff (HereA ⟨0, R⟩ φ ⟨(), x⟩ ⟨(), y⟩) (ap1 ⟨0, f⟩ φ)) := hyp
  iffR (allL_at (.there (.here _)) hf χ) (.mp (.gen fun φ : V (.fn1 .ind) 0 => iffL (allL_at (.here _) hf φ)
    (anc_same (anc_mono (fun h => wk (hC h.compr)) (Nat.zero_le k) (wk h)) φ)) (wk (hA (.mk f χ))))
/-- With (A), ✱89·34 for λ of every order, and with R∗ₘ for any m, the first order included. A theorem of the same systems. -/
theorem p89_34_of_inferA (hC : ∀ {p}, Compr 0 p → BThm A p) (hA : ∀ {p}, InferA p → BThm A p) (k i : Nat) : BThm A (p89_34 k i) :=
  p89_34_of hC k i fun _ _ _ ν => impI (ind_of_inferA (fun h => wk (hC h)) (fun h => wk (hA h)) ν hyp)
/-- With (A) all orders reach the same: ✱89·33 for all orders, and so ✱89·29. -/
theorem p89_33_of_inferA (hC : ∀ {p}, Compr 0 p → BThm A p) (hA : ∀ {p}, InferA p → BThm A p) (k m : Nat) : BThm A (p89_33 k m) :=
  .gen fun _ => .gen fun _ => .gen fun _ => iffI (anc_mono (fun h => wk (hC h.compr)) (Nat.le_add_right k m) hyp)
    (andI (andL hyp) (.gen fun μ => ind_of_inferA (fun h => wk (hC h)) (fun h => wk (hA h)) μ hyp))
theorem p89_29_of_inferA (hC : ∀ {p}, Compr 0 p → BThm A p) (hA : ∀ {p}, InferA p → BThm A p) (k m : Nat) : BThm A (p89_29 k m) :=
  .gen fun R => impI (wk (allE (p89_33_of_inferA hC hA k m) R))
/-- So all three hold with extensionality in Landini's form. -/
theorem inferA_of_ext (hC : ∀ {p}, Compr 0 p → BThm A p) (hE : ∀ {p}, ExtLandini p → BThm A p) {p : BF V} (h : InferA p) : BThm A p :=
  inferA_of_extFirst hC (fun h => hE h.landini) h

/-- With apparent variables of the function's own order too (`Compr 1`), "some predicative function has the values of φ" is itself of the first
    order as a function of φ, and then (A) gives ✱12·1 for functions of individuals. With `Compr 0` this proof is not to be had. -/
theorem red1_of_inferA (hC : ∀ {p}, Compr 1 p → BThm A p) (hA : ∀ {p}, InferA p → BThm A p) {n : Nat} (χ : V (.fn1 .ind) n) :
    BThm A (ex fun ψ : V (.fn1 .ind) 0 => .all fun x : V .ind () => iff (.app1 χ x) (.app1 ψ x)) :=
  exE (hC (.one 0 (Γ := []) (fun v => Pred1 (a := .ind) () v.1) () 0 [n] (wr_pred1 (a := .ind) () (Nat.lt_succ_self 1)) trivial)) fun f =>
  have hf : BThm (Add A _) (allL 0 [n] fun φ : Any V (.fn1 .ind) => iff (Pred1 (a := .ind) () φ) (ap1 ⟨0, f⟩ φ)) := hyp
  iffR (allL_at (.there (.here _)) hf χ) (.mp (.gen fun φ : V (.fn1 .ind) 0 => iffL (allL_at (.here _) hf φ)
    (exI φ (.gen fun x => iffRfl (.app1 φ x)))) (wk (hA (.mk f χ))))

/-! ## Identity of functions -/
/-- P = Q (✱13·01), "every predicative function that holds of P holds of Q", for functions P, Q of one type and of any orders. -/
abbrev identF {a : STy} {k l : Nat} (P : V (.fn1 a) k) (Q : V (.fn1 a) l) : BF V :=
  .all fun H : V (.fn1 (.fn1 a)) 0 => imp (.app1 H P) (.app1 H Q)
/-- ✱13·101 for functions of individuals, at formulas of every order. A theorem of every system that has `Compr 0` and `ExtLow`: "φ holds
    of x" is of the first order as a function of φ, so identical functions have the same values. -/
theorem idn_functions (hC : ∀ {p}, Compr 0 p → BThm A p) (hE : ∀ {p}, ExtLow p → BThm A p) {k l : Nat} (P : V (.fn1 .ind) k)
    (Q : V (.fn1 .ind) l) {Γ : List STy} {M : Nat} {ψ : Env V (.fn1 .ind :: Γ) → BF V} (h : Wr M ψ) (v : Env V Γ) :
    BThm A (imp (identF P Q) (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v)))) :=
  impI (.mp (.gen fun x : V .ind () =>
    exE (wk (hC (.one 0 (Γ := [.ind]) (fun v => ap1 v.1 v.2.1) (⟨(), x⟩, ()) k [l] (.app1 .z (.s .z)) ⟨Nat.zero_le _, trivial⟩))) fun H =>
    exE (wk (wk (hC (.one 0 (Γ := [.ind]) (fun v => .neg (ap1 v.1 v.2.1)) (⟨(), x⟩, ()) k [l] (Wr.app1 .z (.s .z)).neg
      ⟨Nat.zero_le _, trivial⟩)))) fun K =>
    have hH : BThm (Add (Add (Add A _) _) _) (allL k [l] fun φ : Any V (.fn1 .ind) => iff (ap1 φ ⟨(), x⟩) (ap1 ⟨0, H⟩ φ)) := wk hyp
    have hK : BThm (Add (Add (Add A _) _) _) (allL k [l] fun φ : Any V (.fn1 .ind) => iff (.neg (ap1 φ ⟨(), x⟩)) (ap1 ⟨0, K⟩ φ)) := hyp
    have e (H : V (.fn1 (.fn1 .ind)) 0) : BThm (Add (Add (Add A (identF P Q)) _) _) (imp (.app1 H P) (.app1 H Q)) :=
      allE (φ := fun H => imp (.app1 H P) (.app1 H Q)) (wk (wk hyp)) H
    have pq : BThm (Add (Add (Add A _) _) _) (imp (.app1 P x) (.app1 Q x)) :=
      impI (iffR (wk (allL_at (.there (.here _)) hH Q)) (.mp (iffL (wk (allL_at (.here _) hH P)) hyp) (wk (e H))))
    have nn : BThm (Add (Add (Add A _) _) _) (imp (.neg (.app1 P x)) (.neg (.app1 Q x))) :=
      impI (iffR (wk (allL_at (.there (.here _)) hK Q)) (.mp (iffL (wk (allL_at (.here _) hK P)) hyp) (wk (e K))))
    andI pq (.mp nn (tau (F.imp (F.imp (.neg (.var "p")) (.neg (.var "q"))) (F.imp (.var "q") (.var "p"))) rfl _ _ (.app1 P x) (.app1 P x))))
    (wk (hE (extLow_ind P Q h v))))
/-- ✱13·101 for functions of functions, in the one case "P(χ)": identical P and Q have the same value for χ of every order. -/
inductive IdnFunctions : BF V → Prop where
  | mk {n : Nat} (P Q : V (.fn1 (.fn1 .ind)) 0) (χ : V (.fn1 .ind) n) :
      IdnFunctions (imp (identF P Q) (imp (.app1 P χ) (.app1 Q χ)))
/-- That is no longer harmless. By `ExtLow` functions of functions of the first order that agree for predicative arguments are identical by
    ✱13·01; so ✱13·101 for them gives `ExtFirst`, and with it (A) and induction for all orders. -/
theorem extFirst_of_idnFunctions (hE : ∀ {p}, ExtLow p → BThm A p) (hI : ∀ {p}, IdnFunctions p → BThm A p) {p : BF V} :
    ExtFirst p → BThm A p
  | .mk P Q χ => impI (.mp (.gen fun H => .mp hyp (wk (hE (.one 1 (0 : Nat) P Q (Γ := [.fn1 (.fn1 (.fn1 .ind))]) (fun v => ap1 v.2.1 v.1)
      (⟨0, H⟩, ()) (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1) (.app1 (.s .z) .z) ⟨Nat.le_refl 1, trivial⟩)))) (wk (hI (.mk P Q χ))))

/-! ## An example for the grammar -/
/-- `p‘κ ∈ κ`, for `κ = α̂(R̆“α ⊂ α . x ∈ α)` (1925, p. xl), the example from which Gödel took the grammar (Linsky, p. 159). κ is of the first
    order. π is p‘κ, where the members of κ are taken of the order k + 1, so π is of the next order. That π is a κ is a formula of this
    grammar, and it follows from the definitions of κ and π. -/
theorem p_kappa_mem {k : Nat} (κ : V (.fn1 (.fn1 .ind)) 0) (π : V (.fn1 .ind) (k + 1))
    (hκ : BThm A (allL k [k + 1] fun α : Any V (.fn1 .ind) =>
      iff (and (.all fun z : V .ind () => .all fun w : V .ind () => imp (and (ap1 α ⟨(), z⟩) (.app2 R z w)) (ap1 α ⟨(), w⟩)) (ap1 α ⟨(), x⟩))
        (ap1 ⟨0, κ⟩ α)))
    (hπ : BThm A (.all fun y : V .ind () => iff (.all fun α : V (.fn1 .ind) k => imp (.app1 κ α) (.app1 α y)) (.app1 π y))) :
    BThm A (.app1 κ π) :=
  have e (y : V .ind ()) : BThm A (iff (.all fun α : V (.fn1 .ind) k => imp (.app1 κ α) (.app1 α y)) (.app1 π y)) :=
    allE (φ := fun y => iff (.all fun α : V (.fn1 .ind) k => imp (.app1 κ α) (.app1 α y)) (.app1 π y)) hπ y
  have mem (α : V (.fn1 .ind) k) : BThm (Add A (.app1 κ α)) (and (Closed R fun z => .app1 α z) (.app1 α x)) :=
    iffR (allL_at (.here _) (wk hκ) α) hyp
  iffL (allL_at (.there (.here _)) hκ π) (andI
    (.gen fun z => .gen fun w => impI (iffL (wk (e w)) (.gen fun α => impI (closedE (ψ := fun z => .app1 α z)
      (andL ((mem α).sub fun h => h.elim (fun h => .inl (.inl h)) .inr))
      (.mp hyp (allE (φ := fun α : V (.fn1 .ind) k => imp (.app1 κ α) (.app1 α z)) (iffR (wk (wk (e z))) (andL (wk hyp))) α)) (andR (wk hyp))))))
    (iffL (e x) (.gen fun α => impI (andR (mem α)))))
end AppendixB
end PM
