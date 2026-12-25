import PM.WithoutRed.AppendixB.Support
import PM.WithoutRed.AppendixB.Refuted
/-!
  The implication (A) of the Introduction of 1925 (p. xxxvii), `(φ) . g!(φ!ẑ, x) . ⊃ . g!(φ₂ẑ, x)`, in the grammar of
  PM/WithoutRed/AppendixB/Grammar.lean: for the g! that is described there, and for every function of functions of the first order.

  1. "g!(φ!ẑ, x) will be derived from a stroke-function G(p, q, r, …) by substituting φ!x, φ!a′, φ!b′, … for some of p, q, r, …"
     (p. xxxviii). So g! is made by ∼ and ∨ from finitely many values of φ!, and from propositions in which φ! does not occur (`Stroke`).
     For such a g! the implication is a theorem of both systems, for φ of any order in place of φ₂ (`stroke_A`). For φ, whatever its order,
     agrees at any finite number of individuals with some predicative function: if φ holds of a and not of b, a and b are not identical, by
     ✱13·101 for individuals, and so by ✱13·01 some predicative function holds of a and not of b. The Introduction claims less. It
     warrants the inference if `(φ) . g!(φ!ẑ, x)` "is known to be true because" G is always true (p. xxxviii); where it "is not a truth of
     logic, but a hypothesis", the inference "is sometimes legitimate and sometimes not" (p. xxxix), and φ₂ has there the form
     (φ) . f!(φ!ẑ, x) or (∃φ) . f!(φ!ẑ, x). Here the implication itself is derived, for any φ, with ✱13·101 for individuals granted.
  2. With apparent variables for individuals in g! that is not always so. "If φ is hereditary and holds of x, it holds of y" is such a
     function of φ, and there (A) says that R∗₁ gives induction for φ₂. That is not a theorem of the smaller system (`not_ind`).
  3. For every g! of the first order, g! being itself a variable, it is `infA 0 1` of PM/WithoutRed/AppendixB/Identity.lean. It is a theorem
     of neither system (`not_infA`, `sysAll_not_infA`, in Support.lean).
  4. The case of p. xl, `(α) . fα . ⊃ . f(R⃖∗‘a)`, for every f of the first order and that one class alone, is not settled here.

  P. xxxix prints extensionality as a formula, `φx ≡ₓ ψx . ⊃ . f(φẑ) ≡ f(ψẑ)`, for "all functions of functions", and an apparent variable
  is of one definite order. `ext39 d` is this formula for functions of classes, everything of the first order, with classes α of the order
  d + 1 for x.
  - With ✱13·101 for functions of classes it gives `infA d n` for all n (`A_of_both`). For d = 0 the two together are `infA 0 n` for all n,
    exactly (`both_iff_A`).
  - So for no order of α is it a theorem of the larger system (`not_ext39`), and the larger system cannot have it without `infA`. The
    systems have extensionality as a rule, with a premise for the α of each order.
  - The smaller system may have it for every d: `wideInd` does (`wideInd_ext39`).
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## A stroke function of values of φ -/
/-- The functions of φ made by ∼ and ∨ from values φx, for given individuals x, and from propositions in which φ does not occur. -/
inductive Stroke {V : Vars} : (Tm V (.fn1 .ind) → BF V) → Prop where
  | val (x : V .ind ()) : Stroke fun φ => .app1 φ (.var () x)
  | con (q : BF V) : Stroke fun _ => q
  | neg {G : Tm V (.fn1 .ind) → BF V} : Stroke G → Stroke fun φ => .neg (G φ)
  | or {G H : Tm V (.fn1 .ind) → BF V} : Stroke G → Stroke H → Stroke fun φ => .or (G φ) (H φ)
/-- φ and ψ have the same values at the individuals of the list L. -/
abbrev Agree (E : Prop) (A : BF V → Prop) (L : List (V .ind ())) (φ ψ : Tm V (.fn1 .ind)) : Prop :=
  ∀ x, x ∈ L → BThm E A (iff (.app1 φ (.var () x)) (.app1 ψ (.var () x)))
/-- Such a function depends on finitely many values of φ. -/
theorem Stroke.congr {G : Tm V (.fn1 .ind) → BF V} (h : Stroke G) : ∃ L : List (V .ind ()), ∀ {A : BF V → Prop} {φ ψ : Tm V (.fn1 .ind)},
    Agree E A L φ ψ → BThm E A (iff (G φ) (G ψ)) := by
  induction h with
  | val x => exact ⟨[x], fun h => h x (.head _)⟩
  | con q => exact ⟨[], fun _ => iffRfl q⟩
  | neg _ ih =>
    exact have ⟨L, h⟩ := ih
      ⟨L, fun k => have e := h k
        iffI (negI (absurd' (iffR (wk (wk e)) hyp) (wk hyp))) (negI (absurd' (iffL (wk (wk e)) hyp) (wk hyp)))⟩
  | or _ _ ih1 ih2 =>
    exact have ⟨L, h⟩ := ih1; have ⟨L', h'⟩ := ih2
      ⟨L ++ L', fun k =>
        have e := h fun x hx => k x (List.mem_append_left L' hx)
        have e' := h' fun x hx => k x (List.mem_append_right L hx)
        iffI (orE hyp (orL (iffL (wk (wk e)) hyp)) (orR (iffL (wk (wk e')) hyp)))
          (orE hyp (orL (iffR (wk (wk e)) hyp)) (orR (iffR (wk (wk e')) hyp)))⟩
/-- A function of the first order with the values of a formula in first-order variables. -/
theorem cls1 (hC : ∀ {p}, Compr 0 p → BThm E A p) {Γ : List STy} {φ : TEnv V (.ind :: Γ) → BF V} (hφ : Wr 1 φ) (v : Env V Γ) (hv : v.le 1) :
    BThm E A (ex (a := .fn1 .ind) 0 fun σ => allI fun x => iff (.app1 (.var 0 σ) x) (φ (x, v.tm))) :=
  exS hC (k := 0) (φ := φ) v (ψ := fun w : TEnv V (.fn1 .ind :: Γ) => allI fun x => iff (.app1 w.1 x) (φ (x, w.2))) v.tm hφ hv (M := 1)
    (.all (a := .ind) () Nat.one_pos ((Wr.app1 .v1 .v0).iff (hφ.ren (Δ := .ind :: .fn1 .ind :: Γ) (ρ := fun v => (v.1, v.2.2))
      (.cons .z (((Good.self Γ).wk _).wk _))))) (genT fun x => .conv1 hφ v.tm x)
/-- If α holds of a, some first-order θ holds of a and, among the individuals of L, of those alone of which α holds. This is put as a
    rule: r follows if it does from such a θ. f is any function of the first order, for a beginning. -/
theorem apart (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) (hC : ∀ {p}, Compr 0 p → BThm E A p) (f : V (.fn1 .ind) 0) (α : Tm V (.fn1 .ind))
    {a : V .ind ()} (ha : BThm E A (.app1 α (.var () a))) {r : BF V} : ∀ L : List (V .ind ()),
    (∀ (θ : V (.fn1 .ind) 0) (B : BF V → Prop), (∀ {p}, A p → B p) → BThm E B (.app1 (.var 0 θ) (.var () a)) →
      (∀ x, x ∈ L → BThm E B (.or (.app1 α (.var () x)) (.neg (.app1 (.var 0 θ) (.var () x))))) → BThm E B r) → BThm E A r
  | [], k => exE (cls1 hC (φ := fun v : TEnv V [.ind, .fn1 .ind] => imp (.app1 v.2.1 v.1) (.app1 v.2.1 v.1))
      ((Wr.app1 .v1 .v0).imp (.app1 .v1 .v0))
      (⟨0, f⟩, ()) ⟨Nat.le_refl 1, trivial⟩) fun θ => k θ _ .inl (iffR (allT hyp (.var () a)) (rfl1 _)) fun _ h => nomatch h
  | b :: L, k => apart hI hC f α ha L fun θ B hB h1 h2 =>
      have hC' {p : BF V} (h : Compr 0 p) : BThm E B p := (hC h).sub hB
      orE (em (.app1 α (.var () b)))
        (k θ _ (fun h => .inl (hB h)) (wk h1) fun x hx => by
          cases hx with
          | head => exact orL hyp
          | tail _ hx => exact wk (h2 x hx))
        (orE (em (ex (a := .fn1 .ind) 0 fun ψ => and (.app1 (.var 0 ψ) (.var () a)) (.neg (.app1 (.var 0 ψ) (.var () b)))))
          (exE hyp fun ψ => exE (cls1 (fun h => wk (wk (wk (hC' h)))) (φ := fun v : TEnv V [.ind, .fn1 .ind, .fn1 .ind] =>
              and (.app1 v.2.1 v.1) (.app1 v.2.2.1 v.1)) ((Wr.app1 .v1 .v0).and (.app1 .v2 .v0)) (⟨0, θ⟩, ⟨0, ψ⟩, ())
              ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩) fun σ =>
            have e (x : V .ind ()) := allT (φ := fun x => iff (.app1 (.var 0 σ) x) (and (.app1 (.var 0 θ) x) (.app1 (.var 0 ψ) x))) hyp
                (.var () x)
            k σ _ (fun h => .inl (.inl (.inl (.inl (hB h))))) (iffR (e a) (andI (wk (wk (wk (wk h1)))) (andL (wk hyp)))) fun x hx => by
              cases hx with
              | head => exact orR (negI (absurd' (andR (iffL (wk (e b)) hyp)) (andR (wk (wk hyp)))))
              | tail _ hx =>
                exact orE (wk (wk (wk (wk (h2 x hx))))) (orL hyp)
                  (orR (negI (absurd' (andL (iffL (wk (wk (e x))) hyp)) (wk hyp)))))
          -- without such a ψ, a and b would be identical
          (absurd' (iffL (id_cls (fun h => wk (wk ((hI h).sub hB))) α (.gen fun ψ => impI (negneg (negI (absurd'
              (exI (φ := fun ψ => and (.app1 (.var 0 ψ) (.var () a)) (.neg (.app1 (.var 0 ψ) (.var () b)))) ψ (andI (wk hyp) hyp))
                (wk (wk hyp))))))) (wk (wk (ha.sub hB)))) (wk hyp)))
/-- So for every function α, of whatever order, and every finite number of individuals some first-order φ has the values of α there. -/
theorem agree1 (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) (hC : ∀ {p}, Compr 0 p → BThm E A p) (f : V (.fn1 .ind) 0) (α : Tm V (.fn1 .ind))
    {r : BF V} : ∀ L : List (V .ind ()),
    (∀ (φ : V (.fn1 .ind) 0) (B : BF V → Prop), (∀ {p}, A p → B p) → Agree E B L (.var 0 φ) α → BThm E B r) → BThm E A r
  | [], k => k f _ id fun _ h => nomatch h
  | a :: L, k => agree1 hI hC f α L fun φ B hB h =>
      have hI' {p : BF V} (h : LeibAt .ind 0 p) : BThm E B p := (hI h).sub hB
      have hC' {p : BF V} (h : Compr 0 p) : BThm E B p := (hC h).sub hB
      orE (em (.app1 α (.var () a)))
        -- α holds of a: φ or θ
        (apart (fun h => wk (hI' h)) (fun h => wk (hC' h)) f α hyp L fun θ C hC1 h1 h2 =>
          exE (cls1 (fun h => (wk (hC' h)).sub hC1)
              (φ := fun v : TEnv V [.ind, .fn1 .ind, .fn1 .ind] => .or (.app1 v.2.1 v.1) (.app1 v.2.2.1 v.1))
            ((Wr.app1 .v1 .v0).or (.app1 .v2 .v0)) (⟨0, φ⟩, ⟨0, θ⟩, ()) ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩) fun σ =>
            have e (x : V .ind ()) := allT (φ := fun x => iff (.app1 (.var 0 σ) x) (.or (.app1 (.var 0 φ) x) (.app1 (.var 0 θ) x))) hyp
                (.var () x)
            have ha : BThm E C (.app1 α (.var () a)) := hyp.sub hC1
            k σ _ (fun h => .inl (hC1 (.inl (hB h)))) fun x hx => iffTrans (e x) (by
              cases hx with
              | head => exact iffOf (orR (wk h1)) (wk ha)
              | tail _ hx =>
                have g := wk (e := allI fun x => iff (.app1 (.var 0 σ) x) (.or (.app1 (.var 0 φ) x) (.app1 (.var 0 θ) x)))
                    ((wk (h x hx)).sub hC1)
                exact iffI (orE hyp (iffL (wk (wk g)) hyp) (orE (wk (wk (wk (h2 x hx)))) hyp (absurd' (wk hyp) hyp)))
                    (orL (iffR (wk g) hyp))))
        -- α does not hold of a: φ and not θ
        (have c {A : BF V → Prop} (x : V .ind ()) := BThm.conv1 (E := E) (A := A)
            (φ := fun v : TEnv V [.ind, .fn1 .ind] => .neg (.app1 v.2.1 v.1))
            (M := 0) (Wr.app1 .v1 .v0).neg (α, ()) (.var () x)
         apart (fun h => wk (hI' h)) (fun h => wk (hC' h)) f (.abs1 fun o x => .neg (.app1 α (.var o x))) (iffR (c a) hyp) L
             fun θ C hC1 h1 h2 =>
          exE (cls1 (fun h => (wk (hC' h)).sub hC1) (φ := fun v : TEnv V [.ind, .fn1 .ind, .fn1 .ind] =>
              and (.app1 v.2.1 v.1) (.neg (.app1 v.2.2.1 v.1)))
            ((Wr.app1 .v1 .v0).and (Wr.app1 .v2 .v0).neg) (⟨0, φ⟩, ⟨0, θ⟩, ()) ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩) fun σ =>
            have e (x : V .ind ()) := allT (φ := fun x => iff (.app1 (.var 0 σ) x) (and (.app1 (.var 0 φ) x) (.neg (.app1 (.var 0 θ) x))))
                hyp (.var () x)
            have ha : BThm E C (.neg (.app1 α (.var () a))) := hyp.sub hC1
            k σ _ (fun h => .inl (hC1 (.inl (hB h)))) fun x hx => iffTrans (e x) (by
              cases hx with
              | head => exact iffI (absurd' (wk (wk h1)) (andR hyp)) (absurd' hyp (wk (wk ha)))
              | tail _ hx =>
                have g := wk (e := allI fun x => iff (.app1 (.var 0 σ) x) (and (.app1 (.var 0 φ) x) (.neg (.app1 (.var 0 θ) x))))
                  ((wk (h x hx)).sub hC1)
                exact iffI (iffL (wk g) (andL hyp)) (andI (iffR (wk g) hyp)
                  (orE (wk (wk (h2 x hx))) (absurd' (wk hyp) (iffL (c x) hyp)) hyp))))
/-- (A) for a stroke function G of finitely many values of φ: if G holds of every φ of the first order, it holds of β, for β of any order.
    Extensionality is not used. -/
theorem stroke_A (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) (hC : ∀ {p}, Compr 0 p → BThm E A p) (f : V (.fn1 .ind) 0)
    {G : Tm V (.fn1 .ind) → BF V} (hG : Stroke G) (β : Tm V (.fn1 .ind)) (h : BThm E A (.all (a := .fn1 .ind) 0 fun φ => G (.var 0 φ))) :
    BThm E A (G β) :=
  have ⟨L, hL⟩ := hG.congr (E := E)
  agree1 hI hC f β L fun φ _ hB ag => iffL (hL ag) (allE (φ := fun φ => G (.var 0 φ)) (h.sub hB) φ)
/-- So it is a theorem of the smaller system, whatever the variables are, if there is some function of the first order. -/
theorem sysInd_stroke_A (hV : Nonempty (V (.fn1 .ind) 0)) {G : Tm V (.fn1 .ind) → BF V} (hG : Stroke G) (β : Tm V (.fn1 .ind)) :
    BThm True sysInd (imp (.all (a := .fn1 .ind) 0 fun φ => G (.var 0 φ)) (G β)) :=
  have ⟨f⟩ := hV
  impI (stroke_A (fun h => .ax (.inl (.leib rfl h))) (fun h => .ax (.inl (.compr h))) f hG β hyp)

/-! ## Extensionality as p. xxxix prints it -/
/-- `infA 0 n` for all n gives the formula with α of the first order: P and Q that agree at the classes of the first order agree at those of
    every order. -/
theorem ext39_of_A (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) (h : ∀ n, BThm E A (infA 0 n)) : BThm E A (ext39 0) :=
  .gen fun P => .gen fun Q => .gen fun F => .ext1 hE _ (.var 0 P) (.var 0 Q)
    (ψ := fun v : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 (.fn1 .ind))] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0) (.var 0 F, ())
    fun n => impI (.gen fun β => infA_put (fun h => wk (hC h)) (wk (h n))
      (φ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .fn1 (.fn1 .ind)] => iff (.app1 v.2.1 v.1) (.app1 v.2.2.1 v.1))
      (⟨0, P⟩, ⟨0, Q⟩, ()) ((Wr.app1 .v1 .v0).iff (.app1 .v2 .v0)) ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩
      (fun α => allE (φ := fun α => iff (.app1 (.var 0 P) (.var 0 α)) (.app1 (.var 0 Q) (.var 0 α))) hyp α) β)
/-- `infA 0 n` for all n is what two things together give: the formula of p. xxxix for functions of classes, everything of the first order,
    and ✱13·101 for functions of classes, both of the first order. -/
theorem both_iff_A (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) :
    (BThm E A (ext39 0) ∧ ∀ n, BThm E A (p13_101 .ind 0 n)) ↔ ∀ n, BThm E A (infA 0 n) :=
  ⟨fun h n => A_of_both hC h.1 (h.2 n), fun h => ⟨ext39_of_A hE hC h, fun n => p13_101_of_infA hC (h n)⟩⟩
/-- For no order of α is the formula a theorem of the larger system, whatever apparent variables are allowed in comprehension. -/
theorem not_ext39 (s d : Nat) : ¬ Provable (Sys s fun _ => True) fun _ => ext39 d := fun H =>
  sysAll_not_infA s (Nat.lt_succ_self d) fun V hV => A_of_both (fun h => .ax (.compr (h.mono (Nat.zero_le s)))) (H V hV)
    (p13_101_of_leib (fun h => .ax (.leib trivial h)) (d + 1))
/-- `wideInd` has it for every order of α. -/
theorem wideInd_ext39 (d : Nat) : Provable wideInd fun _ => ext39 d := fun _ _ => ext39_of_ext (Nat.zero_le d) fun h => .ax (.ext h)
end AppendixB
end PM
