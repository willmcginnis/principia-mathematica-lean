import PM.Types.Star63To65
/-!
  Beside the table of ✱63 to ✱65 (PM/Types/Star63To65.lean; docs/SIGNIFICANCE_63_65.md; claim B17 of docs/PM_CLAIMS.md):

  - `definitions`: the 27 definitions of the three chapters, and of what kind the defined sign is (`definition_kinds`).
  - `occurrences`: ✱65 with a letter of its own for every occurrence of its typically ambiguous symbol. "Throughout
    this number, R and α do not stand for proper variables, but for typically ambiguous symbols" (p. 434). In ten of the
    eleven propositions the kinds of the occurrences are the same, because the proposition could not be read otherwise.
    In ✱65·15, a product of two identities, the R of the first and the R of the second may be of different kinds
    (`occurrence_kinds`, `check_two_determinations65_15`).
  - `Narrower`: three Dem.s in ✱63 and ✱64 cite a proposition for a part of it. The part can be read wherever what is
    proved can be read, and the whole cannot (`cites63_391`, `cites64_62`, `cites64_63`).
  - `check_note63_31`: PM's note on the use of ✱10·221 in the Dem. of ✱63·31 (p. 424).

  Every declaration here uses no axiom.
-/
namespace PM
namespace Signif
open Print

/-! ## The definitions -/

set_option genInjectivity false in
/-- A definition: its number and page, the definiens, its kind, and the kinds of its letters. -/
structure Defn where
  /-- PM's number -/
  number : String
  /-- the page of the 1910 print -/
  page : Nat
  /-- the definiens -/
  sign : Sign
  /-- the pattern of its kind -/
  value : Pat Nat
  /-- the patterns of its letters -/
  letters : Cond
/-- t₃'κ = t₁'t₂'κ (✱63·051) -/
abbrev t₃ (κ : Sign) : Sign := t₁ (t₂ κ)
/-- ✱63·01 to ·051, ✱64·01 to ·041, ✱65·01 to ·04 and ·1 to ·12 -/
def definitions : List Defn := [
  ⟨"63·01", 421, ιʻx ∪ₛ −ₛιʻx, .cls τ, [x ∶ τ]⟩,
  ⟨"63·011", 421, tʻx, .cls τ, [x ∶ τ]⟩,
  ⟨"63·02", 421, α ∪ₛ −ₛα, .cls τ, [α ∶ .cls τ]⟩,
  ⟨"63·03", 421, t₀ʻsₛʻκ, .cls τ, [κ ∶ .cls (.cls τ)]⟩,
  ⟨"63·04", 421, tʻtʻx, .cls (.cls τ), [x ∶ τ]⟩,
  ⟨"63·041", 421, tʻt²ʻx, .cls (.cls (.cls τ)), [x ∶ τ]⟩,
  ⟨"63·05", 422, t₁ʻt₁ʻκ, .cls τ, [κ ∶ .cls (.cls (.cls τ))]⟩,
  ⟨"63·051", 422, t₁ʻt₂ʻκ, .cls τ, [κ ∶ .cls (.cls (.cls (.cls τ)))]⟩,
  ⟨"64·01", 430, tʻ(t₀ʻα ↑ₛ t₀ʻα), .cls (.rel τ τ), [α ∶ .cls τ]⟩,
  ⟨"64·011", 430, tʻ(tʻx ↑ₛ tʻx), .cls (.rel τ τ), [x ∶ τ]⟩,
  ⟨"64·012", 430, tʻ(tʻx ↑ₛ t²ʻx), .cls (.rel τ (.cls τ)), [x ∶ τ]⟩,
  ⟨"64·013", 430, tʻ(t²ʻx ↑ₛ tʻx), .cls (.rel (.cls τ) τ), [x ∶ τ]⟩,
  ⟨"64·014", 430, tʻ(t²ʻx ↑ₛ t²ʻx), .cls (.rel (.cls τ) (.cls τ)), [x ∶ τ]⟩,
  ⟨"64·02", 430, tʻ(t₀ʻα ↑ₛ t₁ʻα), .cls (.rel (.cls τ) τ), [α ∶ .cls (.cls τ)]⟩,
  ⟨"64·021", 430, tʻ(t₁ʻα ↑ₛ t₀ʻα), .cls (.rel τ (.cls τ)), [α ∶ .cls (.cls τ)]⟩,
  ⟨"64·022", 430, tʻ(t₁ʻα ↑ₛ t₁ʻα), .cls (.rel τ τ), [α ∶ .cls (.cls τ)]⟩,
  ⟨"64·03", 430, tʻ(t₀ʻα ↑ₛ tʻα), .cls (.rel τ (.cls τ)), [α ∶ .cls τ]⟩,
  ⟨"64·031", 430, tʻ(t₁ʻα ↑ₛ tʻα), .cls (.rel τ (.cls (.cls τ))), [α ∶ .cls (.cls τ)]⟩,
  ⟨"64·04", 430, tʻ(tʻα ↑ₛ t₀ʻα), .cls (.rel (.cls τ) τ), [α ∶ .cls τ]⟩,
  ⟨"64·041", 430, tʻ(tʻα ↑ₛ t₁ʻα), .cls (.rel (.cls (.cls τ)) τ), [α ∶ .cls (.cls τ)]⟩,
  ⟨"65·01", 435, α ∩ₛ tʻx, .cls τ, [α ∶ .cls τ, x ∶ τ]⟩,
  ⟨"65·02", 435, α ∩ₛ tʻtʻx, .cls (.cls τ), [α ∶ .cls (.cls τ), x ∶ τ]⟩,
  ⟨"65·03", 435, Sign.limDom (tʻx) R, .rel τ σ, [R ∶ .rel τ σ, x ∶ τ]⟩,
  ⟨"65·04", 435, Sign.limDom (t²ʻx) R, .rel (.cls τ) σ, [R ∶ .rel (.cls τ) σ, x ∶ τ]⟩,
  ⟨"65·1", 435, Sign.limBoth (tʻx) R (tʻy), .rel τ σ, [R ∶ .rel τ σ, x ∶ τ, y ∶ σ]⟩,
  ⟨"65·11", 435, Sign.limBoth (t²ʻx) R (tʻy), .rel (.cls τ) σ, [R ∶ .rel (.cls τ) σ, x ∶ τ, y ∶ σ]⟩,
  ⟨"65·12", 435, Sign.limBoth (t²ʻx) R (t²ʻy), .rel (.cls τ) (.cls σ), [R ∶ .rel (.cls τ) (.cls σ), x ∶ τ, y ∶ σ]⟩]
/-- **What the definitions fix.** Let w be a letter that does not occur in the definiens (the letter 20). "w is the
    thing defined" can be read just when the kinds of the letters come from their patterns and that of w from the
    pattern of the definiens. -/
theorem definition_kinds : ∀ d, d ∈ definitions → ∀ Γ : Kinds, Compat Γ (.eq (.letter 20) d.sign) ↔
    ∃ τ, Γ.letter 20 = d.value.val τ ∧ Fits Γ.letter τ d.letters := fun d hd Γ =>
  (condIs_iff (ss := []) (all_true (l := definitions)
    (f := fun d => condIs (.eq (.letter 20) d.sign) ((20, d.value) :: d.letters) []) (by decide +kernel) d hd) Γ).trans
    ⟨fun ⟨τ, h, _⟩ => ⟨τ, h⟩, fun ⟨τ, h⟩ => ⟨τ, h, trivial⟩⟩
theorem check_definitions_length : definitions.length = 27 := by decide +kernel

/-! ## ✱65 with a kind for each occurrence -/

set_option genInjectivity false in
/-- A proposition of ✱65 in which the occurrences of the ambiguous symbol are the letters 20, 21, …, in the order of the
    print. -/
structure Apart where
  /-- PM's number -/
  number : String
  /-- the formula -/
  form : Form
  /-- the patterns of the occurrences -/
  symbol : Cond
  /-- the patterns of the other letters -/
  letters : Cond
/-- The eleven. In ✱65·16 and ✱65·3, a = b = c, the middle term is one occurrence. -/
def occurrences : List Apart :=
  let o (n : Nat) : Sign := .letter (20 + n)
  [⟨"65·13", links [α =ₛ (o 0)₍x₎, α =ₛ tʻx ∩ₛ (o 1), α ⊂ₛ tʻx ∧ₛ α =ₛ (o 2)], [(20, .cls τ), (21, .cls τ), (22,
      .cls τ)],
      [x ∶ τ, α ∶ .cls τ]⟩,
    ⟨"65·14", .imp (x ∈ₛ t₀ʻα) ((o 0)⸨x⸩ =ₛ (o 1)₍α₎), [(20, .cls (.cls τ)), (21, .cls (.cls τ))], [x ∶ τ, α ∶ .cls τ]⟩,
    ⟨"65·15", .imp (x ∈ₛ t₀ʻα) ((o 0)⸨x⸩ᵣ =ₛ (o 1)₍α₎ᵣ ∧ₛ (o 2)⸨x⸤y⸩ =ₛ (o 3)₍α, y₎),
      [(20, .rel (.cls τ) σ), (21, .rel (.cls τ) σ), (22, .rel (.cls τ) υ), (23, .rel (.cls τ) υ)],
      [x ∶ τ, y ∶ υ, α ∶ .cls τ]⟩,
    ⟨"65·16", .imp (x ∈ₛ t₀ʻα ∧ₛ y ∈ₛ t₀ʻβ) ((o 0)⸨x, y⸩ =ₛ (o 1)⸨x⸤β⸩ =ₛ (o 2)₍α, β₎),
      [(20, .rel (.cls τ) (.cls σ)), (21, .rel (.cls τ) (.cls σ)), (22, .rel (.cls τ) (.cls σ))],
      [x ∶ τ, y ∶ σ, α ∶ .cls τ, β ∶ .cls σ]⟩,
    ⟨"65·2", sgʻ((o 0)₍x, y₎) =ₛ (refₛ (o 1))⸨x⸤y⸩, [(20, .rel τ σ), (21, .rel τ σ)], [x ∶ τ, y ∶ σ]⟩,
    ⟨"65·21", (o 0)₍x, y₎ =ₛ ((o 1)₍x, y₎)₍x, y₎, [(20, .rel τ σ), (21, .rel τ σ)], [x ∶ τ, y ∶ σ]⟩,
    ⟨"65·22", (o 0)⸨x, y⸩ =ₛ ((o 1)⸨x, y⸩)⸨x, y⸩, [(20, .rel (.cls τ) (.cls σ)), (21, .rel (.cls τ) (.cls σ))],
      [x ∶ τ, y ∶ σ]⟩,
    ⟨"65·23", (o 0)⸨x⸤y⸩ =ₛ ((o 1)⸨x⸤y⸩)⸨x⸤y⸩, [(20, .rel (.cls τ) σ), (21, .rel (.cls τ) σ)], [x ∶ τ, y ∶ σ]⟩,
    ⟨"65·24", (o 0)₍x₎ᵣ =ₛ ((o 1)₍x₎ᵣ)₍x₎ᵣ, [(20, .rel τ σ), (21, .rel τ σ)], [x ∶ τ]⟩,
    ⟨"65·25", (o 0)⸨x⸩ᵣ =ₛ ((o 1)⸨x⸩ᵣ)⸨x⸩ᵣ, [(20, .rel (.cls τ) σ), (21, .rel (.cls τ) σ)], [x ∶ τ]⟩,
    ⟨"65·3", (o 0)₍β₎ᵣ ʻʻₛ μ =ₛ ((o 1) ʻʻₛ μ)₍β₎ =ₛ (o 2) ʻʻₛ μ ∩ₛ tʻβ, [(20, .rel τ σ), (21, .rel τ σ), (22,
        .rel τ σ)],
      [β ∶ τ, μ ∶ .cls σ]⟩]
/-- The kinds of the occurrences and of the other letters. -/
theorem occurrence_kinds : ∀ a, a ∈ occurrences → ∀ Γ : Kinds, Compat Γ a.form ↔
    ∃ τ, Fits Γ.letter τ (a.symbol ++ a.letters) := fun a ha Γ =>
  (condIs_iff (ss := []) (all_true (l := occurrences) (f := fun a => condIs a.form (a.symbol ++ a.letters) [])
    (by decide +kernel) a ha) Γ).trans ⟨fun ⟨τ, h, _⟩ => ⟨τ, h⟩, fun ⟨τ, h⟩ => ⟨τ, h, trivial⟩⟩
/-- All the patterns are one. -/
def onePattern : Cond → Bool
  | [] => true
  | (_, p) :: L => (Cond.pats L).all fun q => decide (p = q)
/-- In every one but ✱65·15 the occurrences have one pattern. -/
theorem check_occurrences_one :
    (occurrences.map fun a => onePattern a.symbol) = [true, true, false, true, true, true, true, true, true, true,
        true] := by
  decide +kernel
/-- **✱65·15 can be read with two determinations of R**: here x and y are individuals, and the first R relates
    classes of individuals to classes of individuals, the second to individuals. -/
theorem check_two_determinations65_15 : ∃ Γ : Kinds, Compat Γ (.imp (x ∈ₛ t₀ʻα)
    ((Sign.letter 20)⸨x⸩ᵣ =ₛ (Sign.letter 21)₍α₎ᵣ ∧ₛ (Sign.letter 22)⸨x⸤y⸩ =ₛ (Sign.letter 23)₍α, y₎)) ∧
    Γ.letter 20 ≠ Γ.letter 22 := by
  let Γ : Kinds := ⟨fun n => match n with
    | 3 => .cls (.ind .ind)
    | 20 => .rel (.cls (.ind .ind)) (.cls (.ind .ind))
    | 21 => .rel (.cls (.ind .ind)) (.cls (.ind .ind))
    | 22 => .rel (.cls (.ind .ind)) (.ind .ind)
    | 23 => .rel (.cls (.ind .ind)) (.ind .ind)
    | _ => .ind .ind, fun _ => .ind .ind⟩
  refine ⟨Γ, (condIs_iff (ls := [(20, .rel (.cls τ) σ), (21, .rel (.cls τ) σ), (22, .rel (.cls τ) υ), (23,
      .rel (.cls τ) υ),
    x ∶ τ, y ∶ υ, α ∶ .cls τ]) (ss := []) (by decide +kernel) Γ).2 ⟨fun n => match n with
      | 1 => .cls (.ind .ind)
      | _ => .ind .ind, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, trivial⟩, fun h => ?_⟩
  exact nomatch (congrArg snd h : Arg.cls (.ind .ind) = .ind .ind)

/-! ## What the Dem.s cite

  Whether the premisses of a proof can be read wherever its conclusion can is not to be seen from the table alone: it
  depends on what is put for the letters of the proposition cited. These three were found by reading the Dem.s of the
  three chapters. In each the citation is to a chain of equivalences or a product, of which one part is used, and
  another part asks for more. PM often cites a whole number for one part, and says of ✱64·231 that what its last part
  asks for "is not required by the rest of the proposition" (p. 429). -/

/-- p can be read at some assignment at which q cannot, and wherever p can be read, q' can. -/
def Narrower (p q q' : Form) : Prop := (∃ Γ, Compat Γ p ∧ ¬ Compat Γ q) ∧ ∀ Γ, Compat Γ p → Compat Γ q'
/-- **✱63·391**, t'x = t'y . ≡ . t²'x = t²'y, cites ✱63·39 with t'x and t'y for κ and λ. That has t₁'t'x in it and
    can be read only when x is a class. What is used is ✱63·37, t₀'κ = t₀'λ . ≡ . t'κ = t'λ. -/
theorem cites63_391 : Narrower (.iff (tʻx =ₛ tʻy) (t²ʻx =ₛ t²ʻy))
    (links [t₁ʻtʻx =ₛ t₁ʻtʻy, t₀ʻtʻx =ₛ t₀ʻtʻy, tʻtʻx =ₛ tʻtʻy]) (.iff (t₀ʻtʻx =ₛ t₀ʻtʻy) (tʻtʻx =ₛ tʻtʻy)) := by
  have a := fun Γ => condIs_iff (p := .iff (tʻx =ₛ tʻy) (t²ʻx =ₛ t²ʻy)) (ls := [x ∶ τ, y ∶ τ]) (ss := [])
      (by decide +kernel) Γ
  have b := fun Γ => condIs_iff (p := links [t₁ʻtʻx =ₛ t₁ʻtʻy, t₀ʻtʻx =ₛ t₀ʻtʻy, tʻtʻx =ₛ tʻtʻy])
    (ls := [x ∶ .cls τ, y ∶ .cls τ]) (ss := []) (by decide +kernel) Γ
  have c := fun Γ => condIs_iff (p := .iff (t₀ʻtʻx =ₛ t₀ʻtʻy) (tʻtʻx =ₛ tʻtʻy)) (ls := [x ∶ τ, y ∶ τ]) (ss := [])
    (by decide +kernel) Γ
  exact ⟨⟨⟨fun _ => .ind .ind, fun _ => .ind .ind⟩, (a _).2 ⟨fun _ => .ind .ind, ⟨rfl, rfl, trivial⟩, trivial⟩,
    fun h => ((b _).1 h).elim fun _ h => nomatch h.1.1⟩, fun Γ h => (c Γ).2 ((a Γ).1 h)⟩
/-- An assignment under which P and Q relate individuals to classes, α is a class of individuals and β one of
    classes. -/
def unlike : Kinds := ⟨fun n => match n with
  | 3 => .cls (.ind .ind)
  | 4 => .cls (.cls (.ind .ind))
  | _ => .rel (.ind .ind) (.cls (.ind .ind)), fun _ => .ind .ind⟩
/-- **✱64·62** cites ✱64·231, with P for R. The part C'P ∈ t'C'Q can be read only when P and Q relate things of one
    kind, and ✱64·62 can be read of any two relations of the same two kinds. What is used is the part about D'P and
    ᗡ'P. -/
theorem cites64_62 : Narrower (links [DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ, P ∈ₛ tʻQ, tʻP =ₛ tʻQ])
    (.imp (P ∈ₛ tʻQ) (DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ ∧ₛ CʻP ∈ₛ tʻCʻQ)) (.imp (P ∈ₛ tʻQ) (DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ))
        := by
  have a := fun Γ => condIs_iff (p := links [DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ, P ∈ₛ tʻQ, tʻP =ₛ tʻQ])
    (ls := [P ∶ .rel τ σ, Q ∶ .rel τ σ]) (ss := []) (by decide +kernel) Γ
  have b := fun Γ => condIs_iff (p := .imp (P ∈ₛ tʻQ) (DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ ∧ₛ CʻP ∈ₛ tʻCʻQ))
    (ls := [P ∶ .rel τ τ, Q ∶ .rel τ τ]) (ss := []) (by decide +kernel) Γ
  have c := fun Γ => condIs_iff (p := .imp (P ∈ₛ tʻQ) (DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ))
    (ls := [P ∶ .rel τ σ, Q ∶ .rel τ σ]) (ss := []) (by decide +kernel) Γ
  exact ⟨⟨unlike, (a _).2 ⟨fun n => match n with
      | 0 => .ind .ind
      | _ => .cls (.ind .ind), ⟨rfl, rfl, trivial⟩, trivial⟩,
    fun h => ((b _).1 h).elim fun _ h => nomatch (rel_iff.1 h.1.1).1.trans (rel_iff.1 h.1.1).2.symm⟩,
    fun Γ h => (c Γ).2 ((a Γ).1 h)⟩
/-- **✱64·63** cites ✱64·231 with P for R and t₀'α ↑ t₀'β for Q. So α and β would have to be classes of things of one
    kind, which ✱64·63 does not ask. -/
theorem cites64_63 : Narrower (links [DʻP ∈ₛ tʻα ∧ₛ ᗡʻP ∈ₛ tʻβ, tʻP =ₛ tʻ(α ↑ₛ β), P ∈ₛ tʻ(α ↑ₛ β)])
    (.imp (P ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)) (DʻP ∈ₛ tʻDʻ(t₀ʻα ↑ₛ t₀ʻβ) ∧ₛ ᗡʻP ∈ₛ tʻᗡʻ(t₀ʻα ↑ₛ t₀ʻβ) ∧ₛ
      CʻP ∈ₛ tʻCʻ(t₀ʻα ↑ₛ t₀ʻβ)))
    (.imp (P ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)) (DʻP ∈ₛ tʻDʻ(t₀ʻα ↑ₛ t₀ʻβ) ∧ₛ ᗡʻP ∈ₛ tʻᗡʻ(t₀ʻα ↑ₛ t₀ʻβ))) := by
  have a := fun Γ => condIs_iff (p := links [DʻP ∈ₛ tʻα ∧ₛ ᗡʻP ∈ₛ tʻβ, tʻP =ₛ tʻ(α ↑ₛ β), P ∈ₛ tʻ(α ↑ₛ β)])
    (ls := [P ∶ .rel τ σ, α ∶ .cls τ, β ∶ .cls σ]) (ss := []) (by decide +kernel) Γ
  have b := fun Γ => condIs_iff (p := .imp (P ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)) (DʻP ∈ₛ tʻDʻ(t₀ʻα ↑ₛ t₀ʻβ) ∧ₛ
      ᗡʻP ∈ₛ tʻᗡʻ(t₀ʻα ↑ₛ t₀ʻβ) ∧ₛ CʻP ∈ₛ tʻCʻ(t₀ʻα ↑ₛ t₀ʻβ)))
    (ls := [P ∶ .rel τ τ, α ∶ .cls τ, β ∶ .cls τ]) (ss := []) (by decide +kernel) Γ
  have c := fun Γ => condIs_iff (p := .imp (P ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)) (DʻP ∈ₛ tʻDʻ(t₀ʻα ↑ₛ t₀ʻβ) ∧ₛ
      ᗡʻP ∈ₛ tʻᗡʻ(t₀ʻα ↑ₛ t₀ʻβ))) (ls := [P ∶ .rel τ σ, α ∶ .cls τ, β ∶ .cls σ]) (ss := []) (by decide +kernel) Γ
  exact ⟨⟨unlike, (a _).2 ⟨fun n => match n with
      | 0 => .ind .ind
      | _ => .cls (.ind .ind), ⟨rfl, rfl, rfl, trivial⟩, trivial⟩,
    fun h => ((b _).1 h).elim fun _ h => nomatch (rel_iff.1 h.1.1).1.trans (rel_iff.1 h.1.1).2.symm⟩,
    fun Γ h => (c Γ).2 ((a Γ).1 h)⟩
/-- "Note that the use of ✱10·221 in the above proof depends upon the fact that x ∈ s'κ occurs both in (2) and in
    (3), so that these are both of the form f(x ∈ s'κ)" (p. 424, on ✱63·31). Here (2), x ∈ s'κ . ∨ . x ∈ s'−κ, (3), x
    ∈ s'κ . ∨ . x ∈ −s'κ, and x ∈ s'κ can each be read under the same assignments. So the product of (2) and (3) can
    be read wherever either can. -/
theorem check_note63_31 (Γ : Kinds) :
    (Compat Γ (.or (x ∈ₛ sₛʻκ) (x ∈ₛ sₛʻ−ₛκ)) ↔ Compat Γ (x ∈ₛ sₛʻκ)) ∧
      (Compat Γ (.or (x ∈ₛ sₛʻκ) (x ∈ₛ −ₛsₛʻκ)) ↔ Compat Γ (x ∈ₛ sₛʻκ)) := by
  have a := condIs_iff (p := .or (x ∈ₛ sₛʻκ) (x ∈ₛ sₛʻ−ₛκ)) (ls := [x ∶ τ, κ ∶ .cls (.cls τ)]) (ss := [])
      (by decide +kernel) Γ
  have b := condIs_iff (p := .or (x ∈ₛ sₛʻκ) (x ∈ₛ −ₛsₛʻκ)) (ls := [x ∶ τ, κ ∶ .cls (.cls τ)]) (ss := [])
      (by decide +kernel) Γ
  have c := condIs_iff (p := x ∈ₛ sₛʻκ) (ls := [x ∶ τ, κ ∶ .cls (.cls τ)]) (ss := []) (by decide +kernel) Γ
  exact ⟨a.trans c.symm, b.trans c.symm⟩
end Signif
end PM
