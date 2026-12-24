import PM.Types.Star63To65
import PM.Types.RangeOfSignificance
/-!
  Beside the table of ✱63 to ✱65 (PM/Types/Star63To65.lean; docs/SIGNIFICANCE_63_65.md; claim B17 of docs/PM_CLAIMS.md):

  - `definitions`: the 27 definitions of the three chapters, and of what kind the defined sign is (`definition_kinds`).
  - `check_table_letters`: the letters that the table has as apparent are those that are bound in the formula.
  - `occurrences`: ✱65 with a letter of its own for every occurrence of its typically ambiguous symbol. "Throughout
    this number, R and α do not stand for proper variables, but for typically ambiguous symbols" (p. 434). In ten of the
    eleven propositions the kinds of the occurrences are the same, because the proposition could not be read otherwise.
    In ✱65·15, whose conclusion is a product of two identities, the R of the first and the R of the second may be of
    different kinds (`occurrence_kinds`, `check_two_determinations65_15`). `occurrences_true`: if occurrences of one
    kind have one value, all eleven are true wherever they can be read. That condition is needed (`check_one_value`).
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
  ⟨"63·05", 421, t₁ʻt₁ʻκ, .cls τ, [κ ∶ .cls (.cls (.cls τ))]⟩,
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

/-- **Which letters are real.** In every row of the table the letters listed as apparent are those that stand in an "(x)"
    of the formula, and no letter listed as real does. -/
theorem check_table_letters : (table.all fun r => (r.form.binds.all fun n => inList n r.hidden.keys) &&
    ((r.hidden.keys.all fun n => inList n r.form.binds) &&
      r.shown.keys.all fun n => !inList n r.form.binds)) = true := by decide +kernel

/-! ## ✱65 with a kind and a value for each occurrence

  "Throughout this number, R and α do not stand for proper variables, but for typically ambiguous symbols" (p. 434). One
  letter need not mean one thing, then, wherever it occurs: "When a typically ambiguous symbol, such as 'sm' or 'Nc,'
  occurs more than once in a given context, it must not be assumed, unless required by the conditions of significance,
  that it is to receive the same typical determination in each case" (Vol. II, p. 12). So here each occurrence is a
  letter with a kind and a value of its own. Of the values this is asked, as a condition on what stands for the
  ambiguous symbol: occurrences of one kind have one value. -/

set_option genInjectivity false in
/-- A proposition of ✱65 in which the occurrences of the ambiguous symbol are the letters 20, 21, …, in the order of the
    print. -/
structure Apart where
  /-- PM's number -/
  number : String
  /-- the formula -/
  form : Form
  /-- the patterns of the other letters -/
  letters : Cond
  /-- the patterns of the occurrences -/
  symbol : Cond
  /-- the occurrences that have the pattern of an earlier one, each with the first that has it -/
  joins : List (Nat × Nat)
  /-- the letter that `table65` has for all of them -/
  letter : Nat
/-- The eleven. In ✱65·16 and ✱65·3, a = b = c, the middle term is one occurrence. -/
def occurrences : List Apart :=
  let o (n : Nat) : Sign := .letter (20 + n)
  [⟨"65·13", links [α =ₛ (o 0)₍x₎, α =ₛ tʻx ∩ₛ (o 1), α ⊂ₛ tʻx ∧ₛ α =ₛ (o 2)], [x ∶ τ, α ∶ .cls τ],
      [(20, .cls τ), (21, .cls τ), (22, .cls τ)], [(21, 20), (22, 20)], no β⟩,
    ⟨"65·14", .imp (x ∈ₛ t₀ʻα) ((o 0)⸨x⸩ =ₛ (o 1)₍α₎), [x ∶ τ, α ∶ .cls τ],
      [(20, .cls (.cls τ)), (21, .cls (.cls τ))], [(21, 20)], no γ⟩,
    ⟨"65·15", .imp (x ∈ₛ t₀ʻα) ((o 0)⸨x⸩ᵣ =ₛ (o 1)₍α₎ᵣ ∧ₛ (o 2)⸨x⸤y⸩ =ₛ (o 3)₍α, y₎), [x ∶ τ, y ∶ σ, α ∶ .cls τ],
      [(20, .rel (.cls τ) υ), (21, .rel (.cls τ) υ), (22, .rel (.cls τ) σ), (23, .rel (.cls τ) σ)],
      [(21, 20), (23, 22)], no R⟩,
    ⟨"65·16", .imp (x ∈ₛ t₀ʻα ∧ₛ y ∈ₛ t₀ʻβ) ((o 0)⸨x, y⸩ =ₛ (o 1)⸨x⸤β⸩ =ₛ (o 2)₍α, β₎),
      [x ∶ τ, y ∶ σ, α ∶ .cls τ, β ∶ .cls σ],
      [(20, .rel (.cls τ) (.cls σ)), (21, .rel (.cls τ) (.cls σ)), (22, .rel (.cls τ) (.cls σ))],
      [(21, 20), (22, 20)], no R⟩,
    ⟨"65·2", sgʻ((o 0)₍x, y₎) =ₛ (refₛ (o 1))⸨x⸤y⸩, [x ∶ τ, y ∶ σ], [(20, .rel τ σ), (21, .rel τ σ)], [(21, 20)], no R⟩,
    ⟨"65·21", (o 0)₍x, y₎ =ₛ ((o 1)₍x, y₎)₍x, y₎, [x ∶ τ, y ∶ σ], [(20, .rel τ σ), (21, .rel τ σ)], [(21, 20)], no R⟩,
    ⟨"65·22", (o 0)⸨x, y⸩ =ₛ ((o 1)⸨x, y⸩)⸨x, y⸩, [x ∶ τ, y ∶ σ],
      [(20, .rel (.cls τ) (.cls σ)), (21, .rel (.cls τ) (.cls σ))], [(21, 20)], no R⟩,
    ⟨"65·23", (o 0)⸨x⸤y⸩ =ₛ ((o 1)⸨x⸤y⸩)⸨x⸤y⸩, [x ∶ τ, y ∶ σ], [(20, .rel (.cls τ) σ), (21, .rel (.cls τ) σ)],
      [(21, 20)], no R⟩,
    ⟨"65·24", (o 0)₍x₎ᵣ =ₛ ((o 1)₍x₎ᵣ)₍x₎ᵣ, [x ∶ τ], [(20, .rel τ σ), (21, .rel τ σ)], [(21, 20)], no R⟩,
    ⟨"65·25", (o 0)⸨x⸩ᵣ =ₛ ((o 1)⸨x⸩ᵣ)⸨x⸩ᵣ, [x ∶ τ], [(20, .rel (.cls τ) σ), (21, .rel (.cls τ) σ)], [(21, 20)], no R⟩,
    ⟨"65·3", (o 0)₍β₎ᵣ ʻʻₛ μ =ₛ ((o 1) ʻʻₛ μ)₍β₎ =ₛ (o 2) ʻʻₛ μ ∩ₛ tʻβ, [β ∶ τ, μ ∶ .cls σ],
      [(20, .rel τ σ), (21, .rel τ σ), (22, .rel τ σ)], [(21, 20), (22, 20)], no R⟩]
/-- The kinds of the occurrences and of the other letters. -/
theorem occurrence_kinds : ∀ a, a ∈ occurrences → ∀ Γ : Kinds, Compat Γ a.form ↔
    ∃ τ, Fits Γ.letter τ (a.letters ++ a.symbol) := fun a ha Γ =>
  (condIs_iff (ss := []) (all_true (l := occurrences) (f := fun a => condIs a.form (a.letters ++ a.symbol) [])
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
  refine ⟨Γ, (condIs_iff (ls := [x ∶ τ, y ∶ σ, α ∶ .cls τ, (20, .rel (.cls τ) υ), (21, .rel (.cls τ) υ),
    (22, .rel (.cls τ) σ), (23, .rel (.cls τ) σ)]) (ss := []) (by decide +kernel) Γ).2 ⟨fun n => match n with
      | 2 => .cls (.ind .ind)
      | _ => .ind .ind, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, trivial⟩, fun h => ?_⟩
  exact nomatch (congrArg snd h : Arg.cls (.ind .ind) = .ind .ind)

/-- p with the second letter of each pair in the place of the first, one pair after the other -/
def Form.join : List (Nat × Nat) → Form → Form
  | [], p => p
  | (z, y) :: L, p => join L (p.at z (.letter y))
/-- None of these letters is apparent, at any step. -/
def joinable : List (Nat × Nat) → Form → Bool
  | [], _ => true
  | (z, y) :: L, p => (p.real z && p.real y) && joinable L (p.at z (.letter y))
/-- **One letter for several.** For each pair of the list let the two letters be of one kind and have one value under ρ.
    If p with the one letter for the other is a theorem for the values ρ, so is p. -/
theorem true_of_join {V : Ty → Type} {S : Sys V} {Γ : Kinds} {ρ : Env V Γ} : (L : List (Nat × Nat)) → {p : Form} →
    joinable L p = true → (∀ z y, (z, y) ∈ L → ∃ h : Γ.letter z = Γ.letter y, ρ z = h ▸ ρ y) →
    (∀ r : PReads Γ (p.join L), QThm S (r.den ρ)) → (r : PReads Γ p) → QThm S (r.den ρ)
  | [], _, _, _, t, r => t r
  | (z, y) :: L, p, j, h, t, r => by
    have j := and_true' j
    have ⟨e, v⟩ := h z y (.head _)
    have r' : PReads Γ (p.at z (.letter y)) := .toAt (.letter y rfl) e (fun _ _ => rfl) (fun _ => rfl) r
    have a := true_of_join L j.2 (fun z y m => h z y (.tail _ m)) t r'
    cases r.eq_of (PReads.unAt e r')
    exact .mp a (qiffMp (PReads.den_at e (and_true' j.1).1 (and_true' j.1).2 r' (fun _ _ => rfl) v))
/-- the pattern of the letter n in the list -/
def Cond.pat (n : Nat) : Cond → Option (Pat Nat)
  | [] => none
  | (m, p) :: L => if m = n then some p else pat n L
theorem Fits.pat {F τ : Nat → Arg} {n : Nat} {p : Pat Nat} : (L : Cond) → Fits F τ L → L.pat n = some p →
    F n = p.val τ ∧ inList n L.keys = true
  | (m, q) :: L, h, e => by
    by_cases o : m = n
    · subst o
      have e : some q = some p := (ite_eq_left rfl : (if m = m then some q else Cond.pat m L) = some q).symm.trans e
      cases e; exact ⟨h.1, or_true.2 (.inl (decide_eq_true rfl))⟩
    · have e : Cond.pat n L = some p := (ite_eq_right o : (if m = n then some q else Cond.pat n L) = _).symm.trans e
      have a := Fits.pat L h.2 e
      exact ⟨a.1, or_true.2 (.inr a.2)⟩
/-- The two letters of each pair have one pattern in the list. -/
def samePattern (L : Cond) : List (Nat × Nat) → Bool
  | [] => true
  | (z, y) :: J => (match L.pat z with
    | none => false
    | some p => match L.pat y with
      | none => false
      | some q => decide (p = q)) && samePattern L J
theorem samePattern_mem {L : Cond} : {J : List (Nat × Nat)} → samePattern L J = true → ∀ {z y}, (z, y) ∈ J →
    ∃ p, L.pat z = some p ∧ L.pat y = some p
  | (z, y) :: J, h, _, _, .head _ => by
    have h := (and_true' h).1
    cases e : L.pat z with
    | none => rw [e] at h; cases h
    | some p => cases e' : L.pat y with
      | none => rw [e, e'] at h; cases h
      | some q => rw [e, e'] at h; cases of_decide_eq_true h; exact ⟨p, rfl, rfl⟩
  | _ :: _, h, _, _, .tail _ m => samePattern_mem (and_true' h).2 m
/-- The letters of the list are occurrences of one symbol: those of one kind have one value. -/
def OneSymbol {V : Ty → Type} {Γ : Kinds} (ρ : Env V Γ) (L : List Nat) : Prop :=
  ∀ m n, inList m L = true → inList n L = true → ∀ h : Γ.letter m = Γ.letter n, ρ m = h ▸ ρ n
/-- The letters of L being the occurrences of one symbol in p, p is true wherever it can be read: a theorem at every
    assignment of kinds, for all admissible values at which occurrences of one kind have one value. -/
def EverywhereOneSymbol (p : Form) (L : List Nat) : Prop := ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (Γ : Kinds)
  (r : PReads Γ p) (ρ : Env V Γ), (∀ n, QThm S (QF.symGiven (ρ n))) → OneSymbol ρ L → QThm S (r.den ρ)
/-- With one letter for the occurrences of one pattern the eleven are true wherever they can be read. -/
theorem joined_true : ∀ a, a ∈ occurrences → Everywhere (a.form.join a.joins) := by
  intro a h
  cases h with | head => exact everywhere65_13 x α (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere65_14 x α (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere65_15 x y α (.letter 20) (.letter 22) | tail _ h => ?_
  cases h with | head => exact everywhere65_16 x y α β (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere65_2 x y (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere_limBoth2 (ιʻx) (ιʻy) (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere_limBoth2 (ιʻtʻx) (ιʻtʻy) (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere_limBoth2 (ιʻtʻx) (ιʻy) (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere_limDom2 (ιʻx) (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere_limDom2 (ιʻtʻx) (.letter 20) | tail _ h => ?_
  cases h with | head => exact everywhere65_3 β (.letter 20) μ | tail _ h => cases h
/-- **✱65 as PM reads it.** Let each occurrence of the ambiguous symbol have a kind and a value of its own, and let those
    of one kind have one value. Then each of the eleven is a theorem wherever it can be read, for all admissible values.
    In ✱65·15 the first two occurrences and the last two may then have different kinds, and different values. -/
theorem occurrences_true : ∀ a, a ∈ occurrences → EverywhereOneSymbol a.form a.symbol.keys := by
  intro a ha V S _ Γ r ρ hρ one
  have c := all_true (l := occurrences) (f := fun a => joinable a.joins a.form && samePattern a.symbol a.joins)
    (by decide +kernel) a ha
  have ⟨τ, h⟩ := (occurrence_kinds a ha Γ).1 ⟨r⟩
  have f := ((Fits.append _ _).1 h).2
  refine true_of_join a.joins (and_true' c).1 (fun z y m => ?_) (fun r => joined_true a ha S Γ r ρ hρ) r
  have ⟨p, e, e'⟩ := samePattern_mem (and_true' c).2 m
  have i := Fits.pat _ f e; have i' := Fits.pat _ f e'
  have k : Γ.letter z = Γ.letter y := i.1.trans i'.1.symm
  exact ⟨k, one z y i.2 i'.2 k⟩
open QF in
open Arg (Sym) in
/-- **Why occurrences of one kind are to have one value.** ✱65·14 with a letter for each γ is not a theorem at all
    admissible values, though it can be read only with the two of one kind (`occurrence_kinds`). In the proof there is
    one individual, the first γ is V and the second Λ. Then γ(x) is t't'x, and that is not Λ. -/
theorem check_one_value : ¬ Everywhere (.imp (x ∈ₛ t₀ʻα) ((Sign.letter 20)⸨x⸩ =ₛ (Sign.letter 21)₍α₎)) := fun h => by
  let Γ : Kinds := ⟨fun n => match n with
    | 0 | 1 | 2 => .ind .ind
    | 3 => .cls (.ind .ind)
    | _ + 4 => .cls (.cls (.ind .ind)), fun _ => .ind .ind⟩
  let ρ : Env oneModel.den Γ := fun n => match n with
    | 0 | 1 | 2 => (show oneModel.den .ind from ())
    | 3 => (symNull : Sym oneModel.den (.cls (.ind .ind)))
    | m + 4 => (if m = 16 then symUniv else symNull : Sym oneModel.den (.cls (.cls (.ind .ind))))
  have g := (Arg.isKind (S := redOnly oneModel.den) (.ind .ind)).red_p (show oneModel.den .ind from ())
  let a : Reads Γ x (.ind .ind) := .letter 0 rfl
  let b : Reads Γ α (.cls (.ind .ind)) := .letter 3 rfl
  let r : PReads Γ (.imp (x ∈ₛ t₀ʻα) ((Sign.letter 20)⸨x⸩ =ₛ (Sign.letter 21)₍α₎)) := .or (.neg (.mem a b.t0))
    (.eq (.inter (.letter 20 rfl) a.t.t) (.inter (.letter 21 rfl) b.t))
  exact not_qthm_of_countermodel oneModel (by decide +kernel) (h (redOnly oneModel.den) Γ r ρ fun n => match n with
    | 0 | 1 | 2 => g
    | 3 => qgivenNull
    | m + 4 => by
      show QThm _ (symGiven (if m = 16 then symUniv else symNull : Sym oneModel.den (.cls (.cls (.ind .ind)))))
      split
      · exact qgivenUniv
      · exact qgivenNull)
/-- With the letter of the table for all the occurrences they are the formulas of `table65`, in its order. -/
theorem check_occurrences_rows : (occurrences.map fun a => a.number) = table65.map Row.number ∧
    (occurrences.map fun a => a.form.join (a.symbol.keys.map fun n => (n, a.letter))) = table65.map Row.form :=
  ⟨rfl, by decide +kernel⟩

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
