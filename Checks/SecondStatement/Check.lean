import SecondStatement.ByHand
import SecondStatement.Theirs.Star50to53
import SecondStatement.Theirs.Star60to62
/-!
  Runs the comparison for the chapters named in the environment variable SECOND_CHAPTERS ("30 31"), row by row of
  data/second_statement.tsv, and does the two controls: one altered statement of the other model for each row but two, and
  five altered statements of ours, none of which may pass. An error for every row that is not as the table says, and for
  every row where a search did not come to an end. scripts/second_statement.py runs it and adds the figures up.
-/
open Lean Meta Elab Command
set_option maxHeartbeats 0

namespace Second
/-- theirs, with the class and the relation that ours has put for `b73Corr` and `b73Sm`, is ours; and the two are equivalent -/
def Link.similarity : Link := fun S a b => do
  let c ← Core.transform a (pre := fun e => do
    if e.isAppOfArity ``PM.b73Corr 6 then
      return .visit (mkApp e.appArg! (mkAppN (mkConst ``PM.QF.symCorr) (e.getAppArgs.extract 0 5))).headBeta
    if e.isAppOf ``PM.b73Sm then return .done (mkAppN (mkConst ``PM.QF.symSim) e.getAppArgs)
    return .continue)
  unless ← isDefEq c b do throwError "not ours but for the scope"
  return some (← (Repl.go S (← instantiateMVars a) (← instantiateMVars b)).run {}, #[])
/-- what joins the two formulas, if they are not one -/
def linkOf (n by_ : String) : Option Link := match (by_.splitOn ";").head! with
  | "brackets" => some .brackets
  | "similarity" => some .similarity
  | "scope" | "relative product" => some (.theorem n)
  | _ => none

/-! ## The control: an altered statement -/
/-- signs of one type, each with the one put for it -/
def swaps : List (Name × Name) :=
  let l := [(``PM.QF.and, ``PM.QF.or), (``PM.QF.imp, ``PM.QF.iff), (``PM.QF.ex, ``PM.QF.all), (``PM.QF.symEx, ``PM.QF.symAll),
    (``PM.QF.symEq, ``PM.QF.symNe), (``PM.QF.symInter, ``PM.QF.symUnion), (``PM.QF.symRInter, ``PM.QF.symRUnion),
    (``PM.QF.symNull, ``PM.QF.symUniv)]
  l ++ l.map fun (a, b) => (b, a)
/-- The statement with one sign of its formula changed, the i-th, or with the whole denied if it has no such sign or if
    `deny`. -/
def altered (ty : Expr) (i : Nat) (deny : Bool) : MetaM Expr := forallTelescope ty fun xs tb => do
  let φ := tb.getArg! 2
  let count ← IO.mkRef 0
  let walk (at_ : Nat) : MetaM Expr := do
    count.set 0
    Core.transform φ (post := fun e => do
      if let .const c us := e then if let some (_, d) := swaps.find? (·.1 == c) then
        let k ← count.get; count.set (k + 1)
        if k == at_ then return .done (.const d us)
      return .done e)
  discard <| walk (10 ^ 9)
  let n ← count.get
  let φ' ← if n == 0 || deny then mkAppM ``PM.QF.neg #[φ] else walk (i % n)
  check φ'
  mkForallFVars xs (mkApp tb.appFn! φ')

/-! ## A row -/
/-- what a search found: a proof, that there is none, or that it did not come to an end within its steps -/
inductive Tried where
  | found (f : Found)
  | none
  | unfinished
def Tried.get? : Tried → Option Found | .found f => some f | _ => Option.none
def attempt (steps : Nat) (x : MetaM Found) : MetaM Tried := withoutModifyingEnv do
  let s ← saveState
  tryCatchRuntimeEx (do return .found (← withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := steps * 1000000 }) x))
    fun e => do s.restore; return if e.isRuntime then .unfinished else .none
def full (r : Option Found) : Bool := r.any (·.missing.isEmpty)
/-- That a search did not come to an end shows nothing: such a row is reported apart, and fails. -/
def undecided : String := "UNDECIDED"
def Tried.open? : Tried → Bool | .unfinished => true | _ => false
/-- Theirs from ours, and ours from theirs, which is a hypothesis: at the reducible definitions first, as is quicker. -/
def both (steps : Nat) (t c : Expr) (l : Link) : MetaM (Tried × Tried) := do
  let o ← inferType c
  let run (x : MetaM Found) : MetaM Tried := do
    let r ← attempt steps (withReducible x)
    if full r.get? then return r
    attempt steps x   -- what fails at the reducible definitions is decided here
  let a ← run (derive c o t l true)
  let b ← run <| withLocalDeclD `h t fun h => do
    let r ← derive h t o l false
    return { r with proof := ← if r.missing.isEmpty then mkLambdaFVars #[h] r.proof else pure c }
  return (a, b)
/-- adds the proof as a theorem: the kernel checks it -/
def keep (n : Name) (t : Expr) (r : Option Found) : MetaM Unit := do
  let some r := r | throwError "nothing found"
  addDecl (.thmDecl { name := n, levelParams := [], type := t, value := ← instantiateMVars r.proof })
/-- For the verdict "different": the two formulas, for the same letters, taken at terms, with every sign written out down to the
    connectives, the quantifiers and the values of functions. None if they differ then. No search is made, so that this is
    decided. -/
def oneFormula (t o : Expr) : MetaM (Option String) := do
  let atTerm (e : Expr) : MetaM (Array Expr × Expr) := do
    let (ms, _, b) ← forallMetaTelescope e
    return (ms, b)
  let (ms, tb) ← atTerm t; let (os, ob) ← atTerm o
  withLocalDeclD `V (← mkArrow (mkConst ``PM.Ty) (mkSort 1)) fun V => do
    let fill (xs : Array Expr) (given : Array Expr) : MetaM (Array Expr) := do
      let mut letters := #[]
      for m in xs do
        let d ← instantiateMVars (← inferType m)
        if d.isConstOf ``PM.Arg then m.mvarId!.assign (mkApp (mkConst ``PM.Arg.ind) (mkConst ``PM.Ty.ind))
        else if ← isDefEq d (← inferType V) then m.mvarId!.assign V
        else letters := letters.push m
      let mut used := #[]
      for m in letters do
        let d ← instantiateMVars (← inferType m)
        if ← isProp d then continue
        for x in given do unless used.contains x || (← m.mvarId!.isAssigned) do
          if ← isDefEq (← inferType x) d then m.mvarId!.assign x; used := used.push x
      return letters
    let left ← fill ms #[]
    let mut ds : Array (Name × (Array Expr → MetaM Expr)) := #[]
    for m in left do
      let d ← instantiateMVars (← inferType m); let k := ds.size
      ds := ds.push (Name.mkSimple s!"x{k}", fun xs => return d.replace fun e => (left.toList.take k |>.idxOf? e).map (xs[·]!))
    withLocalDeclsD ds fun xs => do
      for m in left, x in xs do m.mvarId!.assign x
      discard <| fill os xs
      let write (b : Expr) : MetaM Expr := do withReducible <| Meta.reduce (skipTypes := false) (← instantiateMVars (b.getArg! 2))
      let a ← write tb; let b ← write ob
      if a.hasExprMVar || b.hasExprMVar then return some "a letter of the one is not in the other"
      let signs := #[``PM.QF.neg, ``PM.QF.or, ``PM.QF.all]
      for e in [a, b] do for c in e.getUsedConstants do
        if (`PM.QF).isPrefixOf c && !(signs.contains c) then
          unless (← getConstInfo c).isCtor do return some s!"{c} is not written out"
      return if a == b then some "is one formula" else none
/-- Is the reason that a row gives for "ours wider" true of the two statements? -/
def because (r : String) (t o : Expr) : MetaM Bool := do
  let has (e : Expr) (ns : List Name) := (e.find? fun x => ns.any x.isConstOf).isSome
  let red (e : Expr) := has e [``PM.Reducibility]
  let letters (e : Expr) : MetaM Nat := forallTelescope e fun xs _ => xs.foldlM (init := 0) fun k x => do
    let d ← inferType x
    return if (← isProp d) || d.isConstOf ``PM.Arg || d.isConstOf ``PM.Ty then k else k + 1
  match (r.splitOn "; ").getLast! with
  | "no axiom of reducibility" => return red t && !red o
  | "two letters where the print has one" => return red t == red o && (← letters t) < (← letters o)
  | _ => return false
/-- The numbered theorem is the second theorem with less said, and with nothing else changed: the second gives the
    numbered one's formula, letter by letter; what it wants besides is, for the types, only that there is something of a
    type, for κ, only that some φ! gives κ, which follows from ours, and for ♀ nothing. -/
def restricts (reason : String) (thm numType : Expr) : MetaM (Option String) := do
  let ty ← inferType thm
  match ← attempt 400 (derive thm ty numType .same true) with
  | .unfinished => return some undecided
  | .none => return some "the numbered theorem is not the second one with less said"
  | .found r => match reason with
    | "the types of the other terms" =>
      return if !r.missing.isEmpty && !r.missing.contains true then none else some "the second theorem wants something else than a term"
    | "the premise on κ" =>
      unless r.missing == #[true] do return some "the second theorem wants something else than one premise"
      -- that premise, from the numbered theorem's
      let ok ← forallTelescope numType fun xs _ => do
        let (ms, _, b) ← forallMetaTelescope ty
        unless ← isDefEq b (← instantiateForall numType xs) do return false
        for m in ms do unless ← m.mvarId!.isAssigned do
          let d ← instantiateMVars (← inferType m)
          if (← isClass? d).isSome then m.mvarId!.assign (← synthInstance d)
          else if ← isProp d then
            unless (← byLemma ``PM.qgivenOfClsExt d (among xs)).isSome do return false
          else return false
        return true
      return if ok then none else some "the premise on κ is not the numbered theorem's"
    | "the condition on ♀" =>
      return if r.missing.isEmpty then none else some "the second theorem wants something"
    | _ => return some s!"no such reason: {reason}"
def row (n verdict by_ widened : String) (thm : Name) (i : Nat) : MetaM (Option String) := do
  let t ← theirs n; let l := (linkOf n by_).getD .same
  let nm (s : String) := `Second ++ Name.mkSimple s!"{s}_{n}"
  let bad (s : String) : MetaM (Option String) := return some s
  if by_ == "types" then
    -- the theorem of ByHand.lean says that the two whole statements are equivalent
    let ty ← inferType (mkConst (nm "iff"))
    unless ty.isAppOfArity ``Iff 2 && ty.appFn!.appArg! == t && ty.appArg! == (← getConstInfo thm).type do
      return ← bad "the theorem is of other statements"
    return none
  if verdict == "different" then
    if let some e ← oneFormula t (← getConstInfo thm).type then return ← bad e
    unless ← isDefEq (← getConstInfo (nm "theirs")).type t do return ← bad "the theorem is of another statement"
    return none
  let (a, b) ← both 400 t (mkConst thm) l
  if a.open? || b.open? then return ← bad undecided
  let a := a.get?; let b := b.get?
  -- a link is named only where the two formulas are not one
  if (linkOf n by_).isSome then
    let (a, b) ← both 400 t (mkConst thm) .same
    if a.open? || b.open? then return ← bad undecided
    if a.get?.isSome || b.get?.isSome then return ← bad s!"is one formula, without {by_}"
  if verdict == "ours wider" then
    unless full a do return ← bad "theirs does not follow by instances"
    if full b then return ← bad "ours is not the wider"
    unless ← because by_ t (← getConstInfo thm).type do return ← bad s!"the reason is not true: {by_}"
    keep (nm "theirs") t a
  else if verdict == "check, term" then
    unless full b do return ← bad "the check theorem does not follow"
    let some r := a | return ← bad "not the formula of the check theorem"
    if r.missing.isEmpty then return ← bad "no term is missing"
    if r.missing.contains true then return ← bad "a premise is missing, not a term"
    keep (nm "ours") (← mkArrow t (← getConstInfo thm).type) b
  else
    unless full a && full b do return ← bad s!"theirs from ours {full a}, ours from theirs {full b}"
    let other := a.any (·.other) || b.any (·.other)
    if other != (by_ == "premise") then return ← bad s!"a premise in its other form: {other}"
    keep (nm "theirs") t a
    keep (nm "ours") (← mkArrow t (← getConstInfo thm).type) b
  -- a second theorem is compared only where the numbered one will not do, and that one is the second with less said
  if verdict.startsWith "check" then
    let (a, b) ← both 400 t (mkConst (ours n)) l
    if a.open? || b.open? then return ← bad undecided
    if full a.get? && full b.get? then return ← bad "the numbered theorem says the same"
    if let some e ← restricts widened (mkConst thm) (← getConstInfo (ours n)).type then return ← bad e
  -- the control
  for k in [0:3] do
    match ← both 5 (← altered t (i + k) (k == 2)) (mkConst thm) l with
    | (.none, .none) => return some "ok"
    | (.found _, _) | (_, .found _) => return ← bad "THE ALTERED STATEMENT PASSED"
    | _ => continue
  bad s!"{undecided}: none of three altered statements"
/-! ## The control: faults in ours -/
section
open PM QF Arg
variable {V : Ty → Type}
/-- ✱37·2 as it is, by which the others are judged -/
def right_37_2 : Prop := ∀ {a b : Ty} {S : Sys V} [Reducibility S] (P : V a → V b → QF V) (α β : V b → QF V),
  QThm S (imp (α ⊂ β) (P ʻʻ α ⊂ P ʻʻ β))
/-- a letter: the last β is α -/
def letter_37_2 : Prop := ∀ {a b : Ty} {S : Sys V} [Reducibility S] (P : V a → V b → QF V) (α β : V b → QF V),
  QThm S (imp (α ⊂ β) (P ʻʻ α ⊂ P ʻʻ α))
/-- a type: R relates things of one type -/
def type_35_41 : Prop := ∀ {a : Ty} {S : Sys V} [Reducibility S] (α α' : V a → QF V) (R : V a → V a → QF V),
  QThm S (relEq ((α ∪ α') ↿ R) (α ↿ R ⊍ α' ↿ R))
/-- a premise: it is not said that Q is given -/
def premise_43_1 : Prop := ∀ {k l m : Arg} {S : Sys V} [Reducibility S] (P : Sym V (.rel k m)) (R : Sym V (.rel k l))
  (Q : Sym V (.rel l m)), QThm S (iff (symHolds P (symProdL R) Q) (P =ₖ R ❘ₖ Q))
/-- a printed hypothesis: that y is in ᗡ'R is left out -/
def hypothesis_71_31 : Prop := ∀ {k l : Arg} {S : Sys V} [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
  QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (R ʻₖ y) fun x => symHolds x R y))
/-- a letter in a numbered theorem that has a wider one beside it: Q for the last R -/
def numbered_50_76 : Prop := ∀ {k l : Arg} {S : Sys V} [Reducibility S] {P R Q : Sym V (.rel k l)} (_ : QThm S (symGiven P))
  (_ : QThm S (symGiven R)), QThm S (iff (symProdL (m := l) P =ₖ symProdL R) (P =ₖ Q))
end
/-- Taken as proved, is it the other model's statement? Only `right_37_2` may be. And is `numbered_50_76` the second theorem
    of ✱50·76 with less said? -/
def fault (n what : String) : MetaM String := do
  let some o := (← getConstInfo (`Second ++ Name.mkSimple s!"{what}_{n}")).value? | throwError "no such fault"
  let o ← lambdaTelescope o fun xs b => mkForallFVars xs b
  if what == "numbered" then
    return match ← restricts "the types of the other terms" (mkConst ``PM.check_star50_76_any_type) o with
      | some e => if e == undecided then undecided else "refused"
      | none => "passed"
  withLocalDeclD `h o fun h => do
    match ← both 400 (← theirs n) h .same with
    | (.unfinished, _) | (_, .unfinished) => return undecided
    | (a, b) => return if full a.get? && full b.get? then "passed" else "refused"
end Second

run_cmd liftTermElabM do
  let some cs ← IO.getEnv "SECOND_CHAPTERS" | throwError "SECOND_CHAPTERS is not set"
  let cs := cs.splitOn " "
  let lines := ((← IO.FS.readFile "data/second_statement.tsv").splitOn "\n").drop 1
  let mut i := 0
  for l in lines do
    let [n, verdict, by_, thm, widened] := l.splitOn "\t" | continue
    i := i + 1
    let n := (n.drop 1).toString.replace "·" "_"
    unless cs.contains (n.splitOn "_").head! do continue
    let r ← try Second.row n verdict by_ widened (`PM ++ Name.mkSimple thm) (i * 7) catch e => pure (some s!"{(← e.toMessageData.toString).take 300}")
    match r with
    | none => IO.println s!"ROW\t{n}\t{verdict}\tnot altered"
    | some "ok" => IO.println s!"ROW\t{n}\t{verdict}\taltered"
    | some e => IO.println s!"FAILED\t{n}\t{verdict}\t{e}"
  for (n, what) in [("37_2", "right"), ("37_2", "letter"), ("35_41", "type"), ("43_1", "premise"), ("71_31", "hypothesis"), ("50_76", "numbered")] do
    if cs.contains (n.splitOn "_").head! then
      IO.println s!"FAULT\t{n}\t{what}\t{← liftMetaM (Second.fault n what)}"
  -- what the theorems found rest on
  let mut n := 0
  for (c, info) in (← getEnv).constants.toList do
    if info matches .thmInfo _ then
      if ["theirs_", "ours_", "iff_"].any fun p => (`Second).isPrefixOf c && c.getString!.startsWith p then
        for a in ← collectAxioms c do IO.println s!"FAILED\t{c}\trests on the axiom {a}"
        n := n + 1
  IO.println s!"THEOREMS\t{n}"
