-- The Lean side of the statement check of `metamath/pm-ramified.mm`'s base (scripts/pm_mm/pm_ramified.py).
-- Run from the repository root: `lake env lean scripts/pm_mm/RamifiedBase.lean` (after `lake build`).
-- It writes nothing and prints one line per statement of the base that comes from PM, each read from the
-- declaration it names as Lean stores it, never from the Metamath file:
--   ENTRY {"label": …, "lean": …, "kind": "ax" | "df", "types": …, "hyps": [...], "stmt": …,
--          "vars": {token: sort}, "dv": [[a, b], ...], "system": [...]}
-- and one line `CTORS [...]` with every constructor of `PM.QThm`, so that pm_ramified.py can require each
-- to be in the base or named as left out (comprehension).
--
-- `ax`: a constructor of `PM.QThm` (✱1·1–✱1·6, ✱10·1, ✱10·11, ✱10·12, ✱12·1, ✱12·11), its type at the fixed
-- types named in `types` (every `{τ : Ty}` is instantiated, never a type variable). Each
-- binder `QThm S X` is a hypothesis `|- X`, a binder `∀ y, QThm S X` a hypothesis `|- X` whose y is bound
-- there; the conclusion is `|- X`. A binder `S.red = true` is the system's flag, printed under `system`.
-- `df`: a definition of `PM.QF` (✱1·01, ✱3·01, ✱4·01, ✱10·01–✱10·03, ✱11·01–✱11·06, ✱13·01) at those
-- types, as the judgment `|- [ c x… =Df body ]`, body being the definition's stored value.
--
-- Formulas are printed in the file's notation: a real function variable is a
-- term applied to variables, `φ y` printing `( ph y )`, `φ x y` `( ( ph2 x ) y )`; `fun x => p` prints
-- `( \ x . p )`; `.app1 f x` prints `( f! x )`, `.app2 f x y` `( f!! x y )`; `.all φ` `( all ph )`; the defined
-- signs print as `( ex ph )`, `( fimp ph ps )`, `( fiff ph ps )`, `( all2 ph2 )`, `( all3 ph3 )`,
-- `( ex2 ph2 )`, `( ex3 ph3 )`, `( fimp2 ph2 ps2 )`, `( fiff2 ph2 ps2 )`, `( x = y )`, and ⊃ . ≡ as pm.mm
-- prints them. Anything else is refused (the run fails).
--
-- Variables: a binder's name (φ ψ χ θ as ph ps ch th, a prime as p: e' as ep) and a suffix for its sort, so
-- that one token has one sort: formulas, individuals and functions of one individual none; predicative
-- functions of an individual `!`, of two `!!`; functions of two or three individuals `2`, `3`; functions of a
-- predicative function of an individual `'`, of two `''`. A token printed with two sorts fails the run. A
-- bound name that a variable in scope already prints as is printed with the first spare name of its sort
-- that none does (`spare`, `freshName`; ExportRamified.lean names its binders the same way).
--
-- Theorems: with PM_MM_RAMIFIED_THMS naming a file of labels (one per line, as ExportRamified.lean labels a
-- theorem at its types), each is printed as a constructor is, kind `thm`, at those types; a binder
-- `[Reducibility S]` is printed under `system`. One that cannot be printed is a line `THMFAIL {label,
-- reason}`. scripts/pm_mm/pm_ramified.py compares each with the theorem the file proves under that label.
-- A label `t4_71` names a ✱1–✱5 theorem of `PM.Thm` over `PM.F` (those Part 1 adds to pm.mm); its formulas
-- print as `PM.QF`'s do, a definition that is not one of PM's signs (`s4_71`) unfolded.
--
-- Distinct variables: for each binder (a `fun`, or the `∀` of a hypothesis) and each other variable printed
-- inside its scope, a `$d` pair, unless the two are of different sorts that can never contain each other
-- (an individual and a predicative function: terms of those sorts are variables only).
import Lean
import PM.Star13
open Lean Meta

namespace PMRamifiedBase

def version : String := "0.3.0"

def tyInd : Expr := mkConst ``PM.Ty.ind
def tyP1 : Expr := mkApp (mkConst ``PM.Ty.pred1) tyInd
def tyP2 : Expr := mkApp2 (mkConst ``PM.Ty.pred2) tyInd tyInd

/-- The statements of the base that come from PM: label, Lean constant, kind, and the types its
    `Ty` binders are instantiated at, in order. -/
def entries : List (String × Name × String × List Expr) :=
  [("ax-mp", ``PM.QThm.mp, "ax", []), ("ax-taut", ``PM.QThm.taut, "ax", []),
   ("ax-add", ``PM.QThm.add, "ax", []), ("ax-perm", ``PM.QThm.perm, "ax", []),
   ("ax-assoc", ``PM.QThm.assoc, "ax", []), ("ax-sum", ``PM.QThm.sum, "ax", []),
   ("df-imp", ``PM.QF.imp, "df", []), ("df-and", ``PM.QF.and, "df", []), ("df-iff", ``PM.QF.iff, "df", []),
   ("ax-10.1", ``PM.QThm.inst, "ax", [tyInd]), ("ax-10.11", ``PM.QThm.gen, "ax", [tyInd]),
   ("ax-10.12", ``PM.QThm.distrib, "ax", [tyInd]),
   ("ax-10.1-p1", ``PM.QThm.inst, "ax", [tyP1]), ("ax-10.11-p1", ``PM.QThm.gen, "ax", [tyP1]),
   ("ax-10.12-p1", ``PM.QThm.distrib, "ax", [tyP1]),
   ("ax-12.1", ``PM.QThm.red1, "ax", [tyInd]), ("ax-12.11", ``PM.QThm.red2, "ax", [tyInd, tyInd]),
   ("df-ex", ``PM.QF.ex, "df", [tyInd]), ("df-ex-p1", ``PM.QF.ex, "df", [tyP1]),
   ("df-ex-p2", ``PM.QF.ex, "df", [tyP2]),
   ("df-fimp", ``PM.QF.fimp, "df", [tyInd]), ("df-fimp-p1", ``PM.QF.fimp, "df", [tyP1]),
   ("df-fiff", ``PM.QF.fiff, "df", [tyInd]), ("df-fiff-p1", ``PM.QF.fiff, "df", [tyP1]),
   ("df-all2", ``PM.QF.all2, "df", [tyInd, tyInd]), ("df-all3", ``PM.QF.all3, "df", [tyInd, tyInd, tyInd]),
   ("df-ex2", ``PM.QF.ex2, "df", [tyInd, tyInd]), ("df-ex3", ``PM.QF.ex3, "df", [tyInd, tyInd, tyInd]),
   ("df-fimp2", ``PM.QF.fimp2, "df", [tyInd, tyInd]), ("df-fiff2", ``PM.QF.fiff2, "df", [tyInd, tyInd]),
   ("df-ident", ``PM.QF.ident, "df", [tyInd])]

/-- The sort of a variable of type `t`: `wff`, `ind`, `p1`, `p2`, or `ab` and one digit per argument of a
    real function variable (0 an individual, 1 or 2 a predicative function of one or two individuals). -/
partial def sortOf (t : Expr) : MetaM String := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``PM.QF 1 || t.isConstOf ``PM.F then return "wff"
  if t.isForall then
    let r ← forallTelescope t fun xs b => do
      unless b.isAppOfArity ``PM.QF 1 do throwError "base: not a formula-valued function: {← ppExpr t}"
      let mut s := "ab"
      for x in xs do
        match ← sortOf (← inferType x) with
        | "ind" => s := s ++ "0"
        | "p1" => s := s ++ "1"
        | "p2" => s := s ++ "2"
        | k => throwError "base: an argument of sort {k} in {← ppExpr t}"
      return s
    return r
  if t.isApp && t.getAppFn.isFVar && t.getAppNumArgs == 1 then
    let τ := t.appArg!
    if ← isDefEq τ tyInd then return "ind"
    if ← isDefEq τ tyP1 then return "p1"
    if ← isDefEq τ tyP2 then return "p2"
    throwError "base: a variable of a type the file does not use: {← ppExpr τ}"
  throwError "base: no sort for {← ppExpr t}"

def suffix : String → String
  | "p1" => "!" | "p2" => "!!" | "ab00" => "2" | "ab000" => "3" | "ab1" => "'" | "ab2" => "''"
  | _ => ""

def stem (n : Name) : MetaM String := do
  if n.hasMacroScopes then throwError "base: an inaccessible binder name {n}"
  let s := match n.toString with
    | "φ" => "ph" | "ψ" => "ps" | "χ" => "ch" | "θ" => "th" | s => s.replace "'" "p"
  unless s.length > 0 && s.all (fun c => c.isAlpha) do throwError "base: binder name {n} is not a token stem"
  return s

/-- Names a binder may be printed with instead of its own, by sort (as ExportRamified.lean's `spare`). -/
def spare : String → List Name
  | "ind" => [`x, `y, `z, `w, `u, `v, `t, `i, `j, `k, `m, `n, `o]
  | "p1" => [`x, `y, `z, `w, `f, `g, `φ, `ψ, `m, `n, `o, `h, `k]
  | "ab0" => [`φ, `ψ, `χ, `θ]
  | _ => []

structure St where
  sorts : Std.HashMap String String := {}
  dv : Array (String × String) := #[]
  scope : Array String := #[]       -- tokens of the free variables and the binders around the current point

abbrev M := StateRefT St MetaM

/-- The token of a local variable, recorded with its sort; two sorts for one token fail. -/
def varTok (x : Expr) : M (String × String) := do
  let d ← x.fvarId!.getDecl
  let k ← sortOf d.type
  let t := (← stem d.userName) ++ suffix k
  let st ← get
  if let some k' := st.sorts.get? t then
    if k' != k then throwError "base: token {t} printed with two sorts, {k'} and {k}"
  modify fun s => { s with sorts := s.sorts.insert t k }
  return (t, k)

/-- A local of the formula language: a formula, a variable `V τ`, or a real function variable. -/
def isVarType (t : Expr) : MetaM Bool := do
  if t.isAppOfArity ``PM.QF 1 || t.isConstOf ``PM.F then return true
  if t.isApp && t.getAppFn.isFVar && t.getAppNumArgs == 1 then return true
  if t.isForall then
    let r : Bool ← forallTelescope t fun xs b => do
      let mut ok : Bool := b.isAppOfArity ``PM.QF 1
      for x in xs do
        let tx ← inferType x
        ok := ok && tx.isApp && tx.getAppFn.isFVar && tx.getAppNumArgs == 1
      pure ok
    return r
  return false

def atomic (k : String) : Bool := k == "ind" || k == "p1" || k == "p2"

/-- Record the $d pairs of a binder `b` (sort `kb`) with the variables `occ` printed in its scope. -/
def bindDv (b kb : String) (occ : Array (String × String)) : M Unit := do
  for (v, kv) in occ do
    if v == b then continue
    if atomic kv && kv != kb then continue
    let p := if b < v then (b, v) else (v, b)
    unless (← get).dv.contains p do modify fun s => { s with dv := s.dv.push p }

/-- The name a binder of type `ty` is printed with: its own, unless a variable in scope already prints as that
    token, then the first spare name that does not (ExportRamified.lean's `freshName`, so that the two
    printers agree). -/
def freshName (n : Name) (ty : Expr) : M Name := do
  let k ← sortOf ty
  let scope := (← get).scope
  if !scope.contains ((← stem n) ++ suffix k) then return n
  for m in spare k do
    if !scope.contains ((← stem m) ++ suffix k) then return m
  throwError "base: no name for a variable of sort {k} outside {scope}"

/-- Print a formula or a term; returns the text and the variables (token, sort) it contains. -/
partial def fml (e : Expr) : M (String × Array (String × String)) := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .fvar _ => let (t, k) ← varTok e; return (t, #[(t, k)])
  | .lam n ty b _ =>
    withLocalDeclD (← freshName n ty) ty fun x => do
      let (t, k) ← varTok x
      modify fun s => { s with scope := s.scope.push t }
      let (bs, occ) ← fml (b.instantiate1 x)
      modify fun s => { s with scope := s.scope.pop }
      bindDv t k occ
      return (s!"( \\ {t} . {bs} )", occ.push (t, k))
  | _ =>
    let f := e.getAppFn
    let as := e.getAppArgs
    match f with
    | .const c _ =>
      let un (op : String) (i : Nat) : M (String × Array (String × String)) := do
        let (a, o) ← fml as[i]!; return (s!"{op}{a}", o)
      let pre (op : String) (is : List Nat) : M (String × Array (String × String)) := do
        let mut s := s!"( {op}"
        let mut o : Array (String × String) := #[]
        for i in is do
          let (a, oa) ← fml as[i]!
          s := s ++ " " ++ a; o := o ++ oa
        return (s ++ " )", o)
      let bin (op : String) (i j : Nat) : M (String × Array (String × String)) := do
        let (a, oa) ← fml as[i]!
        let (b, ob) ← fml as[j]!
        return (s!"( {a} {op} {b} )", oa ++ ob)
      if c == ``PM.QF.neg && as.size == 2 then return ← un "-. " 1
      if c == ``PM.QF.or && as.size == 3 then return ← bin "\\/" 1 2
      if c == ``PM.QF.imp && as.size == 3 then return ← bin "->" 1 2
      if c == ``PM.QF.and && as.size == 3 then return ← bin "/\\" 1 2
      if c == ``PM.QF.iff && as.size == 3 then return ← bin "<->" 1 2
      if c == ``PM.QF.all && as.size == 3 then return ← pre "all" [2]
      if c == ``PM.QF.app1 && as.size == 5 then
        let (fs, of) ← fml as[3]!
        let (xs, ox) ← fml as[4]!
        return (s!"( {fs} {xs} )", of ++ ox)
      if c == ``PM.QF.app2 && as.size == 7 then
        let (fs, of) ← fml as[4]!
        let (xs, ox) ← fml as[5]!
        let (ys, oy) ← fml as[6]!
        return (s!"( {fs} {xs} {ys} )", of ++ ox ++ oy)
      if c == ``PM.QF.ex && as.size == 3 then return ← pre "ex" [2]
      if c == ``PM.QF.fimp && as.size == 4 then return ← pre "fimp" [2, 3]
      if c == ``PM.QF.fiff && as.size == 4 then return ← pre "fiff" [2, 3]
      if c == ``PM.QF.all2 && as.size == 4 then return ← pre "all2" [3]
      if c == ``PM.QF.all3 && as.size == 5 then return ← pre "all3" [4]
      if c == ``PM.QF.ex2 && as.size == 4 then return ← pre "ex2" [3]
      if c == ``PM.QF.ex3 && as.size == 5 then return ← pre "ex3" [4]
      if c == ``PM.QF.fimp2 && as.size == 5 then return ← pre "fimp2" [3, 4]
      if c == ``PM.QF.fiff2 && as.size == 5 then return ← pre "fiff2" [3, 4]
      if c == ``PM.QF.ident && as.size == 4 then return ← bin "=" 2 3
      if c == ``PM.F.neg && as.size == 1 then return ← un "-. " 0
      if c == ``PM.F.or && as.size == 2 then return ← bin "\\/" 0 1
      if c == ``PM.F.imp && as.size == 2 then return ← bin "->" 0 1
      if c == ``PM.F.and && as.size == 2 then return ← bin "/\\" 0 1
      if c == ``PM.F.iff && as.size == 2 then return ← bin "<->" 0 1
      if (← inferType e).isConstOf ``PM.F && !(`PM.F).isPrefixOf c then
        if let some e' ← unfoldDefinition? e then return ← fml e'
      throwError "base: cannot print {← ppExpr e}"
    | .fvar _ =>
      let (s0, o0) ← fml f
      let mut s := s0
      let mut o := o0
      for a in as do
        let (t, oa) ← fml a
        s := s!"( {s} {t} )"; o := o ++ oa
      return (s, o)
    | _ => throwError "base: cannot print {← ppExpr e}"

/-- `QThm S X` ↦ X, and `Thm X` ↦ X. -/
def qthmArg? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``PM.QThm 3 || t.isAppOfArity ``PM.Thm 1 then some t.appArg! else none

/-- A hypothesis ∀ y, … QThm S X: `|- X`, its y bound there (in scope while X is printed, each named by
    `freshName`), with a `$d` of each y and the variables of X; none if it does not conclude a `QThm`. -/
partial def hypBinders (t : Expr) (bound : Array (String × String)) : M (Option String) := do
  match t.consumeMData with
  | .forallE n d b _ =>
    withLocalDeclD (← freshName n d) d fun y => do
      let (tok, k) ← varTok y
      modify fun s => { s with scope := s.scope.push tok }
      hypBinders (b.instantiate1 y) (bound.push (tok, k))
  | b =>
    let some a := qthmArg? b | return none
    let (s, occ) ← fml a
    for (tok, k) in bound do bindDv tok k occ
    return some s!"|- {s}"

/-- Instantiate the leading binders of `t` (a type or a value): a binder of type `Ty` with the next of
    `tys`, any other with a new local, then run `k` on the locals and the rest. -/
partial def telescope (t : Expr) (tys : List Expr) (isLam : Bool) (acc : Array Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let t := t.consumeMData
  match t, isLam with
  | .forallE n d b bi, false | .lam n d b bi, true =>
    if d.isConstOf ``PM.Ty then
      match tys with
      | τ :: rest => telescope (b.instantiate1 τ) rest isLam acc k
      | [] => throwError "base: more Ty binders than types given"
    else withLocalDecl n bi d fun x => telescope (b.instantiate1 x) tys isLam (acc.push x) k
  | _, _ =>
    unless tys.isEmpty do throwError "base: fewer Ty binders than types given"
    k acc t

def jsonOf (label lean kind : String) (tys : List Expr) (hyps : Array String) (stmt : String) (st : St)
    (system : Array String) : MetaM Json := do
  let mut ts : Array Json := #[]
  for τ in tys do ts := ts.push (toJson (toString (← ppExpr τ)))
  let vars := Json.mkObj (st.sorts.toList.map fun (t, k) => (t, toJson k))
  let dvs := st.dv.map fun (a, b) => toJson #[a, b]
  return Json.mkObj [("label", toJson label), ("lean", toJson lean), ("kind", toJson kind),
    ("types", toJson ts), ("hyps", toJson hyps), ("stmt", toJson stmt), ("vars", vars),
    ("dv", Json.arr dvs), ("system", toJson system)]

/-- A constructor of `QThm` at the given types. -/
def axEntry (label : String) (c : Name) (tys : List Expr) (kind : String := "ax") : MetaM Json := do
  let info ← getConstInfo c
  telescope info.type tys false #[] fun xs body => do
    let some concl := qthmArg? body | throwError "base: {c} does not conclude a QThm"
    let go : M (Array String × String × Array String) := do
      -- the free variables first, so that a bound name equal to one of them is printed with a spare name
      for x in xs do
        if ← isVarType (← inferType x) then
          let (tok, _) ← varTok x
          modify fun s => { s with scope := s.scope.push tok }
      let mut hyps : Array String := #[]
      let mut system : Array String := #[]
      for x in xs do
        let t ← inferType x
        if let some a := qthmArg? t then
          let (s, _) ← fml a
          hyps := hyps.push s!"|- {s}"
        else if t.isAppOfArity ``Eq 3 then
          system := system.push (toString (← ppExpr t))
        else if t.isAppOfArity ``PM.Reducibility 2 then
          system := system.push "Reducibility S"
        else if t.isForall && (← forallTelescope t fun _ b => pure (qthmArg? b).isSome) then
          let scope0 := (← get).scope
          let r ← hypBinders t #[]
          modify fun s => { s with scope := scope0 }
          if let some s := r then hyps := hyps.push s
      let (s, _) ← fml concl
      return (hyps, s!"|- {s}", system)
    let ((hyps, stmt, system), st) ← go.run {}
    jsonOf label c.toString kind tys hyps stmt st system

/-- A definition of `PM.QF` at the given types, as a judgment. -/
def dfEntry (label : String) (c : Name) (tys : List Expr) : MetaM Json := do
  let info ← getConstInfo c
  let some v := info.value? | throwError "base: {c} has no value"
  telescope v tys true #[] fun xs body => do
    let lhs := mkAppN (mkConst c (info.levelParams.map mkLevelParam)) (← allArgs info.type tys xs)
    let go : M String := do
      for x in xs do
        if ← isVarType (← inferType x) then
          let (tok, _) ← varTok x
          modify fun s => { s with scope := s.scope.push tok }
      let (l, _) ← fml lhs
      let (r, _) ← fml body
      return s!"|- [ {l} =Df {r} ]"
    let (stmt, st) ← go.run {}
    jsonOf label c.toString "df" tys #[] stmt st #[]
where
  /-- The arguments of `c` in order: the given types where its type has a `Ty` binder, the locals
      elsewhere. -/
  allArgs (t : Expr) (tys : List Expr) (xs : Array Expr) : MetaM (Array Expr) := do
    let mut out : Array Expr := #[]
    let mut t := t
    let mut tys := tys
    let mut i := 0
    repeat
      match t.consumeMData with
      | .forallE _ d b _ =>
        if d.isConstOf ``PM.Ty then
          match tys with
          | τ :: rest => out := out.push τ; t := b.instantiate1 τ; tys := rest
          | [] => throwError "base: more Ty binders than types given"
        else
          let x := xs[i]!
          out := out.push x; t := b.instantiate1 x; i := i + 1
      | _ => break
    return out

/-- An exported theorem's label (ExportRamified.lean's `label`): its Lean name without `PM.`, then its
    types if they are not all individuals; the theorem and those types. -/
def thmOf (label : String) : MetaM (Name × List Expr) := do
  let parts := label.splitOn "-"
  let n := (`PM).append parts.head!.toName
  let info ← getConstInfo n
  let mut k := 0
  let mut t := info.type
  repeat
    match t.consumeMData with
    | .forallE _ d b _ =>
      if d.isConstOf ``PM.Ty then k := k + 1
      t := b
    | _ => break
  let tags := parts.tail
  if tags.isEmpty then return (n, List.replicate k tyInd)
  unless tags.length == k do throwError "base: {label} names {tags.length} types for {k} Ty binders"
  let tyOf : String → MetaM Expr
    | "ind" => pure tyInd | "p1" => pure tyP1 | "p2" => pure tyP2
    | g => throwError "base: no type {g}"
  return (n, ← tags.mapM tyOf)

end PMRamifiedBase

open PMRamifiedBase in
#eval show MetaM Unit from do
  for (label, c, kind, tys) in entries do
    let j ← if kind == "ax" then axEntry label c tys else dfEntry label c tys
    IO.println s!"ENTRY {j.compress}"
  -- the exported theorems named in the file PM_MM_RAMIFIED_THMS (one label per line), each as `ax` prints a
  -- constructor, kind `thm`; one it cannot print is a line THMFAIL with the reason
  if let some f ← IO.getEnv "PM_MM_RAMIFIED_THMS" then
    for l in (← IO.FS.lines f) do
      let l := l.trimAscii.toString
      if l.isEmpty then continue
      try
        let (n, tys) ← thmOf l
        IO.println s!"ENTRY {(← axEntry l n tys "thm").compress}"
      catch e =>
        IO.println s!"THMFAIL {(Json.mkObj [("label", toJson l), ("reason", toJson (← e.toMessageData.toString))]).compress}"
  let ind ← getConstInfoInduct ``PM.QThm
  IO.println s!"CTORS {(toJson (ind.ctors.toArray.map (·.toString))).compress}"
  IO.println s!"RamifiedBase {version}: {entries.length} statements printed"
