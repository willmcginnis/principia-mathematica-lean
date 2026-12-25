import PM.Star37
/-!
  ✱38: relations and classes derived from a double descriptive function (1910 print, pp. 311–313; summary pp. 311–312,
  numbered items pp. 312–313). The print has 16 numbered items: the definitions ✱38·01 to ✱38·03 (p. 312) and 13
  propositions, ✱38·1 to ✱38·31. All 13 are proved here.

  "A double descriptive function is a non-propositional function of two arguments, such as α ∩ β, α ∪ β, R ∩̇ S, R ⊍ S,
  R | S, α ↿ R, R ↾ α, R ⥏ α. The propositions of the present number apply to all such functions" (p. 311). PM writes
  x ♀ y, "where '♀' stands for any such sign as ∩, ∪, ∩̇, ⊍, |, ↿, ↾, ⥏, or any functional sign to be hereafter defined
  and satisfying the condition (x, y) . E!(x ♀ y)", and defines
    ✱38·01   x♀ = ûŷ(u = x ♀ y)       Df   (`QF.opLeft op x`)
    ✱38·02   ♀y = ûx̂(u = x ♀ y)       Df   (`QF.opRight op y`)
    ✱38·03   α ♀,, y = ♀y''α          Df   (`QF.opImg op α y`)
  Each is a macro, as in the earlier files.

  Kinds of argument. In PM's own examples x, y and x ♀ y are classes or relations, and by ✱38·03 x ♀ y may be a class
  of classes, a class of relations and so on. The letters x, y, u of ✱38 are therefore of any kind. `Arg` lists the
  kinds: the terms of a type, the classes of any kind of thing, and the relations of any kind of thing to any other.
  For each, `Arg.Sym` is what stands for a symbol of the kind, `Arg.app` is the symbol that a predicative function
  gives, and `Arg.el k X f` is f{X}, the expression that PM's definition of the symbol gives (✱20·01, ✱20·08, ✱21·01,
  ✱21·08). For the kinds met in ✱20 to ✱37 these are the macros of the earlier files, `cls`, `rel`, `clsCls`, `relCI`
  and the others (`check_star38_kinds`), so that a proposition of ✱38 at ∩ or | is one in the notation of those files.
  Every kind of the list has the laws of PM/Kinds.lean (`Arg.isKind`, `Arg.isCls`, `Arg.isRel`). No rule and no
  primitive is added.

  The sign ♀. PM's ♀ stands in for other signs. Here it is not a sign of the system either, but a Lean variable: `op`
  is any Lean function of a symbol of a kind k and a symbol of a kind l whose value x ♀ y is a symbol of a kind m; ∩,
  ∪, ∩̇, ⊍, |, ↿, ↾ and ⥏ are such functions in the earlier files. `Double S op` is the condition on it, in three
  parts:
  - (x, y) . E!(x ♀ y), PM's condition (p. 311), read as (x, y) . E!(ιu)(u = x ♀ y);
  - x = x' . ⊃ . x ♀ y = x' ♀ y;
  - y = y' . ⊃ . x ♀ y = x ♀ y'.

  PM defines E! for descriptions only (✱14·02), and x ♀ y is a class or a relation in its examples. Landini argues
  that "E!(x ♀ y)" is ungrammatical, since x ♀ y is not a description. In its place he expects E!x♀'y, which is
  ✱38·12, and at the sign | he expects E!(ιT)(T = R | S), which has the form of the reading taken here ("A Note on
  Principia's ✱38 on Operations", Russell: the Journal of Bertrand Russell Studies, vol. 41, no. 2, doi
  10.15173/russell.v41i2.5046).

  PM does not print the second and third part. PM treats a function of a class as extensional (✱20·11, p. 200), and
  puts equals for equals in it by ✱20·18, and by ✱21·18 for a relation; a Lean function need not have the property.
  Where x and y are terms the two parts follow by ✱13·12, and PM's condition is the whole of the premise
  (`Double.ofTerms`). Where x ♀ y is a term, a class of terms or a relation between terms, E!(ιu)(u = x ♀ y) is a
  theorem for every Lean function (`qsymE_iff` with `Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`), and the two
  parts are the whole condition. The second part is needed: for α ♀ β = ẑ(tagExpr α), a class of terms formed by a
  Lean function that is not extensional, PM's printed condition holds (`check_star38_tagged_E`) and ✱38·101 is not a
  theorem of any system (`not_qthm_star38_101_tagged`). The third part is the like condition on y; no counter-model
  for it is given here.

  The condition is proved for the eight signs that PM names, for classes of terms and relations between terms
  (`Double.inter` to `Double.limFld`), for a function of two classes of terms whose value is a class of terms and which
  is formed as `ClsExpr` allows, in each of its arguments (`Double.ofClsExpr`), and for α ♀,, y where x ♀ y has it
  (`Double.img`), as p. 312 says. ✱38·2 asks nothing of ♀, and ✱38·31 need not (`check_star38_31_any_operation`).
  Conversely, suppose ✱38·1, ✱38·101 and the first part of ✱38·12 for every u and for
  all x and y that predicative functions give: the three parts follow for such x and y (`check_star38_double_needed`).

  The other reading, x ♀ y as a description (ιv)Φ(v, x, y) like the R'y of ✱30, is at the end of the file. There x ♀ y
  has a scope, and ✱38·1 to ✱38·131 are proved separately (`check_star38_1_desc` and those after it). `Double.ofDesc`
  proves the condition for α ♀,, y, which gives ✱38·22, ✱38·23 and the first links of ✱38·3 and ✱38·31.
  The function was taken for the numbered propositions because PM's own examples are classes and relations, which are
  functions of this sort here, and because an instance is then a proposition about α ∩ β itself. With the description
  it would be about (ιγ)(γ = α ∩ β).

  Real letters. Six propositions have a premise that certain real letters are given by some predicative function, for y
  (∃φ) . y = φ! (`symGiven`): y in ✱38·1, x in ✱38·101, x and y in ✱38·11 and ✱38·12, α and y in ✱38·22 and ✱38·23. For a term, a
  class of terms and a relation between terms it is a theorem (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`;
  ✱12·1, ✱12·11). For a class of classes, or a class of any other kind of thing, it holds when the defining function
  is extensional (`Arg.given_of_ext`), which PM treats as automatic (✱20·11, p. 200). It is proved for every class of
  classes of terms that `ClsExpr` builds and for every class of relations between terms that `RelExpr` builds
  (`Arg.given_clsExpr`, `Arg.given_relExpr`), so for these letters the six hold as printed for a sign ♀ satisfying
  `Double`. The premise on κ in ✱37·71 is of this sort. Each of the six propositions implies it
  (`check_star38_1_given_needed` and those after it), and without it the six are not theorems for every Lean function
  (the counter-models at the end). No other letter has a premise: u, x in ✱38·1, y in ✱38·101, and the letters of the
  other seven propositions may be any Lean function that stands for a symbol of the kind.

  Scope, as in PM/Star33.lean: the smallest printed proposition a description occurs in, and of several the one
  written first has the larger scope. A chain of identities is the product of its links (✱38·11, ✱38·22, ✱38·3), and
  the three links of ✱38·31 are grouped from the left.

  The statements and the Dem. of ✱38·24 were read from the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription, and the print is followed. The transcription has = for the ≡ of ✱38·131, and in
  ✱38·3 "γ = α ♀,, γ" for "γ = α ♀,, y" and "γ ∈ β" for the second "y ∈ β". The Errata page of Vol I and Whitehead and
  Russell's lists in Vol II and Vol III have no entry for these pages.

  PM gives ✱38·24 a Dem. and the others a bracketed hint, and each proof is built from these. Its docstring describes
  some differences. A proposition that PM cites for relations between terms is replaced by its analogue for any kind.
  `data/star38_ledger.json` records, per proposition, which cited propositions are used, which are not and what stands
  in their place, and which further ones the proof uses. Steps done silently are those of PM/Star11.lean's header and
  of PM/Star14.lean's.

  Names: `q38_1` is ✱38·1, and so on. `x ♀ y` is written for `op x y` in this file.
-/
namespace PM
open QF

/-! ## Kinds of argument -/

-- without the injectivity lemmas of the constructors, which Lean would prove by propext and which nothing here uses
set_option genInjectivity false in
/-- A kind of argument: the terms of a type, the classes of things of a kind, the relations of things of one kind to
    things of another. -/
inductive Arg where
  /-- the terms of the type a -/
  | ind (a : Ty) : Arg
  /-- the classes of things of the kind k -/
  | cls (k : Arg) : Arg
  /-- the relations of things of the kind k to things of the kind l -/
  | rel (k l : Arg) : Arg

namespace Arg
/-- The type of the predicative functions that give the symbols of a kind; for terms, their own type. -/
@[reducible] def ty : Arg → Ty
  | ind a => a
  | cls k => .pred1 k.ty
  | rel k l => .pred2 k.ty l.ty
/-- What stands for a symbol of a kind: a term, or the defining function of a class or of a relation. -/
@[reducible] def Sym (V : Ty → Type) : Arg → Type
  | ind a => V a
  | cls k => Sym V k → QF V
  | rel k l => Sym V k → Sym V l → QF V
/-- f{X̂(ψX)}, from the symbols p φ and the elimination e of the things of the kind k: ✱20·01 for a class of terms,
    ✱20·08 for a class of anything else. -/
@[reducible] def elCls {V : Ty → Type} : (k : Arg) → (V k.ty → Sym V k) → (Sym V k → (V k.ty → QF V) → QF V) →
    (Sym V k → QF V) → (V (.pred1 k.ty) → QF V) → QF V
  | ind _, _, _, ψ, f => QF.cls ψ f
  | cls _, p, e, ψ, f => ex fun φ => QF.and (.all fun θ => iff (ψ (p θ)) (e (p θ) fun χ => .app1 φ χ)) (f φ)
  | rel _ _, p, e, ψ, f => ex fun φ => QF.and (.all fun θ => iff (ψ (p θ)) (e (p θ) fun χ => .app1 φ χ)) (f φ)
/-- f{X̂Ŷψ(X, Y)}: ✱21·01 for a relation between terms, ✱21·08 (`Kind.relOf`) for any other relation. -/
@[reducible] def elRel {V : Ty → Type} : (k l : Arg) → (V k.ty → Sym V k) → (Sym V k → (V k.ty → QF V) → QF V) →
    (V l.ty → Sym V l) → (Sym V l → (V l.ty → QF V) → QF V) → (Sym V k → Sym V l → QF V) →
    (V (.pred2 k.ty l.ty) → QF V) → QF V
  | ind _, ind _, _, _, _, _, ψ, f => QF.rel ψ f
  | ind _, cls _, p, e, p', e', ψ, f => Kind.relOf p e p' e' ψ f
  | ind _, rel _ _, p, e, p', e', ψ, f => Kind.relOf p e p' e' ψ f
  | cls _, _, p, e, p', e', ψ, f => Kind.relOf p e p' e' ψ f
  | rel _ _, _, p, e, p', e', ψ, f => Kind.relOf p e p' e' ψ f
mutual
/-- The symbol that a predicative φ! gives: φ!X̂ for a class and φ!(X̂, Ŷ) for a relation, X and Y being eliminated from
    φ!(…) by their own definitions, X first. -/
@[reducible] def app {V : Ty → Type} : (k : Arg) → V k.ty → Sym V k
  | ind _ => fun x => x
  | cls k => fun φ X => el k X fun χ => .app1 φ χ
  | rel k l => fun φ X Y => el k X fun χ => el l Y fun θ => .app2 φ χ θ
/-- f{X}, by PM's definition of the symbol X; for a term it is fx. -/
@[reducible] def el {V : Ty → Type} : (k : Arg) → Sym V k → (V k.ty → QF V) → QF V
  | ind _ => fun x f => f x
  | cls k => elCls k (app k) (el k)
  | rel k l => elRel k l (app k) (el k) (app l) (el l)
end

variable {V : Ty → Type} {S : Sys V}
/-- The classes of things of a kind k are given as PM/Kinds.lean asks. -/
theorem isCls : (k : Arg) → Kind.IsCls S (app k) (el k) (el (cls k))
  | ind _ => Kind.isCls_cls
  | cls _ => fun _ _ => QL.t4_2 _
  | rel _ _ => fun _ _ => QL.t4_2 _
/-- So are the relations. -/
theorem isRel : (k l : Arg) → Kind.IsRel S (app k) (el k) (app l) (el l) (el (rel k l))
  | ind _, ind _ => Kind.isRel_rel
  | ind _, cls _ => fun _ _ => QL.t4_2 _
  | ind _, rel _ _ => fun _ _ => QL.t4_2 _
  | cls _, _ => fun _ _ => QL.t4_2 _
  | rel _ _, _ => fun _ _ => QL.t4_2 _
/-- Every kind has the laws of PM/Kinds.lean. -/
theorem isKind [Reducibility S] : (k : Arg) → Kind.IsKind S (app k) (el k)
  | ind _ => Kind.isKind_ind
  | cls k => (isCls k).kind
  | rel k l => (isRel k l).kind
end Arg
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l m : Arg}
/-- X = Y, for symbols of one kind: ✱13·01, X and Y eliminated, X first. -/
@[reducible] def symEq (X Y : Sym V k) : QF V := Kind.eq (Arg.el k) X Y
/-- X ∈ α, α a class of things of the kind of X (✱20·02, ✱20·081). -/
@[reducible] def symMem (X : Sym V k) (α : Sym V (.cls k)) : QF V := Kind.mem (Arg.el k) (Arg.el (.cls k)) X α
/-- XRY (✱21·02, ✱21·081). -/
@[reducible] def symHolds (X : Sym V k) (R : Sym V (.rel k l)) (Y : Sym V l) : QF V :=
  Kind.holds (Arg.el k) (Arg.el l) (Arg.el (.rel k l)) X R Y
/-- (∃X) . FX, X being an apparent letter of the kind k (✱20·071, ✱21·071). -/
@[reducible] def symEx (F : Sym V k → QF V) : QF V := ex fun φ => F (Arg.app k φ)
/-- (∃φ) . X = φ!: X is given by some predicative function (✱12·1, ✱12·11, ✱20·151). -/
@[reducible] def symGiven (X : Sym V k) : QF V := Kind.red (Arg.app k) (Arg.el k) X
/-- [(ιX)(ΦX)] . G(ιX)(ΦX) (✱14·01, ✱20·072, ✱21·072). -/
@[reducible] def symDesc (Φ G : Sym V k → QF V) : QF V := Kind.desc (Arg.app k) (Arg.el k) Φ G
/-- E!(ιX)(ΦX) (✱14·02). -/
@[reducible] def symE (Φ : Sym V k → QF V) : QF V := Kind.exists1 (Arg.app k) (Arg.el k) Φ
/-- ✱30·01, the condition of R'Y = (ιX)(XRY). -/
@[reducible] def symFn (R : Sym V (.rel k l)) (Y : Sym V l) : Sym V k → QF V := fun X => symHolds X R Y
/-- ✱37·01 for any kinds: R''β = X̂{(∃Y) . Y ∈ β . XRY}. -/
@[reducible] def symImg (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : Sym V (.cls k) :=
  Kind.img (Arg.el k) (Arg.app l) (Arg.el l) (Arg.el (.cls l)) (Arg.el (.rel k l)) R β
/-- ✱37·02 for any kinds: R_∈ = α̂β̂(α = R''β). -/
@[reducible] def symEps (R : Sym V (.rel k l)) : Sym V (.rel (.cls k) (.cls l)) := fun α β => symEq α (symImg R β)
/-- ✱37·04 for any kinds: R'''κ = R_∈''κ. -/
@[reducible] def symImgEps (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) : Sym V (.cls (.cls k)) :=
  symImg (symEps R) κ
/-- ✱24·03 for any kind: ∃!α. -/
@[reducible] def symNonempty (α : Sym V (.cls k)) : QF V := symEx fun X => symMem X α

/-- ✱38·01 `x♀ = ûŷ(u = x ♀ y)` Df: "x♀ is the relation of x ♀ y to y for any y" (p. 312). -/
@[reducible] def opLeft (op : Sym V k → Sym V l → Sym V m) (x : Sym V k) : Sym V (.rel m l) := fun u y =>
  symEq u (op x y)
/-- ✱38·02 `♀y = ûx̂(u = x ♀ y)` Df: the relation of x ♀ y to x for any x (p. 312). -/
@[reducible] def opRight (op : Sym V k → Sym V l → Sym V m) (y : Sym V l) : Sym V (.rel m k) := fun u x =>
  symEq u (op x y)
/-- ✱38·03 `α ♀,, y = ♀y''α` Df: "the class of values of x ♀ y when x is an α" (p. 312). -/
@[reducible] def opImg (op : Sym V k → Sym V l → Sym V m) (α : Sym V (.cls k)) (y : Sym V l) : Sym V (.cls m) :=
  symImg (opRight op y) α
end QF

variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-- The condition on ♀: PM's "(x, y) . E!(x ♀ y)" (p. 311), read as (x, y) . E!(ιu)(u = x ♀ y), and that x ♀ y is
    identical with x' ♀ y when x = x', and with x ♀ y' when y = y'. The second and third are not printed (the file
    header). -/
def Double (S : Sys V) (op : Sym V k → Sym V l → Sym V m) : Prop :=
  (∀ x y, QThm S (symE fun u => symEq u (op x y))) ∧
    (∀ x x' y, QThm S (imp (symEq x x') (symEq (op x y) (op x' y)))) ∧
    ∀ x y y', QThm S (imp (symEq y y') (symEq (op x y) (op x y')))

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- Two propositions that each imply r are equivalent if they are so under r. -/
theorem qiffOfBoth {A B r : QF V} (h1 : QThm S (imp A r)) (h2 : QThm S (imp B r)) (h : QThm S (imp r (iff A B))) :
    QThm S (iff A B) :=
  qiffI (qimpMpH (QL.t2_08 _) (qsyl h1 (qsyl h (QL.t3_26 _ _))))
    (qimpMpH (QL.t2_08 _) (qsyl h2 (qsyl h (QL.t3_27 _ _))))

/-- What holds of every φ! holds of an X that some φ! gives, that being a hypothesis. -/
theorem qgivenImp {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G)
    (h : ∀ φ, QThm S (G (Arg.app k φ))) (X : Sym V k) : QThm S (imp (symGiven X) (G X)) :=
  QThm.mp (q10_11 fun φ => QThm.mp (h φ) (QThm.mp (qsyl (hG X (Arg.app k φ)) (QL.t3_27 _ _)) (QL.t2_04 _ _ _)))
    (qiffMp (q10_23 _ _))

/-- XRY asserts that X and Y are given by predicative functions (✱21·08). -/
theorem qholdsGiven [Reducibility S] (X : Sym V k) (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (imp (symHolds X R Y) (QF.and (symGiven X) (symGiven Y))) :=
  QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qcomp ((Arg.isKind k).el_red X _)
    (qsyl (qiffMp ((Arg.isKind k).elim X _)) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) ((Arg.isKind l).el_red Y _))
      (qiffMp (q10_23 _ _)))))) (qiffMp (qiffTrans (q10_23 _ _)
      (QThm.mp (qiffSymm ((Arg.isRel k l) R _)) (QL.t4_84 _ _ _))))

/-- The analogue of ✱20·3 at any X, for an extensional ψ that implies that X is given by a predicative function. -/
theorem qsymMem [Reducibility S] {ψ : Sym V (.cls k)} (hψ : Kind.Ext S (Arg.el k) ψ) {X : Sym V k}
    (h : QThm S (imp (ψ X) (symGiven X))) : QThm S (iff (symMem X ψ) (ψ X)) :=
  qiffOfBoth (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) ((Arg.isKind k).el_red X _)) (qiffMp (qiffTrans (q10_23 _ _)
      (QThm.mp (qiffSymm ((Arg.isCls k) ψ _)) (QL.t4_84 _ _ _))))) h
    (qgivenImp (G := fun X => iff (symMem X ψ) (ψ X)) (Kind.ext_iff ((Arg.isCls k).ext_mem (Arg.isKind k) ψ) hψ)
      (fun φ => (Arg.isCls k).mem_iff (Arg.isKind k) hψ ((Arg.isKind k).red_p φ)) X)

/-- The analogue of ✱21·3 at any X and at a Y that is given by a predicative function, for an extensional R(X, Y) that
    implies that X is so given. -/
theorem qsymHolds [Reducibility S] {R : Sym V (.rel k l)} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => R X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (R X)) {X : Sym V k} {Y : Sym V l} (h : QThm S (imp (R X Y) (symGiven X)))
    (hY : QThm S (symGiven Y)) : QThm S (iff (symHolds X R Y) (R X Y)) :=
  qiffOfBoth (qsyl (qholdsGiven X R Y) (QL.t3_26 _ _)) h
    (qgivenImp (G := fun X => iff (symHolds X R Y) (R X Y))
      (Kind.ext_iff ((Arg.isRel k l).ext_holdsL (Arg.isKind k) R Y) (h1 Y))
      (fun φ => (Arg.isRel k l).holds_iff (Arg.isKind k) (Arg.isKind l) h1 h2 ((Arg.isKind k).red_p φ) hY) X)

/-- E!(ιu)(u = X) says that X is given by a predicative function. -/
theorem qsymE_iff [Reducibility S] (X : Sym V k) : QThm S (iff (symE fun u => symEq u X) (symGiven X)) :=
  have hK := Arg.isKind (S := S) k
  qiffI (q10_11_28 fun θ => qsyl (qsyl (q10_1 (fun χ => iff (symEq (Arg.app k χ) X)
      (symEq (Arg.app k χ) (Arg.app k θ))) θ) (qsyl (QL.t3_27 _ _) (QThm.mp (hK.refl θ) (QL.t2_27 _ _)))) (hK.symm _ _))
    (q10_11_28 fun θ => q10_11_21 fun χ => hK.congrR X (Arg.app k θ) (Arg.app k χ))

/-- "⊃ ⊢ . Prop" for an identity of classes of any kind, from X ∈ ψ . ≡ . χX. -/
theorem qsymEqMem [Reducibility S] {ψ χ : Sym V (.cls k)} (hψ : Kind.Ext S (Arg.el k) ψ)
    (h : ∀ φ, QThm S (iff (symMem (Arg.app k φ) ψ) (χ (Arg.app k φ)))) : QThm S (symEq ψ χ) :=
  (Arg.isCls k).eqI (Arg.isKind k) hψ fun φ =>
    qiffTrans (qiffSymm ((Arg.isCls k).mem_iff (Arg.isKind k) hψ ((Arg.isKind k).red_p φ))) (h φ)

/-- R''β is extensional. -/
theorem qsymExtImg [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    Kind.Ext S (Arg.el k) (symImg R β) := Kind.ext_img (Arg.isKind k) (Arg.isRel k l) R β

/-- So it is given by a predicative function, whatever R and β are. -/
theorem qsymGivenImg [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S (symGiven (symImg R β)) :=
  (Arg.isCls k).redOf (Arg.isKind k) (qsymExtImg R β)

/-- The analogue of ✱37·1, at any X. -/
theorem qsym37_1 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (X : Sym V k) :
    QThm S (iff (symMem X (symImg R β)) (symEx fun Y => QF.and (symMem Y β) (symHolds X R Y))) :=
  qsymMem (qsymExtImg R β) (QThm.mp (q10_11 fun η => qsyl (QL.t3_27 _ _) (qsyl (qholdsGiven X R (Arg.app l η))
    (QL.t3_26 _ _))) (qiffMp (q10_23 _ _)))

/-- The analogue of ✱37·101. -/
theorem qsym37_101 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) : QThm S (iff (symHolds α (symEps R) β) (symEq α (symImg R β))) :=
  qsymHolds (R := symEps R) (fun β => Kind.ext_eqL (Arg.isKind (.cls k)) (symImg R β))
    (fun α β γ => qsyl (Kind.imgCongr (Arg.isKind k) (Arg.isCls k) (Arg.isCls l) (Arg.isRel k l) R β γ)
      ((Arg.isKind (.cls k)).congrR _ _ α)) ((Arg.isKind (.cls k)).el_red α _) hβ

/-- The analogue of ✱37·103. -/
theorem qsym37_103 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls l))) :
    QThm S (iff (symMem α (symImgEps R κ)) (symEx fun β => QF.and (symMem β κ) (symEq α (symImg R β)))) :=
  qiffTrans (qsym37_1 (symEps R) κ α)
    (q10_11_281 fun η => qandCongrR _ (qsym37_101 R α ((Arg.isKind (.cls l)).red_p η)))

section Condition
variable {op : Sym V k → Sym V l → Sym V m}
/-- x ♀ y is given by a predicative function. -/
theorem Double.given [Reducibility S] (h : Double S op) (x : Sym V k) (y : Sym V l) : QThm S (symGiven (op x y)) :=
  QThm.mp (h.1 x y) (qiffMp (qsymE_iff _))
/-- u = x ♀ y is extensional in x, -/
theorem Double.extL [Reducibility S] (h : Double S op) (u : Sym V m) (y : Sym V l) :
    Kind.Ext S (Arg.el k) fun x => symEq u (op x y) := fun x x' =>
  qsyl (h.2.1 x x' y) ((Arg.isKind m).congrR _ _ u)
/-- and in y. -/
theorem Double.extR [Reducibility S] (h : Double S op) (u : Sym V m) (x : Sym V k) :
    Kind.Ext S (Arg.el l) fun y => symEq u (op x y) := fun y y' =>
  qsyl (h.2.2 x y y') ((Arg.isKind m).congrR _ _ u)
end Condition

variable {op : Sym V k → Sym V l → Sym V m}
/-- `x ♀ y`, for the sign `op` of this file. -/
local infix:70 " ♀ " => op

/-! ## ✱38·1 to ✱38·131 -/

/-- ✱38·1 `⊢ : u(x♀)y . ≡ . u = x ♀ y` [(✱38·01)]. The step from u{ûŷ(u = x ♀ y)}y to u = x ♀ y is ✱21·3, which the hint
    leaves out, in its form for these kinds (`qsymHolds`). y has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star38_1_without_given`). The premise is for the implication from right to left; the other holds
    for any y (`check_star38_1_half`). -/
theorem q38_1 [Reducibility S] (h : Double S op) (u : Sym V m) (x : Sym V k) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds u (opLeft op x) y) (symEq u (x ♀ y))) :=
  qsymHolds (R := opLeft op x) (fun y => Kind.ext_eqL (Arg.isKind m) (x ♀ y)) (fun u => h.extR u x)
    ((Arg.isKind m).el_red u _) hy

/-- ✱38·101 `⊢ : u(♀y)x . ≡ . u = x ♀ y` [(✱38·02)], as ✱38·1. x has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star38_101_without_given`). The premise is for the implication from right to left; the other
    holds for any x (`check_star38_101_half`). -/
theorem q38_101 [Reducibility S] (h : Double S op) (u : Sym V m) {x : Sym V k} (hx : QThm S (symGiven x))
    (y : Sym V l) : QThm S (iff (symHolds u (opRight op y) x) (symEq u (x ♀ y))) :=
  qsymHolds (R := opRight op y) (fun x => Kind.ext_eqL (Arg.isKind m) (x ♀ y)) (fun u => h.extL u y)
    ((Arg.isKind m).el_red u _) hx

/-- ✱38·11 `⊢ . x♀'y = ♀y'x = x ♀ y` [✱38·1·101 . ✱30·3]: x♀'y = ♀y'x and ♀y'x = x ♀ y. In the first x♀'y has the
    larger scope. The step of ✱30·3 is `Kind.IsKind.descIs`, for a description of any kind, with the description
    first. x ♀ y is then put for each description. x and y have the premise that some φ! gives them, which PM does not
    print (`not_qthm_star38_11_without_given`). -/
theorem q38_11 [Reducibility S] (h : Double S op) {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l}
    (hy : QThm S (symGiven y)) :
    QThm S (QF.and (symDesc (symFn (opLeft op x) y) fun u => symDesc (symFn (opRight op y) x) fun v => symEq u v)
      (symDesc (symFn (opRight op y) x) fun u => symEq u (x ♀ y))) :=
  have hK := Arg.isKind (S := S) m
  have a : QThm S (symDesc (symFn (opLeft op x) y) fun u => symEq u (x ♀ y)) :=
    hK.descIs (h.given x y) fun χ => q38_1 h (Arg.app m χ) x hy                   -- [✱38·1.✱30·3]
  have b : QThm S (symDesc (symFn (opRight op y) x) fun u => symEq u (x ♀ y)) :=
    hK.descIs (h.given x y) fun χ => q38_101 h (Arg.app m χ) hx y                 -- [✱38·101.✱30·3]
  qandI (QThm.mp (QThm.mp (hK.reflX (h.given x y)) (qiffMpr (hK.descPut b (Kind.ext_eqR hK (x ♀ y)))))
    (qiffMpr (hK.descPut a (Kind.ext_desc _ fun θ => Kind.ext_eqL hK (Arg.app m θ))))) b

/-- ✱38·12 `⊢ . E!x♀'y . E!♀y'x` [✱38·11 . ✱14·21]. The step of ✱14·21 is `Kind.descE`, for a description of any kind.
    x and y have the premise that some φ! gives them, which PM does not print (`not_qthm_star38_12_without_given`). -/
theorem q38_12 [Reducibility S] (h : Double S op) {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l}
    (hy : QThm S (symGiven y)) : QThm S (QF.and (symE (symFn (opLeft op x) y)) (symE (symFn (opRight op y) x))) :=
  QThm.mp (q38_11 h hx hy) (QThm.mp (qandI (Kind.descE _) (Kind.descE _)) (QL.t3_47 _ _ _ _))

/-- ✱38·13 `⊢ : u ∈ x♀''α . ≡ . (∃y) . y ∈ α . u = x ♀ y` [✱38·1 . ✱37·1], with the analogue of ✱37·1 (`qsym37_1`). -/
theorem q38_13 [Reducibility S] (h : Double S op) (u : Sym V m) (x : Sym V k) (α : Sym V (.cls l)) :
    QThm S (iff (symMem u (symImg (opLeft op x) α)) (symEx fun y => QF.and (symMem y α) (symEq u (x ♀ y)))) :=
  qiffTrans (qsym37_1 (opLeft op x) α u) (q10_11_281 fun η => qandCongrR _ (q38_1 h u x ((Arg.isKind l).red_p η)))

/-- ✱38·131 `⊢ : u ∈ ♀y''α . ≡ . (∃x) . x ∈ α . u = x ♀ y` [✱38·101 . ✱37·1], as ✱38·13. -/
theorem q38_131 [Reducibility S] (h : Double S op) (u : Sym V m) (y : Sym V l) (α : Sym V (.cls k)) :
    QThm S (iff (symMem u (symImg (opRight op y) α)) (symEx fun x => QF.and (symMem x α) (symEq u (x ♀ y)))) :=
  qiffTrans (qsym37_1 (opRight op y) α u) (q10_11_281 fun η => qandCongrR _ (q38_101 h u ((Arg.isKind k).red_p η) y))

/-! ## ✱38·2 to ✱38·31: the class α ♀,, y -/

/-- ✱38·2 `⊢ . α ♀,, y = ♀y''α` [(✱38·03)]. By the definition the two members are one expression, and the identity is
    the analogue of ✱20·2. Nothing is asked of ♀. -/
theorem q38_2 [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (α : Sym V (.cls k)) (y : Sym V l) :
    QThm S (symEq (opImg op α y) (symImg (opRight op y) α)) :=
  (Arg.isKind (.cls m)).reflX (qsymGivenImg (opRight op y) α)

/-- ✱38·21 `⊢ . α ♀,, y = û{(∃x) . x ∈ α . u = x ♀ y}` [✱38·2·131]. -/
theorem q38_21 [Reducibility S] (h : Double S op) (α : Sym V (.cls k)) (y : Sym V l) :
    QThm S (symEq (opImg op α y) fun u => symEx fun x => QF.and (symMem x α) (symEq u (x ♀ y))) :=
  QThm.mp (qandI (q38_2 op α y) (qsymEqMem (qsymExtImg (opRight op y) α) fun φ => q38_131 h (Arg.app m φ) y α))
    ((Arg.isKind (.cls m)).trans _ _ _)

/-- "Since α ♀,, y is again a descriptive double function, the first two of the above definitions can be applied to it"
    (p. 312): the condition on ♀ gives the same condition on ♀,,. -/
theorem Double.img [Reducibility S] (h : Double S op) : Double S (opImg op) :=
  ⟨fun α y => QThm.mp (qsymGivenImg (opRight op y) α) (qiffMpr (qsymE_iff (opImg op α y))),
    fun α β y => Kind.imgCongr (Arg.isKind m) (Arg.isCls m) (Arg.isCls k) (Arg.isRel m k) (opRight op y) α β,
    fun α y y' => (Arg.isCls m).eqH (Arg.isKind m) (qsymExtImg (opRight op y) α) fun φ => Kind.qimpEx fun χ =>
      have hx := (Arg.isKind (S := S) k).red_p χ
      qsyl (qimpIffTransL (q38_101 h (Arg.app m φ) hx y) (qimpIffTransR
        (h.extR (Arg.app m φ) (Arg.app k χ) y y') (qiffSymm (q38_101 h (Arg.app m φ) hx y')))) (qandCongrRImp _ _ _)⟩

/-- ✱38·22 `⊢ . α♀,,'y = ♀,,y'α = α ♀,, y` [✱38·11]: ✱38·11 for ♀,, in place of ♀. α and y have the premise that some φ!
    gives them, which PM does not print (`not_qthm_star38_22_without_given`). -/
theorem q38_22 [Reducibility S] (h : Double S op) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {y : Sym V l}
    (hy : QThm S (symGiven y)) :
    QThm S (QF.and
      (symDesc (symFn (opLeft (opImg op) α) y) fun β => symDesc (symFn (opRight (opImg op) y) α) fun γ => symEq β γ)
      (symDesc (symFn (opRight (opImg op) y) α) fun β => symEq β (opImg op α y))) := q38_11 h.img hα hy

/-- ✱38·23 `⊢ . E!α♀,,'y . E!♀,,y'α` [✱38·22 . ✱14·21], as ✱38·12. α and y have the premise that some φ! gives them,
    which PM does not print (`not_qthm_star38_23_without_given`). -/
theorem q38_23 [Reducibility S] (h : Double S op) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {y : Sym V l}
    (hy : QThm S (symGiven y)) :
    QThm S (QF.and (symE (symFn (opLeft (opImg op) α) y)) (symE (symFn (opRight (opImg op) y) α))) :=
  QThm.mp (q38_22 h hα hy) (QThm.mp (qandI (Kind.descE _) (Kind.descE _)) (QL.t3_47 _ _ _ _))

/-- ✱38·24 `⊢ : ∃!α ♀,, y . ≡ . ∃!α`. Line (2) of the Dem. is followed. For (1) PM has "✱38·2 . ✱37·29 . Transp"; here
    it is had from ✱38·131 and ✱10·5. To put Λ for α when ∼∃!α, as ✱37·29 would ask, α would have to be given by a
    predicative function; this way α may be any Lean function. -/
theorem q38_24 [Reducibility S] (h : Double S op) (α : Sym V (.cls k)) (y : Sym V l) :
    QThm S (iff (symNonempty (opImg op α y)) (symNonempty α)) :=
  have h1 : QThm S (imp (symNonempty (opImg op α y)) (symNonempty α)) :=                                       -- (1)
    QThm.mp (q10_11 fun φ => qsyl (qiffMp (q38_131 h (Arg.app m φ) y α)) (qsyl (q10_5 _ _) (QL.t3_26 _ _)))
      (qiffMp (q10_23 _ _))
  -- [✱38·21]
  have h2 : ∀ χ, QThm S (imp (symMem (Arg.app k χ) α) (symMem (Arg.app k χ ♀ y) (opImg op α y))) := fun χ =>
    let B : Sym V (.cls m) := fun u => symEx fun x => QF.and (symMem x α) (symEq u (x ♀ y))
    have hB : Kind.Ext S (Arg.el m) B := Kind.ext_ex fun θ => Kind.ext_and (Kind.ext_const _)
      (Kind.ext_eqL (Arg.isKind m) (Arg.app k θ ♀ y))
    qsyl (qsyl (QThm.mp ((Arg.isKind m).reflX (h.given (Arg.app k χ) y)) (QL.t3_21 _ _))
        (q10_24 (fun θ => QF.and (symMem (Arg.app k θ) α) (symEq (Arg.app k χ ♀ y) (Arg.app k θ ♀ y))) χ))
      (qsyl (qiffMpr ((Arg.isCls m).mem_iff (Arg.isKind m) hB (h.given (Arg.app k χ) y)))
        (qiffMpr (QThm.mp (q38_21 h α y) ((Arg.isCls m).memEq (Arg.app k χ ♀ y) _ B))))
  qiffI h1 (QThm.mp (q10_11 fun χ => qsyl (h2 χ)
      (Kind.ex_at ((Arg.isCls m).ext_mem (Arg.isKind m) (opImg op α y)) (h.given (Arg.app k χ) y)))  -- [✱10·24]
    (qiffMp (q10_23 _ _)))

/-- X̂{(∃η) . Cη . X = Fη} is extensional. -/
theorem qextFam [Reducibility S] {F : V l.ty → Sym V m} (C : V l.ty → QF V) :
    Kind.Ext S (Arg.el m) fun X => ex fun η => QF.and (C η) (symEq X (F η)) :=
  Kind.ext_ex fun η => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind m) (F η))

/-- ✱38·3 `⊢ . α♀,,''β = γ̂{(∃y) . y ∈ β . γ = α ♀,, y} = γ̂{(∃y) . y ∈ β . γ = ♀y''α}` [✱38·13·2]: ✱38·13 for ♀,, in
    place of ♀, and ✱38·2 under (∃y). -/
theorem q38_3 [Reducibility S] (h : Double S op) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (QF.and
      (symEq (symImg (opLeft (opImg op) α) β) fun γ => symEx fun y => QF.and (symMem y β) (symEq γ (opImg op α y)))
      (symEq (k := .cls (.cls m)) (fun γ => symEx fun y => QF.and (symMem y β) (symEq γ (opImg op α y)))
        fun γ => symEx fun y => QF.and (symMem y β) (symEq γ (symImg (opRight op y) α)))) :=
  qandI (qsymEqMem (qsymExtImg _ β) fun φ => q38_13 h.img (Arg.app (.cls m) φ) α β)
    ((Arg.isCls (.cls m)).eqI (Arg.isKind (.cls m)) (qextFam (l := l) _) fun _ => q10_11_281 fun η => qandCongrR _
      (QThm.mp (q38_2 op α (Arg.app l η)) ((Arg.isKind (.cls m)).congrR _ _ _)))

/-- ✱38·31 `⊢ . ♀,,y''κ = γ̂{(∃α) . α ∈ κ . γ = α ♀,, y} = γ̂{(∃α) . α ∈ κ . γ = ♀y''α} = ♀y'''κ` [✱38·131·2 .
    ✱37·103], as ✱38·3, with the analogue of ✱37·103 (`qsym37_103`) for the last link. The condition on ♀ is that of the
    chapter; the proposition holds without it (`check_star38_31_any_operation`). -/
theorem q38_31 [Reducibility S] (h : Double S op) (κ : Sym V (.cls (.cls k))) (y : Sym V l) :
    QThm S (QF.and (QF.and
      (symEq (symImg (opRight (opImg op) y) κ) fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (opImg op α y)))
      (symEq (k := .cls (.cls m)) (fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (opImg op α y)))
        fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (symImg (opRight op y) α))))
      (symEq (k := .cls (.cls m)) (fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (symImg (opRight op y) α)))
        (symImgEps (opRight op y) κ))) :=
  qandI (qandI (qsymEqMem (qsymExtImg _ κ) fun φ => q38_131 h.img (Arg.app (.cls m) φ) y κ)
    ((Arg.isCls (.cls m)).eqI (Arg.isKind (.cls m)) (qextFam (l := .cls k) _) fun _ => q10_11_281 fun η => qandCongrR _
      (QThm.mp (q38_2 op (Arg.app (.cls k) η) y) ((Arg.isKind (.cls m)).congrR _ _ _))))
    (QThm.mp (qsymEqMem (qsymExtImg (symEps (opRight op y)) κ) fun φ =>
        qsym37_103 (opRight op y) (Arg.app (.cls m) φ) κ) ((Arg.isKind (.cls (.cls m))).symm _ _))

/-- ✱38·31 for any ♀, without its condition: ♀ stands only in ♀y''α, for the one y, and ♀y''α is a class that some φ!
    gives whatever ♀ is. So ✱38·131 is used for the operation that has ♀y''α for its value whatever the second argument.
    `q38_31` is a case of this. -/
theorem check_star38_31_any_operation [Reducibility S] (op : Sym V k → Sym V l → Sym V m)
    (κ : Sym V (.cls (.cls k))) (y : Sym V l) :
    QThm S (QF.and (QF.and
      (symEq (symImg (opRight (opImg op) y) κ) fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (opImg op α y)))
      (symEq (k := .cls (.cls m)) (fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (opImg op α y)))
        fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (symImg (opRight op y) α))))
      (symEq (k := .cls (.cls m)) (fun γ => symEx fun α => QF.and (symMem α κ) (symEq γ (symImg (opRight op y) α)))
        (symImgEps (opRight op y) κ))) :=
  have hd : Double S (fun (α : Sym V (.cls k)) (_ : Sym V l) => opImg op α y) :=
    ⟨fun α _ => QThm.mp (qsymGivenImg (opRight op y) α) (qiffMpr (qsymE_iff (opImg op α y))),
      fun α β _ => Kind.imgCongr (Arg.isKind m) (Arg.isCls m) (Arg.isCls k) (Arg.isRel m k) (opRight op y) α β,
      fun α _ _ => QThm.mp ((Arg.isKind (.cls m)).reflX (qsymGivenImg (opRight op y) α)) (QL.t2_02 _ _)⟩
  qandI (qandI (qsymEqMem (qsymExtImg _ κ) fun φ => q38_131 hd (Arg.app (.cls m) φ) y κ)
    ((Arg.isCls (.cls m)).eqI (Arg.isKind (.cls m)) (qextFam (l := .cls k) _) fun _ => q10_11_281 fun η => qandCongrR _
      (QThm.mp (q38_2 op (Arg.app (.cls k) η) y) ((Arg.isKind (.cls m)).congrR _ _ _))))
    (QThm.mp (qsymEqMem (qsymExtImg (symEps (opRight op y)) κ) fun φ =>
        qsym37_103 (opRight op y) (Arg.app (.cls m) φ) κ) ((Arg.isKind (.cls (.cls m))).symm _ _))

/-! ## The definitions and the kinds checked -/

/-- For the kinds of the earlier files f{X} is what they have: ✱20·01, ✱21·01, ✱20·08 for a class of classes, ✱21·082
    for a class of relations, and ✱21·08 for two relations and for the pairs of PM/MixedRelations.lean,
    PM/Star33.lean and PM/Star37.lean. -/
theorem check_star38_kinds (a b c d : Ty) :
    @Arg.el V (.cls (.ind a)) = QF.cls ∧ @Arg.el V (.rel (.ind a) (.ind b)) = QF.rel ∧
    @Arg.el V (.cls (.cls (.ind a))) = clsCls ∧ @Arg.el V (.cls (.rel (.ind a) (.ind b))) = relCls ∧
    @Arg.el V (.rel (.rel (.ind a) (.ind b)) (.rel (.ind c) (.ind d))) = relRel ∧
    @Arg.el V (.rel (.cls (.ind a)) (.ind b)) = relCI ∧ @Arg.el V (.rel (.ind a) (.cls (.ind b))) = relIC ∧
    @Arg.el V (.rel (.cls (.ind a)) (.cls (.ind b))) = relCC ∧
    @Arg.el V (.rel (.cls (.ind c)) (.rel (.ind a) (.ind b))) = relCR ∧
    @Arg.el V (.rel (.ind c) (.rel (.ind a) (.ind b))) = relIR ∧
    @Arg.el V (.rel (.rel (.cls (.ind c)) (.ind d)) (.rel (.ind a) (.ind b))) = relAR ∧
    @Arg.el V (.rel (.cls (.rel (.ind a) (.ind b))) (.cls (.ind c))) = relKC :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The definitions are abbreviations: ✱38·01. -/
theorem check_star38_01 (op : Sym V k → Sym V l → Sym V m) (x : Sym V k) :
    opLeft op x = fun u y => symEq u (op x y) := rfl

/-- ✱38·02. -/
theorem check_star38_02 (op : Sym V k → Sym V l → Sym V m) (y : Sym V l) :
    opRight op y = fun u x => symEq u (op x y) := rfl

/-- ✱38·03. -/
theorem check_star38_03 (op : Sym V k → Sym V l → Sym V m) (α : Sym V (.cls k)) (y : Sym V l) :
    opImg op α y = symImg (opRight op y) α := rfl

/-! ## Real letters given by a predicative function -/

/-- A term is given by itself. -/
theorem Arg.given_ind [Reducibility S] {a : Ty} (x : V a) : QThm S (symGiven (k := .ind a) x) :=
  (Arg.isKind (.ind a)).red_p x

/-- A class of terms is given by some φ!ẑ: ✱20·151. -/
theorem Arg.given_cls [Reducibility S] {a : Ty} (α : V a → QF V) : QThm S (symGiven (k := .cls (.ind a)) α) :=
  Kind.red_cls α

/-- A relation between terms is given by some φ!(x̂, ŷ): ✱12·11. -/
theorem Arg.given_rel [Reducibility S] {a b : Ty} (R : V a → V b → QF V) :
    QThm S (symGiven (k := .rel (.ind a) (.ind b)) R) :=
  Kind.isRel_rel.redOf Kind.isKind_ind Kind.isKind_ind (fun _ => Kind.ext_ind _) fun _ => Kind.ext_ind _

/-- A class of any kind of thing is given by some φ! if its defining function is extensional: ✱20·7. -/
theorem Arg.given_of_ext [Reducibility S] {ψ : Sym V (.cls k)} (h : Kind.Ext S (Arg.el k) ψ) : QThm S (symGiven ψ) :=
  (Arg.isCls k).redOf (Arg.isKind k) h

/-- A class of classes of terms that `ClsExpr` builds is given by some φ!, so that the premise of ✱38·1 and the five
    others holds for it. -/
theorem Arg.given_clsExpr [Reducibility S] {a : Ty} {ψ : (V a → QF V) → QF V} (h : ClsExpr ψ) :
    QThm S (symGiven (k := .cls (.cls (.ind a))) ψ) :=
  Arg.given_of_ext (k := .cls (.ind a)) (Kind.ext_cls (clsExpr_ext h))

/-- The same for a class of relations between terms that `RelExpr` builds. -/
theorem Arg.given_relExpr [Reducibility S] {a b : Ty} {ψ : (V a → V b → QF V) → QF V} (h : RelExpr ψ) :
    QThm S (symGiven (k := .cls (.rel (.ind a) (.ind b))) ψ) :=
  Arg.given_of_ext (k := .rel (.ind a) (.ind b)) (qrel21_18 ψ (relExpr_ext h))

/-! ## The condition on ♀ for the signs that PM names (p. 311) -/

/-- The condition from the existence of a predicative function that gives x ♀ y. -/
theorem Double.ofGiven [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (g : ∀ x y, QThm S (symGiven (op x y)))
    (h1 : ∀ x x' y, QThm S (imp (symEq x x') (symEq (op x y) (op x' y))))
    (h2 : ∀ x y y', QThm S (imp (symEq y y') (symEq (op x y) (op x y')))) : Double S op :=
  ⟨fun x y => QThm.mp (g x y) (qiffMpr (qsymE_iff _)), h1, h2⟩

/-- The condition for a class x ♀ y whose defining function is extensional in its argument, in x and in y. -/
theorem Double.ofCls [Reducibility S] {op : Sym V k → Sym V l → Sym V (.cls m)}
    (h : ∀ x y, Kind.Ext S (Arg.el m) (op x y)) (h1 : ∀ y z, Kind.Ext S (Arg.el k) fun x => op x y (Arg.app m z))
    (h2 : ∀ x z, Kind.Ext S (Arg.el l) fun y => op x y (Arg.app m z)) : Double S op :=
  .ofGiven (fun x y => Arg.given_of_ext (h x y))
    (fun x x' y => (Arg.isCls m).eqH (Arg.isKind m) (h x y) fun z => h1 y z x x')
    fun x y y' => (Arg.isCls m).eqH (Arg.isKind m) (h x y) fun z => h2 x z y y'

/-- The condition for a function of two classes of terms whose value is a class of terms, if `ClsExpr` builds
    z ∈ α ♀ β from α and from β. -/
theorem Double.ofClsExpr [Reducibility S] {a b c : Ty} {op : (V a → QF V) → (V b → QF V) → V c → QF V}
    (h1 : ∀ β z, ClsExpr fun α => op α β z) (h2 : ∀ α z, ClsExpr fun β => op α β z) :
    Double (k := .cls (.ind a)) (l := .cls (.ind b)) (m := .cls (.ind c)) S op :=
  .ofCls (fun _ _ => Kind.ext_ind _) (fun β z => Kind.ext_cls (clsExpr_ext (h1 β z)))
    fun α z => Kind.ext_cls (clsExpr_ext (h2 α z))

/-- The same as `Double.ofCls` for a relation x ♀ y. -/
theorem Double.ofRel [Reducibility S] {n : Arg} {op : Sym V k → Sym V l → Sym V (.rel m n)}
    (h : ∀ x y, (∀ w, Kind.Ext S (Arg.el m) fun z => op x y z w) ∧ ∀ z, Kind.Ext S (Arg.el n) (op x y z))
    (h1 : ∀ y z w, Kind.Ext S (Arg.el k) fun x => op x y (Arg.app m z) (Arg.app n w))
    (h2 : ∀ x z w, Kind.Ext S (Arg.el l) fun y => op x y (Arg.app m z) (Arg.app n w)) : Double S op :=
  have hr : ∀ x y, QThm S (symGiven (op x y)) := fun x y =>
    (Arg.isRel m n).redOf (Arg.isKind m) (Arg.isKind n) (h x y).1 (h x y).2
  .ofGiven hr
    (fun x x' y => qsyl (q10_11_21 fun z => q10_11_21 fun w => h1 y z w x x') ((Arg.isRel m n).eqOf (hr x y) (op x' y)))
    fun x y y' => qsyl (q10_11_21 fun z => q10_11_21 fun w => h2 x z w y y') ((Arg.isRel m n).eqOf (hr x y) (op x y'))

/-- Where x and y are terms, PM's condition as it is printed, (x, y) . E!(x ♀ y), is enough: ✱13·12. -/
theorem Double.ofTerms [Reducibility S] {a b : Ty} {op : V a → V b → Sym V m}
    (h : QThm S (all2 fun x y => symE fun u => symEq u (op x y))) : Double (k := .ind a) (l := .ind b) S op :=
  have hE : ∀ x y, QThm S (symE fun u => symEq u (op x y)) := fun x y => QThm.mp h (q11_1 _ x y)
  have g := fun x y => (Arg.isKind (S := S) m).reflX (QThm.mp (hE x y) (qiffMp (qsymE_iff _)))
  ⟨hE, fun x x' y => qsyl (Kind.ext_ind (fun x' => symEq (op x y) (op x' y)) x x')
      (qsyl (QL.t3_26 _ _) (QThm.mp (g x y) (QL.t2_27 _ _))),
    fun x y y' => qsyl (Kind.ext_ind (fun y' => symEq (op x y) (op x y')) y y')
      (qsyl (QL.t3_26 _ _) (QThm.mp (g x y) (QL.t2_27 _ _)))⟩

/-- A sum of two extensional expressions is extensional. -/
theorem qextOr {F G : Sym V k → QF V} (hF : Kind.Ext S (Arg.el k) F) (hG : Kind.Ext S (Arg.el k) G) :
    Kind.Ext S (Arg.el k) fun X => .or (F X) (G X) := fun X Y =>
  qsyl (qcomp (hF X Y) (hG X Y)) (QL.t4_39 _ _ _ _)

section Signs
variable [Reducibility S] {a b c : Ty}
/-- x ∈ α is extensional in α. -/
theorem qextMemR (x : V a) : Kind.Ext S QF.cls fun α => x ∈ α := Kind.isCls_cls.memEq x
/-- xRy is extensional in R. -/
theorem qextHoldsM (x : V a) (y : V b) : Kind.Ext S QF.rel fun R => relHolds x R y := Kind.isRel_rel.ext_holds x y
/-- An expression of two terms is extensional in each. -/
theorem qextTerms (F : V a → V b → QF V) : (∀ w, Kind.Ext S (Arg.el (.ind a)) fun z => F z w) ∧
    ∀ z, Kind.Ext S (Arg.el (.ind b)) (F z) := ⟨fun _ => Kind.ext_ind _, fun _ => Kind.ext_ind _⟩

/-- α ∩ β -/
theorem Double.inter : Double (k := .cls (.ind a)) (l := .cls (.ind a)) (m := .cls (.ind a)) S clsInter :=
  .ofCls (fun _ _ => Kind.ext_ind _) (fun _ z => Kind.ext_and (qextMemR z) (Kind.ext_const _))
    fun _ z => Kind.ext_and (Kind.ext_const _) (qextMemR z)
/-- α ∪ β -/
theorem Double.union : Double (k := .cls (.ind a)) (l := .cls (.ind a)) (m := .cls (.ind a)) S clsUnion :=
  .ofCls (fun _ _ => Kind.ext_ind _) (fun _ z => qextOr (k := .cls (.ind a)) (qextMemR z) (Kind.ext_const _))
    fun _ z => qextOr (k := .cls (.ind a)) (Kind.ext_const _) (qextMemR z)
/-- R ∩̇ S -/
theorem Double.relInter :
    Double (k := .rel (.ind a) (.ind b)) (l := .rel (.ind a) (.ind b)) (m := .rel (.ind a) (.ind b)) S QF.relInter :=
  .ofRel (fun _ _ => qextTerms _) (fun _ z w => Kind.ext_and (qextHoldsM z w) (Kind.ext_const _))
    fun _ z w => Kind.ext_and (Kind.ext_const _) (qextHoldsM z w)
/-- R ⊍ S -/
theorem Double.relUnion :
    Double (k := .rel (.ind a) (.ind b)) (l := .rel (.ind a) (.ind b)) (m := .rel (.ind a) (.ind b)) S QF.relUnion :=
  .ofRel (fun _ _ => qextTerms _)
    (fun _ z w => qextOr (k := .rel (.ind a) (.ind b)) (qextHoldsM z w) (Kind.ext_const _))
    fun _ z w => qextOr (k := .rel (.ind a) (.ind b)) (Kind.ext_const _) (qextHoldsM z w)
/-- R | S -/
theorem Double.relProd :
    Double (k := .rel (.ind a) (.ind b)) (l := .rel (.ind b) (.ind c)) (m := .rel (.ind a) (.ind c)) S QF.relProd :=
  .ofRel (fun _ _ => qextTerms _) (fun _ z _ => Kind.ext_ex fun y => Kind.ext_and (qextHoldsM z y) (Kind.ext_const _))
    fun _ _ w => Kind.ext_ex fun y => Kind.ext_and (Kind.ext_const _) (qextHoldsM y w)
/-- α ↿ R -/
theorem Double.limDom :
    Double (k := .cls (.ind a)) (l := .rel (.ind a) (.ind b)) (m := .rel (.ind a) (.ind b)) S QF.limDom :=
  .ofRel (fun _ _ => qextTerms _) (fun _ z _ => Kind.ext_and (qextMemR z) (Kind.ext_const _))
    fun _ z w => Kind.ext_and (Kind.ext_const _) (qextHoldsM z w)
/-- R ↾ β -/
theorem Double.limCdom :
    Double (k := .rel (.ind a) (.ind b)) (l := .cls (.ind b)) (m := .rel (.ind a) (.ind b)) S QF.limCdom :=
  .ofRel (fun _ _ => qextTerms _) (fun _ z w => Kind.ext_and (qextHoldsM z w) (Kind.ext_const _))
    fun _ _ w => Kind.ext_and (Kind.ext_const _) (qextMemR w)
/-- R ⥏ α -/
theorem Double.limFld :
    Double (k := .rel (.ind a) (.ind a)) (l := .cls (.ind a)) (m := .rel (.ind a) (.ind a)) S QF.limFld :=
  .ofRel (fun _ _ => qextTerms _)
    (fun _ z w => Kind.ext_and (Kind.ext_and (Kind.ext_const _) (qextHoldsM z w)) (Kind.ext_const _))
    fun _ z w => Kind.ext_and (Kind.ext_and (qextMemR z) (Kind.ext_const _)) (qextMemR w)
/-- α ↑ β, which PM does not name here -/
theorem Double.clsArrow :
    Double (k := .cls (.ind a)) (l := .cls (.ind b)) (m := .rel (.ind a) (.ind b)) S QF.clsArrow :=
  .ofRel (fun _ _ => qextTerms _) (fun _ z _ => Kind.ext_and (qextMemR z) (Kind.ext_const _))
    fun _ _ w => Kind.ext_and (Kind.ext_const _) (qextMemR w)

/-! Propositions of ✱38 at ∩ and |, in the notation of the earlier files. -/

/-- ✱38·1 at ∩: `γ(α∩)β . ≡ . γ = α ∩ β`. α, β and γ are any classes of terms. -/
theorem check_star38_1_inter (α β γ : V a → QF V) :
    QThm S (iff (relCCHolds γ (fun γ β => clsEq γ (α ∩ β)) β) (clsEq γ (α ∩ β))) :=
  q38_1 (k := .cls (.ind a)) (l := .cls (.ind a)) (m := .cls (.ind a)) .inter γ α (Arg.given_cls β)

/-- ✱38·13 at ∩: `γ ∈ α∩''κ . ≡ . (∃β) . β ∈ κ . γ = α ∩ β`, "the classes of foreign members of the various English
    Clubs" (p. 311). κ is any class of classes. -/
theorem check_star38_13_inter (α γ : V a → QF V) (κ : (V a → QF V) → QF V) :
    QThm S (iff (clsClsMem γ (relImgCC (fun γ β => clsEq γ (α ∩ β)) κ))
      (clsEx fun β => QF.and (β ∈ κ) (clsEq γ (α ∩ β)))) :=
  q38_13 (k := .cls (.ind a)) (l := .cls (.ind a)) (m := .cls (.ind a)) .inter γ α κ

/-- ✱38·11 at |: `R|'S = |S'R = R | S` (p. 311). R and S are any relations between terms. -/
theorem check_star38_11_relProd (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (QF.and
      (descRel ((fun T S' => relEq T (R ❘ S')) ʻ S') fun T =>
        descRel ((fun T R => relEq T (R ❘ S')) ʻ R) fun U => relEq T U)
      (descRel ((fun T R => relEq T (R ❘ S')) ʻ R) fun T => relEq T (R ❘ S'))) :=
  q38_11 (k := .rel (.ind a) (.ind b)) (l := .rel (.ind b) (.ind c)) (m := .rel (.ind a) (.ind c)) .relProd
    (Arg.given_rel R) (Arg.given_rel S')

/-- ✱38·1 at |, which PM states as ✱43·1: `P(R|)Q . ≡ . P = R | Q`. P, Q and R are any relations between terms. -/
theorem check_star38_1_relProd (P : V a → V c → QF V) (R : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (iff (relRelHolds P (fun P Q => relEq P (R ❘ Q)) Q) (relEq P (R ❘ Q))) :=
  q38_1 (k := .rel (.ind a) (.ind b)) (l := .rel (.ind b) (.ind c)) (m := .rel (.ind a) (.ind c)) .relProd P R
    (Arg.given_rel Q)

/-- ✱38·3 at |: `λ|,,''μ = γ̂{(∃S) . S ∈ μ . γ = λ |,, S} = γ̂{(∃S) . S ∈ μ . γ = |S''λ}`, the class of p. 312 of which
    "the members of its members" are the products R | S with R ∈ λ and S ∈ μ. λ and μ are any classes of relations, and
    `I S'` is λ |,, S, or |S''λ, by ✱38·03 one expression. -/
theorem check_star38_3_relProd (lam : (V a → V b → QF V) → QF V) (μ : (V b → V c → QF V) → QF V) :
    let I : (V b → V c → QF V) → (V a → V c → QF V) → QF V := fun S' T => relEx fun R =>
      QF.and (relClsMem R lam) (relRelHolds T (fun T R => relEq T (R ❘ S')) R)
    QThm S (QF.and
      (symEq (k := .cls (.cls (.rel (.ind a) (.ind c))))
        (symImg (k := .cls (.rel (.ind a) (.ind c))) (l := .rel (.ind b) (.ind c)) (fun γ S' => relClsEq γ (I S')) μ)
        fun γ => relEx fun S' => QF.and (relClsMem S' μ) (relClsEq γ (I S')))
      (symEq (k := .cls (.cls (.rel (.ind a) (.ind c))))
        (fun γ => relEx fun S' => QF.and (relClsMem S' μ) (relClsEq γ (I S')))
        fun γ => relEx fun S' => QF.and (relClsMem S' μ) (relClsEq γ (I S')))) :=
  q38_3 (k := .rel (.ind a) (.ind b)) (l := .rel (.ind b) (.ind c)) (m := .rel (.ind a) (.ind c)) .relProd lam μ

/-- "In this case, since α ∩ β = β ∩ α, we have α∩ = ∩α" (p. 311). -/
theorem check_star38_inter_comm (α : V a → QF V) :
    QThm S (relCCEq (fun γ β => clsEq γ (α ∩ β)) fun γ β => clsEq γ (β ∩ α)) :=
  QThm.mp (q10_11 fun φ => q10_11 fun θ => QThm.mp (q22_51 α (pf θ)) (Kind.kind_cls.congrR _ _ (pf φ)))
    (Kind.isRel_relCC.eqOf (Kind.isRel_relCC.redOf Kind.kind_cls Kind.kind_cls
      (fun β => Kind.ext_eqL Kind.kind_cls (α ∩ β)) fun γ => Double.inter.extR γ α) fun γ β => clsEq γ (β ∩ α))
end Signs

/-- `x♀ = ♀x . ⊃ . x ♀ y = y ♀ x`, where both arguments are of one kind. -/
theorem qopCommGives [Reducibility S] {op : Sym V k → Sym V k → Sym V m} (h : Double S op) (x : Sym V k) {y : Sym V k}
    (hy : QThm S (symGiven y)) : QThm S (imp (symEq (opLeft op x) (opRight op x)) (symEq (op x y) (op y x))) :=
  qsyl ((Arg.isRel m k).ext_holds (op x y) y (opLeft op x) (opRight op x))
    (qsyl (QL.t3_26 _ _) (qsyl (QThm.mp (QThm.mp ((Arg.isKind m).reflX (h.given x y))
      (qiffMpr (q38_1 h (op x y) x hy))) (QL.t2_27 _ _)) (qiffMp (q38_101 h (op x y) hy x))))

/-- "When the function concerned is not commutative, this does not hold. Thus for example we do not have R| = |R" (p.
    311). R| = |R is not a theorem for every R, in any system: with two terms, R holding of x and y when x = a and T
    when y = a, it would give R | T = T | R. -/
theorem not_qthm_star38_relProd_comm (S : Sys twoModel.den) :
    ¬ ∀ R : Sym twoModel.den (.rel (.ind .ind) (.ind .ind)),
      QThm S (symEq
        (opLeft (l := .rel (.ind .ind) (.ind .ind)) (m := .rel (.ind .ind) (.ind .ind)) QF.relProd R)
        (opRight (k := .rel (.ind .ind) (.ind .ind)) (m := .rel (.ind .ind) (.ind .ind)) QF.relProd R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys twoModel.den) := ⟨rfl⟩
  let a : twoModel.den .ind := true
  let o : twoModel.den .ind := false
  let R : twoModel.den .ind → twoModel.den .ind → QF twoModel.den := fun x _ => ident x a
  let T : twoModel.den .ind → twoModel.den .ind → QF twoModel.den := fun _ y => ident y a
  have e : QThm _ (relEq (R ❘ T) (T ❘ R)) := QThm.mp (qthm_withRed (h R))
    (qopCommGives (k := .rel (.ind .ind) (.ind .ind)) (m := .rel (.ind .ind) (.ind .ind)) .relProd R (Arg.given_rel T))
  have c : ∀ (P Q : twoModel.den .ind → twoModel.den .ind → QF twoModel.den) x z,
      QThm _ (iff (relHolds x (P ❘ Q) z) (ex fun y => QF.and (P x y) (Q y z))) := fun P Q x z =>
    qiffTrans (q34_1 P Q x z) (q10_11_281 fun y => QThm.mp (qandI (q21_3 P x y) (q21_3 Q y z)) (QL.t4_38 _ _ _ _))
  not_qthm_of_countermodel twoModel
    (p := iff (ex fun y => QF.and (R o y) (T y o)) (ex fun y => QF.and (T o y) (R y o))) rfl
    (QThm.mp (QThm.mp (QThm.mp e (qiffMp (q21_43 _ _))) (q11_1 _ o o)) (qiffMp (qiffIffCongr (c R T o o) (c T R o o))))

/-! ## x ♀ y as a description

  Here x ♀ y is (ιv)Φ(v, x, y) for a condition Φ, as R'y is (ιx)(xRy) in ✱30, and has a scope: u = x ♀ y is
  `[(ιv)Φ(v, x, y)] . u = (ιv)Φ(v, x, y)`. PM's (x, y) . E!(x ♀ y) is then ✱14·02 as it stands. α ♀,, y is a class, not
  a description, so that ✱38·22, ✱38·23 and the first links of ✱38·3 and ✱38·31 for it are had from the numbered
  propositions by `Double.ofDesc`. -/

namespace QF
/-- ✱38·01 with x ♀ y a description. -/
@[reducible] def descLeft (Φ : Sym V m → Sym V k → Sym V l → QF V) (x : Sym V k) : Sym V (.rel m l) :=
  fun u y => symDesc (fun v => Φ v x y) fun v => symEq u v
/-- ✱38·02 with x ♀ y a description. -/
@[reducible] def descRight (Φ : Sym V m → Sym V k → Sym V l → QF V) (y : Sym V l) : Sym V (.rel m k) :=
  fun u x => symDesc (fun v => Φ v x y) fun v => symEq u v
end QF

/-- The condition on Φ: (x, y) . E!(ιv)Φ(v, x, y), and that Φ is extensional in x and in y. -/
def DoubleDesc (S : Sys V) (Φ : Sym V m → Sym V k → Sym V l → QF V) : Prop :=
  (∀ x y, QThm S (symE fun v => Φ v x y)) ∧ (∀ v y, Kind.Ext S (Arg.el k) fun x => Φ v x y) ∧
    ∀ v x, Kind.Ext S (Arg.el l) (Φ v x)

/-- A function x ♀ y is the case of v = x ♀ y for Φ. -/
theorem Double.toDesc [Reducibility S] (h : Double S op) : DoubleDesc S fun v x y => symEq v (op x y) :=
  ⟨h.1, fun v y => h.extL v y, fun v x => h.extR v x⟩

section Description
variable {Φ : Sym V m → Sym V k → Sym V l → QF V}
/-- G(ιv)Ψ(v, X) is extensional in X if Ψ is. -/
theorem qextDescCond {n : Arg} (Ψ : Sym V m → Sym V n → QF V) (h : ∀ v, Kind.Ext S (Arg.el n) (Ψ v))
    (G : Sym V m → QF V) : Kind.Ext S (Arg.el n) fun X => symDesc (fun v => Ψ v X) G :=
  Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_all fun χ => Kind.ext_iff (h (Arg.app m χ)) (Kind.ext_const _))
    (Kind.ext_const _)
/-- u = (ιv)(Ψv) is extensional in u. -/
theorem qextEqDesc [Reducibility S] (Ψ : Sym V m → QF V) :
    Kind.Ext S (Arg.el m) fun u => symDesc Ψ fun v => symEq u v :=
  Kind.ext_desc Ψ fun θ => Kind.ext_eqL (Arg.isKind m) (Arg.app m θ)
/-- u = (ιv)(Ψv) asserts that u is given by a predicative function. -/
theorem qeqDescGiven [Reducibility S] (Ψ : Sym V m → QF V) (u : Sym V m) :
    QThm S (imp (symDesc Ψ fun v => symEq u v) (symGiven u)) :=
  QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) ((Arg.isKind m).el_red u _)) (qiffMp (q10_23 _ _))
/-- `Ψv . ≡_v . v = θ : ⊃ : χ = (ιv)(Ψv) . ≡ . χ = θ` -/
theorem qeqDescUnder [Reducibility S] (Ψ : Sym V m → QF V) (θ χ : V m.ty) :
    QThm S (imp (.all fun χ => iff (Ψ (Arg.app m χ)) (symEq (Arg.app m χ) (Arg.app m θ)))
      (iff (symDesc Ψ fun v => symEq (Arg.app m χ) v) (symEq (Arg.app m χ) (Arg.app m θ)))) :=
  (Arg.isKind m).descUnder (Kind.ext_eqR (Arg.isKind m) (Arg.app m χ)) θ
/-- From E!(ιv)(Ψv) to G(ιu)(Cu), where Cu is u = (ιv)(Ψv) and G holds of the θ that is (ιv)(Ψv). -/
theorem qdescOfDesc [Reducibility S] {Ψ C G : Sym V m → QF V} (hE : QThm S (symE Ψ))
    (hC : ∀ χ, QThm S (iff (C (Arg.app m χ)) (symDesc Ψ fun v => symEq (Arg.app m χ) v)))
    (hG : ∀ θ, QThm S (imp (.all fun χ => iff (Ψ (Arg.app m χ)) (symEq (Arg.app m χ) (Arg.app m θ)))
      (G (Arg.app m θ)))) : QThm S (symDesc C G) :=
  QThm.mp hE (q10_11_28 fun θ => qcomp (q10_11_21 fun χ => qimpIffTransL (hC χ) (qeqDescUnder Ψ θ χ)) (hG θ))

/-- ✱38·1 -/
theorem check_star38_1_desc [Reducibility S] (h : DoubleDesc S Φ) (u : Sym V m) (x : Sym V k) {y : Sym V l}
    (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds u (descLeft Φ x) y) (symDesc (fun v => Φ v x y) fun v => symEq u v)) :=
  qsymHolds (R := descLeft Φ x) (fun y => qextEqDesc fun v => Φ v x y)
    (fun _ => qextDescCond (fun v y => Φ v x y) (fun v => h.2.2 v x) _) (qeqDescGiven _ u) hy

/-- ✱38·101 -/
theorem check_star38_101_desc [Reducibility S] (h : DoubleDesc S Φ) (u : Sym V m) {x : Sym V k}
    (hx : QThm S (symGiven x)) (y : Sym V l) :
    QThm S (iff (symHolds u (descRight Φ y) x) (symDesc (fun v => Φ v x y) fun v => symEq u v)) :=
  qsymHolds (R := descRight Φ y) (fun x => qextEqDesc fun v => Φ v x y)
    (fun _ => qextDescCond (fun v x => Φ v x y) (fun v => h.2.1 v y) _) (qeqDescGiven _ u) hx

/-- ✱38·11 -/
theorem check_star38_11_desc [Reducibility S] (h : DoubleDesc S Φ) {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (QF.and
      (symDesc (symFn (descLeft Φ x) y) fun u => symDesc (symFn (descRight Φ y) x) fun v => symEq u v)
      (symDesc (symFn (descRight Φ y) x) fun u => symDesc (fun v => Φ v x y) fun v => symEq u v)) :=
  have r := fun θ => (Arg.isKind (S := S) m).refl θ
  have hL := fun χ => check_star38_1_desc h (Arg.app m χ) x hy
  have hR := fun χ => check_star38_101_desc h (Arg.app m χ) hx y
  qandI
    (qdescOfDesc (h.1 x y) hL fun θ => qsyl
      (qcomp (q10_11_21 fun χ => qimpIffTransL (hR χ) (qeqDescUnder (fun v => Φ v x y) θ χ))
        (QThm.mp (r θ) (QL.t2_02 _ _))) (q10_24 (fun η => QF.and
          (.all fun χ => iff (symFn (descRight Φ y) x (Arg.app m χ)) (symEq (Arg.app m χ) (Arg.app m η)))
          (symEq (Arg.app m θ) (Arg.app m η))) θ))
    (qdescOfDesc (h.1 x y) hR fun θ => qsyl (qeqDescUnder (fun v => Φ v x y) θ θ)
      (qsyl (QL.t3_27 _ _) (QThm.mp (r θ) (QL.t2_27 _ _))))

/-- ✱38·12 -/
theorem check_star38_12_desc [Reducibility S] (h : DoubleDesc S Φ) {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (QF.and (symE (symFn (descLeft Φ x) y)) (symE (symFn (descRight Φ y) x))) :=
  QThm.mp (check_star38_11_desc h hx hy) (QThm.mp (qandI (Kind.descE _) (Kind.descE _)) (QL.t3_47 _ _ _ _))

/-- ✱38·13 -/
theorem check_star38_13_desc [Reducibility S] (h : DoubleDesc S Φ) (u : Sym V m) (x : Sym V k) (α : Sym V (.cls l)) :
    QThm S (iff (symMem u (symImg (descLeft Φ x) α))
      (symEx fun y => QF.and (symMem y α) (symDesc (fun v => Φ v x y) fun v => symEq u v))) :=
  qiffTrans (qsym37_1 (descLeft Φ x) α u)
    (q10_11_281 fun η => qandCongrR _ (check_star38_1_desc h u x ((Arg.isKind l).red_p η)))

/-- ✱38·131, which with ✱38·03 is ✱38·21 as well -/
theorem check_star38_131_desc [Reducibility S] (h : DoubleDesc S Φ) (u : Sym V m) (y : Sym V l) (α : Sym V (.cls k)) :
    QThm S (iff (symMem u (symImg (descRight Φ y) α))
      (symEx fun x => QF.and (symMem x α) (symDesc (fun v => Φ v x y) fun v => symEq u v))) :=
  qiffTrans (qsym37_1 (descRight Φ y) α u)
    (q10_11_281 fun η => qandCongrR _ (check_star38_101_desc h u ((Arg.isKind k).red_p η) y))

/-- α ♀,, y = ♀y''α has the condition of the numbered propositions when x ♀ y is a description. ✱38·11, ✱38·12, ✱38·13
    and ✱38·131 at this function are ✱38·22, ✱38·23 and the first links of ✱38·3 and ✱38·31. -/
theorem Double.ofDesc [Reducibility S] (h : DoubleDesc S Φ) :
    Double S fun (α : Sym V (.cls k)) (y : Sym V l) => symImg (descRight Φ y) α :=
  .ofGiven (fun α y => qsymGivenImg (descRight Φ y) α)
    (fun α β y => Kind.imgCongr (Arg.isKind m) (Arg.isCls m) (Arg.isCls k) (Arg.isRel m k) (descRight Φ y) α β)
    fun α y y' => (Arg.isCls m).eqH (Arg.isKind m) (qsymExtImg (descRight Φ y) α) fun φ => Kind.qimpEx fun χ =>
      have hx := (Arg.isKind (S := S) k).red_p χ
      qsyl (qimpIffTransL (check_star38_101_desc h (Arg.app m φ) hx y) (qimpIffTransR
        (qextDescCond (fun v y => Φ v (Arg.app k χ) y) (fun v => h.2.2 v (Arg.app k χ)) _ y y')
        (qiffSymm (check_star38_101_desc h (Arg.app m φ) hx y')))) (qandCongrRImp _ _ _)
end Description

/-! ## What the premises are for -/

/-- `E!R'Y . ⊃ . (∃φ) . Y = φ!`, for any R. -/
theorem qfnGiven [Reducibility S] (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (imp (symE (symFn R Y)) (symGiven Y)) :=
  qsyl (Arg.isKind k).exOf (QThm.mp (q10_11 fun χ => qsyl (qholdsGiven (Arg.app k χ) R Y) (QL.t3_27 _ _))
    (qiffMp (q10_23 _ _)))

/-- The implication of ✱38·1 from left to right, for any y. -/
theorem check_star38_1_half [Reducibility S] (h : Double S op) (u : Sym V m) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds u (opLeft op x) y) (symEq u (op x y))) :=
  have g : QThm S (imp (symGiven y) (iff (symHolds u (opLeft op x) y) (symEq u (op x y)))) :=
    qgivenImp (G := fun y => iff (symHolds u (opLeft op x) y) (symEq u (op x y)))
      (Kind.ext_iff ((Arg.isRel m l).ext_holdsR (Arg.isKind m) (Arg.isKind l) (opLeft op x) u) (h.extR u x))
      (fun φ => q38_1 h u x ((Arg.isKind l).red_p φ)) y
  qimpMpH (QL.t2_08 _) (qsyl (qsyl (qholdsGiven u (opLeft op x) y) (QL.t3_27 _ _)) (qsyl g (QL.t3_26 _ _)))

/-- The implication of ✱38·101 from left to right, for any x. -/
theorem check_star38_101_half [Reducibility S] (h : Double S op) (u : Sym V m) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds u (opRight op y) x) (symEq u (op x y))) :=
  have g : QThm S (imp (symGiven x) (iff (symHolds u (opRight op y) x) (symEq u (op x y)))) :=
    qgivenImp (G := fun x => iff (symHolds u (opRight op y) x) (symEq u (op x y)))
      (Kind.ext_iff ((Arg.isRel m k).ext_holdsR (Arg.isKind m) (Arg.isKind k) (opRight op y) u) (h.extL u y))
      (fun φ => q38_101 h u ((Arg.isKind k).red_p φ) y) x
  qimpMpH (QL.t2_08 _) (qsyl (qsyl (qholdsGiven u (opRight op y) x) (QL.t3_27 _ _)) (qsyl g (QL.t3_26 _ _)))

/-- If ✱38·1 holds at u = x ♀ y, then y is given by a predicative function. -/
theorem check_star38_1_given_needed [Reducibility S] (h : Double S op) (x : Sym V k) (y : Sym V l)
    (k1 : QThm S (iff (symHolds (op x y) (opLeft op x) y) (symEq (op x y) (op x y)))) : QThm S (symGiven y) :=
  QThm.mp (QThm.mp ((Arg.isKind m).reflX (h.given x y)) (qiffMpr k1)) (qsyl (qholdsGiven _ _ y) (QL.t3_27 _ _))

/-- If ✱38·101 holds at u = x ♀ y, then x is. -/
theorem check_star38_101_given_needed [Reducibility S] (h : Double S op) (x : Sym V k) (y : Sym V l)
    (k101 : QThm S (iff (symHolds (op x y) (opRight op y) x) (symEq (op x y) (op x y)))) : QThm S (symGiven x) :=
  QThm.mp (QThm.mp ((Arg.isKind m).reflX (h.given x y)) (qiffMpr k101)) (qsyl (qholdsGiven _ _ x) (QL.t3_27 _ _))

/-- If ✱38·12 holds, x and y both are, whatever ♀ is. ✱38·11 implies ✱38·12 (✱14·21), and ✱38·22 and ✱38·23 are ✱38·11
    and ✱38·12 for ♀,,. -/
theorem check_star38_12_given_needed [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (x : Sym V k) (y : Sym V l)
    (k12 : QThm S (QF.and (symE (symFn (opLeft op x) y)) (symE (symFn (opRight op y) x)))) :
    QThm S (QF.and (symGiven x) (symGiven y)) :=
  qandI (QThm.mp (QThm.mp k12 (QL.t3_27 _ _)) (qfnGiven _ x)) (QThm.mp (QThm.mp k12 (QL.t3_26 _ _)) (qfnGiven _ y))

/-- The condition on ♀ follows, for the letters that predicative functions give, from ✱38·1, ✱38·101 and the first part
    of ✱38·12, taken for every u and for all x and y so given. Where every x and y is given (terms, classes of terms,
    relations between terms) it is the whole of `Double`. -/
theorem check_star38_double_needed [Reducibility S]
    (k1 : ∀ u x y, QThm S (symGiven x) → QThm S (symGiven y) →
      QThm S (iff (symHolds u (opLeft op x) y) (symEq u (op x y))))
    (k101 : ∀ u x y, QThm S (symGiven x) → QThm S (symGiven y) →
      QThm S (iff (symHolds u (opRight op y) x) (symEq u (op x y))))
    (k12 : ∀ x y, QThm S (symGiven x) → QThm S (symGiven y) → QThm S (symE (symFn (opLeft op x) y))) :
    (∀ x y, QThm S (symGiven x) → QThm S (symGiven y) → QThm S (symE fun u => symEq u (op x y))) ∧
    (∀ x x' y, QThm S (symGiven x) → QThm S (symGiven x') → QThm S (symGiven y) →
      QThm S (imp (symEq x x') (symEq (op x y) (op x' y)))) ∧
    ∀ x y y', QThm S (symGiven x) → QThm S (symGiven y) → QThm S (symGiven y') →
      QThm S (imp (symEq y y') (symEq (op x y) (op x y'))) :=
  have hE : ∀ x y, QThm S (symGiven x) → QThm S (symGiven y) → QThm S (symE fun u => symEq u (op x y)) :=
    fun x y hx hy => QThm.mp (k12 x y hx hy) (qiffMp (Kind.exists1Congr fun χ => k1 (Arg.app m χ) x y hx hy))
  have g := fun x y hx hy => (Arg.isKind (S := S) m).reflX (QThm.mp (hE x y hx hy) (qiffMp (qsymE_iff _)))
  ⟨hE, fun x x' y hx hx' hy => qsyl (qimpIffTransL (qiffSymm (k101 (op x y) x y hx hy)) (qimpIffTransR
      ((Arg.isRel m k).ext_holdsR (Arg.isKind m) (Arg.isKind k) (opRight op y) (op x y) x x')
      (k101 (op x y) x' y hx' hy))) (qsyl (QL.t3_26 _ _) (QThm.mp (g x y hx hy) (QL.t2_27 _ _))),
    fun x y y' hx hy hy' => qsyl (qimpIffTransL (qiffSymm (k1 (op x y) x y hx hy)) (qimpIffTransR
      ((Arg.isRel m l).ext_holdsR (Arg.isKind m) (Arg.isKind l) (opLeft op x) (op x y) y y')
      (k1 (op x y) x y' hx hy'))) (qsyl (QL.t3_26 _ _) (QThm.mp (g x y hx hy) (QL.t2_27 _ _)))⟩

namespace QF
/-- κ ∩ λ for classes of classes: ✱22·02 one type up. -/
@[reducible] def clsClsInter {a : Ty} (κ l : (V a → QF V) → QF V) : (V a → QF V) → QF V := fun α =>
  QF.and (α ∈ κ) (α ∈ l)
end QF

/-- κ ∩ λ has the condition on ♀, for any Lean functions κ and λ of a class. -/
theorem Double.clsClsInter [Reducibility S] {a : Ty} : Double (k := .cls (.cls (.ind a))) (l := .cls (.cls (.ind a)))
    (m := .cls (.cls (.ind a))) S QF.clsClsInter :=
  .ofCls (fun κ l => Kind.ext_and (Kind.isCls_clsCls.ext_mem Kind.kind_cls κ)
      (Kind.isCls_clsCls.ext_mem Kind.kind_cls l))
    (fun _ z => Kind.ext_and (Kind.isCls_clsCls.memEq (pf z)) (Kind.ext_const _))
    fun _ z => Kind.ext_and (Kind.ext_const _) (Kind.isCls_clsCls.memEq (pf z))

section CounterModels
/-- `tagExpr` (PM/Star35.lean), a Lean function of a class that is not extensional, is identical with no φ!: that some
    φ! gives it is not a theorem of any system. -/
theorem not_qthm_tagExpr_given (S : Sys tagModel.den) :
    ¬ QThm S (symGiven (k := .cls (.cls (.ind .ind))) tagExpr) := fun h =>
  not_qthm_tagExpr_red S (QThm.mp h (QThm.mp (q10_11 fun θ => qredOfEq tagExpr (clsApp θ)) (qiffMp (q10_23 _ _))))

/-- ✱38·1 at κ ∩ λ, a function that has the condition on ♀ (`Double.clsClsInter`), is not a theorem for all Lean
    functions u, κ and λ of a class, in any system. -/
theorem not_qthm_star38_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ u x y : Sym tagModel.den (.cls (.cls (.ind .ind))),
      QThm S (iff (symHolds u (opLeft (l := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter x) y)
        (symEq u (clsClsInter x y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (check_star38_1_given_needed .clsClsInter tagExpr tagExpr (qthm_withRed (h _ _ _)))

/-- The same for ✱38·101. -/
theorem not_qthm_star38_101_without_given (S : Sys tagModel.den) :
    ¬ ∀ u x y : Sym tagModel.den (.cls (.cls (.ind .ind))),
      QThm S (iff (symHolds u (opRight (k := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter y) x)
        (symEq u (clsClsInter x y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (check_star38_101_given_needed .clsClsInter tagExpr tagExpr (qthm_withRed (h _ _ _)))

/-- The same for ✱38·12. -/
theorem not_qthm_star38_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ x y : Sym tagModel.den (.cls (.cls (.ind .ind))),
      QThm S (QF.and
        (symE (symFn (opLeft (l := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter x) y))
        (symE (symFn (opRight (k := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter y) x))) :=
  fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (check_star38_12_given_needed _ tagExpr tagExpr (qthm_withRed (h _ _)))
    (QL.t3_26 _ _))

/-- The same for ✱38·11, which implies ✱38·12. -/
theorem not_qthm_star38_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ x y : Sym tagModel.den (.cls (.cls (.ind .ind))),
      QThm S (QF.and
        (symDesc (symFn (opLeft (l := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter x) y) fun u =>
          symDesc (symFn (opRight (k := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter y) x)
            fun v => symEq u v)
        (symDesc (symFn (opRight (k := .cls (.cls (.ind .ind))) (m := .cls (.cls (.ind .ind))) clsClsInter y) x)
          fun u => symEq u (clsClsInter x y))) := fun h =>
  not_qthm_star38_12_without_given S fun x y => QThm.mp (h x y)
    (QThm.mp (qandI (Kind.descE _) (Kind.descE _)) (QL.t3_47 _ _ _ _))

/-- ✱38·23 at α ∩ β, α and β classes of terms, is not a theorem for every Lean function κ of a class, in any system. -/
theorem not_qthm_star38_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (β : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (QF.and
        (symE (symFn (opLeft (opImg (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) clsInter) κ) β))
        (symE (symFn (opRight (opImg (k := .cls (.ind .ind)) (m := .cls (.ind .ind)) clsInter) β) κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (check_star38_12_given_needed _ tagExpr _ (qthm_withRed (h _ fun x => ident x x)))
    (QL.t3_26 _ _))

/-- The same for ✱38·22, which implies ✱38·23. -/
theorem not_qthm_star38_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (β : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (QF.and
        (symDesc (symFn (opLeft (opImg (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) clsInter) κ) β) fun μ =>
          symDesc (symFn (opRight (opImg (k := .cls (.ind .ind)) (m := .cls (.ind .ind)) clsInter) β) κ) fun ν =>
            symEq μ ν)
        (symDesc (symFn (opRight (opImg (k := .cls (.ind .ind)) (m := .cls (.ind .ind)) clsInter) β) κ) fun μ =>
          symEq μ (opImg (k := .cls (.ind .ind)) (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) clsInter κ β))) :=
  fun h => not_qthm_star38_23_without_given S fun κ β => QThm.mp (h κ β)
    (QThm.mp (qandI (Kind.descE _) (Kind.descE _)) (QL.t3_47 _ _ _ _))

/-- α ♀ β = ẑ(tagExpr α): a function of two classes of terms that is formed by the Lean function `tagExpr`
    (PM/Star35.lean), which is not extensional. It uses neither z nor β. -/
@[reducible] def taggedOp (α _β : tagModel.den .ind → QF tagModel.den) : tagModel.den .ind → QF tagModel.den :=
  fun _ => tagExpr α

/-- PM's printed condition, E!(ιγ)(γ = α ♀ β) for all α and β, holds of it. -/
theorem check_star38_tagged_E {S : Sys tagModel.den} [Reducibility S] (α β : tagModel.den .ind → QF tagModel.den) :
    QThm S (symE (k := .cls (.ind .ind)) fun γ => symEq γ (taggedOp α β)) :=
  QThm.mp (Arg.given_cls _) (qiffMpr (qsymE_iff (k := .cls (.ind .ind)) _))

/-- ✱38·101 is not a theorem for it, in any system: the second part of `Double` is needed beside PM's printed
    condition. All the letters are classes of terms, which predicative functions give. -/
theorem not_qthm_star38_101_tagged (S : Sys tagModel.den) :
    ¬ ∀ γ α β : tagModel.den .ind → QF tagModel.den, QThm S (iff
      (symHolds (k := .cls (.ind .ind)) (l := .cls (.ind .ind)) γ
        (opRight (k := .cls (.ind .ind)) (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) taggedOp β) α)
      (symEq (k := .cls (.ind .ind)) γ (taggedOp α β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let S' : Sys tagModel.den := ⟨S.compr, true, S.style⟩
  let k : Arg := .cls (.ind .ind)
  let N : tagModel.den .ind → QF tagModel.den := fun x => ident x x
  let o : tagModel.den .ind := ()
  have k101 := fun u x y => qthm_withRed (h u x y)
  have c : ∀ x x', QThm S' (imp (symEq (k := k) x x') (symEq (k := k) (taggedOp x N) (taggedOp x' N))) := fun x x' =>
    qsyl (qimpIffTransL (qiffSymm (k101 (taggedOp x N) x N)) (qimpIffTransR
      ((Arg.isRel k k).ext_holdsR (Arg.isKind k) (Arg.isKind k) (opRight (k := k) (l := k) (m := k) taggedOp N)
        (taggedOp x N) x x') (k101 (taggedOp x N) x' N)))
      (qsyl (QL.t3_26 _ _) (QThm.mp ((Arg.isKind k).reflX (Arg.given_cls (taggedOp x N))) (QL.t2_27 _ _)))
  have e : ∀ x x', QThm S' (imp (symEq (k := k) x x') (iff (tagExpr x) (tagExpr x'))) := fun x x' =>
    qsyl (c x x') (qimpIffTransL (qiffSymm (q20_3 (fun _ => tagExpr x) o)) (qimpIffTransR
      ((Kind.isCls_cls.memEq o) (taggedOp x N) (taggedOp x' N)) (q20_3 (fun _ => tagExpr x') o)))
  not_qthm_tagExpr S' (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ =>
    QThm.mp (qsyl (e (pf θ) (pf φ)) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))) (q10_27 _ _))
end CounterModels

end PM
