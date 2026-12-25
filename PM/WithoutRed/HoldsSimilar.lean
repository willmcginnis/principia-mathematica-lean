import PM.WithoutRed.SimilarGiven
import PM.WithoutRed.Letters
/-!
  For ✱73·4·52·521·53·531 (docs/REDUCIBILITY_MAP_RELATIONS.md): PM's sign "sm" is given between classes of classes and between classes of relations, on the third reading of "predicative", since what it comes to is given
  (PM/WithoutRed/SimilarGiven.lean); and the correlator for the last four.
-/
namespace PM.WithoutRed.Code
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V} {e : QF V}
/-! ## What "sm" comes to -/
section
variable {σ τ ρ : Ty}
/-- T ∈ 1 → 1, as it comes out: what has T to y, if anything has, is all that is the same as one thing; and conversely. -/
abbrev Units (E : V σ → V σ → QF V) (T : V σ → V τ → QF V) : QF V := .all fun y => imp (ex fun x => T x y) (ex fun x₀ => .all fun x => iff (T x y) (E x x₀))
abbrev Dom (T : V σ → V τ → QF V) (A : V σ → QF V) : QF V := .all fun x => iff (A x) (ex fun y => T x y)
abbrev Cdom (T : V σ → V τ → QF V) (H : V τ → QF V) : QF V := .all fun y => iff (H y) (ex fun x => T x y)
abbrev Nf (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (T : V σ → V τ → QF V) (A : V σ → QF V) (H : V τ → QF V) : QF V :=
  QF.and (QF.and (QF.and (Units E T) (Units F fun y x => T x y)) (Dom T A)) (Cdom T H)
theorem nf_cor {E : V σ → V σ → QF V} {F : V τ → V τ → QF V} {T : V σ → V τ → QF V} (i : QThm S (Ident E)) (j : QThm S (Ident F)) (l : QThm S (MindsL E T)) (r : QThm S (MindsL F fun y x => T x y))
    (A : V σ → QF V) (H : V τ → QF V) : QThm S (iff (Nf E F T A H) (Cor E F T A H)) := by
  refine FollowsFrom.done (.iff_i ?_ ?_)
  · take u
    exact .and_i (.and_i (.and_i (of_units (.of i) u.l.l.l) (of_units (.of j) u.l.l.r)) u.l.r) u.r
  · take u
    exact .and_i (.and_i (.and_i (units_of (.of i) (.of l) u.l.l.l) (units_of (.of j) (.of r) u.l.l.r)) u.l.r) u.r
theorem ex_iff {φ ψ : V ρ → QF V} (h : ∀ T, QThm S (iff (φ T) (ψ T))) : QThm S (iff (ex φ) (ex ψ)) := q10_11_281 h
/-- the same with the one form for the other -/
theorem rep_iff {κ κ' μ : Ty} {φ ψ : V κ → V κ' → QF V} {χ : V μ → V κ → V κ' → QF V} (h : ∀ A H, QThm S (iff (φ A H) (ψ A H))) (g : QThm S (ex fun M => .all fun A => .all fun H => iff (ψ A H) (χ M A H))) :
    QThm S (ex fun M => .all fun A => .all fun H => iff (φ A H) (χ M A H)) := by
  refine FollowsFrom.done ?_
  name M m := FollowsFrom.of g
  refine .ex_i M (chained2 (.of (q11_11 h)) fun A H => (m.at_ A).at_ H)
end
variable (hS : Presupposes .presupposed S)
include hS
theorem given_CC : QThm S (symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel (.cls kC) (.cls kC)))) :=
  reads% hS (written% rep_iff (fun A H => ex_iff fun T => nf_cor eC_ident eC_ident (rC_mindsL T) (rC_mindsR T) (mC A) (mC H)) (similarCC hS))
theorem given_BB : QThm S (symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel (.cls kB) (.cls kB)))) :=
  reads% hS (written% rep_iff (fun A H => ex_iff fun T => nf_cor eB_ident eB_ident (rB_mindsL T) (rB_mindsR T) (mB A) (mB H)) (similarBB hS))
/-! ## ✱73·52·521·53·531 -/
/-- r is one-many. The class d is taken to the class of all that some member of d has r to. This is one-one for those d all of whose members have r to something. -/
theorem images (r : V .ind → V .ind → QF V) (α : V (Arg.cls kC).ty) (g : ∀ d : V kC.ty, QThm S (ex fun c : V kC.ty => .all fun t => iff (ex fun u => QF.and (.app1 d u) (r u t)) (.app1 c t)))
    (g' : QThm S (ex fun U : V (Arg.rel kC kC).ty => .all fun c => .all fun d => iff (QF.and (mC α d) (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d u) (r u t)))) (rC U c d))) :
    QThm S (imp (QF.and (.all fun t => imp (ex fun u => r u t) (.all fun u => .all fun u' => imp (r u t) (imp (r u' t) (AnyKind.EqI u u')))) (.all fun d => imp (mC α d) (.all fun u => imp (.app1 d u) (ex fun t => r u t))))
      (ex fun T : V (Arg.rel kC kC).ty => Nf eC eC (rC T) (fun c => ex fun d => QF.and (mC α d) (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d u) (r u t)))) (mC α))) := by
  have at_ {e : QF V} (d : V kC.ty) {u u' : V .ind} (i : FollowsFrom S e (AnyKind.EqI u u')) (h : FollowsFrom S e (.app1 d u)) : FollowsFrom S e (.app1 d u') := (FollowsFrom.use (AnyKind.idn_at1 hS.low d u u') i.r).to h
  have c : QThm S (imp (QF.and (.all fun t => imp (ex fun u => r u t) (.all fun u => .all fun u' => imp (r u t) (imp (r u' t) (AnyKind.EqI u u')))) (.all fun d => imp (mC α d) (.all fun u => imp (.app1 d u) (ex fun t => r u t))))
      (Er eC eC rC (fun c => ex fun d => QF.and (mC α d) (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d u) (r u t)))) (mC α))) := by
    refine FollowsFrom.done ?_
    take h
    refine er_of (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_) g'
    · take d c c' u u' t
      refine .iff_i ?_ ?_
      · take v
        exact (u'.r.at_ t).back ((u.r.at_ t).to v)
      · take v
        exact (u.r.at_ t).back ((u'.r.at_ t).to v)
    · have half {e : QF V} {c d d' : V kC.ty} {u : V .ind} (h : FollowsFrom S e (QF.and (.all fun t => imp (ex fun u => r u t) (.all fun u => .all fun u' => imp (r u t) (imp (r u' t) (AnyKind.EqI u u')))) (.all fun d => imp (mC α d) (.all fun u => imp (.app1 d u) (ex fun t => r u t)))))
          (k : FollowsFrom S e (QF.and (mC α d) (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d u) (r u t))))) (k' : FollowsFrom S e (QF.and (mC α d') (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d' u) (r u t)))))
          (v : FollowsFrom S e (.app1 d u)) : FollowsFrom S e (.app1 d' u) := by
        name t w := ((h.r.at_ d).mp k.l).at_ u |>.mp v
        name u' o := (k'.r.at_ t).to ((k.r.at_ t).back (.ex_i u (.and_i v w)))
        exact at_ d' ((((h.l.at_ t).mp (.ex_i u w)).at_ u').at_ u |>.mp o.r |>.mp w) o.l
      take c d d' k k' u
      refine .iff_i ?_ ?_
      · take v
        exact half h k k' v
      · take v
        exact half h k' k v
    · take c
      exact .self''
    · take d
      refine .iff_i ?_ ?_
      · take u
        name c k := FollowsFrom.of (g d)
        refine .ex_i c (.and_i u ?_)
        take t
        exact .use (i_flip _ _) (k.at_ t)
      · take u
        name c k := u
        exact k.l
  exact qsyl c (qiffMpr (ex_iff fun T => nf_cor eC_ident eC_ident (rC_mindsL T) (rC_mindsR T) _ (mC α)))

end PM.WithoutRed.Code
