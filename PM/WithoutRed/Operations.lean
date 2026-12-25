import PM.WithoutRed.HoldsClosed
/-!
  The operations of ✱43 on relations, R|, |R and R ‖ S, on the third reading of "predicative" (docs/REDUCIBILITY_MAP_RELATIONS.md).

  Each is a relation P̂Q̂(P = FQ) (✱38·01·02, ✱43·01). What is asked of it is `Acts`: for letters P and Q, `P = FQ` comes to
  `P!(x, z) . ≡_{x,z} . f(x, z)`, where f is a formula in Q with apparent individuals only (`Cong`: it regards the values of Q), and this is granted as a
  function of P and Q. The relative product of two such relations is again one, and belongs to the operations one after the other (`Acts.comp`).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
section
/-- a formula for a relation between individuals, made from the values of another -/
abbrev Op (V : Ty → Type) := (V .ind → V .ind → QF V) → V .ind → V .ind → QF V
/-- P has the values that f gives for Q. -/
abbrev Is (f : Op V) (P Q : V kJ.ty) : QF V := .all fun x : V .ind => .all fun z : V .ind => iff (.app2 P x z) (f (fun x y => .app2 Q x y) x z)
/-- f regards the values only. -/
def Cong (S : Sys V) (f : Op V) : Prop := ∀ m n : V .ind → V .ind → QF V, QThm S (imp (fiff2 m n) (fiff2 (f m) (f n)))
/-- the operations R| and |R, r being the values of R -/
abbrev opL (r : V .ind → V .ind → QF V) : Op V := fun m x z => ex fun y => QF.and (r x y) (m y z)
abbrev opR (r : V .ind → V .ind → QF V) : Op V := fun m x z => ex fun y => QF.and (m x y) (r y z)
end
theorem cong_L (r : V .ind → V .ind → QF V) : Cong S (opL r) := fun _ _ => byLogic% 10000
theorem cong_R (r : V .ind → V .ind → QF V) : Cong S (opR r) := fun _ _ => byLogic% 10000
theorem Cong.comp {f g : Op V} (hf : Cong S f) (hg : Cong S g) : Cong S fun m => f (g m) := fun m n => qsyl (hg m n) (hf _ _)
theorem is_extL (f : Op V) (P P' Q : V kJ.ty) : QThm S (imp (sJ P' P) (iff (Is f P' Q) (Is f P Q))) :=
  have l (c : V .ind → V .ind → QF V) : QThm S (imp (sJ P' P) (iff (.all fun x => .all fun z => iff (.app2 P' x z) (c x z)) (.all fun x => .all fun z => iff (.app2 P x z) (c x z)))) := byLogic% 10000
  l _
theorem is_extR {f : Op V} (hf : Cong S f) (P Q Q' : V kJ.ty) : QThm S (imp (sJ Q' Q) (iff (Is f P Q') (Is f P Q))) :=
  have l (c d : V .ind → V .ind → QF V) : QThm S (imp (fiff2 c d) (iff (.all fun x => .all fun z => iff (.app2 P x z) (c x z)) (.all fun x => .all fun z => iff (.app2 P x z) (d x z)))) := byLogic% 10000
  qsyl (hf _ _) (l _ _)
/-- T is the relation of P to Q when P has the values f(Q). -/
structure Acts (S : Sys V) (A : Sym V (.rel kJ kJ)) (f : Op V) : Prop where
  val : ∀ P Q, QThm S (iff (A (lJ P) (lJ Q)) (Is f P Q))
  cong : Cong S f
  rep : Rep2 S (Is f)
  /-- f(Q) is given for every letter Q. -/
  each : ∀ Q : V kJ.ty, Rep2 S (f fun x y => .app2 Q x y)
theorem Acts.holds {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (P Q : V kJ.ty) : QThm S (iff (symHolds (lJ P) A (lJ Q)) (Is f P Q)) :=
  rel_valJJ h.val (fun P P' Q => is_extL f P P' Q) (fun P Q Q' => is_extR h.cong P Q Q') h.rep P Q
theorem Acts.ofFun (hS : Low false S) {F : Sym V kJ → Sym V kJ} {f : Op V} (h : ∀ (Q : V kJ.ty) (x z : V .ind), QThm S (iff ((F (lJ Q)) x z) (f (fun x y => .app2 Q x y) x z))) (hf : Cong S f)
    (r : Rep2 S (Is f)) (e : ∀ Q : V kJ.ty, Rep2 S (f fun x y => .app2 Q x y)) : Acts S (fun X Y => X =ₖ F Y) f :=
  ⟨fun P Q => eq_iff2 hS (A := lJ P) (ψ := fun x z => .app2 P x z) (fun _ _ => iff_refl' _) (h Q) (rep2_var P), hf, r, e⟩
theorem Acts.comp {A B : Sym V (.rel kJ kJ)} {f g : Op V} (h : Acts S A f) (k : Acts S B g) (r : Rep2 S (Is fun m => f (g m))) (e : ∀ Q : V kJ.ty, Rep2 S (f (g fun x y => .app2 Q x y))) :
    Acts S (A ❘ₖ B) fun m => f (g m) :=
  have l (F : V kJ.ty → V .ind → V .ind → QF V) (P : V kJ.ty) (c d : V .ind → V .ind → QF V) : QThm S (imp (.all fun M : V kJ.ty => imp (fiff2 (fun x z => .app2 M x z) c) (fiff2 (F M) d))
      (imp (ex fun M : V kJ.ty => fiff2 c fun x z => .app2 M x z)
        (iff (ex fun M : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 P x z) (F M x z)) (.all fun x => .all fun z => iff (.app2 M x z) (c x z)))
          (.all fun x => .all fun z => iff (.app2 P x z) (d x z))))) := byLogic% 100000
  ⟨fun P Q => qiffTrans (q10_11_281 fun M => qandIffCongr (h.holds P M) (k.holds M Q))
    (QThm.mp (k.each Q) (QThm.mp (q10_11 fun _ => h.cong _ _) (l (fun M => f fun x y => .app2 M x y) P _ _))), h.cong.comp k.cong, r, e⟩
/-! ## Identity of relations between relations, of classes of relations and of classes of classes: both have the values Ψ, and Ψ is granted -/
section
variable {τ σ : Ty} (E : V τ → V τ → QF V) (F : V σ → V σ → QF V)
theorem eq_any2 (A B Ψ : V τ → V σ → QF V) (h : ∀ θ η, QThm S (iff (A θ η) (Ψ θ η))) (h' : ∀ θ η, QThm S (iff (B θ η) (Ψ θ η))) (k : ∀ θ, QThm S (E θ θ)) (k' : ∀ η, QThm S (F η η))
    (x : ∀ θ χ η, QThm S (imp (E χ θ) (iff (Ψ χ η) (Ψ θ η)))) (x' : ∀ θ η ζ, QThm S (imp (F ζ η) (iff (Ψ θ ζ) (Ψ θ η)))) (r : Rep2 S Ψ) :
    QThm S (ex fun K : V (Ty.pred2 τ σ) => QF.and (.all fun θ => .all fun η => iff (A θ η) (ex fun χ => QF.and (E χ θ) (ex fun ζ => QF.and (F ζ η) (.app2 K χ ζ))))
      (ex fun K' : V (Ty.pred2 τ σ) => QF.and (.all fun θ => .all fun η => iff (B θ η) (ex fun χ => QF.and (E χ θ) (ex fun ζ => QF.and (F ζ η) (.app2 K' χ ζ)))) (ident K K'))) :=
  have l1 (K : V (Ty.pred2 τ σ)) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => F θ θ) (imp (.all fun θ => .all fun χ => .all fun η => imp (E χ θ) (iff (Ψ χ η) (Ψ θ η)))
      (imp (.all fun θ => .all fun η => .all fun ζ => imp (F ζ η) (iff (Ψ θ ζ) (Ψ θ η))) (imp (.all fun θ => .all fun η => iff (Ψ θ η) (.app2 K θ η))
        (.all fun θ => .all fun η => iff (Ψ θ η) (ex fun χ => QF.and (E χ θ) (ex fun ζ => QF.and (F ζ η) (.app2 K χ ζ))))))))) := byLogic% 100000
  have l2 (G : V (Ty.pred2 τ σ) → V τ → V σ → QF V) (I : V (Ty.pred2 τ σ) → V (Ty.pred2 τ σ) → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (A θ η) (Ψ θ η)) (imp (.all fun θ => .all fun η => iff (B θ η) (Ψ θ η))
      (imp (.all fun K => I K K) (imp (.all fun K => imp (.all fun θ => .all fun η => iff (Ψ θ η) (.app2 K θ η)) (.all fun θ => .all fun η => iff (Ψ θ η) (G K θ η)))
        (imp (ex fun K : V (Ty.pred2 τ σ) => .all fun θ => .all fun η => iff (Ψ θ η) (.app2 K θ η))
          (ex fun K => QF.and (.all fun θ => .all fun η => iff (A θ η) (G K θ η)) (ex fun K' => QF.and (.all fun θ => .all fun η => iff (B θ η) (G K' θ η)) (I K K')))))))) := byLogic% 100000
  QThm.mp r (QThm.mp (q10_11 fun K => QThm.mp (q10_11 fun θ => q11_11 fun η ζ => x' θ η ζ) (QThm.mp (q10_11 fun θ => q11_11 fun χ η => x θ χ η) (QThm.mp (q10_11 k') (QThm.mp (q10_11 k) (l1 K)))))
    (QThm.mp (q10_11 fun K => q13_15 K) (QThm.mp (q11_11 h') (QThm.mp (q11_11 h) (l2 _ _)))))
theorem eq_any1 (A B Ψ : V τ → QF V) (h : ∀ θ, QThm S (iff (A θ) (Ψ θ))) (h' : ∀ θ, QThm S (iff (B θ) (Ψ θ))) (k : ∀ θ, QThm S (E θ θ))
    (x : ∀ θ χ, QThm S (imp (E χ θ) (iff (Ψ χ) (Ψ θ)))) (r : Rep1 S Ψ) :
    QThm S (ex fun K : V (Ty.pred1 τ) => QF.and (.all fun θ => iff (A θ) (ex fun χ => QF.and (E χ θ) (.app1 K χ)))
      (ex fun K' : V (Ty.pred1 τ) => QF.and (.all fun θ => iff (B θ) (ex fun χ => QF.and (E χ θ) (.app1 K' χ))) (ident K K'))) :=
  have l1 (K : V (Ty.pred1 τ)) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (E χ θ) (iff (Ψ χ) (Ψ θ)))
      (imp (.all fun θ => iff (Ψ θ) (.app1 K θ)) (.all fun θ => iff (Ψ θ) (ex fun χ => QF.and (E χ θ) (.app1 K χ)))))) := byLogic% 100000
  have l2 (G : V (Ty.pred1 τ) → V τ → QF V) (I : V (Ty.pred1 τ) → V (Ty.pred1 τ) → QF V) : QThm S (imp (.all fun θ => iff (A θ) (Ψ θ)) (imp (.all fun θ => iff (B θ) (Ψ θ))
      (imp (.all fun K => I K K) (imp (.all fun K => imp (.all fun θ => iff (Ψ θ) (.app1 K θ)) (.all fun θ => iff (Ψ θ) (G K θ)))
        (imp (ex fun K : V (Ty.pred1 τ) => .all fun θ => iff (Ψ θ) (.app1 K θ))
          (ex fun K => QF.and (.all fun θ => iff (A θ) (G K θ)) (ex fun K' => QF.and (.all fun θ => iff (B θ) (G K' θ)) (I K K')))))))) := byLogic% 100000
  QThm.mp r (QThm.mp (q10_11 fun K => QThm.mp (q11_11 x) (QThm.mp (q10_11 k) (l1 K))) (QThm.mp (q10_11 fun K => q13_15 K) (QThm.mp (q10_11 h') (QThm.mp (q10_11 h) (l2 _ _)))))
end
/-- Two relations are identical if they belong to operations with the same values. -/
theorem Acts.eq {A B : Sym V (.rel kJ kJ)} {f g : Op V} (h : Acts S A f) (k : Acts S B g)
    (e : ∀ (Q : V kJ.ty) (x z : V .ind), QThm S (iff (g (fun x y => .app2 Q x y) x z) (f (fun x y => .app2 Q x y) x z))) : QThm S (A =ₖ B) :=
  eq_any2 sJ sJ (fun P Q => A (lJ P) (lJ Q)) (fun P Q => B (lJ P) (lJ Q)) (Is f) h.val
    (fun P Q => qiffTrans (k.val P Q) (iff_all' _ _ fun x => iff_all' _ _ fun z => iff_right_congr (e Q x z))) sJ_refl sJ_refl (fun P P' Q => is_extL f P P' Q) (fun P Q Q' => is_extR h.cong P Q Q') h.rep
/-! ## Descriptions of a relation -/
theorem desc_valJ (hS : Low false S) {Φ : Sym V kJ → QF V} {m : V .ind → V .ind → QF V} (h : ∀ θ, QThm S (iff (Φ (lJ θ)) (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)))) (hr : Rep2 S m)
    (G : Sym V kJ → QF V) : QThm S (iff (symDesc Φ G) (ex fun θ => QF.and (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)) (G (lJ θ)))) :=
  have l (φ G : V kJ.ty → QF V) (E : V kJ.ty → V kJ.ty → QF V) : QThm S (imp (.all fun θ => iff (φ θ) (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)))
      (imp (.all fun θ => .all fun χ => iff (E θ χ) (sJ θ χ)) (imp (ex fun θ : V kJ.ty => .all fun x => .all fun z => iff (m x z) (.app2 θ x z))
        (iff (ex fun θ => QF.and (.all fun χ => iff (φ χ) (E χ θ)) (G θ)) (ex fun θ => QF.and (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)) (G θ)))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q11_11 (eqJ_let hS)) (QThm.mp (q10_11 h) (l _ _ _)))
/-- [T‘Q]G(T‘Q) -/
theorem Acts.desc (hS : Low false S) {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (Q : V kJ.ty) (G : Sym V kJ → QF V) :
    QThm S (iff (symDesc (symFn A (lJ Q)) G) (ex fun P => QF.and (Is f P Q) (G (lJ P)))) := desc_valJ hS (Φ := symFn A (lJ Q)) (fun P => h.holds P Q) (h.each Q) G
theorem Acts.exists (hS : Low false S) {A : Sym V (.rel kJ kJ)} {f : Op V} (h : Acts S A f) (Q : V kJ.ty) : QThm S (symE (symFn A (lJ Q))) :=
  have l (m : V .ind → V .ind → QF V) : QThm S (imp (ex fun θ : V kJ.ty => .all fun x => .all fun z => iff (m x z) (.app2 θ x z)) (ex fun θ : V kJ.ty => QF.and (.all fun x => .all fun z => iff (.app2 θ x z) (m x z)) T)) :=
    byLogic% 10000
  QThm.mp (QThm.mp (QThm.mp (h.each Q) (l _)) (qiffMpr (h.desc hS Q fun _ => T))) (Kind.descE _)
end WithoutRed
end PM
