import PM.WithoutRed.ByValues
/-!
  ✱40·5 to ✱40·69 for predicative letters and relations between individuals: theorems on the third reading of "predicative"
  (`Presupposes .individuals`; docs/REDUCIBILITY_MAP_RELATIONS.md), without the axioms of reducibility.

  κ is here R⃗‘‘β or R⃖‘‘β, or the like for C‘R and so on. In general x ∈ s‘κ has an apparent class α. For κ = R⃗‘‘β the α are the classes x̂(xRy) for the y
  of β, and there is such a class for every y; so the class can be spared: x ∈ s‘R⃗‘‘β . ≡ . (∃y) . y ∈ β . xRy, and x ∈ p‘R⃗‘‘β . ≡ : y ∈ β . ⊃_y . xRy (`sum_ref`,
  `prod_ref`). These have an apparent individual only.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-- the values of a letter, of α ∩ β and of α − β -/
theorem mI' (α : V kK.ty) (x : V .ind) : QThm S (iff (lK α x) (.app1 α x)) := iff_refl' _
theorem cap_val {A B : Sym V kK} {m n : V .ind → QF V} (hr : Rep1 S fun x => QF.and (m x) (n x)) (h : ∀ x : V .ind, QThm S (iff (symMem (k := kI) x A) (m x)))
    (k : ∀ x : V .ind, QThm S (iff (symMem (k := kI) x B) (n x))) (x : V .ind) : QThm S (iff (symMem (k := kI) x (A ∩ₖ B)) (QF.and (m x) (n x))) := mem_val (fun x => qandIffCongr (h x) (k x)) hr x
theorem diff_let (hS : Low false S) (β γ : V kK.ty) (x : V .ind) : QThm S (iff (symMem (k := kI) x ((lK β) −ₖ lK γ)) (QF.and (.app1 β x) (.neg (.app1 γ x)))) :=
  cap_val (rep1_built hS _ (.neg (.or (.neg (.app1 β)) (.neg (.neg (.app1 γ)))))) (mI β) (mem_val (fun x => iff_neg' (mI γ x)) (rep1_built hS _ (.neg (.app1 γ)))) x
/-! ## Sums and products of classes of classes, for letters -/
theorem sum_val {A : Sym V (.cls kK)} {Ψ : V kK.ty → QF V} (h : ∀ θ, QThm S (iff (lK θ ∈ₖ A) (Ψ θ))) (x : V .ind) : QThm S (iff ((sʻA) x) (ex fun θ => QF.and (Ψ θ) (.app1 θ x))) :=
  q10_11_281 fun θ => qandIffCongr (h θ) (mI θ x)
theorem prod_val {A : Sym V (.cls kK)} {Ψ : V kK.ty → QF V} (h : ∀ θ, QThm S (iff (lK θ ∈ₖ A) (Ψ θ))) (x : V .ind) : QThm S (iff ((pʻA) x) (.all fun θ => imp (Ψ θ) (.app1 θ x))) :=
  iff_all' _ _ fun θ => iff_or' (iff_neg' (h θ)) (mI θ x)
/-! ## The classes R⃗‘‘β and R⃖‘‘β: θ is a member if it is x̂(xRy), or ŷ(xRy), for a member of β

  N is R or its converse, and m says what the members of β are. -/
section
variable (N : V .ind → V .ind → QF V) (m : V .ind → QF V)
/-- the θ that are the sections of N at the individuals that have m -/
abbrev Secs (θ : V kK.ty) : QF V := ex fun y : V .ind => QF.and (m y) (.all fun x => iff (.app1 θ x) (N x y))
theorem secs_sum (hN : ∀ y, Rep1 S fun x => N x y) (x : V .ind) : QThm S (iff (ex fun θ => QF.and (Secs N m θ) (.app1 θ x)) (ex fun y => QF.and (m y) (N x y))) :=
  QThm.mp (q10_11 hN) (byLogic% 10000)
theorem secs_prod (hN : ∀ y, Rep1 S fun x => N x y) (x : V .ind) : QThm S (iff (.all fun θ => imp (Secs N m θ) (.app1 θ x)) (.all fun y => imp (m y) (N x y))) :=
  QThm.mp (q10_11 hN) (byLogic% 10000)
variable (hS : Low false S) {G : V .ind → V .ind → QF V} (hG : ∀ x y, QThm S (iff (G x y) (N x y))) (hr : Rep2 S fun θ y => Sec N θ y) {β : Sym V kK} (hβ : ∀ y : V .ind, QThm S (iff (symMem (k := kI) y β) (m y)))
  (hr1 : Rep1 S (Secs N m))
include hS hG hr hβ hr1
/-- the image of β by the relation of x̂G(x, y) to y -/
theorem mem_secs (θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ symImg (k := kK) (l := kI) (fun (α : Sym V kK) (y : Sym V kI) => α =ₖ fun x : Sym V kI => G x y) β) (Secs N m θ)) :=
  mem_valK (A := symImg (k := kK) (l := kI) (fun (α : Sym V kK) (y : Sym V kI) => α =ₖ fun x : Sym V kI => G x y) β) (Ψ := Secs N m)
    (fun θ => q10_11_281 fun y => qandIffCongr (hβ y) (holds_sec hG hS hr θ y)) (fun _ _ => byLogic% 10000) hr1 θ
end
section
variable (hS : Presupposes .individuals S) (R : V kJ.ty)
include hS
/-- R⃗‘‘β and R⃖‘‘β, β being a letter, and R⃗‘‘Λ, R⃖‘‘Λ -/
theorem mem_ref (β θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ (lJ R)⃗ₖ ʻʻₖ lK β) (Secs (fun x y => .app2 R x y) (fun y => .app1 β y) θ)) :=
  mem_secs (fun x y => .app2 R x y) (fun y => .app1 β y) hS.low (hI R) (given% hS) (mI β) (given% hS) θ
theorem mem_rela (β θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ (lJ R)⃖ₖ ʻʻₖ lK β) (Secs (fun y x => .app2 R x y) (fun x => .app1 β x) θ)) :=
  mem_secs (G := fun y x => symHolds (k := kI) (l := kI) x (lJ R) y) (fun y x => .app2 R x y) (fun y => .app1 β y) hS.low (fun y x => hI R x y) (given% hS) (mI β) (given% hS) θ
theorem mem_null (x : V .ind) : QThm S (iff (symMem (k := kI) x (Λₖ : Sym V kK)) (Fm (V := V))) :=
  have v (x : V .ind) : QThm S (iff (symMem (k := kI) x (𝐕ₖ : Sym V kK)) (T (V := V))) := mem_val (ψ := fun _ => T (V := V)) (fun x => iff_T (q13_15 x)) (given% hS) x
  mem_val (ψ := fun _ => Fm (V := V)) (fun x => iff_neg' (v x)) (given% hS) x
/-! Their sums and products -/
theorem sum_ref (β : V kK.ty) (x : V .ind) : QThm S (iff ((sʻ(lJ R)⃗ₖ ʻʻₖ lK β) x) (ex fun y => QF.and (.app1 β y) (.app2 R x y))) :=
  qiffTrans (sum_val (mem_ref hS R β) x) (secs_sum (fun x y => .app2 R x y) (fun y => .app1 β y) (fun _ => given% hS) x)
theorem sum_rela (β : V kK.ty) (y : V .ind) : QThm S (iff ((sʻ(lJ R)⃖ₖ ʻʻₖ lK β) y) (ex fun x => QF.and (.app1 β x) (.app2 R x y))) :=
  qiffTrans (sum_val (mem_rela hS R β) y) (secs_sum (fun y x => .app2 R x y) (fun y => .app1 β y) (fun _ => given% hS) y)
theorem prod_ref (β : V kK.ty) (x : V .ind) : QThm S (iff ((pʻ(lJ R)⃗ₖ ʻʻₖ lK β) x) (.all fun y => imp (.app1 β y) (.app2 R x y))) :=
  qiffTrans (prod_val (mem_ref hS R β) x) (secs_prod (fun x y => .app2 R x y) (fun y => .app1 β y) (fun _ => given% hS) x)
theorem prod_rela (β : V kK.ty) (y : V .ind) : QThm S (iff ((pʻ(lJ R)⃖ₖ ʻʻₖ lK β) y) (.all fun x => imp (.app1 β x) (.app2 R x y))) :=
  qiffTrans (prod_val (mem_rela hS R β) y) (secs_prod (fun y x => .app2 R x y) (fun y => .app1 β y) (fun _ => given% hS) y)
theorem in_prod_ref (β : V kK.ty) (x : V .ind) : QThm S (iff (symMem (k := kI) x (pʻ(lJ R)⃗ₖ ʻʻₖ lK β)) (.all fun y => imp (.app1 β y) (.app2 R x y))) :=
  mem_val (prod_ref hS R β) (given% hS) x
theorem in_prod_rela (β : V kK.ty) (y : V .ind) : QThm S (iff (symMem (k := kI) y (pʻ(lJ R)⃖ₖ ʻʻₖ lK β)) (.all fun x => imp (.app1 β x) (.app2 R x y))) :=
  mem_val (prod_rela hS R β) (given% hS) y
omit hS in
theorem img_rl (β : V kK.ty) (x : V .ind) : QThm S (iff ((lJ R ʻʻₖ lK β) x) (ex fun y => QF.and (.app1 β y) (.app2 R x y))) := q10_11_281 fun y => qandIffCongr (mI β y) (hI R x y)
theorem conv_rl (y x : V .ind) : QThm S (iff (symHolds (k := kI) (l := kI) y (lJ R)̆ₖ x) (.app2 R x y)) := rel_val (A := (lJ R)̆ₖ) (ψ := fun y x => .app2 R x y) (fun y x => hI R x y) (given% hS) y x
theorem img_conv (β : V kK.ty) (y : V .ind) : QThm S (iff (((lJ R)̆ₖ ʻʻₖ lK β) y) (ex fun x => QF.and (.app1 β x) (.app2 R x y))) := q10_11_281 fun x => qandIffCongr (mI β x) (conv_rl hS R y x)
/-! ## ✱40·5 to ✱40·53 -/
/-- ✱40·5 `s‘R⃗‘‘β = R‘‘β` -/
theorem pred_40_5 (β : V kK.ty) : QThm S (sʻ(lJ R)⃗ₖ ʻʻₖ lK β =ₖ lJ R ʻʻₖ lK β) := eq_val hS.low (sum_ref hS R β) (img_rl R β) (given% hS)
/-- ✱40·51 `p‘R⃗‘‘β = x̂(y ∈ β . ⊃_y . xRy)` -/
theorem pred_40_51 (β : V kK.ty) : QThm S (pʻ(lJ R)⃗ₖ ʻʻₖ lK β =ₖ fun x => symAll fun y => imp (y ∈ₖ lK β) (symHolds x (lJ R) y)) :=
  eq_val hS.low (prod_ref hS R β) (fun x => iff_all' _ _ fun y => iff_or' (iff_neg' (mI β y)) (hI R x y)) (given% hS)
/-- ✱40·52 `s‘R⃖‘‘β = R̆‘‘β` -/
theorem pred_40_52 (β : V kK.ty) : QThm S (sʻ(lJ R)⃖ₖ ʻʻₖ lK β =ₖ (lJ R)̆ₖ ʻʻₖ lK β) := eq_val hS.low (sum_rela hS R β) (img_conv hS R β) (given% hS)
/-- ✱40·53 `p‘R⃖‘‘β = ŷ(x ∈ β . ⊃_x . xRy)` -/
theorem pred_40_53 (β : V kK.ty) : QThm S (pʻ(lJ R)⃖ₖ ʻʻₖ lK β =ₖ fun y => symAll fun x => imp (x ∈ₖ lK β) (symHolds x (lJ R) y)) :=
  eq_val hS.low (prod_rela hS R β) (fun y => iff_all' _ _ fun x => iff_or' (iff_neg' (mI β x)) (hI R x y)) (given% hS)
/-! ## Descriptions of a class: [(ιγ)(Φγ)] . Gγ, where Φγ says that the members of γ are those x for which mx, and some function gives these -/
omit hS in
theorem desc_val (hS : Low false S) {Φ : Sym V kK → QF V} {m : V .ind → QF V} (h : ∀ θ, QThm S (iff (Φ (lK θ)) (.all fun x => iff (.app1 θ x) (m x)))) (hr : Rep1 S m) (G : Sym V kK → QF V) :
    QThm S (iff (symDesc Φ G) (ex fun θ => QF.and (.all fun x => iff (.app1 θ x) (m x)) (G (lK θ)))) :=
  have l (φ G : V kK.ty → QF V) (E : V kK.ty → V kK.ty → QF V) : QThm S (imp (.all fun θ => iff (φ θ) (.all fun x => iff (.app1 θ x) (m x))) (imp (.all fun θ => .all fun χ => iff (E θ χ) (sK θ χ))
      (imp (ex fun θ : V kK.ty => .all fun x => iff (m x) (.app1 θ x))
        (iff (ex fun θ => QF.and (.all fun χ => iff (φ χ) (E χ θ)) (G θ)) (ex fun θ => QF.and (.all fun x => iff (.app1 θ x) (m x)) (G θ)))))) := byLogic% 10000
  QThm.mp hr (QThm.mp (q11_11 (eqK_let hS)) (QThm.mp (q10_11 h) (l _ _ _)))
/-- θ is R⃗‘y, or R⃖‘x; C‘R, D‘R or ᗡ‘R -/
theorem is_ref (θ : V kK.ty) (y : V .ind) : QThm S (iff (symHolds (l := kI) (lK θ) (lJ R)⃗ₖ y) (.all fun x => iff (.app1 θ x) (.app2 R x y))) := holds_sec (hI R) hS.low (given% hS) θ y
theorem is_rela (θ : V kK.ty) (x : V .ind) : QThm S (iff (symHolds (l := kI) (lK θ) (lJ R)⃖ₖ x) (.all fun y => iff (.app1 θ y) (.app2 R x y))) :=
  holds_sec (G := fun y x => symHolds (k := kI) (l := kI) x (lJ R) y) (N := fun y x => .app2 R x y) (fun y x => hI R x y) hS.low (given% hS) θ x
theorem is_fld (θ : V kK.ty) : QThm S (iff (symHolds (lK θ) (𝐂ₖ : Sym V (.rel kK kJ)) (lJ R)) (.all fun x => iff (.app1 θ x) (ex fun y => .or (.app2 R x y) (.app2 R y x)))) :=
  rel_valKJ (A := 𝐂ₖ) (Ψ := fun θ R => .all fun x => iff (.app1 θ x) (ex fun y => .or (.app2 R x y) (.app2 R y x)))
    (fun θ R => eq_iff hS.low (mI' θ) (fun x => q10_11_281 fun y => iff_or' (hI R x y) (hI R y x)) (rep1_var θ)) (fun _ _ _ => byLogic% 10000) (fun _ _ _ => byLogic% 10000) (given% hS) θ R
theorem is_dom (θ : V kK.ty) : QThm S (iff (symHolds (lK θ) (𝐃ₖ : Sym V (.rel kK kJ)) (lJ R)) (.all fun x => iff (.app1 θ x) (ex fun y => .app2 R x y))) :=
  rel_valKJ (A := 𝐃ₖ) (Ψ := fun θ R => .all fun x => iff (.app1 θ x) (ex fun y => .app2 R x y))
    (fun θ R => eq_iff hS.low (mI' θ) (fun x => q10_11_281 fun y => hI R x y) (rep1_var θ)) (fun _ _ _ => byLogic% 10000) (fun _ _ _ => byLogic% 10000) (given% hS) θ R
theorem is_cdom (θ : V kK.ty) : QThm S (iff (symHolds (lK θ) (ᗡₖ : Sym V (.rel kK kJ)) (lJ R)) (.all fun y => iff (.app1 θ y) (ex fun x => .app2 R x y))) :=
  rel_valKJ (A := ᗡₖ) (Ψ := fun θ R => .all fun y => iff (.app1 θ y) (ex fun x => .app2 R x y))
    (fun θ R => eq_iff hS.low (mI' θ) (fun y => q10_11_281 fun x => hI R x y) (rep1_var θ)) (fun _ _ _ => byLogic% 10000) (fun _ _ _ => byLogic% 10000) (given% hS) θ R
theorem d_rela (x : V .ind) (G : Sym V kK → QF V) : QThm S (iff (symDesc (symFn (l := kI) (lJ R)⃖ₖ x) G) (ex fun θ => QF.and (.all fun y => iff (.app1 θ y) (.app2 R x y)) (G (lK θ)))) :=
  desc_val hS.low (Φ := symFn (l := kI) (lJ R)⃖ₖ x) (m := fun y => .app2 R x y) (fun θ => is_rela hS R θ x) (given% hS) G
theorem d_ref (y : V .ind) (G : Sym V kK → QF V) : QThm S (iff (symDesc (symFn (l := kI) (lJ R)⃗ₖ y) G) (ex fun θ => QF.and (.all fun x => iff (.app1 θ x) (.app2 R x y)) (G (lK θ)))) :=
  desc_val hS.low (Φ := symFn (l := kI) (lJ R)⃗ₖ y) (m := fun x => .app2 R x y) (fun θ => is_ref hS R θ y) (given% hS) G
theorem d_fld (G : Sym V kK → QF V) : QThm S (iff (symDesc (symFn (𝐂ₖ : Sym V (.rel kK kJ)) (lJ R)) G) (ex fun θ => QF.and (.all fun x => iff (.app1 θ x) (ex fun y => .or (.app2 R x y) (.app2 R y x))) (G (lK θ)))) :=
  desc_val hS.low (Φ := symFn (𝐂ₖ : Sym V (.rel kK kJ)) (lJ R)) (m := fun x => ex fun y => .or (.app2 R x y) (.app2 R y x)) (is_fld hS R) (given% hS) G
theorem d_dom (G : Sym V kK → QF V) : QThm S (iff (symDesc (symFn (𝐃ₖ : Sym V (.rel kK kJ)) (lJ R)) G) (ex fun θ => QF.and (.all fun x => iff (.app1 θ x) (ex fun y => .app2 R x y)) (G (lK θ)))) :=
  desc_val hS.low (Φ := symFn (𝐃ₖ : Sym V (.rel kK kJ)) (lJ R)) (m := fun x => ex fun y => .app2 R x y) (is_dom hS R) (given% hS) G
theorem d_cdom (G : Sym V kK → QF V) : QThm S (iff (symDesc (symFn (ᗡₖ : Sym V (.rel kK kJ)) (lJ R)) G) (ex fun θ => QF.and (.all fun y => iff (.app1 θ y) (ex fun x => .app2 R x y)) (G (lK θ)))) :=
  desc_val hS.low (Φ := symFn (ᗡₖ : Sym V (.rel kK kJ)) (lJ R)) (m := fun y => ex fun x => .app2 R x y) (is_cdom hS R) (given% hS) G
/-! The functions that are always true and always false are given. -/
omit hS in
theorem rep_T (hS : Low false S) : Rep1 S fun _ : V .ind => T (V := V) := rep1_built hS _ (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
omit hS in
theorem rep_F (hS : Low false S) : Rep1 S fun _ : V .ind => Fm (V := V) := rep1_built hS _ (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))))
/-! What a class is identical with V, or with Λ, comes to -/
omit hS in
theorem is_all (hS : Low false S) (A : Sym V kK) : QThm S (iff (A =ₖ 𝐕ₖ) (.all fun x : V .ind => A x)) :=
  have l (p v : V .ind → QF V) : QThm S (imp (.all fun x => iff (v x) T) (iff (fiff p v) (.all fun x => p x))) := byLogic% 10000
  have e (x : V .ind) : QThm S (iff ((𝐕ₖ : Sym V kK) x) T) := iff_T (q13_15 x)
  qiffTrans (clsEq_rep_right hS (A : V .ind → QF V) (𝐕ₖ : Sym V kK) (rep1_congr _ _ e (rep_T hS)))
    (QThm.mp (q10_11 e) (l _ _))
omit hS in
theorem null_val (hS : Low false S) (x : V .ind) : QThm S (iff ((Λₖ : Sym V kK) x) Fm) :=
  iff_neg' (mem_val (ψ := fun _ => T (V := V)) (fun x => iff_T (q13_15 x)) (rep_T hS) x)
omit hS in
theorem is_null (hS : Low false S) (A : Sym V kK) : QThm S (iff (A =ₖ Λₖ) (.all fun x : V .ind => .neg (A x))) :=
  have l (p v : V .ind → QF V) : QThm S (imp (.all fun x => iff (v x) Fm) (iff (fiff p v) (.all fun x => .neg (p x)))) := byLogic% 10000
  qiffTrans (clsEq_rep_right hS (A : V .ind → QF V) (Λₖ : Sym V kK) (rep1_congr _ _ (null_val hS) (rep_F hS)))
    (QThm.mp (q10_11 (null_val hS)) (l _ _))
theorem in_img (β : V kK.ty) (x : V .ind) : QThm S (iff (symMem (k := kI) x (lJ R ʻʻₖ lK β)) (ex fun y => QF.and (.app1 β y) (.app2 R x y))) := mem_val (img_rl R β) (given% hS) x
theorem in_conv (β : V kK.ty) (y : V .ind) : QThm S (iff (symMem (k := kI) y ((lJ R)̆ₖ ʻʻₖ lK β)) (ex fun x => QF.and (.app1 β x) (.app2 R x y))) := mem_val (img_conv hS R β) (given% hS) y
theorem cap_ref (α β : V kK.ty) (x : V .ind) : QThm S (iff (symMem (k := kI) x (lK α ∩ₖ pʻ(lJ R)⃗ₖ ʻʻₖ lK β)) (QF.and (.app1 α x) (.all fun y => imp (.app1 β y) (.app2 R x y)))) :=
  cap_val (m := fun x => .app1 α x) (n := fun x => .all fun y => imp (.app1 β y) (.app2 R x y)) (given% hS) (mI α) (in_prod_ref hS R β) x
theorem cap_rela (α β : V kK.ty) (y : V .ind) : QThm S (iff (symMem (k := kI) y (lK α ∩ₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK β)) (QF.and (.app1 α y) (.all fun x => imp (.app1 β x) (.app2 R x y)))) :=
  cap_val (m := fun y => .app1 α y) (n := fun y => .all fun x => imp (.app1 β x) (.app2 R x y)) (given% hS) (mI α) (in_prod_rela hS R β) y
theorem img_prod_ref (α : V kK.ty) (x : V .ind) : QThm S (iff (symMem (k := kI) x (lJ R ʻʻₖ pʻ(lJ R)⃗ₖ ʻʻₖ lK α)) (ex fun y => QF.and (.all fun z => imp (.app1 α z) (.app2 R y z)) (.app2 R x y))) :=
  mem_val (ψ := fun x => ex fun y => QF.and (.all fun z => imp (.app1 α z) (.app2 R y z)) (.app2 R x y)) (fun x => q10_11_281 fun y => qandIffCongr (in_prod_ref hS R α y) (hI R x y)) (given% hS) x
theorem img_prod_rela (α : V kK.ty) (y : V .ind) : QThm S (iff (symMem (k := kI) y ((lJ R)̆ₖ ʻʻₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK α)) (ex fun x => QF.and (.all fun z => imp (.app1 α z) (.app2 R z x)) (.app2 R x y))) :=
  mem_val (ψ := fun y => ex fun x => QF.and (.all fun z => imp (.app1 α z) (.app2 R z x)) (.app2 R x y)) (fun y => q10_11_281 fun x => qandIffCongr (in_prod_rela hS R α x) (conv_rl hS R y x)) (given% hS) y
/-! ## ✱40·54 to ✱40·69 -/
/-- ✱40·54 `p‘R⃗‘‘β = x̂(β ⊂ R⃖‘x)` -/
theorem pred_40_54 (β : V kK.ty) : QThm S (pʻ(lJ R)⃗ₖ ʻʻₖ lK β =ₖ fun x => symDesc ((lJ R)⃖ₖ ʻₖ x) fun γ => lK β ⊂ₖ γ) :=
  eq_val hS.low (prod_ref hS R β) (fun x => byValues% [d_rela hS R, mI] [(given% hS : Rep1 S fun y => .app2 R x y)] 10000) (given% hS)
/-- ✱40·55 `p‘R⃖‘‘α = ŷ(α ⊂ R⃗‘y)` -/
theorem pred_40_55 (α : V kK.ty) : QThm S (pʻ(lJ R)⃖ₖ ʻʻₖ lK α =ₖ fun y => symDesc ((lJ R)⃗ₖ ʻₖ y) fun γ => lK α ⊂ₖ γ) :=
  eq_val hS.low (prod_rela hS R α) (fun y => byValues% [d_ref hS R, mI] [(given% hS : Rep1 S fun x => .app2 R x y)] 10000) (given% hS)
omit hS in
/-- The image of Λ by any relation of classes to individuals has no members. -/
theorem img_of_null (hS : Low false S) (Q : Sym V (.rel kK kI)) (θ : V kK.ty) : QThm S (iff (lK θ ∈ₖ Q ʻʻₖ Λₖ) Fm) :=
  have l (p q : V .ind → QF V) : QThm S (imp (.all fun y => iff (p y) Fm) (iff (ex fun y => QF.and (p y) (q y)) Fm)) := byLogic% 10000
  have m (y : V .ind) : QThm S (iff (symMem (k := kI) y (Λₖ : Sym V kK)) Fm) := mem_val (ψ := fun _ => Fm (V := V)) (null_val hS) (rep_F hS) y
  mem_valK (A := Q ʻʻₖ Λₖ) (Ψ := fun _ => Fm (V := V)) (fun _ => QThm.mp (q10_11 m) (l _ _)) (fun _ _ => QThm.mp (iff_refl' _) (QL.t2_02 _ _))
    (rep1_built hS _ (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))))) θ
omit hS in
/-- ✱40·6 `p‘R⃗‘‘Λ = V . p‘R⃖‘‘Λ = V`: matrices are enough, whether R⃗ and R⃖ are given or not. -/
theorem pred_40_6 (hS : Low false S) (R : V kJ.ty) : QThm S (QF.and (pʻ(lJ R)⃗ₖ ʻʻₖ Λₖ =ₖ 𝐕ₖ) (pʻ(lJ R)⃖ₖ ʻʻₖ Λₖ =ₖ 𝐕ₖ)) :=
  byValues% [is_all hS, prod_val (img_of_null hS (lJ R)⃗ₖ), prod_val (img_of_null hS (lJ R)⃖ₖ)] [] 10000
/-- ✱40·61 `∃!β . ⊃ . p‘R⃗‘‘β ⊂ R‘‘β . p‘R⃖‘‘β ⊂ R̆‘‘β` -/
theorem pred_40_61 (β : V kK.ty) : QThm S (imp (∃!ₖ lK β) (QF.and (pʻ(lJ R)⃗ₖ ʻʻₖ lK β ⊂ₖ lJ R ʻʻₖ lK β) (pʻ(lJ R)⃖ₖ ʻʻₖ lK β ⊂ₖ (lJ R)̆ₖ ʻʻₖ lK β))) :=
  byValues% [mI, in_prod_ref hS R, in_prod_rela hS R, in_img hS R, in_conv hS R] [] 10000
/-- ✱40·62 `∃!β . ⊃ . p‘R⃗‘‘β ⊂ C‘R . p‘R⃖‘‘β ⊂ C‘R` -/
theorem pred_40_62 (β : V kK.ty) : QThm S (imp (∃!ₖ lK β) (QF.and (symDesc (𝐂ₖ ʻₖ lJ R) fun γ => pʻ(lJ R)⃗ₖ ʻʻₖ lK β ⊂ₖ γ)
    (symDesc (𝐂ₖ ʻₖ lJ R) fun γ => pʻ(lJ R)⃖ₖ ʻʻₖ lK β ⊂ₖ γ))) :=
  byValues% [mI, in_prod_ref hS R, in_prod_rela hS R, d_fld hS R] [(given% hS : Rep1 S fun x => ex fun y => .or (.app2 R x y) (.app2 R y x))] 10000
/-- ✱40·63 `∃!β − ᗡ‘R . ⊃ . p‘R⃗‘‘β = Λ` -/
theorem pred_40_63 (β : V kK.ty) : QThm S (imp (symDesc (ᗡₖ ʻₖ lJ R) fun γ => ∃!ₖ (lK β) −ₖ γ) (pʻ(lJ R)⃗ₖ ʻʻₖ lK β =ₖ Λₖ)) :=
  byValues% [diff_let hS.low β, mI, prod_ref hS R, is_null hS.low, d_cdom hS R] [] 10000
/-- ✱40·64 `∃!β − D‘R . ⊃ . p‘R⃖‘‘β = Λ` -/
theorem pred_40_64 (β : V kK.ty) : QThm S (imp (symDesc (𝐃ₖ ʻₖ lJ R) fun γ => ∃!ₖ (lK β) −ₖ γ) (pʻ(lJ R)⃖ₖ ʻʻₖ lK β =ₖ Λₖ)) :=
  byValues% [diff_let hS.low β, mI, prod_rela hS R, is_null hS.low, d_dom hS R] [] 10000
/-- ✱40·65 `∃!β − C‘R . ⊃ . p‘R⃗‘‘β = Λ . p‘R⃖‘‘β = Λ` -/
theorem pred_40_65 (β : V kK.ty) : QThm S (imp (symDesc (𝐂ₖ ʻₖ lJ R) fun γ => ∃!ₖ (lK β) −ₖ γ) (QF.and (pʻ(lJ R)⃗ₖ ʻʻₖ lK β =ₖ Λₖ) (pʻ(lJ R)⃖ₖ ʻʻₖ lK β =ₖ Λₖ))) :=
  byValues% [diff_let hS.low β, mI, prod_ref hS R, prod_rela hS R, is_null hS.low, d_fld hS R] [] 10000
/-- ✱40·66 `α ⊂ p‘R⃗‘‘β . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy` -/
theorem pred_40_66 (α β : V kK.ty) : QThm S (iff (lK α ⊂ₖ pʻ(lJ R)⃗ₖ ʻʻₖ lK β) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ lK α) (y ∈ₖ lK β)) (symHolds x (lJ R) y))) :=
  byValues% [mI, hI, in_prod_ref hS R] [] 10000
/-- ✱40·67, the same with β ⊂ p‘R⃖‘‘α before it -/
theorem pred_40_67 (α β : V kK.ty) : QThm S (QF.and
    (iff (lK β ⊂ₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK α) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ lK α) (y ∈ₖ lK β)) (symHolds x (lJ R) y)))
    (iff (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ lK α) (y ∈ₖ lK β)) (symHolds x (lJ R) y)) (lK α ⊂ₖ pʻ(lJ R)⃗ₖ ʻʻₖ lK β))) :=
  qandI (byValues% [mI, hI, in_prod_rela hS R] [] 10000) (qiffSymm (pred_40_66 hS R α β))
/-- ✱40·68 `α ∩ p‘P⃖‘‘α ⊂ P̆‘‘p‘P⃖‘‘α` -/
theorem pred_40_68 (α : V kK.ty) : QThm S (lK α ∩ₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK α ⊂ₖ (lJ R)̆ₖ ʻʻₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK α) :=
  byValues% [cap_rela hS R, img_prod_rela hS R] [] 10000
/-- ✱40·681 `α ∩ p‘P⃗‘‘α ⊂ P‘‘p‘P⃗‘‘α` -/
theorem pred_40_681 (α : V kK.ty) : QThm S (lK α ∩ₖ pʻ(lJ R)⃗ₖ ʻʻₖ lK α ⊂ₖ lJ R ʻʻₖ pʻ(lJ R)⃗ₖ ʻʻₖ lK α) :=
  byValues% [cap_ref hS R, img_prod_ref hS R] [] 10000
/-- ✱40·682 `∃!α ∩ p‘P⃖‘‘β . ⊃ . β ⊂ P‘‘α` -/
theorem pred_40_682 (α β : V kK.ty) : QThm S (imp (∃!ₖ lK α ∩ₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK β) (lK β ⊂ₖ lJ R ʻʻₖ lK α)) :=
  byValues% [cap_rela hS R, mI, in_img hS R] [] 10000
/-- ✱40·69 `∃!C‘P ∩ p‘P⃖‘‘α . ≡ . ∃̇!P . ∃!p‘P⃖‘‘α` -/
theorem pred_40_69 (α : V kK.ty) : QThm S (iff (symDesc (𝐂ₖ ʻₖ lJ R) fun γ => ∃!ₖ γ ∩ₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK α) (QF.and (∃̇!ₖ lJ R) (∃!ₖ pʻ(lJ R)⃖ₖ ʻʻₖ lK α))) :=
  byValues% [cap_rela hS R, hI, d_fld hS R, in_prod_rela hS R]
    [(given% hS : Rep1 S fun x => ex fun y => .or (.app2 R x y) (.app2 R y x))] 10000
end
end WithoutRed
end PM
