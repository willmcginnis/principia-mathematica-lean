import PM.WithoutRed.TwoSteps.ToStar81
/-!
  What `ThirdPlace` grants (ThreePlaces.lean: page 57 said of three arguments, one of them, of no higher order than another, being held constant) page 56 grants already, for functions of two arguments (`third_in_orders`).
  So it gives neither relative product, even beside the other (`third_not_lu`, `third_not_lbh`).

  A formula with three places and a constant put for the last is a formula with two (`fsub`); its order is no higher, since the constant's is not; and what the constant presupposes is of no higher order than it.
-/
namespace PM.WithoutRed
open QF
variable {V : Ty → Type}
/-- a constant put for the last of three places, under the places Δ -/
def psub {a b c : Ty} (z : V c) : (Δ : List Ty) → {τ : Ty} → Place (Δ ++ [a, b, c]) τ → Term V (Δ ++ [a, b]) τ
  | [], _, i => match i with
    | .z => .place .z
    | .s .z => .place (.s .z)
    | .s (.s .z) => .var z
  | _ :: Δ, _, i => match i with
    | .z => .place .z
    | .s i => match psub z Δ i with
      | .place j => .place (.s j)
      | .var x => .var x
def tsub {a b c : Ty} (z : V c) (Δ : List Ty) {τ : Ty} : Term V (Δ ++ [a, b, c]) τ → Term V (Δ ++ [a, b]) τ
  | .var x => .var x
  | .place i => psub z Δ i
def e3 {a b c : Ty} (z : V c) (x : V a) (y : V b) : (Δ : List Ty) → Env V Δ → Env V (Δ ++ [a, b, c])
  | [], _ => (x, y, z, ())
  | _ :: Δ, e => (e.1, e3 z x y Δ e.2)
def e2 {a b : Ty} (x : V a) (y : V b) : (Δ : List Ty) → Env V Δ → Env V (Δ ++ [a, b])
  | [], _ => (x, y, ())
  | _ :: Δ, e => (e.1, e2 x y Δ e.2)
theorem psub_get {a b c : Ty} (z : V c) (x : V a) (y : V b) : (Δ : List Ty) → {τ : Ty} → (i : Place (Δ ++ [a, b, c]) τ) → (e : Env V Δ) → (psub z Δ i).get (e2 x y Δ e) = i.get (e3 z x y Δ e)
  | [], _, i, _ => match i with
    | .z => rfl
    | .s .z => rfl
    | .s (.s .z) => rfl
  | _ :: Δ, _, i, e => match i with
    | .z => rfl
    | .s i => by
      have h := psub_get z x y Δ i e.2
      show Term.get (match psub z Δ i with | .place j => Term.place (.s j) | .var x => Term.var x) _ = i.get (e3 z x y Δ e.2)
      revert h
      cases psub z Δ i with
      | place j => exact fun h => h
      | var w => exact fun h => h
theorem tsub_get {a b c : Ty} (z : V c) (x : V a) (y : V b) (Δ : List Ty) {τ : Ty} (t : Term V (Δ ++ [a, b, c]) τ) (e : Env V Δ) : (tsub z Δ t).get (e2 x y Δ e) = t.get (e3 z x y Δ e) := match t with
  | .var _ => rfl
  | .place i => psub_get z x y Δ i e
theorem tsub_var {a b c : Ty} (z : V c) (Δ : List Ty) {τ : Ty} (t : Term V (Δ ++ [a, b, c]) τ) (h : ¬ t.IsPlace) : ¬ (tsub z Δ t).IsPlace := match t, h with
  | .var _, _ => fun h => h
  | .place _, h => absurd trivial h
def fsub {a b c : Ty} (z : V c) : (Δ : List Ty) → {Γ : List Ty} → Γ = Δ ++ [a, b, c] → Frm V Γ → Frm V (Δ ++ [a, b])
  | _, _, h, .atom P xs => .atom P (xs.map fun t => tsub z _ (h ▸ t))
  | _, _, h, .app1 f x => .app1 (tsub z _ (h ▸ f)) (tsub z _ (h ▸ x))
  | _, _, h, .app2 f x y => .app2 (tsub z _ (h ▸ f)) (tsub z _ (h ▸ x)) (tsub z _ (h ▸ y))
  | _, _, h, .neg A => .neg (fsub z _ h A)
  | _, _, h, .or A B => .or (fsub z _ h A) (fsub z _ h B)
  | Δ, _, h, .all τ A => .all τ (fsub z (τ :: Δ) (congrArg (τ :: ·) h) A)
theorem map_sub {a b c : Ty} (z : V c) (x : V a) (y : V b) (Δ : List Ty) {τ : Ty} (e : Env V Δ) : (xs : List (Term V (Δ ++ [a, b, c]) τ)) → (xs.map fun t => tsub z Δ t).map (·.get (e2 x y Δ e)) = xs.map (·.get (e3 z x y Δ e))
  | [] => rfl
  | t :: xs => congr (congrArg List.cons (tsub_get z x y Δ t e)) (map_sub z x y Δ e xs)
theorem iff_of_eq' {S : Sys V} {p q : QF V} : p = q → QThm S (iff p q) | rfl => QL.t4_2 _
/-- the formula with the constant put in is equivalent to the formula at the constant -/
theorem fsub_iff {S : Sys V} {a b c : Ty} (z : V c) (x : V a) (y : V b) : (Δ : List Ty) → {Γ : List Ty} → (h : Γ = Δ ++ [a, b, c]) → (A : Frm V Γ) → (e : Env V Δ) → QThm S (iff ((fsub z Δ h A).den (e2 x y Δ e)) (A.den (h ▸ e3 z x y Δ e)))
  | _, _, rfl, .atom P xs, e => iff_of_eq' (congrArg (QF.atom P) (map_sub z x y _ e xs))
  | _, _, rfl, .app1 f t, e => iff_of_eq' (congr (congrArg QF.app1 (tsub_get z x y _ f e)) (tsub_get z x y _ t e))
  | _, _, rfl, .app2 f t u, e => iff_of_eq' (congr (congr (congrArg QF.app2 (tsub_get z x y _ f e)) (tsub_get z x y _ t e)) (tsub_get z x y _ u e))
  | _, _, rfl, .neg A, e => QThm.mp (fsub_iff z x y _ rfl A e) (qiffMp (QL.t4_11 _ _))
  | _, _, rfl, .or A B, e => QThm.mp (qandI (fsub_iff z x y _ rfl A e) (fsub_iff z x y _ rfl B e)) (QL.t4_39 _ _ _ _)
  | Δ, _, rfl, .all τ A, e => QThm.mp (q10_11 fun w => fsub_iff z x y (τ :: Δ) rfl A (w, e)) (q10_271 _ _)
theorem fsub_ok {a b c : Ty} (z : V c) {P P' : Ty → Bool} (hP : ∀ τ, P τ = true → P' τ = true) {n m : Nat} (hn : n ≤ m) : (Δ : List Ty) → {Γ : List Ty} → (h : Γ = Δ ++ [a, b, c]) → (A : Frm V Γ) → A.Ok P n → (fsub z Δ h A).Ok P' m
  | _, _, rfl, .atom _ _, _ => trivial
  | _, _, rfl, .app1 _ x, o => ⟨Nat.le_trans o.1 (Nat.succ_le_succ hn), o.2.imp (tsub_var z _ x) id⟩
  | _, _, rfl, .app2 _ x y, o => ⟨Nat.le_trans o.1 (Nat.succ_le_succ hn), o.2.imp (fun h => ⟨tsub_var z _ x h.1, tsub_var z _ y h.2⟩) id⟩
  | _, _, rfl, .neg A, o => fsub_ok z hP hn _ rfl A o
  | _, _, rfl, .or A B, o => ⟨fsub_ok z hP hn _ rfl A o.1, fsub_ok z hP hn _ rfl B o.2⟩
  | Δ, _, rfl, .all τ A, o => ⟨hP τ o.1, fsub_ok z hP hn (τ :: Δ) rfl A o.2⟩
theorem or_true' {p q : Bool} : (p || q) = true → p = true ∨ q = true := match p, q with
  | true, _ => fun _ => .inl rfl
  | false, true => fun _ => .inr rfl
  | false, false => fun h => .inl h
theorem true_or' {p q : Bool} : p = true ∨ q = true → (p || q) = true := match p, q with
  | true, _ => fun _ => rfl
  | false, true => fun _ => rfl
  | false, false => fun h => h.elim id id
theorem le_max_or {n a b : Nat} (h : n ≤ max a b) : n ≤ a ∨ n ≤ b :=
  if k : a ≤ b then .inr (Nat.le_trans h (Nat.le_of_eq (ite_eq_left k))) else .inl (Nat.le_trans h (Nat.le_of_eq (ite_eq_right k)))
theorem max_le_of {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) : max a b ≤ n :=
  if k : a ≤ b then Nat.le_trans (Nat.le_of_eq (ite_eq_left k)) hb else Nat.le_trans (Nat.le_of_eq (ite_eq_right k)) ha
theorem at_orders {a τ : Ty} (h : τ.ord ≤ a.ord) : Apparent.orders.at_ a τ = true := true_or' (.inr (Nat.ble_eq_true_of_le h))
/-- what is granted for three arguments, the last held constant: a formula that page 56 allows is equivalent to it -/
theorem third_within {S : Sys V} {a b c : Ty} (χ : V a → V b → V c → QF V) (z : V c) (o : c.ord ≤ max a.ord b.ord) (h : Within3 χ) :
    ∃ ψ : V a → V b → QF V, Within2 .orders ψ ∧ ∀ x y, QThm S (iff (ψ x y) (χ x y z)) :=
  have ⟨A, ok, e⟩ := h
  ⟨fun x y => (fsub z [] rfl A).den (x, y, ()),
    ⟨fsub z [] rfl A, fsub_ok z (fun _ h => match or_true' h with
        | .inl h => match or_true' h with
          | .inl h => true_or' (.inl (Apparent.wide _ h))
          | .inr h => true_or' (.inr (Apparent.wide _ h))
        | .inr h => match le_max_or (Nat.le_trans (Apparent.ord .presupposed h) o) with
          | .inl h => true_or' (.inl (at_orders h))
          | .inr h => true_or' (.inr (at_orders h))) (max_le_of (Nat.le_refl _) o) [] rfl A ok, rfl⟩,
    fun x y => e ▸ fsub_iff z x y [] rfl A ()⟩
/-- from ψ ≡ χ, for f that agrees with ψ -/
theorem swap_l {S : Sys V} {e p q r : QF V} (h : FollowsFrom S e (imp p r)) (k : QThm S (iff p q)) : FollowsFrom S e (imp q r) := .imp_i fun _ l b => .mp (h.mono' l) (.use (qiffMpr k) b)
theorem swap_r {S : Sys V} {e p q r : QF V} (h : FollowsFrom S e (imp r p)) (k : QThm S (iff p q)) : FollowsFrom S e (imp r q) := .imp_i fun _ l b => .use (qiffMp k) (.mp (h.mono' l) b)
/-- What the system with the rule for a third argument proves, the system of page 56 proves. -/
theorem third_in_orders {p : QF V} (h : QThm (sysThird (V := V)) p) : QThm (sysWithin (V := V) .orders) p := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut p
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | inst φ y => exact .inst φ y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib p φ
  | compr1 _ ψ hψ => exact .compr1 rfl ψ ⟨hψ.1, Within.wide hψ.2⟩
  | compr2 _ ψ hψ =>
    rcases hψ with ⟨rfl, h | ⟨_, χ, z, ⟨o, h⟩, e⟩⟩
    · exact .compr2 rfl ψ ⟨rfl, Within2.wide h⟩
    · subst e
      have ⟨ψ', w, k⟩ := third_within (S := sysWithin .orders) χ z o h
      exact FollowsFrom.done (.ex_e (.of (.compr2 rfl ψ' ⟨rfl, w⟩)) fun _ f _ g => .ex_i f (.all_i fun x => .all_i fun y =>
        .iff_i (swap_l ((g.at_ x).at_ y).l (k x y)) (swap_r ((g.at_ x).at_ y).r (k x y))))
  | red1 h _ => exact nomatch h
  | red2 h _ => exact nomatch h
/-- so the bounded rule gives neither product, even beside the other -/
theorem third_not_lu : ¬ ∀ V, QThm (sysThird (V := V)) (imp (LBh V) LU) := fun h => lbh_sim_not_lu .orders fun V => qsyl (QL.t3_26 _ _) (third_in_orders (h V))
theorem third_not_lbh : ¬ ∀ V, QThm (sysThird (V := V)) (imp LU (LBh V)) := fun h => lu_sim_not_lbh .orders fun V => qsyl (QL.t3_26 _ _) (third_in_orders (h V))
/-! The 397 refutations common to pages 56 and 57 stand with the bounded rule for a third argument: for all but three `individualsOnly_third` is enough; the three rest on a bound that page 56 keeps. -/
section
open QF
theorem third_not_41_32 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls (.rel (.ind .ind) (.ind .ind)))).ty), QThm (sysThird (V := V))
    (𝐂𝐧𝐯ₖ ʻʻₖ 𝐩̇ₖ ʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ =ₖ 𝐩̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ) := fun h =>
  notWithin_41_32 (fun _ => sysWithin .orders) (fun _ => upToOne_within _) fun V κ => third_in_orders (h V κ)
theorem third_not_41_33 : ¬ ∀ (V : Ty → Type) (κ : V (Arg.cls (.cls (.rel (.ind .ind) (.ind .ind)))).ty), QThm (sysThird (V := V))
    (𝐂𝐧𝐯ₖ ʻʻₖ 𝐬̇ₖ ʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ =ₖ 𝐬̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ Arg.app (.cls (.cls (.rel (.ind .ind) (.ind .ind)))) κ) := fun h =>
  notWithin_41_33 (fun _ => sysWithin .orders) (fun _ => upToOne_within _) fun V κ => third_in_orders (h V κ)
theorem third_not_42_21 : ¬ ∀ (V : Ty → Type) (P : V (Arg.rel Supports.H Supports.H).ty), QThm (sysThird (V := V)) (symGiven (Arg.app (.rel Supports.H Supports.H) P)) → QThm (sysThird (V := V)) (QF.and (QF.and (QF.and (symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun β => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P)) fun γ => 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P)) fun γ => symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => 𝐂ₖ ʻʻₖ γ =ₖ 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α)) (symDesc (𝐂ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ Arg.app (.rel Supports.H Supports.H) P) fun γ => 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) := fun h =>
  notWithin_42_21 (fun _ => sysWithin .orders) (fun _ => upToOne_within _) fun V P _ => third_in_orders (h V P (symGiven_app _ _))
end
end PM.WithoutRed
