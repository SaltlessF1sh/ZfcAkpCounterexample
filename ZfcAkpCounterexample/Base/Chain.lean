import ZfcAkpCounterexample.Base.BoundedP

/-!
# Terminal Sequence of `G = P_{<κ}`: Size Bounds and Stabilization at `κ + ω`

Proves for `G = boundedP`:
1. `card_boundedP_le_theta`: `#X ≤ lift θ → #(boundedP.obj X) ≤ lift θ`
2. `card_stage_boundedP_le_theta`: `∀ α < kappaOrd, #(A boundedP α) ≤ lift θ`
3. `two_pow_kappa_le_card_stage_boundedP_kappaOrd`: `lift (2 ^ κ) ≤ #(A boundedP kappaOrd)`
   and `hCard_le_card_stage_boundedP_kappaOrd`: `lift h ≤ #(A boundedP kappaOrd)`
4. `boundedP_tail_monic`: `f_α^β` is injective for all `kappaOrd ≤ α ≤ β`
5. `boundedP_stabilizesAt_kappaOrd_add_omega`: `StabilizesAt boundedP (kappaOrd + ω)`
6. `boundedP_final`: final coalgebra `Ω_G` with `obs Ω_G kappaOrd` injective
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump

namespace ZfcAkpCounterexample.Base

/-- If `#X ≤ lift θ`, then `#(P_{<κ}(X)) ≤ lift θ`. -/
theorem card_boundedP_le_theta {X : Type 1} (hX : Cardinal.mk X ≤ Cardinal.lift.{1, 0} theta) :
    Cardinal.mk (boundedP.obj X) ≤ Cardinal.lift.{1, 0} theta := by
  let Dom : Type 1 := Option (Σ i : ULift.{1, 0} kappaOrd.ToType, ULift.{1, 0} i.down.toOrd.1.ToType → X)
  let eval : Dom → boundedP.obj X
    | none => boundedP_empty X
    | some ⟨i, g⟩ =>
      ⟨Set.range g, lt_of_le_of_lt Cardinal.mk_range_le (by
        rw [Cardinal.mk_uLift, Cardinal.mk_toType]
        exact Cardinal.lift_lt.2 (Cardinal.lt_ord.1 i.down.toOrd.2))⟩
  have hsurj : Function.Surjective eval := by
    intro s
    by_cases hempty : s.1 = ∅
    · refine ⟨none, Subtype.ext ?_⟩
      simpa [eval, boundedP_empty] using hempty.symm
    · obtain ⟨c, hc_lt, hc_eq⟩ := Cardinal.lt_lift_iff.1 s.2
      have hord_lt : c.ord < kappaOrd := Cardinal.ord_lt_ord.2 hc_lt
      let i : ULift.{1, 0} kappaOrd.ToType := ULift.up (Ordinal.ToType.mk ⟨c.ord, hord_lt⟩)
      have hi_ord : i.down.toOrd.1 = c.ord := by simp [i]
      have hcard_eq : Cardinal.mk (ULift.{1, 0} i.down.toOrd.1.ToType) = Cardinal.mk (↥s.1) := by
        rw [Cardinal.mk_uLift, Cardinal.mk_toType, hi_ord, Cardinal.card_ord, hc_eq]
      let e : ULift.{1, 0} i.down.toOrd.1.ToType ≃ ↥s.1 := (Cardinal.eq.1 hcard_eq).some
      refine ⟨some ⟨i, fun a => (e a).1⟩, Subtype.ext ?_⟩
      ext y
      simp only [eval, Set.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact (e a).2
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  have hDom : Cardinal.mk Dom ≤ Cardinal.lift.{1, 0} theta := by
    have hfib : ∀ i : ULift.{1, 0} kappaOrd.ToType,
        Cardinal.mk (ULift.{1, 0} i.down.toOrd.1.ToType → X) ≤ Cardinal.lift.{1, 0} theta := by
      intro i
      rw [Cardinal.mk_arrow, Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.lift_id, Cardinal.lift_id]
      calc Cardinal.mk X ^ Cardinal.lift.{1, 0} i.down.toOrd.1.card
          ≤ (Cardinal.lift.{1, 0} theta) ^ (Cardinal.lift.{1, 0} i.down.toOrd.1.card) :=
            Cardinal.power_le_power_right hX
        _ = Cardinal.lift.{1, 0} (theta ^ i.down.toOrd.1.card) := (Cardinal.lift_power _ _).symm
        _ ≤ Cardinal.lift.{1, 0} theta :=
            Cardinal.lift_le.2 (theta_pow_le_theta_of_lt_kappa (Cardinal.lt_ord.1 i.down.toOrd.2))
    have hsig : Cardinal.mk (Σ i : ULift.{1, 0} kappaOrd.ToType, ULift.{1, 0} i.down.toOrd.1.ToType → X) ≤
        Cardinal.lift.{1, 0} theta := by
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun i : ULift.{1, 0} kappaOrd.ToType =>
              Cardinal.mk (ULift.{1, 0} i.down.toOrd.1.ToType → X))
          ≤ Cardinal.sum (fun _ : ULift.{1, 0} kappaOrd.ToType => Cardinal.lift.{1, 0} theta) :=
            Cardinal.sum_le_sum _ _ hfib
        _ = Cardinal.mk (ULift.{1, 0} kappaOrd.ToType) * Cardinal.lift.{1, 0} theta := by
            simp [Cardinal.sum_const]
        _ = Cardinal.lift.{1, 0} kappa * Cardinal.lift.{1, 0} theta := by
            rw [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
        _ ≤ Cardinal.lift.{1, 0} theta * Cardinal.lift.{1, 0} theta :=
            mul_le_mul' (Cardinal.lift_le.2 kappa_le_theta) le_rfl
        _ = Cardinal.lift.{1, 0} theta :=
            Cardinal.mul_eq_self (Cardinal.aleph0_le_lift.2 aleph0_le_theta)
    calc Cardinal.mk Dom
        = Cardinal.mk (Σ i : ULift.{1, 0} kappaOrd.ToType, ULift.{1, 0} i.down.toOrd.1.ToType → X) + 1 :=
          Cardinal.mk_option
      _ ≤ Cardinal.lift.{1, 0} theta + 1 := add_le_add_left hsig 1
      _ = Cardinal.lift.{1, 0} theta :=
          Cardinal.add_one_eq (Cardinal.aleph0_le_lift.2 aleph0_le_theta)
  exact (Cardinal.mk_le_of_surjective hsurj).trans hDom

/-- For every `α < kappaOrd`, `#(A boundedP α) ≤ lift θ`. -/
theorem card_stage_boundedP_le_theta :
    ∀ {α : Ordinal.{0}}, α < kappaOrd → Cardinal.mk (A boundedP α) ≤ Cardinal.lift.{1, 0} theta := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro hα
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · have h0 : Cardinal.mk (A boundedP 0) = 1 := by
        rw [Cardinal.mk_congr (zeroEquiv boundedP)]
        simp
      rw [h0]
      exact (le_of_lt Cardinal.one_lt_aleph0).trans (Cardinal.aleph0_le_lift.2 aleph0_le_theta)
    · rw [Cardinal.mk_congr (succEquiv boundedP δ)]
      exact card_boundedP_le_theta (IH δ (Order.lt_succ δ) ((Order.lt_succ δ).trans hα))
    · have hinj : Function.Injective (fun x : A boundedP α =>
          fun i : α.ToType => f (F := boundedP) i.toOrd.2.le x) := by
        intro x₁ x₂ h
        apply (limitEquiv boundedP hlim).injective
        apply Subtype.ext
        funext i
        rw [limitEquiv_proj, limitEquiv_proj]
        exact congrFun h i
      calc Cardinal.mk (A boundedP α)
          ≤ Cardinal.mk (∀ i : α.ToType, A boundedP i.toOrd.1) := Cardinal.mk_le_of_injective hinj
        _ = Cardinal.prod (fun i : α.ToType => Cardinal.mk (A boundedP i.toOrd.1)) := Cardinal.mk_pi _
        _ ≤ Cardinal.prod (fun _ : α.ToType => Cardinal.lift.{1, 0} theta) :=
            Cardinal.prod_le_prod _ _ fun i => IH i.toOrd.1 i.toOrd.2 (i.toOrd.2.trans hα)
        _ = (Cardinal.lift.{1, 0} theta) ^ (Cardinal.lift.{1, 0} α.card) := by
            simp [Cardinal.prod_const, Cardinal.mk_toType]
        _ = Cardinal.lift.{1, 0} (theta ^ α.card) := (Cardinal.lift_power _ _).symm
        _ ≤ Cardinal.lift.{1, 0} theta :=
            Cardinal.lift_le.2 (theta_pow_le_theta_of_lt_kappa (Cardinal.lt_ord.1 hα))

/-- `lift (2 ^ κ) ≤ #(A boundedP kappaOrd)` via compatible threads encoding subsets `H ⊆ κ`. -/
theorem two_pow_kappa_le_card_stage_boundedP_kappaOrd :
    Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ kappa) ≤ Cardinal.mk (A boundedP kappaOrd) := by
  let q (β : Ordinal.{0}) : ordTestCoalg.carrier → A boundedP β := obs ordTestCoalg β
  -- For every `β < kappaOrd`, the image `q β '' H` has cardinality `< lift κ`.
  have himg_lt : ∀ (H : Set ordTestCoalg.carrier) {β : Ordinal.{0}} (hβ : β < kappaOrd),
      Cardinal.mk (q β '' H) < Cardinal.lift.{1, 0} kappa := by
    intro H β hβ
    have hs_lt : Order.succ β < kappaOrd := kappaOrd_isSuccLimit.succ_lt hβ
    let g : ULift.{1, 0} (Order.succ β).ToType → A boundedP β := fun z =>
      q β (ULift.up (Ordinal.ToType.mk ⟨z.down.toOrd.1, z.down.toOrd.2.trans hs_lt⟩))
    have hsub : q β '' H ⊆ Set.range g := by
      rintro _ ⟨x, _, rfl⟩
      by_cases hx : x.down.toOrd.1 ≤ β
      · refine ⟨ULift.up (Ordinal.ToType.mk ⟨x.down.toOrd.1, Order.lt_succ_of_le hx⟩), ?_⟩
        let w : ordTestCoalg.carrier :=
          ULift.up (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk ⟨x.down.toOrd.1, Order.lt_succ_of_le hx⟩).toOrd.1,
            (Ordinal.ToType.mk ⟨x.down.toOrd.1, Order.lt_succ_of_le hx⟩).toOrd.2.trans hs_lt⟩)
        change obs ordTestCoalg β w = obs ordTestCoalg β x
        rw [ordTestCoalg_obs_eq_iff]
        have hw : w.down.toOrd.1 = x.down.toOrd.1 := by simp [w]
        rw [hw]
      · refine ⟨ULift.up (Ordinal.ToType.mk ⟨β, Order.lt_succ β⟩), ?_⟩
        let w : ordTestCoalg.carrier :=
          ULift.up (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk ⟨β, Order.lt_succ β⟩).toOrd.1,
            (Ordinal.ToType.mk ⟨β, Order.lt_succ β⟩).toOrd.2.trans hs_lt⟩)
        change obs ordTestCoalg β w = obs ordTestCoalg β x
        rw [ordTestCoalg_obs_eq_iff]
        have hw : w.down.toOrd.1 = β := by simp [w]
        rw [hw, min_self, min_eq_right (le_of_not_ge hx)]
    calc Cardinal.mk (q β '' H)
        ≤ Cardinal.mk (Set.range g) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ Cardinal.mk (ULift.{1, 0} (Order.succ β).ToType) := Cardinal.mk_range_le
      _ = Cardinal.lift.{1, 0} (Order.succ β).card := by rw [Cardinal.mk_uLift, Cardinal.mk_toType]
      _ < Cardinal.lift.{1, 0} kappa := Cardinal.lift_lt.2 (Cardinal.lt_ord.1 hs_lt)
  let mkSet (H : Set ordTestCoalg.carrier) {β : Ordinal.{0}} (hβ : β < kappaOrd) :
      boundedP.obj (A boundedP β) :=
    ⟨q β '' H, himg_lt H hβ⟩
  let bSucc (H : Set ordTestCoalg.carrier) {β : Ordinal.{0}} (hβ : β < kappaOrd) :
      A boundedP (Order.succ β) :=
    (succEquiv boundedP β).symm (mkSet H hβ)
  have hbSucc_compat : ∀ (H : Set ordTestCoalg.carrier) {β₁ β₂ : Ordinal.{0}}
      (h12 : β₁ ≤ β₂) (h₂ : β₂ < kappaOrd),
      f (F := boundedP) (Order.succ_le_succ h12) (bSucc H h₂) = bSucc H (h12.trans_lt h₂) := by
    intro H β₁ β₂ h12 h₂
    apply (succEquiv boundedP β₁).injective
    rw [succEquiv_f_succ h12]
    dsimp only [bSucc]
    rw [(succEquiv boundedP β₂).apply_symm_apply, (succEquiv boundedP β₁).apply_symm_apply]
    apply Subtype.ext
    change f (F := boundedP) h12 '' (q β₂ '' H) = q β₁ '' H
    rw [← Set.image_comp]
    congr 1
    funext x
    exact f_obs ordTestCoalg h12 x
  let threadOf (H : Set ordTestCoalg.carrier) : A boundedP kappaOrd :=
    (limitEquiv boundedP kappaOrd_isSuccLimit).symm
      ⟨fun i => f (F := boundedP) (Order.le_succ i.toOrd.1) (bSucc H i.toOrd.2),
       fun i j hij => by
        rw [← f_comp hij (Order.le_succ j.toOrd.1)]
        have htrans : hij.trans (Order.le_succ j.toOrd.1) =
            (Order.le_succ i.toOrd.1).trans (Order.succ_le_succ hij) := rfl
        rw [htrans, f_comp (Order.le_succ i.toOrd.1) (Order.succ_le_succ hij),
            hbSucc_compat H hij j.toOrd.2]⟩
  have hthread_inj : Function.Injective threadOf := by
    intro H₁ H₂ hEq
    ext x
    let δ : Ordinal.{0} := Order.succ x.down.toOrd.1
    have hδ_lt : δ < kappaOrd := kappaOrd_isSuccLimit.succ_lt x.down.toOrd.2
    have hsδ_lt : Order.succ δ < kappaOrd := kappaOrd_isSuccLimit.succ_lt hδ_lt
    let iS : kappaOrd.ToType := Ordinal.ToType.mk ⟨Order.succ δ, hsδ_lt⟩
    have hiS_ord : iS.toOrd.1 = Order.succ δ := by simp [iS]
    have hproj : f (F := boundedP) iS.toOrd.2.le (threadOf H₁) =
        f (F := boundedP) iS.toOrd.2.le (threadOf H₂) := congrArg (f (F := boundedP) iS.toOrd.2.le) hEq
    rw [← limitEquiv_proj boundedP kappaOrd_isSuccLimit iS (threadOf H₁),
        ← limitEquiv_proj boundedP kappaOrd_isSuccLimit iS (threadOf H₂)] at hproj
    dsimp only [threadOf] at hproj
    rw [(limitEquiv boundedP kappaOrd_isSuccLimit).apply_symm_apply,
        (limitEquiv boundedP kappaOrd_isSuccLimit).apply_symm_apply] at hproj
    have hb_eq_of_eq : ∀ (H : Set ordTestCoalg.carrier) (o : Ordinal.{0}) (ho : o < kappaOrd)
        (heq : o = Order.succ δ),
        cast (congrArg (A boundedP) heq) (f (F := boundedP) (Order.le_succ o) (bSucc H ho)) =
          bSucc H hδ_lt := by
      rintro H o ho rfl
      exact hbSucc_compat H (Order.le_succ δ) ho
    have hb1 := hb_eq_of_eq H₁ iS.toOrd.1 iS.toOrd.2 hiS_ord
    have hb2 := hb_eq_of_eq H₂ iS.toOrd.1 iS.toOrd.2 hiS_ord
    dsimp only at hproj
    have hbEq : bSucc H₁ hδ_lt = bSucc H₂ hδ_lt := by
      rw [← hb1, ← hb2, hproj]
    have himgEq : q δ '' H₁ = q δ '' H₂ := by
      have h1 := congrArg (succEquiv boundedP δ) hbEq
      dsimp only [bSucc] at h1
      rw [(succEquiv boundedP δ).apply_symm_apply, (succEquiv boundedP δ).apply_symm_apply] at h1
      exact congrArg Subtype.val h1
    have hmem_iff : ∀ H : Set ordTestCoalg.carrier, x ∈ H ↔ q δ x ∈ q δ '' H := by
      intro H
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hmin := (ordTestCoalg_obs_eq_iff δ y x).1 hyx
        have hx_min : min x.down.toOrd.1 δ = x.down.toOrd.1 := min_eq_left (Order.le_succ _)
        rw [hx_min] at hmin
        have hy_eq : y.down.toOrd.1 = x.down.toOrd.1 := by
          rcases min_choice y.down.toOrd.1 δ with hm | hm
          · exact hm.symm.trans hmin
          · exfalso
            have : δ = x.down.toOrd.1 := hm.symm.trans hmin
            exact (Order.lt_succ x.down.toOrd.1).ne' this
        have : y = x := congrArg ULift.up (toType_ext hy_eq)
        rwa [← this]
    rw [hmem_iff H₁, himgEq, ← hmem_iff H₂]
  calc Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ kappa)
      = (2 : Cardinal.{1}) ^ (Cardinal.lift.{1, 0} kappa) := by
        rw [Cardinal.lift_power, Cardinal.lift_ofNat]
    _ = Cardinal.mk (Set ordTestCoalg.carrier) := by
        rw [Cardinal.mk_set]
        change (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} kappa =
          (2 : Cardinal.{1}) ^ Cardinal.mk (ULift.{1, 0} kappaOrd.ToType)
        rw [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
    _ ≤ Cardinal.mk (A boundedP kappaOrd) := Cardinal.mk_le_of_injective hthread_inj

theorem hCard_le_card_stage_boundedP_kappaOrd :
    Cardinal.lift.{1, 0} hCard ≤ Cardinal.mk (A boundedP kappaOrd) :=
  (Cardinal.lift_le.2 hCard_le_two_pow_kappa).trans two_pow_kappa_le_card_stage_boundedP_kappaOrd

/-- Every tail transition `f_α^β` of `boundedP` for `kappaOrd ≤ α ≤ β` is injective. -/
theorem boundedP_tail_monic {α β : Ordinal.{0}} (hκα : kappaOrd ≤ α) (hαβ : α ≤ β) :
    Function.Injective (f (F := boundedP) hαβ) :=
  tail_monic_of_accessible kappa_isRegular boundedP_isAccessible hκα hαβ

/-- Cofinality of `{ a + n | n : ℕ }` in `a + ω`. -/
theorem exists_nat_le_of_lt_add_omega {a : Ordinal.{0}} {β : Ordinal.{0}}
    (hβ : β < a + Ordinal.omega0) : ∃ n : ℕ, β ≤ a + (n : Ordinal.{0}) := by
  by_cases hba : β < a
  · exact ⟨0, by simpa using hba.le⟩
  · have hab : a ≤ β := not_lt.1 hba
    have hsub : β - a < Ordinal.omega0 := by
      have heq : a + (β - a) = β := Ordinal.add_sub_cancel_of_le hab
      exact (add_lt_add_iff_left a).1 (heq.symm ▸ hβ)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hsub
    refine ⟨n, ?_⟩
    rw [← Ordinal.add_sub_cancel_of_le hab, hn]

/-- For every ordinal `a`, `a + ω` is a limit ordinal. -/
theorem add_omega_isSuccLimit (a : Ordinal.{0}) : Order.IsSuccLimit (a + Ordinal.omega0) := by
  refine ⟨?_, ?_⟩
  · intro hmin
    have hpos : (0 : Ordinal.{0}) < a + Ordinal.omega0 :=
      lt_of_lt_of_le Ordinal.omega0_pos le_add_self
    exact not_lt_of_ge (hmin bot_le) hpos
  · intro b hcov
    obtain ⟨n, hn⟩ := exists_nat_le_of_lt_add_omega hcov.lt
    have h1 : Order.succ b ≤ Order.succ (a + (n : Ordinal.{0})) := Order.succ_le_succ hn
    have h2 : Order.succ (a + (n : Ordinal.{0})) = a + ((n + 1 : ℕ) : Ordinal.{0}) := by
      rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]
    have hlt : Order.succ b < a + Ordinal.omega0 :=
      lt_of_le_of_lt (h2 ▸ h1) ((add_lt_add_iff_left a).2 (Ordinal.lt_omega0.2 ⟨n + 1, rfl⟩))
    exact hcov.2 (Order.lt_succ b) hlt

/-- `G = P_{<κ}` stabilizes at `kappaOrd + ω`. -/
theorem boundedP_stabilizesAt_kappaOrd_add_omega :
    StabilizesAt boundedP (kappaOrd + Ordinal.omega0) := by
  set L : Ordinal.{0} := kappaOrd + Ordinal.omega0 with hL_def
  have hL_lim : Order.IsSuccLimit L := add_omega_isSuccLimit kappaOrd
  have hκ_le_L : kappaOrd ≤ L := le_self_add
  refine ⟨boundedP_tail_monic hκ_le_L (Order.le_succ L), ?_⟩
  intro x
  have hn_lt : ∀ n : ℕ, kappaOrd + (n : Ordinal.{0}) < L := fun n =>
    (add_lt_add_iff_left kappaOrd).2 (Ordinal.lt_omega0.2 ⟨n, rfl⟩)
  -- At each `n : ℕ`, `s n : Set (A boundedP (kappaOrd + n))` is the set-representation of `x` at `kappaOrd + n + 1`.
  let s (n : ℕ) : boundedP.obj (A boundedP (kappaOrd + (n : Ordinal.{0}))) :=
    succEquiv boundedP (kappaOrd + (n : Ordinal.{0}))
      (f (F := boundedP) (hL_lim.succ_lt (hn_lt n)).le x)
  have hs_step : ∀ {m n : ℕ} (hmn : m ≤ n),
      f (F := boundedP) (add_le_add_right (Nat.cast_le.2 hmn) kappaOrd) '' (s n).1 = (s m).1 := by
    intro m n hmn
    have hle : kappaOrd + (m : Ordinal.{0}) ≤ kappaOrd + (n : Ordinal.{0}) :=
      add_le_add_right (Nat.cast_le.2 hmn) kappaOrd
    have h1 := succEquiv_f_succ (F := boundedP) hle (f (F := boundedP) (hL_lim.succ_lt (hn_lt n)).le x)
    rw [← f_comp (Order.succ_le_succ hle) (hL_lim.succ_lt (hn_lt n)).le x] at h1
    exact (congrArg Subtype.val h1).symm
  -- Push `s n` down to `A boundedP (kappaOrd + 0)`: they ALL equal `(s 0).1`!
  let p₀ (n : ℕ) : A boundedP (kappaOrd + (n : Ordinal.{0})) → A boundedP (kappaOrd + (0 : ℕ)) :=
    f (F := boundedP) (add_le_add_right (Nat.cast_le.2 (Nat.zero_le n)) kappaOrd)
  have hp₀_inj : ∀ n : ℕ, Function.Injective (p₀ n) := fun n =>
    boundedP_tail_monic (by simp) _
  have hp₀_img : ∀ n : ℕ, p₀ n '' (s n).1 = (s 0).1 := fun n => hs_step (Nat.zero_le n)
  have hex_pre : ∀ (z : ↥(s 0).1) (n : ℕ), ∃ w ∈ (s n).1, p₀ n w = z.1 := by
    intro z n
    have hz : z.1 ∈ p₀ n '' (s n).1 := (hp₀_img n).symm ▸ z.2
    exact hz
  let liftN (z : ↥(s 0).1) (n : ℕ) : A boundedP (kappaOrd + (n : Ordinal.{0})) :=
    Classical.choose (hex_pre z n)
  have hliftN_mem : ∀ z n, liftN z n ∈ (s n).1 := fun z n => (Classical.choose_spec (hex_pre z n)).1
  have hliftN_p₀ : ∀ z n, p₀ n (liftN z n) = z.1 := fun z n => (Classical.choose_spec (hex_pre z n)).2
  have hliftN_compat : ∀ (z : ↥(s 0).1) {m n : ℕ} (hmn : m ≤ n),
      f (F := boundedP) (add_le_add_right (Nat.cast_le.2 hmn) kappaOrd) (liftN z n) = liftN z m := by
    intro z m n hmn
    apply hp₀_inj m
    dsimp only [p₀]
    rw [← f_comp]
    change p₀ n (liftN z n) = p₀ m (liftN z m)
    rw [hliftN_p₀ z n, hliftN_p₀ z m]
  let liftElem (z : ↥(s 0).1) : A boundedP L :=
    (limitEquiv boundedP hL_lim).symm
      ⟨fun i =>
        let n := Classical.choose (exists_nat_le_of_lt_add_omega i.toOrd.2)
        f (F := boundedP) (Classical.choose_spec (exists_nat_le_of_lt_add_omega i.toOrd.2)) (liftN z n),
       fun i j hij => by
        dsimp only
        let ni := Classical.choose (exists_nat_le_of_lt_add_omega i.toOrd.2)
        let nj := Classical.choose (exists_nat_le_of_lt_add_omega j.toOrd.2)
        have hni : i.toOrd.1 ≤ kappaOrd + (ni : Ordinal.{0}) :=
          Classical.choose_spec (exists_nat_le_of_lt_add_omega i.toOrd.2)
        have hnj : j.toOrd.1 ≤ kappaOrd + (nj : Ordinal.{0}) :=
          Classical.choose_spec (exists_nat_le_of_lt_add_omega j.toOrd.2)
        let k := max ni nj
        have hik : i.toOrd.1 ≤ kappaOrd + (k : Ordinal.{0}) :=
          hni.trans (add_le_add_right (Nat.cast_le.2 (le_max_left _ _)) kappaOrd)
        have hjk : j.toOrd.1 ≤ kappaOrd + (k : Ordinal.{0}) :=
          hnj.trans (add_le_add_right (Nat.cast_le.2 (le_max_right _ _)) kappaOrd)
        change f (F := boundedP) hij (f (F := boundedP) hnj (liftN z nj)) =
          f (F := boundedP) hni (liftN z ni)
        rw [← hliftN_compat z (le_max_left ni nj), ← hliftN_compat z (le_max_right ni nj)]
        rw [← f_comp hnj, ← f_comp hij hjk, ← f_comp hni]⟩
  have hliftElem_proj : ∀ (z : ↥(s 0).1) (n : ℕ),
      f (F := boundedP) (hn_lt n).le (liftElem z) = liftN z n := by
    intro z n
    let i : L.ToType := Ordinal.ToType.mk ⟨kappaOrd + (n : Ordinal.{0}), hn_lt n⟩
    have hi_ord : i.toOrd.1 = kappaOrd + (n : Ordinal.{0}) := by simp [i]
    have hp := limitEquiv_proj boundedP hL_lim i (liftElem z)
    dsimp only [liftElem] at hp
    rw [(limitEquiv boundedP hL_lim).apply_symm_apply] at hp
    let m := Classical.choose (exists_nat_le_of_lt_add_omega i.toOrd.2)
    have hm : i.toOrd.1 ≤ kappaOrd + (m : Ordinal.{0}) :=
      Classical.choose_spec (exists_nat_le_of_lt_add_omega i.toOrd.2)
    have haux : ∀ (o : Ordinal.{0}) (ho : o < L) (heq : o = kappaOrd + (n : Ordinal.{0}))
        (hle : o ≤ kappaOrd + (m : Ordinal.{0})),
        f (F := boundedP) hle (liftN z m) = f (F := boundedP) ho.le (liftElem z) →
        f (F := boundedP) (hn_lt n).le (liftElem z) = liftN z n := by
      rintro o ho rfl hle heq
      have hnm : n ≤ m := by
        have h1 : (n : Ordinal.{0}) ≤ (m : Ordinal.{0}) := (add_le_add_iff_left kappaOrd).1 hle
        exact Nat.cast_le.1 h1
      rw [← heq]
      exact hliftN_compat z hnm
    exact haux i.toOrd.1 i.toOrd.2 hi_ord hm hp
  let S_top : boundedP.obj (A boundedP L) :=
    ⟨Set.range liftElem, lt_of_le_of_lt Cardinal.mk_range_le (s 0).2⟩
  let y : A boundedP (Order.succ L) := (succEquiv boundedP L).symm S_top
  refine ⟨y, ?_⟩
  apply (limitEquiv boundedP hL_lim).injective
  apply Subtype.ext
  funext i
  rw [limitEquiv_proj, limitEquiv_proj]
  obtain ⟨n, hn⟩ := exists_nat_le_of_lt_add_omega i.toOrd.2
  have hle_sn : i.toOrd.1 ≤ Order.succ (kappaOrd + (n : Ordinal.{0})) := hn.trans (Order.le_succ _)
  rw [f_comp hle_sn (hL_lim.succ_lt (hn_lt n)).le (f (F := boundedP) (Order.le_succ L) y),
      f_comp hle_sn (hL_lim.succ_lt (hn_lt n)).le x]
  congr 1
  apply (succEquiv boundedP (kappaOrd + (n : Ordinal.{0}))).injective
  rw [← f_comp (hL_lim.succ_lt (hn_lt n)).le (Order.le_succ L) y]
  have hsucc_eq : (hL_lim.succ_lt (hn_lt n)).le.trans (Order.le_succ L) =
      Order.succ_le_succ (hn_lt n).le := rfl
  rw [hsucc_eq, succEquiv_f_succ (hn_lt n).le y]
  dsimp only [y]
  rw [(succEquiv boundedP L).apply_symm_apply]
  apply Subtype.ext
  change f (F := boundedP) (hn_lt n).le '' Set.range liftElem = (s n).1
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [hliftElem_proj z n]
    exact hliftN_mem z n
  · intro hw
    have hp0_mem : p₀ n w ∈ (s 0).1 := by
      rw [← hp₀_img n]
      exact ⟨w, hw, rfl⟩
    let z : ↥(s 0).1 := ⟨p₀ n w, hp0_mem⟩
    refine ⟨liftElem z, ⟨z, rfl⟩, ?_⟩
    rw [hliftElem_proj z n]
    apply hp₀_inj n
    exact hliftN_p₀ z n

/-- The canonical final coalgebra `Ω_G` of `G = P_{<κ}`, carried by `A boundedP (kappaOrd + ω)`. -/
def boundedP_final : FinalCoalgebra boundedP :=
  finalCoalgebraOfStabilizesAt boundedP_stabilizesAt_kappaOrd_add_omega

theorem obs_boundedP_final_kappaOrd_injective :
    Function.Injective (obs boundedP_final.coalg kappaOrd) := by
  have heq : obs boundedP_final.coalg kappaOrd = f (F := boundedP) (le_self_add : kappaOrd ≤ kappaOrd + Ordinal.omega0) :=
    funext fun x => obs_finalOfStabilizesAt boundedP_stabilizesAt_kappaOrd_add_omega le_self_add x
  rw [heq]
  exact boundedP_tail_monic le_rfl le_self_add

end ZfcAkpCounterexample.Base
