import ZfcAkpCounterexample.Shift.Local

/-!
# Right-Shift Operators, Moving Small-Image Estimate, and Upper Bound `Stab(F) ≤ κ + ω²`

Formalizes Section 3 and Section 4.1 of the accompanying note
*An Accessible Set Functor Converging in `κ + ω²` Steps in `ZFC`*:
1. **Lemma 4.1 & Corollary 4.2** (`wrap`, `f_wrap`, `f_wrap_lt`, `proj_wrap_injective`,
   `f_wrap_mid`, `proj_wrap_mid_injective`):
   singleton right-shift operators `w_k : A_γ → A_{γ + k}`, shift naturality
   `f_{δ + k}^{γ + k}(w_k(x)) = w_k(f_δ^γ(x))`, prefix collapse `f_r^{γ + k}(w_k(x)) = w_r(*)`,
   and limit injectivity of `x ↦ f_{λ + m}^{λ + k}(w_k(x))`.
2. **Lemma 3.1** (`embC`, `f_embC`, `embC_injective`, `succEquiv_embC`, `card_range_embC_lt_hCard`):
   rigid core subchain `C_ξ = c_ξ[C] ⊆ A_ξ` induced by `(C, L ∘ ω_G)`.
3. **Lemma 3.2** (`moving_small_image`, `moving_small_image_eq`):
   for every ordinal `β`, `f_{κ + β}^{κ + ω + β}[A_{κ + ω + β}] = C_{κ + β}`.
4. **Corollary 3.3** (`omega_add_omega_mul_omega`, `FShift_stabilizesAt_top`, `FShift_final`, `FShift_muFin`):
   `Stab(F) ≤ κ + ω²`, `Ω_F ≅ (C, L ∘ ω_G)`, and `μ_fin(F) = κ`.
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump
open ZfcAkpCounterexample.Base

namespace ZfcAkpCounterexample.Shift

section WrappedSingletons

/-- One step of singleton wrapping `{x} ∈ G(T_α) ⊆ T_{α + 1}`. -/
def wrapStep {α : Ordinal.{0}} (x : A FShift α) : A FShift (Order.succ α) :=
  (succEquiv FShift α).symm (inclG (A FShift α) (boundedP_singleton x))

theorem wrapStep_injective {α : Ordinal.{0}} : Function.Injective (wrapStep (α := α)) := by
  intro x y h
  have h1 := (succEquiv FShift α).symm.injective h
  exact boundedP_singleton_injective (A FShift α) (Sum.inl.inj h1)

theorem f_wrapStep {α β : Ordinal.{0}} (h : α ≤ β) (x : A FShift β) :
    f (F := FShift) (Order.succ_le_succ h) (wrapStep x) = wrapStep (f (F := FShift) h x) := by
  apply (succEquiv FShift α).injective
  rw [succEquiv_f_succ h]
  dsimp only [wrapStep]
  rw [(succEquiv FShift β).apply_symm_apply, (succEquiv FShift α).apply_symm_apply,
      inclG_natural, boundedP_map_singleton]

private theorem add_nat_succ (α : Ordinal.{0}) (k : ℕ) :
    Order.succ (α + (k : Ordinal.{0})) = α + ((k + 1 : ℕ) : Ordinal.{0}) := by
  rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]

/-- Iterated singleton wrapping `w_k(x) ∈ A FShift (α + k)`. -/
def wrap {α : Ordinal.{0}} : (k : ℕ) → A FShift α → A FShift (α + (k : Ordinal.{0}))
  | 0, x => cast (congrArg (A FShift) (by simp)) x
  | k + 1, x => cast (congrArg (A FShift) (add_nat_succ α k)) (wrapStep (wrap k x))

private theorem cast_f_eq {F : SetFunctor} {α₁ α₂ β₁ β₂ : Ordinal.{0}}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (h₁ : α₁ ≤ β₁) (h₂ : α₂ ≤ β₂) (x : A F β₁) :
    cast (congrArg (A F) hα) (f (F := F) h₁ x) = f (F := F) h₂ (cast (congrArg (A F) hβ) x) := by
  subst hα; subst hβ; rfl

theorem wrap_injective {α : Ordinal.{0}} : ∀ k : ℕ, Function.Injective (wrap (α := α) k)
  | 0 => fun x y h => by
      dsimp only [wrap] at h
      have := congrArg (cast (congrArg (A FShift) (by simp : α + ((0 : ℕ) : Ordinal.{0}) = α))) h
      simpa using this
  | k + 1 => fun x y h => by
      dsimp only [wrap] at h
      have h1 : wrapStep (wrap k x) = wrapStep (wrap k y) := by
        have := congrArg (cast (congrArg (A FShift) (add_nat_succ α k).symm)) h
        simpa using this
      exact wrap_injective k (wrapStep_injective h1)

/-- Naturality of `wrap k` with respect to transition maps `f`. -/
theorem f_wrap {α β : Ordinal.{0}} (h : α ≤ β) :
    ∀ (k : ℕ) (x : A FShift β),
      f (F := FShift) (add_le_add_left h (k : Ordinal.{0})) (wrap k x) =
        wrap k (f (F := FShift) h x)
  | 0, x => by
      dsimp only [wrap]
      exact (cast_f_eq (by simp) (by simp) h (add_le_add_left h ((0 : ℕ) : Ordinal.{0})) x).symm
  | k + 1, x => by
      dsimp only [wrap]
      have hstep := f_wrapStep (add_le_add_left h (k : Ordinal.{0})) (wrap k x)
      rw [f_wrap h k x] at hstep
      have hc := cast_f_eq (add_nat_succ α k) (add_nat_succ β k)
        (Order.succ_le_succ (add_le_add_left h (k : Ordinal.{0})))
        (add_le_add_left h ((k + 1 : ℕ) : Ordinal.{0})) (wrapStep (wrap k x))
      rw [← hc, hstep]

private theorem add_assoc_nat (α : Ordinal.{0}) (r m : ℕ) :
    (α + (r : Ordinal.{0})) + (m : Ordinal.{0}) = α + ((r + m : ℕ) : Ordinal.{0}) := by
  rw [add_assoc, Nat.cast_add]

/-- Composition law: `wrap m (wrap r x) = wrap (r + m) x` (up to associativity cast). -/
theorem wrap_add {α : Ordinal.{0}} (r : ℕ) :
    ∀ (m : ℕ) (x : A FShift α),
      cast (congrArg (A FShift) (add_assoc_nat α r m)) (wrap m (wrap r x)) = wrap (r + m) x
  | 0, x => by
      dsimp only [wrap]
      have hcast : ∀ (o₁ o₂ : Ordinal.{0}) (h1 : o₁ = o₂) (h2 : o₂ = o₁) (z : A FShift o₁),
          cast (congrArg (A FShift) h2) (cast (congrArg (A FShift) h1) z) = z := by
        rintro o₁ o₂ rfl _ z; rfl
      exact hcast (α + (r : Ordinal.{0})) ((α + (r : Ordinal.{0})) + ((0 : ℕ) : Ordinal.{0}))
        (by simp) (add_assoc_nat α r 0) (wrap r x)
  | m + 1, x => by
      have ih := wrap_add r m x
      have h1 : ∀ (o₁ o₂ : Ordinal.{0}) (heq : o₁ = o₂) (z : A FShift o₁),
          cast (congrArg (A FShift) (congrArg Order.succ heq)) (wrapStep z) =
            wrapStep (cast (congrArg (A FShift) heq) z) := by
        rintro o₁ o₂ rfl z; rfl
      have hs := h1 _ _ (add_assoc_nat α r m) (wrap m (wrap r x))
      rw [ih] at hs
      have h2 : ∀ (a b c : Ordinal.{0}) (hab : a = b) (hbc : b = c) (hac : a = c) (z : A FShift a),
          cast (congrArg (A FShift) hbc) (cast (congrArg (A FShift) hab) z) =
            cast (congrArg (A FShift) hac) z := by
        rintro a b c rfl rfl _ z; rfl
      change cast (congrArg (A FShift) (add_assoc_nat α r (m + 1)))
          (cast (congrArg (A FShift) (add_nat_succ (α + (r : Ordinal.{0})) m))
            (wrapStep (wrap m (wrap r x)))) =
        cast (congrArg (A FShift) (add_nat_succ α (r + m))) (wrapStep (wrap (r + m) x))
      have hcomp : Order.succ ((α + (r : Ordinal.{0})) + (m : Ordinal.{0})) =
          α + (((r + m) + 1 : ℕ) : Ordinal.{0}) :=
        (add_nat_succ (α + (r : Ordinal.{0})) m).trans (add_assoc_nat α r (m + 1))
      rw [h2 _ _ _ (add_nat_succ (α + (r : Ordinal.{0})) m) (add_assoc_nat α r (m + 1)) hcomp,
          ← hs,
          h2 _ _ _ (congrArg Order.succ (add_assoc_nat α r m)) (add_nat_succ α (r + m)) hcomp]

theorem add_nat_lt_of_isSuccLimit {t : Ordinal.{0}} (ht : Order.IsSuccLimit t) {δ : Ordinal.{0}}
    (hδ : δ < t) : ∀ k : ℕ, δ + (k : Ordinal.{0}) < t
  | 0 => by simpa using hδ
  | k + 1 => by
      rw [← add_nat_succ δ k]
      exact ht.succ_lt (add_nat_lt_of_isSuccLimit ht hδ k)

/-- **Lemma 4.1(1), prefix part**: for all `r < k`, `f_r^{γ + k}(w_k(x)) = w_r(*)`. -/
theorem f_wrap_lt {γ : Ordinal.{0}} {r k : ℕ} (hrk : r < k) (x : A FShift γ) :
    f (F := FShift) ((Nat.cast_le.2 hrk.le).trans le_add_self :
        (r : Ordinal.{0}) ≤ γ + (k : Ordinal.{0})) (wrap k x) =
      cast (congrArg (A FShift) (zero_add (r : Ordinal.{0})))
        (wrap r ((zeroEquiv FShift).symm PUnit.unit)) := by
  let d : ℕ := k - r
  have hdr : d + r = k := Nat.sub_add_cancel hrk.le
  have h0 : (0 : Ordinal.{0}) ≤ γ + (d : Ordinal.{0}) := bot_le
  have hle_dr : (r : Ordinal.{0}) ≤ (γ + (d : Ordinal.{0})) + (r : Ordinal.{0}) := by
    have := add_le_add_left h0 (r : Ordinal.{0})
    rwa [zero_add] at this
  have h1 : f (F := FShift) ((Nat.cast_le.2 hrk.le).trans le_add_self :
        (r : Ordinal.{0}) ≤ γ + (k : Ordinal.{0})) (wrap k x) =
      f (F := FShift) hle_dr (wrap r (wrap d x)) := by
    have haux : ∀ (k' : ℕ) (hk' : d + r = k') (h₁ : (r : Ordinal.{0}) ≤ γ + (k' : Ordinal.{0}))
        (h₂ : (r : Ordinal.{0}) ≤ (γ + (d : Ordinal.{0})) + (r : Ordinal.{0})),
        f (F := FShift) h₁ (wrap k' x) = f (F := FShift) h₂ (wrap r (wrap d x)) := by
      rintro k' rfl h₁ h₂
      rw [← wrap_add d r x]
      exact (cast_f_eq rfl (add_assoc_nat γ d r) h₂ h₁ (wrap r (wrap d x))).symm
    exact haux k hdr _ _
  rw [h1]
  have h2 : cast (congrArg (A FShift) (zero_add (r : Ordinal.{0})))
      (f (F := FShift) (add_le_add_left h0 (r : Ordinal.{0})) (wrap r (wrap d x))) =
      f (F := FShift) hle_dr (wrap r (wrap d x)) := by
    simpa using cast_f_eq (zero_add (r : Ordinal.{0})) rfl
      (add_le_add_left h0 (r : Ordinal.{0})) hle_dr (wrap r (wrap d x))
  rw [← h2, f_wrap h0 r (wrap d x)]
  have hstar : f (F := FShift) h0 (wrap d x) = (zeroEquiv FShift).symm PUnit.unit :=
    Subsingleton.elim _ _
  rw [hstar]

/-- **Lemma 4.1(2) (Limit Injectivity of Right-Shift)**:
for any nonzero limit ordinal `λ` and `k : ℕ`, `x ↦ f_λ^{λ + k}(w_k(x))` is injective on `A_λ`. -/
theorem proj_wrap_injective {t : Ordinal.{0}} (ht : Order.IsSuccLimit t) (k : ℕ) :
    Function.Injective (fun x : A FShift t =>
      f (F := FShift) (le_self_add : t ≤ t + (k : Ordinal.{0})) (wrap k x)) := by
  intro x y hEq
  dsimp only at hEq
  apply (limitEquiv FShift ht).injective
  apply Subtype.ext
  funext i
  rw [limitEquiv_proj, limitEquiv_proj]
  have hlt : i.toOrd.1 + (k : Ordinal.{0}) < t := add_nat_lt_of_isSuccLimit ht i.toOrd.2 k
  apply wrap_injective k
  rw [← f_wrap i.toOrd.2.le k x, ← f_wrap i.toOrd.2.le k y]
  rw [f_comp hlt.le (le_self_add : t ≤ t + (k : Ordinal.{0})) (wrap k x),
      f_comp hlt.le (le_self_add : t ≤ t + (k : Ordinal.{0})) (wrap k y), hEq]

/-- **Corollary 4.2(1)**: for any ordinal `λ` and `m ≤ k`,
`f_{λ + m}^{λ + k}(w_k(x)) = w_m(f_λ^{λ + (k - m)}(w_{k - m}(x)))`. -/
theorem f_wrap_mid {t : Ordinal.{0}} {m k : ℕ} (hmk : m ≤ k) (x : A FShift t) :
    f (F := FShift) (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k x) =
      wrap m (f (F := FShift) (le_self_add : t ≤ t + ((k - m : ℕ) : Ordinal.{0})) (wrap (k - m) x)) := by
  let d : ℕ := k - m
  have hdm : d + m = k := Nat.sub_add_cancel hmk
  have h1 : f (F := FShift) (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k x) =
      f (F := FShift) (add_le_add_left (le_self_add : t ≤ t + (d : Ordinal.{0})) (m : Ordinal.{0}))
        (wrap m (wrap d x)) := by
    have haux : ∀ (k' : ℕ) (hk' : d + m = k') (h₁ : t + (m : Ordinal.{0}) ≤ t + (k' : Ordinal.{0})),
        f (F := FShift) h₁ (wrap k' x) =
          f (F := FShift) (add_le_add_left (le_self_add : t ≤ t + (d : Ordinal.{0})) (m : Ordinal.{0}))
            (wrap m (wrap d x)) := by
      rintro k' rfl h₁
      rw [← wrap_add d m x]
      exact (cast_f_eq rfl (add_assoc_nat t d m)
        (add_le_add_left (le_self_add : t ≤ t + (d : Ordinal.{0})) (m : Ordinal.{0}))
        h₁ (wrap m (wrap d x))).symm
    exact haux k hdm _
  rw [h1, f_wrap (le_self_add : t ≤ t + (d : Ordinal.{0})) m (wrap d x)]

/-- **Corollary 4.2(2)**: for any nonzero limit ordinal `λ` and `m ≤ k`,
`x ↦ f_{λ + m}^{λ + k}(w_k(x))` is injective on `A_λ`. -/
theorem proj_wrap_mid_injective {t : Ordinal.{0}} (ht : Order.IsSuccLimit t) {m k : ℕ} (hmk : m ≤ k) :
    Function.Injective (fun x : A FShift t =>
      f (F := FShift) (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k x)) := by
  intro x y hEq
  dsimp only at hEq
  apply proj_wrap_injective ht k
  dsimp only
  rw [f_comp (le_self_add : t ≤ t + (m : Ordinal.{0}))
        (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k x),
      f_comp (le_self_add : t ≤ t + (m : Ordinal.{0}))
        (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k y), hEq]

end WrappedSingletons

section MovingSmallImage

/-- Canonical embedded copy `embC ξ : Ω_G → A FShift ξ` of the final `G`-coalgebra. -/
def embC (ξ : Ordinal.{0}) (c : boundedP_final.coalg.carrier) : A FShift ξ :=
  inclChain ξ (obs boundedP_final.coalg ξ c)

theorem f_embC {ξ η : Ordinal.{0}} (h : ξ ≤ η) (c : boundedP_final.coalg.carrier) :
    f (F := FShift) h (embC η c) = embC ξ c := by
  dsimp only [embC]
  rw [f_inclChain, f_obs]

theorem embC_injective {ξ : Ordinal.{0}} (hκξ : kappaOrd ≤ ξ) : Function.Injective (embC ξ) := by
  intro c₁ c₂ h
  have h0 : embC kappaOrd c₁ = embC kappaOrd c₂ := by
    rw [← f_embC hκξ c₁, ← f_embC hκξ c₂, h]
  exact obs_boundedP_final_kappaOrd_injective (inclChain_injective kappaOrd h0)

theorem succEquiv_embC (ξ : Ordinal.{0}) (c : boundedP_final.coalg.carrier) :
    succEquiv FShift ξ (embC (Order.succ ξ) c) =
      Sum.inl (boundedP.map (embC ξ) (boundedP_final.coalg.str c)) := by
  dsimp only [embC]
  rw [succEquiv_inclChain, obs_succ, ← boundedP.map_comp_apply]
  rfl

theorem card_range_embC_lt_hCard (ξ : Ordinal.{0}) :
    Cardinal.mk (Set.range (embC ξ)) < Cardinal.lift.{1, 0} hCard :=
  lt_of_le_of_lt Cardinal.mk_range_le card_boundedP_final_lt_hCard

private theorem add_succ_eq_succ_add (a β : Ordinal.{0}) :
    a + Order.succ β = Order.succ (a + β) := by
  rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc]

private theorem add_isSuccLimit_of_right (a : Ordinal.{0}) {β : Ordinal.{0}}
    (hβ : Order.IsSuccLimit β) : Order.IsSuccLimit (a + β) := by
  refine ⟨?_, ?_⟩
  · intro hmin
    have hpos : (0 : Ordinal.{0}) < a + β := lt_of_lt_of_le hβ.bot_lt le_add_self
    exact not_lt_of_ge (hmin bot_le) hpos
  · intro b hcov
    by_cases hba : b < a
    · have hlt : a < a + β := by
        simpa using (add_lt_add_iff_left a).2 hβ.bot_lt
      exact hcov.2 hba hlt
    · have hab : a ≤ b := not_lt.1 hba
      have hsub_lt : b - a < β := by
        have heq : a + (b - a) = b := Ordinal.add_sub_cancel_of_le hab
        exact (add_lt_add_iff_left a).1 (heq.symm ▸ hcov.lt)
      have hs_lt : Order.succ b < a + β := by
        have heq : a + Order.succ (b - a) = Order.succ b := by
          rw [add_succ_eq_succ_add, Ordinal.add_sub_cancel_of_le hab]
        rw [← heq]
        exact (add_lt_add_iff_left a).2 (hβ.succ_lt hsub_lt)
      exact hcov.2 (Order.lt_succ b) hs_lt

/-- **Lemma 3.2 (Moving Small-Image Lemma)**:
for every ordinal `β`, `f_{κ + β}^{κ + ω + β}[A_{κ + ω + β}] ⊆ C_{κ + β}`. -/
theorem moving_small_image :
    ∀ (β : Ordinal.{0}) (x : A FShift (kappaOrd + (Ordinal.omega0 + β))),
      ∃ c : boundedP_final.coalg.carrier,
        f (F := FShift) (add_le_add_right (le_add_self : β ≤ Ordinal.omega0 + β) kappaOrd) x =
          embC (kappaOrd + β) c := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β IH =>
    intro x
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
    · -- Base `β = 0`: push `x` through `retractChain (kappaOrd + ω)` to get `c : Ω_G`.
      have heq0 : kappaOrd + (0 : Ordinal.{0}) = kappaOrd := add_zero kappaOrd
      have heqω : kappaOrd + (Ordinal.omega0 + (0 : Ordinal.{0})) = kappaOrd + Ordinal.omega0 := by
        rw [add_zero]
      let x' : A FShift (kappaOrd + Ordinal.omega0) := cast (congrArg (A FShift) heqω) x
      let c : boundedP_final.coalg.carrier := retractChain (kappaOrd + Ordinal.omega0) x'
      refine ⟨c, ?_⟩
      have hproj_eq :
          cast (congrArg (A FShift) heq0)
            (f (F := FShift) (add_le_add_right (le_add_self : (0 : Ordinal.{0}) ≤ Ordinal.omega0 + 0) kappaOrd) x) =
            f (F := FShift) (le_self_add : kappaOrd ≤ kappaOrd + Ordinal.omega0) x' :=
        cast_f_eq heq0 heqω _ _ x
      have hret : retractChain kappaOrd (f (F := FShift) (le_self_add : kappaOrd ≤ kappaOrd + Ordinal.omega0) x') =
          obs boundedP_final.coalg kappaOrd c := by
        rw [← f_retractChain]
        exact (obs_finalOfStabilizesAt boundedP_stabilizesAt_kappaOrd_add_omega le_self_add c).symm
      have hκ : f (F := FShift) (le_self_add : kappaOrd ≤ kappaOrd + Ordinal.omega0) x' = embC kappaOrd c := by
        rw [← inclChain_retractChain_kappaOrd (f (F := FShift) le_self_add x'), hret]
        rfl
      have hcast_emb : cast (congrArg (A FShift) heq0) (embC (kappaOrd + 0) c) = embC kappaOrd c := by
        have haux : ∀ (o : Ordinal.{0}) (ho : o = kappaOrd),
            cast (congrArg (A FShift) ho) (embC o c) = embC kappaOrd c := by
          rintro o rfl; rfl
        exact haux (kappaOrd + 0) heq0
      have hboth : cast (congrArg (A FShift) heq0)
          (f (F := FShift) (add_le_add_right (le_add_self : (0 : Ordinal.{0}) ≤ Ordinal.omega0 + 0) kappaOrd) x) =
          cast (congrArg (A FShift) heq0) (embC (kappaOrd + 0) c) :=
        hproj_eq.trans (hκ.trans hcast_emb.symm)
      have := congrArg (cast (congrArg (A FShift) heq0.symm)) hboth
      simpa using this
    · -- Successor `β = Order.succ γ`: image of `f_γ` lies in `Set.range (embC (κ + γ))` of size `< h`,
      -- so all `KShift` elements collapse to `∅`, and all `boundedP` elements lift via `lambekEquiv`.
      have heq_lo : kappaOrd + Order.succ γ = Order.succ (kappaOrd + γ) := add_succ_eq_succ_add kappaOrd γ
      have heq_hi : kappaOrd + (Ordinal.omega0 + Order.succ γ) =
          Order.succ (kappaOrd + (Ordinal.omega0 + γ)) := by
        rw [add_succ_eq_succ_add Ordinal.omega0 γ, add_succ_eq_succ_add]
      let x' : A FShift (Order.succ (kappaOrd + (Ordinal.omega0 + γ))) :=
        cast (congrArg (A FShift) heq_hi) x
      let fγ : A FShift (kappaOrd + (Ordinal.omega0 + γ)) → A FShift (kappaOrd + γ) :=
        f (F := FShift) (add_le_add_right (le_add_self : γ ≤ Ordinal.omega0 + γ) kappaOrd)
      have hfγ_range : Set.range fγ ⊆ Set.range (embC (kappaOrd + γ)) := by
        rintro _ ⟨z, rfl⟩
        obtain ⟨c, hc⟩ := IH γ (Order.lt_succ γ) z
        exact ⟨c, hc.symm⟩
      have hcard_fγ : Cardinal.mk (Set.range fγ) < Cardinal.lift.{1, 0} hCard :=
        lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hfγ_range) (card_range_embC_lt_hCard (kappaOrd + γ))
      have hStep_val : ∃ c : boundedP_final.coalg.carrier,
          f (F := FShift) (Order.succ_le_succ (add_le_add_right (le_add_self : γ ≤ Ordinal.omega0 + γ) kappaOrd)) x' =
            embC (Order.succ (kappaOrd + γ)) c := by
        rcases hu : succEquiv FShift (kappaOrd + (Ordinal.omega0 + γ)) x' with s | q
        · let S_im : Set (A FShift (kappaOrd + γ)) := fγ '' s.1
          let S_C : Set boundedP_final.coalg.carrier := embC (kappaOrd + γ) ⁻¹' S_im
          have hS_C_lt : Cardinal.mk S_C < Cardinal.lift.{1, 0} kappa := by
            have hinj : Function.Injective (fun z : ↥S_C => (⟨embC (kappaOrd + γ) z.1, z.2⟩ : ↥S_im)) :=
              fun z₁ z₂ h => Subtype.ext (embC_injective le_self_add (congrArg Subtype.val h))
            exact lt_of_le_of_lt ((Cardinal.mk_le_of_injective hinj).trans Cardinal.mk_image_le) s.2
          let sC : boundedP.obj boundedP_final.coalg.carrier := ⟨S_C, hS_C_lt⟩
          let c : boundedP_final.coalg.carrier := (lambekEquiv boundedP_final).symm sC
          refine ⟨c, ?_⟩
          apply (succEquiv FShift (kappaOrd + γ)).injective
          rw [succEquiv_f_succ, hu, FShift_map_inl, succEquiv_embC]
          have hstr : boundedP_final.coalg.str c = sC := (lambekEquiv boundedP_final).apply_symm_apply sC
          rw [hstr]
          apply congrArg Sum.inl
          apply Subtype.ext
          change S_im = embC (kappaOrd + γ) '' S_C
          ext y
          simp only [S_C, Set.mem_image, Set.mem_preimage]
          constructor
          · intro hy
            rcases hy with ⟨z, hz, rfl⟩
            obtain ⟨cz, hcz⟩ := IH γ (Order.lt_succ γ) z
            exact ⟨cz, ⟨z, hz, hcz⟩, hcz.symm⟩
          · rintro ⟨cz, hcz, rfl⟩
            exact hcz
        · refine Quotient.inductionOn q (fun A hq => ?_) hu
          have hnot : ¬ GoodTail fγ A := by
            rintro ⟨N, hN⟩
            have hle : Cardinal.mk (fγ '' A.1 N) ≤ Cardinal.mk (Set.range fγ) :=
              Cardinal.mk_le_mk_of_subset (Set.image_subset_range fγ (A.1 N))
            rw [hN N le_rfl] at hle
            exact not_lt_of_ge hle hcard_fγ
          let c₀ : boundedP_final.coalg.carrier :=
            (lambekEquiv boundedP_final).symm (boundedP_empty boundedP_final.coalg.carrier)
          refine ⟨c₀, ?_⟩
          apply (succEquiv FShift (kappaOrd + γ)).injective
          rw [succEquiv_f_succ (add_le_add_right (le_add_self : γ ≤ Ordinal.omega0 + γ) kappaOrd),
              hq, FShift_map_inr_of_not_good fγ A hnot, succEquiv_embC]
          have hstr : boundedP_final.coalg.str c₀ = boundedP_empty boundedP_final.coalg.carrier :=
            (lambekEquiv boundedP_final).apply_symm_apply _
          rw [hstr, boundedP_map_empty]
      obtain ⟨c, hc⟩ := hStep_val
      refine ⟨c, ?_⟩
      have hcast_eq := cast_f_eq heq_lo heq_hi
        (add_le_add_right (le_add_self : Order.succ γ ≤ Ordinal.omega0 + Order.succ γ) kappaOrd)
        (Order.succ_le_succ (add_le_add_right (le_add_self : γ ≤ Ordinal.omega0 + γ) kappaOrd)) x
      have hcast_emb : cast (congrArg (A FShift) heq_lo) (embC (kappaOrd + Order.succ γ) c) =
          embC (Order.succ (kappaOrd + γ)) c := by
        have haux : ∀ (o : Ordinal.{0}) (ho : o = Order.succ (kappaOrd + γ)),
            cast (congrArg (A FShift) ho) (embC o c) = embC (Order.succ (kappaOrd + γ)) c := by
          rintro o rfl; rfl
        exact haux (kappaOrd + Order.succ γ) heq_lo
      have hboth : cast (congrArg (A FShift) heq_lo)
          (f (F := FShift) (add_le_add_right (le_add_self : Order.succ γ ≤ Ordinal.omega0 + Order.succ γ) kappaOrd) x) =
          cast (congrArg (A FShift) heq_lo) (embC (kappaOrd + Order.succ γ) c) :=
        hcast_eq.trans (hc.trans hcast_emb.symm)
      have := congrArg (cast (congrArg (A FShift) heq_lo.symm)) hboth
      simpa using this
    · -- Limit `β`: all projections to `κ + γ` (`γ < β`) land in `embC (κ + γ)` for the SAME `c₀`!
      have hlim_κβ : Order.IsSuccLimit (kappaOrd + β) := add_isSuccLimit_of_right kappaOrd hlim
      have h0β : (0 : Ordinal.{0}) < β := hlim.bot_lt
      have hle_0 : kappaOrd + (Ordinal.omega0 + 0) ≤ kappaOrd + (Ordinal.omega0 + β) :=
        add_le_add_right (add_le_add_right h0β.le Ordinal.omega0) kappaOrd
      obtain ⟨c₀, hc₀⟩ := IH 0 h0β (f (F := FShift) hle_0 x)
      refine ⟨c₀, ?_⟩
      apply (limitEquiv FShift hlim_κβ).injective
      apply Subtype.ext
      funext i
      rw [limitEquiv_proj, limitEquiv_proj, f_embC]
      -- Find `γ < β` with `i.toOrd.1 ≤ kappaOrd + γ`.
      have hex_γ : ∃ γ < β, i.toOrd.1 ≤ kappaOrd + γ := by
        by_cases hia : i.toOrd.1 < kappaOrd
        · exact ⟨0, h0β, by simpa using hia.le⟩
        · have hai : kappaOrd ≤ i.toOrd.1 := not_lt.1 hia
          refine ⟨i.toOrd.1 - kappaOrd, ?_, (Ordinal.add_sub_cancel_of_le hai).ge⟩
          have heq : kappaOrd + (i.toOrd.1 - kappaOrd) = i.toOrd.1 := Ordinal.add_sub_cancel_of_le hai
          exact (add_lt_add_iff_left kappaOrd).1 (heq.symm ▸ i.toOrd.2)
      obtain ⟨γ, hγ_lt, hi_le⟩ := hex_γ
      have hγ_le_top : kappaOrd + (Ordinal.omega0 + γ) ≤ kappaOrd + (Ordinal.omega0 + β) :=
        add_le_add_right (add_le_add_right hγ_lt.le Ordinal.omega0) kappaOrd
      obtain ⟨cγ, hcγ⟩ := IH γ hγ_lt (f (F := FShift) hγ_le_top x)
      -- Show `cγ = c₀` by projecting both to `kappaOrd + 0`.
      have h0γ : kappaOrd + (0 : Ordinal.{0}) ≤ kappaOrd + γ :=
        add_le_add_right bot_le kappaOrd
      have hc_eq : cγ = c₀ := by
        apply embC_injective (by simp : kappaOrd ≤ kappaOrd + (0 : Ordinal.{0}))
        rw [← f_embC h0γ cγ, ← hcγ, ← f_comp, ← f_comp, ← hc₀, ← f_comp]
      subst hc_eq
      calc f (F := FShift) i.toOrd.2.le
            (f (F := FShift) (add_le_add_right (le_add_self : β ≤ Ordinal.omega0 + β) kappaOrd) x)
          = f (F := FShift) hi_le
              (f (F := FShift) (add_le_add_right (le_add_self : γ ≤ Ordinal.omega0 + γ) kappaOrd)
                (f (F := FShift) hγ_le_top x)) := by
            rw [← f_comp, ← f_comp, ← f_comp]
        _ = f (F := FShift) hi_le (embC (kappaOrd + γ) cγ) := by rw [hcγ]
        _ = embC i.toOrd.1 cγ := f_embC hi_le cγ

theorem moving_small_image_eq (β : Ordinal.{0}) :
    Set.range (f (F := FShift) (add_le_add_right (le_add_self : β ≤ Ordinal.omega0 + β) kappaOrd)) =
      Set.range (embC (kappaOrd + β)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := moving_small_image β x
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨embC (kappaOrd + (Ordinal.omega0 + β)) c, f_embC _ c⟩

/-- The key ordinal absorption identity `ω + ω * ω = ω * ω`. -/
theorem omega_add_omega_mul_omega :
    Ordinal.omega0 + Ordinal.omega0 * Ordinal.omega0 = Ordinal.omega0 * Ordinal.omega0 := by
  calc Ordinal.omega0 + Ordinal.omega0 * Ordinal.omega0
      = Ordinal.omega0 * 1 + Ordinal.omega0 * Ordinal.omega0 := by rw [mul_one]
    _ = Ordinal.omega0 * (1 + Ordinal.omega0) := (mul_add _ _ _).symm
    _ = Ordinal.omega0 * Ordinal.omega0 := by rw [Ordinal.one_add_omega0]

/-- At stage `topOrd := kappaOrd + ω * ω`, `embC topOrd : Ω_G → A FShift topOrd` is BIJECTIVE! -/
abbrev topOrd : Ordinal.{0} := kappaOrd + Ordinal.omega0 * Ordinal.omega0

theorem embC_top_bijective : Function.Bijective (embC topOrd) := by
  refine ⟨embC_injective le_self_add, fun x => ?_⟩
  have heq : kappaOrd + (Ordinal.omega0 + Ordinal.omega0 * Ordinal.omega0) = topOrd := by
    rw [omega_add_omega_mul_omega]
  obtain ⟨c, hc⟩ := moving_small_image (Ordinal.omega0 * Ordinal.omega0) (cast (congrArg (A FShift) heq.symm) x)
  refine ⟨c, ?_⟩
  have hid := cast_f_eq rfl heq
    (add_le_add_right (le_add_self : Ordinal.omega0 * Ordinal.omega0 ≤
      Ordinal.omega0 + Ordinal.omega0 * Ordinal.omega0) kappaOrd)
    le_rfl (cast (congrArg (A FShift) heq.symm) x)
  have hcast_inv : cast (congrArg (A FShift) heq) (cast (congrArg (A FShift) heq.symm) x) = x := by
    simp
  rw [hcast_inv, f_id] at hid
  exact (hid.symm.trans hc).symm

/-- `F_shift` stabilizes at `kappaOrd + ω * ω`! -/
theorem FShift_stabilizesAt_top : StabilizesAt FShift topOrd := by
  have hcard_top : Cardinal.mk (A FShift topOrd) < Cardinal.lift.{1, 0} hCard := by
    rw [← Cardinal.mk_congr (Equiv.ofBijective _ embC_top_bijective)]
    exact card_boundedP_final_lt_hCard
  have hbij_incl : Function.Bijective (inclG (A FShift topOrd)) := inclG_bijective_of_card_lt hcard_top
  have hbij_comp : Function.Bijective (embC (Order.succ topOrd)) := by
    have heq : succEquiv FShift topOrd ∘ embC (Order.succ topOrd) =
        inclG (A FShift topOrd) ∘ boundedP.map (embC topOrd) ∘ lambekEquiv boundedP_final := by
      funext c
      exact succEquiv_embC topOrd c
    have hcomp : Function.Bijective (succEquiv FShift topOrd ∘ embC (Order.succ topOrd)) := by
      rw [heq]
      exact hbij_incl.comp ((boundedP.map_bijective embC_top_bijective).comp (lambekEquiv boundedP_final).bijective)
    have hinv : embC (Order.succ topOrd) =
        (succEquiv FShift topOrd).symm ∘ (succEquiv FShift topOrd ∘ embC (Order.succ topOrd)) := by
      funext c; simp
    rw [hinv]
    exact (succEquiv FShift topOrd).symm.bijective.comp hcomp
  have hcomm : f (F := FShift) (Order.le_succ topOrd) ∘ embC (Order.succ topOrd) = embC topOrd :=
    funext fun c => f_embC (Order.le_succ topOrd) c
  let eNext := Equiv.ofBijective _ hbij_comp
  have hf_eq : f (F := FShift) (Order.le_succ topOrd) = embC topOrd ∘ eNext.symm := by
    funext y
    have := congrFun hcomm (eNext.symm y)
    dsimp only [Function.comp_def] at this ⊢
    have he : embC (Order.succ topOrd) (eNext.symm y) = y := eNext.apply_symm_apply y
    rwa [he] at this
  show Function.Bijective (f (F := FShift) (Order.le_succ topOrd))
  rw [hf_eq]
  exact embC_top_bijective.comp eNext.symm.bijective

/-- Final coalgebra `Ω_{F_shift}` carried by `A FShift (kappaOrd + ω * ω)`. -/
def FShift_final : FinalCoalgebra FShift :=
  finalCoalgebraOfStabilizesAt FShift_stabilizesAt_top

/-- The behavioral separation depth of `F_shift` is `μ_fin(F_shift) = κ` (`kappaOrd`). -/
theorem FShift_muFin : MuFinIs FShift FShift_final kappaOrd := by
  constructor
  · intro x y hEq
    have hobs_x : obs FShift_final.coalg kappaOrd x = f (F := FShift) (le_self_add : kappaOrd ≤ topOrd) x :=
      obs_finalOfStabilizesAt FShift_stabilizesAt_top le_self_add x
    have hobs_y : obs FShift_final.coalg kappaOrd y = f (F := FShift) (le_self_add : kappaOrd ≤ topOrd) y :=
      obs_finalOfStabilizesAt FShift_stabilizesAt_top le_self_add y
    rw [hobs_x, hobs_y] at hEq
    obtain ⟨c₁, hc₁⟩ := embC_top_bijective.2 x
    obtain ⟨c₂, hc₂⟩ := embC_top_bijective.2 y
    rw [← hc₁, ← hc₂, f_embC, f_embC] at hEq
    rw [← hc₁, ← hc₂]
    exact congrArg (embC topOrd) (embC_injective le_rfl hEq)
  · intro β hβ hinj
    let h_ord : CoalgebraHom ordTestCoalg boundedP_final.coalg :=
      boundedP_final.toFinal ordTestCoalg
    have hsβ : Order.succ β < kappaOrd := kappaOrd_isSuccLimit.succ_lt hβ
    let x₀ : ordTestCoalg.carrier := ULift.up (Ordinal.ToType.mk ⟨β, hβ⟩)
    let x₁ : ordTestCoalg.carrier := ULift.up (Ordinal.ToType.mk ⟨Order.succ β, hsβ⟩)
    let c₀ : boundedP_final.coalg.carrier := h_ord.toFun x₀
    let c₁ : boundedP_final.coalg.carrier := h_ord.toFun x₁
    let z₀ : FShift_final.coalg.carrier := embC topOrd c₀
    let z₁ : FShift_final.coalg.carrier := embC topOrd c₁
    have hobs_eq : obs FShift_final.coalg β z₀ = obs FShift_final.coalg β z₁ := by
      have hβ_le : β ≤ topOrd := hβ.le.trans le_self_add
      have h0 := obs_finalOfStabilizesAt FShift_stabilizesAt_top hβ_le z₀
      have h1 := obs_finalOfStabilizesAt FShift_stabilizesAt_top hβ_le z₁
      change obs (finalCoalgebraOfStabilizesAt FShift_stabilizesAt_top).coalg β z₀ =
        obs (finalCoalgebraOfStabilizesAt FShift_stabilizesAt_top).coalg β z₁
      rw [h0, h1]
      dsimp only [z₀, z₁]
      rw [f_embC, f_embC]
      dsimp only [embC, c₀, c₁]
      rw [obs_hom h_ord β x₀, obs_hom h_ord β x₁]
      congr 1
      rw [ordTestCoalg_obs_eq_iff]
      simp [x₀, x₁]
    have hc_eq : c₀ = c₁ := embC_top_bijective.1 (hinj hobs_eq)
    have hobs_s : obs ordTestCoalg (Order.succ β) x₀ = obs ordTestCoalg (Order.succ β) x₁ := by
      rw [← obs_hom h_ord (Order.succ β) x₀, ← obs_hom h_ord (Order.succ β) x₁]
      exact congrArg (obs boundedP_final.coalg (Order.succ β)) hc_eq
    have hmin := (ordTestCoalg_obs_eq_iff (Order.succ β) x₀ x₁).1 hobs_s
    have h0 : min x₀.down.toOrd.1 (Order.succ β) = β := by simp [x₀]
    have h1 : min x₁.down.toOrd.1 (Order.succ β) = Order.succ β := by simp [x₁]
    rw [h0, h1] at hmin
    exact (Order.lt_succ β).ne hmin

end MovingSmallImage

end ZfcAkpCounterexample.Shift
