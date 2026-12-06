import ZfcAkpCounterexample.Shift.Image

/-!
# Block Cardinality Regeneration, Cofinal Non-Injectivity, and Exact Invariants

Formalizes Sections 4.2 and 4.3 of the accompanying note
*An Accessible Set Functor Converging in `κ + ω²` Steps in `ZFC`*:
1. `blockOrd j := kappaOrd + ω * j` (`λ_j = κ + ω · j`), cofinality `exists_blockOrd_gt` below `κ + ω²`.
2. **Lemma 4.3 (Block Cardinality Regeneration)** (`card_stage_FShift_block_ge_hCard`):
   for every `j : ℕ`, `lift hCard ≤ #(A FShift (blockOrd j))`, via the upper-triangular padded
   array `(E_{m, k}(H))_{k : ℕ}`.
3. **Lemma 4.4 (Cofinal Non-Injectivity)** (`not_injective_step_block`):
   for every `j : ℕ`, `f_{λ_{j+1}}^{λ_{j+1} + 1}` is not injective, proved directly from Lemma 3.2
   (`moving_small_image` at `β = ω · j + m`) via `f_{λ+m}^{λ'}[E_k] ⊆ f_{λ+m}^{λ'+m}[A_{λ'+m}] = C_{λ+m}`.
4. **Monicity Persistence** (`FShift_step_injective_upward`):
   since `FShift` preserves all injections, injectivity of `f_ξ^{ξ+1}` propagates to all larger stages.
5. **Exact invariants**:
   - `FShift_monIs : MonIs FShift topOrd`
   - `FShift_stabilizes : Stabilizes FShift topOrd`
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump
open ZfcAkpCounterexample.Base

namespace ZfcAkpCounterexample.Shift

/-- The `j`-th `ω`-block stage `kappaOrd + ω * j`. -/
abbrev blockOrd (j : ℕ) : Ordinal.{0} :=
  kappaOrd + Ordinal.omega0 * (j : Ordinal.{0})

theorem blockOrd_zero : blockOrd 0 = kappaOrd := by
  simp [blockOrd]

theorem blockOrd_succ (j : ℕ) : blockOrd (j + 1) = blockOrd j + Ordinal.omega0 := by
  dsimp only [blockOrd]
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]

theorem blockOrd_succ_eq_omega_add (j : ℕ) :
    blockOrd (j + 1) = kappaOrd + (Ordinal.omega0 + Ordinal.omega0 * (j : Ordinal.{0})) := by
  dsimp only [blockOrd]
  congr 1
  calc Ordinal.omega0 * ((j + 1 : ℕ) : Ordinal.{0})
      = Ordinal.omega0 * ((1 + j : ℕ) : Ordinal.{0}) := by rw [Nat.add_comm]
    _ = Ordinal.omega0 * (1 + (j : Ordinal.{0})) := by rw [Nat.cast_add, Nat.cast_one]
    _ = Ordinal.omega0 * 1 + Ordinal.omega0 * (j : Ordinal.{0}) := mul_add _ _ _
    _ = Ordinal.omega0 + Ordinal.omega0 * (j : Ordinal.{0}) := by rw [mul_one]

theorem blockOrd_isSuccLimit : ∀ j : ℕ, Order.IsSuccLimit (blockOrd j)
  | 0 => by rw [blockOrd_zero]; exact kappaOrd_isSuccLimit
  | j + 1 => by rw [blockOrd_succ]; exact add_omega_isSuccLimit (blockOrd j)

/-- Helper constructor for the `KShift` summand with opaque `FShift.obj` return type. -/
private def inrK (X : Type 1) (q : KShift X) : FShift.obj X := Sum.inr q

theorem blockOrd_lt_top (j : ℕ) : blockOrd j < topOrd := by
  dsimp only [blockOrd, topOrd]
  exact (add_lt_add_iff_left kappaOrd).2
    (mul_lt_mul_of_pos_left (Ordinal.lt_omega0.2 ⟨j, rfl⟩) Ordinal.omega0_pos)

theorem exists_blockOrd_gt {β : Ordinal.{0}} (hβ : β < topOrd) :
    ∃ j : ℕ, β < blockOrd (j + 1) := by
  by_cases hbk : β < kappaOrd
  · refine ⟨0, lt_of_lt_of_le hbk ?_⟩
    exact le_self_add
  · have hkb : kappaOrd ≤ β := not_lt.1 hbk
    set α : Ordinal.{0} := β - kappaOrd with hα_def
    have hα_lt : α < Ordinal.omega0 * Ordinal.omega0 := by
      have heq : kappaOrd + α = β := Ordinal.add_sub_cancel_of_le hkb
      exact (add_lt_add_iff_left kappaOrd).1 (heq.symm ▸ hβ)
    have hq_lt : α / Ordinal.omega0 < Ordinal.omega0 := by
      by_contra hge
      have h1 : Ordinal.omega0 * Ordinal.omega0 ≤ Ordinal.omega0 * (α / Ordinal.omega0) :=
        mul_le_mul' le_rfl (not_lt.1 hge)
      have h2 : Ordinal.omega0 * (α / Ordinal.omega0) ≤ α := Ordinal.mul_div_le α Ordinal.omega0
      exact not_lt_of_ge (h1.trans h2) hα_lt
    obtain ⟨j, hj⟩ := Ordinal.lt_omega0.1 hq_lt
    have hr_lt : α % Ordinal.omega0 < Ordinal.omega0 :=
      Ordinal.mod_lt α Ordinal.omega0_pos.ne'
    have hα_lt_j : α < Ordinal.omega0 * ((j + 1 : ℕ) : Ordinal.{0}) := by
      calc α = Ordinal.omega0 * (α / Ordinal.omega0) + α % Ordinal.omega0 :=
            (Ordinal.div_add_mod α Ordinal.omega0).symm
        _ = Ordinal.omega0 * (j : Ordinal.{0}) + α % Ordinal.omega0 := by rw [hj]
        _ < Ordinal.omega0 * (j : Ordinal.{0}) + Ordinal.omega0 :=
            (add_lt_add_iff_left _).2 hr_lt
        _ = Ordinal.omega0 * ((j + 1 : ℕ) : Ordinal.{0}) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine ⟨j, ?_⟩
    rw [← Ordinal.add_sub_cancel_of_le hkb]
    exact (add_lt_add_iff_left kappaOrd).2 hα_lt_j

private theorem cast_f_eq' {α₁ α₂ β₁ β₂ : Ordinal.{0}}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (h₁ : α₁ ≤ β₁) (h₂ : α₂ ≤ β₂) (x : A FShift β₁) :
    cast (congrArg (A FShift) hα) (f (F := FShift) h₁ x) =
      f (F := FShift) h₂ (cast (congrArg (A FShift) hβ) x) := by
  subst hα; subst hβ; rfl

section Regeneration

/-- One regeneration step: if `t` is a limit ordinal and `#(A FShift t) ≥ lift h`,
then `#(A FShift (t + ω)) ≥ lift h` via absolute-index-`k` padded sequences. -/
private theorem card_add_omega_ge_hCard {t : Ordinal.{0}} (ht : Order.IsSuccLimit t)
    (ht_card : Cardinal.lift.{1, 0} hCard ≤ Cardinal.mk (A FShift t)) :
    Cardinal.lift.{1, 0} hCard ≤ Cardinal.mk (A FShift (t + Ordinal.omega0)) := by
  have ht_lim : Order.IsSuccLimit (t + Ordinal.omega0) := add_omega_isSuccLimit t
  have hn_lt : ∀ m : ℕ, t + (m : Ordinal.{0}) < t + Ordinal.omega0 := fun m =>
    (add_lt_add_iff_left t).2 (Ordinal.lt_omega0.2 ⟨m, rfl⟩)
  -- Corollary 4.2(2): for any `m ≤ k`, `x ↦ f (t + m ≤ t + k) (wrap k x)` is injective on `A FShift t`.
  have hphi_inj : ∀ {m k : ℕ} (hmk : m ≤ k),
      Function.Injective (fun x : A FShift t =>
        f (F := FShift) (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k x)) :=
    fun hmk => proj_wrap_mid_injective ht hmk
  -- Given any `h`-sized subset `S ⊆ A FShift t`, construct its compatible thread `uThread S : A FShift (t + ω)`.
  let E (S : Set (A FShift t)) (m k : ℕ) : Set (A FShift (t + (m : Ordinal.{0}))) :=
    if hmk : m ≤ k then
      (fun x : A FShift t => f (F := FShift) (add_le_add_right (Nat.cast_le.2 hmk) t) (wrap k x)) '' S
    else
      (fun x : A FShift t => wrap m x) '' S
  have hE_card : ∀ (S : Set (A FShift t)) (hS : Cardinal.mk S = Cardinal.lift.{1, 0} hCard) (m k : ℕ),
      Cardinal.mk (E S m k) = Cardinal.lift.{1, 0} hCard := by
    intro S hS m k
    dsimp only [E]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceDIte]
      rw [Cardinal.mk_image_eq (hphi_inj hmk), hS]
    · simp only [hmk, ↓reduceDIte]
      rw [Cardinal.mk_image_eq (wrap_injective m), hS]
  let Eseq (S : Set (A FShift t)) (hS : Cardinal.mk S = Cardinal.lift.{1, 0} hCard) (m : ℕ) :
      HSeq (A FShift (t + (m : Ordinal.{0}))) :=
    ⟨E S m, hE_card S hS m⟩
  let uSucc (S : Set (A FShift t)) (hS : Cardinal.mk S = Cardinal.lift.{1, 0} hCard) (m : ℕ) :
      A FShift (Order.succ (t + (m : Ordinal.{0}))) :=
    (succEquiv FShift (t + (m : Ordinal.{0}))).symm
      (inrK (A FShift (t + (m : Ordinal.{0}))) (Quotient.mk (eqFinSetoid _) (Eseq S hS m)))
  have huSucc_compat : ∀ (S : Set (A FShift t)) (hS : Cardinal.mk S = Cardinal.lift.{1, 0} hCard)
      {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂),
      f (F := FShift) (Order.succ_le_succ (add_le_add_right (Nat.cast_le.2 hm) t)) (uSucc S hS m₂) =
        uSucc S hS m₁ := by
    intro S hS m₁ m₂ hm
    let g := f (F := FShift) (add_le_add_right (Nat.cast_le.2 hm) t)
    have himg_eq : ∀ k : ℕ, m₂ ≤ k → g '' (Eseq S hS m₂).1 k = (Eseq S hS m₁).1 k := by
      intro k hk
      have hk₁ : m₁ ≤ k := hm.trans hk
      change g '' E S m₂ k = E S m₁ k
      dsimp only [E]
      simp only [hk, hk₁, ↓reduceDIte]
      rw [← Set.image_comp]
      congr 1
      funext x
      exact (f_comp (add_le_add_right (Nat.cast_le.2 hm) t)
        (add_le_add_right (Nat.cast_le.2 hk) t) (wrap k x)).symm
    have hgood : GoodTail g (Eseq S hS m₂) := by
      refine ⟨m₂, fun k hk => ?_⟩
      rw [himg_eq k hk]
      exact (Eseq S hS m₁).2 k
    apply (succEquiv FShift (t + (m₁ : Ordinal.{0}))).injective
    rw [succEquiv_f_succ (add_le_add_right (Nat.cast_le.2 hm) t)]
    dsimp only [uSucc]
    rw [(succEquiv FShift (t + (m₂ : Ordinal.{0}))).apply_symm_apply,
        (succEquiv FShift (t + (m₁ : Ordinal.{0}))).apply_symm_apply]
    change FShift.map g (Sum.inr (Quotient.mk (eqFinSetoid _) (Eseq S hS m₂))) =
      Sum.inr (Quotient.mk (eqFinSetoid _) (Eseq S hS m₁))
    rw [FShift_map_inr_of_good g (Eseq S hS m₂) hgood]
    congr 1
    apply Quotient.sound
    refine ⟨max m₂ (Classical.choose hgood), fun k hk => ?_⟩
    rw [repairSeq_eq_of_ge g (Eseq S hS m₂) hgood ((le_max_right _ _).trans hk)]
    exact himg_eq k ((le_max_left _ _).trans hk)
  let uThread (S : Set (A FShift t)) (hS : Cardinal.mk S = Cardinal.lift.{1, 0} hCard) :
      A FShift (t + Ordinal.omega0) :=
    (limitEquiv FShift ht_lim).symm
      ⟨fun i =>
        let m := Classical.choose (exists_nat_le_of_lt_add_omega i.toOrd.2)
        have hm : i.toOrd.1 ≤ Order.succ (t + (m : Ordinal.{0})) :=
          (Classical.choose_spec (exists_nat_le_of_lt_add_omega i.toOrd.2)).trans (Order.le_succ _)
        f (F := FShift) hm (uSucc S hS m),
       fun i j hij => by
        dsimp only
        let mi := Classical.choose (exists_nat_le_of_lt_add_omega i.toOrd.2)
        let mj := Classical.choose (exists_nat_le_of_lt_add_omega j.toOrd.2)
        have hmi : i.toOrd.1 ≤ Order.succ (t + (mi : Ordinal.{0})) :=
          (Classical.choose_spec (exists_nat_le_of_lt_add_omega i.toOrd.2)).trans (Order.le_succ _)
        have hmj : j.toOrd.1 ≤ Order.succ (t + (mj : Ordinal.{0})) :=
          (Classical.choose_spec (exists_nat_le_of_lt_add_omega j.toOrd.2)).trans (Order.le_succ _)
        let k := max mi mj
        change f (F := FShift) hij (f (F := FShift) hmj (uSucc S hS mj)) =
          f (F := FShift) hmi (uSucc S hS mi)
        rw [← huSucc_compat S hS (le_max_left mi mj), ← huSucc_compat S hS (le_max_right mi mj)]
        rw [← f_comp hmj, ← f_comp hij, ← f_comp hmi]⟩
  have huThread_proj0 : ∀ (S : Set (A FShift t)) (hS : Cardinal.mk S = Cardinal.lift.{1, 0} hCard),
      f (F := FShift) (ht_lim.succ_lt (hn_lt 0)).le (uThread S hS) = uSucc S hS 0 := by
    intro S hS
    let i₀ : (t + Ordinal.omega0).ToType :=
      Ordinal.ToType.mk ⟨Order.succ (t + ((0 : ℕ) : Ordinal.{0})), ht_lim.succ_lt (hn_lt 0)⟩
    have hi₀ : i₀.toOrd.1 = Order.succ (t + ((0 : ℕ) : Ordinal.{0})) := by simp [i₀]
    have hp := limitEquiv_proj FShift ht_lim i₀ (uThread S hS)
    dsimp only [uThread] at hp
    rw [(limitEquiv FShift ht_lim).apply_symm_apply] at hp
    let m := Classical.choose (exists_nat_le_of_lt_add_omega i₀.toOrd.2)
    have hm : i₀.toOrd.1 ≤ Order.succ (t + (m : Ordinal.{0})) :=
      (Classical.choose_spec (exists_nat_le_of_lt_add_omega i₀.toOrd.2)).trans (Order.le_succ _)
    have haux : ∀ (o : Ordinal.{0}) (ho : o < t + Ordinal.omega0)
        (heq : o = Order.succ (t + ((0 : ℕ) : Ordinal.{0})))
        (hle : o ≤ Order.succ (t + (m : Ordinal.{0}))),
        f (F := FShift) hle (uSucc S hS m) = f (F := FShift) ho.le (uThread S hS) →
        f (F := FShift) (ht_lim.succ_lt (hn_lt 0)).le (uThread S hS) = uSucc S hS 0 := by
      rintro o ho rfl hle heq
      rw [← heq]
      exact huSucc_compat S hS (Nat.zero_le m)
    exact haux i₀.toOrd.1 i₀.toOrd.2 hi₀ hm hp
  have huThread_inj : ∀ {S₁ S₂ : Set (A FShift t)}
      (h₁ : Cardinal.mk S₁ = Cardinal.lift.{1, 0} hCard)
      (h₂ : Cardinal.mk S₂ = Cardinal.lift.{1, 0} hCard),
      uThread S₁ h₁ = uThread S₂ h₂ → S₁ = S₂ := by
    intro S₁ S₂ h₁ h₂ hEq
    have h0 : uSucc S₁ h₁ 0 = uSucc S₂ h₂ 0 := by
      rw [← huThread_proj0 S₁ h₁, ← huThread_proj0 S₂ h₂, hEq]
    have hq : Quotient.mk (eqFinSetoid _) (Eseq S₁ h₁ 0) =
        Quotient.mk (eqFinSetoid _) (Eseq S₂ h₂ 0) :=
      Sum.inr.inj ((succEquiv FShift (t + ((0 : ℕ) : Ordinal.{0}))).symm.injective h0)
    rcases Quotient.exact hq with ⟨N, hN⟩
    have hN0 := hN N le_rfl
    change E S₁ 0 N = E S₂ 0 N at hN0
    dsimp only [E] at hN0
    simp only [Nat.zero_le N, ↓reduceDIte] at hN0
    exact Set.image_injective.2 (hphi_inj (Nat.zero_le N)) hN0
  -- Build `hCard` distinct `hCard`-sized subsets `H a := Set.range e₀ \ {e₀ a}` of `A FShift t`.
  have hle_type : Cardinal.mk (ULift.{1, 0} hCard.ord.ToType) ≤ Cardinal.mk (A FShift t) := by
    rwa [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e₀⟩ := (Cardinal.le_def _ _).1 hle_type
  let H (a : ULift.{1, 0} hCard.ord.ToType) : Set (A FShift t) := Set.range e₀ \ {e₀ a}
  have hH_card : ∀ a : ULift.{1, 0} hCard.ord.ToType, Cardinal.mk (H a) = Cardinal.lift.{1, 0} hCard := by
    intro a
    have hrange_card : Cardinal.mk (Set.range e₀) = Cardinal.lift.{1, 0} hCard := by
      rw [Cardinal.mk_range_eq e₀ e₀.injective, Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
    apply le_antisymm
    · exact (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans hrange_card.le
    · by_contra hlt
      have hH_lt : Cardinal.mk (H a) < Cardinal.lift.{1, 0} hCard := lt_of_not_ge hlt
      have hsub : Set.range e₀ ⊆ H a ∪ {e₀ a} := by
        intro y hy
        by_cases hya : y = e₀ a
        · exact Or.inr hya
        · exact Or.inl ⟨hy, hya⟩
      have h1 : Cardinal.lift.{1, 0} hCard ≤ Cardinal.mk (H a) + 1 := by
        calc Cardinal.lift.{1, 0} hCard
            = Cardinal.mk (Set.range e₀) := hrange_card.symm
          _ ≤ Cardinal.mk (H a ∪ {e₀ a} : Set (A FShift t)) := Cardinal.mk_le_mk_of_subset hsub
          _ ≤ Cardinal.mk (H a) + Cardinal.mk ({e₀ a} : Set (A FShift t)) := Cardinal.mk_union_le _ _
          _ = Cardinal.mk (H a) + 1 := by rw [Cardinal.mk_singleton]
      have h2 : Cardinal.mk (H a) + 1 < Cardinal.lift.{1, 0} hCard :=
        Cardinal.add_lt_of_lt (Cardinal.aleph0_le_lift.2 aleph0_lt_hCard.le) hH_lt
          (lt_trans Cardinal.one_lt_aleph0 (Cardinal.aleph0_lt_lift.2 aleph0_lt_hCard))
      exact not_lt_of_ge h1 h2
  have hinj_total : Function.Injective (fun a : ULift.{1, 0} hCard.ord.ToType => uThread (H a) (hH_card a)) := by
    intro a b hEq
    have hHab : H a = H b := huThread_inj (hH_card a) (hH_card b) hEq
    by_contra hab
    have hmem : e₀ a ∈ H b := ⟨⟨a, rfl⟩, fun h => hab (e₀.injective h)⟩
    rw [← hHab] at hmem
    exact hmem.2 rfl
  calc Cardinal.lift.{1, 0} hCard
      = Cardinal.mk (ULift.{1, 0} hCard.ord.ToType) := by
        rw [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
    _ ≤ Cardinal.mk (A FShift (t + Ordinal.omega0)) := Cardinal.mk_le_of_injective hinj_total

/-- **Regeneration Lemma**: for every `j : ℕ`, `lift hCard ≤ #(A FShift (kappaOrd + ω * j))`. -/
theorem card_stage_FShift_block_ge_hCard :
    ∀ j : ℕ, Cardinal.lift.{1, 0} hCard ≤ Cardinal.mk (A FShift (blockOrd j))
  | 0 => by
      rw [blockOrd_zero]
      exact hCard_le_card_stage_FShift_kappaOrd
  | j + 1 => by
      rw [blockOrd_succ j]
      exact card_add_omega_ge_hCard (blockOrd_isSuccLimit j) (card_stage_FShift_block_ge_hCard j)

end Regeneration

section CofinalNonMonicity

private theorem blockOrd_succ_add_eq (j m : ℕ) :
    blockOrd (j + 1) + (m : Ordinal.{0}) =
      kappaOrd + (Ordinal.omega0 + (Ordinal.omega0 * (j : Ordinal.{0}) + (m : Ordinal.{0}))) := by
  rw [blockOrd_succ_eq_omega_add j, add_assoc, add_assoc]

private theorem blockOrd_add_eq (j m : ℕ) :
    blockOrd j + (m : Ordinal.{0}) =
      kappaOrd + (Ordinal.omega0 * (j : Ordinal.{0}) + (m : Ordinal.{0})) := by
  dsimp only [blockOrd]
  rw [add_assoc]

/-- **Lemma 4.4 (Cofinal Non-Injectivity)**: for every `j : ℕ`,
`f_{λ_{j+1}}^{λ_{j+1} + 1}` is not injective. -/
theorem not_injective_step_block (j : ℕ) :
    ¬ Function.Injective (f (F := FShift) (Order.le_succ (blockOrd (j + 1)))) := by
  set t : Ordinal.{0} := blockOrd j with ht_def
  set s : Ordinal.{0} := blockOrd (j + 1) with hs_def
  have hs_eq : s = t + Ordinal.omega0 := blockOrd_succ j
  have hs_lim : Order.IsSuccLimit s := blockOrd_isSuccLimit (j + 1)
  -- Pick an `h`-sized subset `S₀ ⊆ A FShift s` via Lemma 4.3 (`card_stage_FShift_block_ge_hCard`).
  have hle_s : Cardinal.mk (ULift.{1, 0} hCard.ord.ToType) ≤ Cardinal.mk (A FShift s) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
    exact card_stage_FShift_block_ge_hCard (j + 1)
  obtain ⟨e₀⟩ := (Cardinal.le_def _ _).1 hle_s
  let S₀ : Set (A FShift s) := Set.range e₀
  have hS₀_card : Cardinal.mk S₀ = Cardinal.lift.{1, 0} hCard := by
    rw [Cardinal.mk_range_eq e₀ e₀.injective, Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
  let E : HSeq (A FShift s) :=
    ⟨fun k => (fun x : A FShift s => f (F := FShift) (le_self_add : s ≤ s + (k : Ordinal.{0})) (wrap k x)) '' S₀,
     fun k => by rw [Cardinal.mk_image_eq (proj_wrap_injective hs_lim k), hS₀_card]⟩
  let v₁ : A FShift (Order.succ s) :=
    (succEquiv FShift s).symm (inrK (A FShift s) (Quotient.mk (eqFinSetoid (A FShift s)) E))
  let v₀ : A FShift (Order.succ s) :=
    (succEquiv FShift s).symm (inclG (A FShift s) (boundedP_empty (A FShift s)))
  have hv_ne : v₁ ≠ v₀ := by
    intro h
    have h1 := (succEquiv FShift s).symm.injective h
    exact Sum.inr_ne_inl h1
  -- Show `f (Order.le_succ s) v₁ = f (Order.le_succ s) v₀`.
  have hstep_eq : f (F := FShift) (Order.le_succ s) v₁ = f (F := FShift) (Order.le_succ s) v₀ := by
    apply (limitEquiv FShift hs_lim).injective
    apply Subtype.ext
    funext i
    rw [limitEquiv_proj, limitEquiv_proj]
    have hi_lt : i.toOrd.1 < t + Ordinal.omega0 := hs_eq ▸ i.toOrd.2
    obtain ⟨m, hm⟩ := exists_nat_le_of_lt_add_omega hi_lt
    have hm_lt : t + (m : Ordinal.{0}) < s := by
      rw [hs_eq]
      exact (add_lt_add_iff_left t).2 (Ordinal.lt_omega0.2 ⟨m, rfl⟩)
    have hsm_le : Order.succ (t + (m : Ordinal.{0})) ≤ s := (hs_lim.succ_lt hm_lt).le
    have hi_le_sm : i.toOrd.1 ≤ Order.succ (t + (m : Ordinal.{0})) := hm.trans (Order.le_succ _)
    rw [f_comp hi_le_sm hsm_le (f (F := FShift) (Order.le_succ s) v₁),
        f_comp hi_le_sm hsm_le (f (F := FShift) (Order.le_succ s) v₀)]
    congr 1
    apply (succEquiv FShift (t + (m : Ordinal.{0}))).injective
    rw [← f_comp hsm_le (Order.le_succ s) v₁, ← f_comp hsm_le (Order.le_succ s) v₀]
    have htr : hsm_le.trans (Order.le_succ s) = Order.succ_le_succ hm_lt.le := rfl
    rw [htr, succEquiv_f_succ hm_lt.le v₁, succEquiv_f_succ hm_lt.le v₀]
    dsimp only [v₁, v₀]
    rw [(succEquiv FShift s).apply_symm_apply, (succEquiv FShift s).apply_symm_apply]
    rw [inclG_natural, boundedP_map_empty]
    -- Show `¬ GoodTail (f hm_lt.le) E` directly via Lemma 3.2 at `β = ω · j + m`:
    -- for all `k ≥ m`, `f_{λ+m}^{λ'}[E_k] ⊆ f_{λ+m}^{λ'+m}[A_{λ'+m}] = C_{λ+m}` of size `< h`.
    have hnot : ¬ GoodTail (f (F := FShift) hm_lt.le) E := by
      rintro ⟨N, hN⟩
      let k := max N m
      have hmk : m ≤ k := le_max_right N m
      have hsub : f (F := FShift) hm_lt.le '' E.1 k ⊆ Set.range (embC (t + (m : Ordinal.{0}))) := by
        rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
        have htm_sm : t + (m : Ordinal.{0}) ≤ s + (m : Ordinal.{0}) :=
          hm_lt.le.trans le_self_add
        have hsm_sk : s + (m : Ordinal.{0}) ≤ s + (k : Ordinal.{0}) :=
          add_le_add_right (Nat.cast_le.2 hmk) s
        let β : Ordinal.{0} := Ordinal.omega0 * (j : Ordinal.{0}) + (m : Ordinal.{0})
        have hlo : t + (m : Ordinal.{0}) = kappaOrd + β := blockOrd_add_eq j m
        have hhi : s + (m : Ordinal.{0}) = kappaOrd + (Ordinal.omega0 + β) := blockOrd_succ_add_eq j m
        let z : A FShift (s + (m : Ordinal.{0})) := f (F := FShift) hsm_sk (wrap k x)
        obtain ⟨c, hc⟩ := moving_small_image β (cast (congrArg (A FShift) hhi) z)
        refine ⟨c, ?_⟩
        have hfactor :
            f (F := FShift) hm_lt.le
              (f (F := FShift) (le_self_add : s ≤ s + (k : Ordinal.{0})) (wrap k x)) =
              f (F := FShift) htm_sm z := by
          rw [← f_comp hm_lt.le le_self_add (wrap k x),
              ← f_comp htm_sm hsm_sk (wrap k x)]
        have hcf := cast_f_eq' hlo hhi htm_sm
          (add_le_add_right (le_add_self : β ≤ Ordinal.omega0 + β) kappaOrd) z
        have hcast_emb : cast (congrArg (A FShift) hlo) (embC (t + (m : Ordinal.{0})) c) =
            embC (kappaOrd + β) c := by
          have haux : ∀ (o : Ordinal.{0}) (ho : o = kappaOrd + β),
              cast (congrArg (A FShift) ho) (embC o c) = embC (kappaOrd + β) c := by
            rintro o rfl; rfl
          exact haux (t + (m : Ordinal.{0})) hlo
        have hboth : cast (congrArg (A FShift) hlo) (f (F := FShift) htm_sm z) =
            cast (congrArg (A FShift) hlo) (embC (t + (m : Ordinal.{0})) c) :=
          hcf.trans (hc.trans hcast_emb.symm)
        have hfinal : f (F := FShift) htm_sm z = embC (t + (m : Ordinal.{0})) c := by
          have := congrArg (cast (congrArg (A FShift) hlo.symm)) hboth
          simpa using this
        exact (hfactor.trans hfinal).symm
      have hle_card : Cardinal.mk (f (F := FShift) hm_lt.le '' E.1 k) < Cardinal.lift.{1, 0} hCard :=
        lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) (card_range_embC_lt_hCard (t + (m : Ordinal.{0})))
      rw [hN k (le_max_left N m)] at hle_card
      exact lt_irrefl _ hle_card
    exact FShift_map_inr_of_not_good (f (F := FShift) hm_lt.le) E hnot
  intro hinj
  exact hv_ne (hinj hstep_eq)

end CofinalNonMonicity

section ExactInvariants

/-- Since `FShift` preserves ALL monomorphisms, if `f_ξ^{ξ+1}` is injective then every later
transition `f_α^β` (`ξ ≤ α ≤ β`) is injective! -/
theorem FShift_step_injective_upward {ξ : Ordinal.{0}}
    (hξ : Function.Injective (f (F := FShift) (Order.le_succ ξ))) :
    ∀ {α β : Ordinal.{0}}, ξ ≤ α → ∀ (hαβ : α ≤ β), Function.Injective (f (F := FShift) hαβ) := by
  have hstep_inj : ∀ {δ : Ordinal.{0}}, ξ ≤ δ →
      Function.Injective (f (F := FShift) (Order.le_succ δ)) := by
    intro δ
    induction δ using WellFoundedLT.induction with
    | ind δ IH =>
      intro hξδ
      rcases eq_or_lt_of_le hξδ with rfl | hlt
      · exact hξ
      · rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨δ', rfl⟩ | hlim_δ
        · exact absurd hlt (not_lt_of_ge bot_le)
        · have hξδ' : ξ ≤ δ' := Order.lt_succ_iff.1 hlt
          have hδ'_inj := IH δ' (Order.lt_succ δ') hξδ'
          intro x y hxy
          apply (succEquiv FShift (Order.succ δ')).injective
          apply FShift_preserves_injective hδ'_inj
          rw [← succEquiv_f_succ (Order.le_succ δ') x, ← succEquiv_f_succ (Order.le_succ δ') y, hxy]
        · -- Limit `δ > ξ`: first show `f (ξ ≤ δ)` is injective from `IH` on `γ < δ`,
          -- then `FShift_preserves_injective` makes `f (Order.succ ξ ≤ Order.succ δ)` injective,
          -- hence `f (Order.le_succ δ)` is injective!
          have htail_lt : ∀ {γ α : Ordinal.{0}}, γ < δ → ξ ≤ α → ∀ (hαγ : α ≤ γ),
              Function.Injective (f (F := FShift) hαγ) := by
            intro γ
            induction γ using WellFoundedLT.induction with
            | ind γ IHγ =>
              intro α hγδ hξα hαγ a b hab
              rcases eq_or_lt_of_le hαγ with rfl | hlt'
              · simpa using hab
              · rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨γ', rfl⟩ | hlγ
                · exact absurd hlt' (not_lt_of_ge bot_le)
                · have hαγ' : α ≤ γ' := Order.lt_succ_iff.1 hlt'
                  rw [f_comp hαγ' (Order.le_succ γ') a, f_comp hαγ' (Order.le_succ γ') b] at hab
                  exact IH γ' ((Order.lt_succ γ').trans hγδ) (hξα.trans hαγ')
                    (IHγ γ' (Order.lt_succ γ') ((Order.lt_succ γ').trans hγδ) hξα hαγ' hab)
                · apply (limitEquiv FShift hlγ).injective
                  apply Subtype.ext
                  funext i
                  rw [limitEquiv_proj, limitEquiv_proj]
                  rcases le_or_gt i.toOrd.1 α with hiα | hαi
                  · rw [f_comp hiα hlt'.le a, f_comp hiα hlt'.le b, hab]
                  · exact IHγ i.toOrd.1 i.toOrd.2 (i.toOrd.2.trans hγδ) hξα hαi.le (by
                      rw [← f_comp hαi.le i.toOrd.2.le a, ← f_comp hαi.le i.toOrd.2.le b, hab])
          have h_inj_ξδ : Function.Injective (f (F := FShift) hξδ) := by
            intro a b hab
            apply (limitEquiv FShift hlim_δ).injective
            apply Subtype.ext
            funext i
            rw [limitEquiv_proj, limitEquiv_proj]
            rcases le_or_gt i.toOrd.1 ξ with hiξ | hξi
            · rw [f_comp hiξ hξδ a, f_comp hiξ hξδ b, hab]
            · exact htail_lt i.toOrd.2 le_rfl hξi.le (by
                rw [← f_comp hξi.le i.toOrd.2.le a, ← f_comp hξi.le i.toOrd.2.le b, hab])
          intro x y hxy
          have hsucc_eq : f (F := FShift) (Order.succ_le_succ hξδ) x =
              f (F := FShift) (Order.succ_le_succ hξδ) y := by
            have hsξ : Order.succ ξ ≤ δ := (hlim_δ.succ_lt hlt).le
            rw [f_comp hsξ (Order.le_succ δ) x, f_comp hsξ (Order.le_succ δ) y, hxy]
          apply (succEquiv FShift δ).injective
          apply FShift_preserves_injective h_inj_ξδ
          rw [← succEquiv_f_succ hξδ x, ← succEquiv_f_succ hξδ y, hsucc_eq]
  intro α β hξα hαβ
  induction β using WellFoundedLT.induction generalizing α with
  | ind β IHβ =>
    intro x y hxy
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · simpa using hxy
    · rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨β', rfl⟩ | hlim_β
      · exact absurd hlt (not_lt_of_ge bot_le)
      · have hαβ' : α ≤ β' := Order.lt_succ_iff.1 hlt
        rw [f_comp hαβ' (Order.le_succ β') x, f_comp hαβ' (Order.le_succ β') y] at hxy
        exact hstep_inj (hξα.trans hαβ') (IHβ β' (Order.lt_succ β') hξα hαβ' hxy)
      · apply (limitEquiv FShift hlim_β).injective
        apply Subtype.ext
        funext i
        rw [limitEquiv_proj, limitEquiv_proj]
        rcases le_or_gt i.toOrd.1 α with hiα | hαi
        · rw [f_comp hiα hαβ x, f_comp hiα hαβ y, hxy]
        · exact IHβ i.toOrd.1 i.toOrd.2 hξα hαi.le (by
            rw [← f_comp hαi.le i.toOrd.2.le x, ← f_comp hαi.le i.toOrd.2.le y, hxy])

/-- `Mon(F_shift) = κ + ω²` (`topOrd`). -/
theorem FShift_monIs : MonIs FShift topOrd := by
  refine ⟨FShift_stabilizesAt_top.1, fun β hβ hstep => ?_⟩
  obtain ⟨j, hj⟩ := exists_blockOrd_gt hβ
  exact not_injective_step_block j
    (FShift_step_injective_upward hstep hj.le (Order.le_succ (blockOrd (j + 1))))

/-- `Stab(F_shift) = κ + ω²` (`topOrd`). -/
theorem FShift_stabilizes : Stabilizes FShift topOrd :=
  ⟨FShift_stabilizesAt_top, fun β hβ hstab => FShift_monIs.2 β hβ hstab.1⟩

end ExactInvariants

end ZfcAkpCounterexample.Shift
