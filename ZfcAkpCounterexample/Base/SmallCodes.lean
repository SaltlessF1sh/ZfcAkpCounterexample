import ZfcAkpCounterexample.Base.Chain

/-!
# Tree-Free Cardinality Bound `|Ω_G| ≤ θ < h` via Pointed Binary Relations

Proves `card_boundedP_final_le_theta : #(boundedP_final.coalg.carrier) ≤ lift θ`
(and hence `< lift hCard`) without tree unfoldings:
1. Every state `x₀ : Ω_G` generates an `ω`-step reachable sub-coalgebra `U x₀ ⊆ Ω_G`
   of cardinality `< lift κ` (using regularity of `κ > ℵ₀`).
2. Every `< κ`-sized pointed sub-coalgebra is encoded by a triple
   `(i : kappaOrd.ToType, root : i.toOrd.1.ToType, R : i.toOrd.1.ToType → i.toOrd.1.ToType → Bool)`
   in `Type 0`, whose coalgebra evaluates to `x₀` via finality (`boundedP_final.unique`).
3. Counting codes gives `#Code ≤ ∑_{μ < κ} μ * 2^(μ * μ) ≤ κ * θ ≤ θ`, hence `#Ω_G ≤ lift θ < lift h`.
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump

namespace ZfcAkpCounterexample.Base

private def reachStep (x₀ : boundedP_final.coalg.carrier) : ℕ → Set boundedP_final.coalg.carrier
  | 0 => {x₀}
  | n + 1 => ⋃ x : ↥(reachStep x₀ n), (boundedP_final.coalg.str x.1).1

private theorem card_reachStep_lt_kappa (x₀ : boundedP_final.coalg.carrier) :
    ∀ n : ℕ, Cardinal.mk (reachStep x₀ n) < Cardinal.lift.{1, 0} kappa
  | 0 => by
      change Cardinal.mk ({x₀} : Set boundedP_final.coalg.carrier) < Cardinal.lift.{1, 0} kappa
      rw [Cardinal.mk_singleton]
      exact lt_of_lt_of_le Cardinal.one_lt_aleph0 kappa_isRegular.lift.{1, 0}.aleph0_le
  | n + 1 => by
      have ih := card_reachStep_lt_kappa x₀ n
      have hle : Cardinal.mk (reachStep x₀ (n + 1)) ≤
          Cardinal.sum (fun x : ↥(reachStep x₀ n) => Cardinal.mk (boundedP_final.coalg.str x.1).1) :=
        Cardinal.mk_iUnion_le_sum_mk
      have hlt : Cardinal.sum (fun x : ↥(reachStep x₀ n) => Cardinal.mk (boundedP_final.coalg.str x.1).1) <
          Cardinal.lift.{1, 0} kappa :=
        Cardinal.sum_lt_of_isRegular kappa_isRegular.lift.{1, 0} ih (fun x => (boundedP_final.coalg.str x.1).2)
      exact lt_of_le_of_lt hle hlt

private def reachUnion (x₀ : boundedP_final.coalg.carrier) : Set boundedP_final.coalg.carrier :=
  ⋃ n : ℕ, reachStep x₀ n

private theorem mem_reachUnion_self (x₀ : boundedP_final.coalg.carrier) : x₀ ∈ reachUnion x₀ :=
  Set.mem_iUnion.2 ⟨0, Set.mem_singleton x₀⟩

private theorem reachUnion_closed (x₀ : boundedP_final.coalg.carrier)
    {x y : boundedP_final.coalg.carrier} (hx : x ∈ reachUnion x₀)
    (hy : y ∈ (boundedP_final.coalg.str x).1) : y ∈ reachUnion x₀ := by
  rcases Set.mem_iUnion.1 hx with ⟨n, hxn⟩
  exact Set.mem_iUnion.2 ⟨n + 1, Set.mem_iUnion.2 ⟨⟨x, hxn⟩, hy⟩⟩

private theorem card_reachUnion_lt_kappa (x₀ : boundedP_final.coalg.carrier) :
    Cardinal.mk (reachUnion x₀) < Cardinal.lift.{1, 0} kappa := by
  have heq : reachUnion x₀ = ⋃ n : ULift.{1, 0} ℕ, reachStep x₀ n.down := by
    ext y
    simp [reachUnion]
  rw [heq]
  have hle : Cardinal.mk (⋃ n : ULift.{1, 0} ℕ, reachStep x₀ n.down) ≤
      Cardinal.sum (fun n : ULift.{1, 0} ℕ => Cardinal.mk (reachStep x₀ n.down)) :=
    Cardinal.mk_iUnion_le_sum_mk
  have hlt : Cardinal.sum (fun n : ULift.{1, 0} ℕ => Cardinal.mk (reachStep x₀ n.down)) <
      Cardinal.lift.{1, 0} kappa := by
    apply Cardinal.sum_lt_of_isRegular kappa_isRegular.lift.{1, 0}
    · rw [Cardinal.mk_uLift, Cardinal.mk_nat]
      exact Cardinal.lift_lt.2 aleph0_lt_kappa
    · intro n
      exact card_reachStep_lt_kappa x₀ n.down
  exact lt_of_le_of_lt hle hlt

/-- Small code space in `Type 0`: an ordinal `i < κ`, a root `r < i`, and a binary relation `R` on `i`. -/
private abbrev Code : Type 0 :=
  Σ i : kappaOrd.ToType, i.toOrd.1.ToType × (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool)

private def codeCoalg (i : kappaOrd.ToType) (R : i.toOrd.1.ToType → i.toOrd.1.ToType → Bool) :
    Coalgebra boundedP where
  carrier := ULift.{1, 0} i.toOrd.1.ToType
  str x := ⟨{ y : ULift.{1, 0} i.toOrd.1.ToType | R x.down y.down = true }, by
    have hle : Cardinal.mk { y : ULift.{1, 0} i.toOrd.1.ToType | R x.down y.down = true } ≤
        Cardinal.mk (ULift.{1, 0} i.toOrd.1.ToType) := Cardinal.mk_subtype_le _
    rw [Cardinal.mk_uLift, Cardinal.mk_toType] at hle
    exact lt_of_le_of_lt hle (Cardinal.lift_lt.2 (Cardinal.lt_ord.1 i.toOrd.2))⟩

private def evalCode (code : ULift.{1, 0} Code) : boundedP_final.coalg.carrier :=
  (boundedP_final.toFinal (codeCoalg code.down.1 code.down.2.2)).toFun (ULift.up code.down.2.1)

private theorem evalCode_surjective : Function.Surjective evalCode := by
  intro x₀
  obtain ⟨c, hc_lt, hc_eq⟩ := Cardinal.lt_lift_iff.1 (card_reachUnion_lt_kappa x₀)
  have hord_lt : c.ord < kappaOrd := Cardinal.ord_lt_ord.2 hc_lt
  let i : kappaOrd.ToType := Ordinal.ToType.mk ⟨c.ord, hord_lt⟩
  have hi_ord : i.toOrd.1 = c.ord := by simp [i]
  have hcard_eq : Cardinal.mk (ULift.{1, 0} i.toOrd.1.ToType) = Cardinal.mk ↥(reachUnion x₀) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_toType, hi_ord, Cardinal.card_ord, hc_eq]
  let e : ULift.{1, 0} i.toOrd.1.ToType ≃ ↥(reachUnion x₀) := (Cardinal.eq.1 hcard_eq).some
  let root : i.toOrd.1.ToType := (e.symm ⟨x₀, mem_reachUnion_self x₀⟩).down
  let R : i.toOrd.1.ToType → i.toOrd.1.ToType → Bool :=
    fun a b => decide ((e (ULift.up b)).1 ∈ (boundedP_final.coalg.str (e (ULift.up a)).1).1)
  let hHom : CoalgebraHom (codeCoalg i R) boundedP_final.coalg :=
    { toFun := fun a => (e a).1
      comm := fun a => by
        rcases a with ⟨a⟩
        apply Subtype.ext
        change (boundedP_final.coalg.str (e (ULift.up a)).1).1 =
          (fun b => (e b).1) '' { y : ULift.{1, 0} i.toOrd.1.ToType | R a y.down = true }
        ext w
        simp only [Set.mem_image, Set.mem_ofPred_eq, R, decide_eq_true_eq]
        constructor
        · intro hw
          have hw_mem : w ∈ reachUnion x₀ := reachUnion_closed x₀ (e (ULift.up a)).2 hw
          rcases hb : e.symm ⟨w, hw_mem⟩ with ⟨b⟩
          refine ⟨ULift.up b, ?_, ?_⟩
          · have heb : e (ULift.up b) = ⟨w, hw_mem⟩ := by
              rw [← hb]; exact e.apply_symm_apply _
            rw [heb]
            exact hw
          · have heb : e (ULift.up b) = ⟨w, hw_mem⟩ := by
              rw [← hb]; exact e.apply_symm_apply _
            rw [heb]
        · rintro ⟨⟨b⟩, hb, rfl⟩
          exact hb }
  have huniq : hHom.toFun = (boundedP_final.toFinal (codeCoalg i R)).toFun :=
    boundedP_final.unique (codeCoalg i R) hHom (boundedP_final.toFinal (codeCoalg i R))
  refine ⟨ULift.up ⟨i, root, R⟩, ?_⟩
  dsimp only [evalCode]
  rw [← huniq]
  change (e (ULift.up root)).1 = x₀
  dsimp only [root]
  have hup : ULift.up (e.symm ⟨x₀, mem_reachUnion_self x₀⟩).down = e.symm ⟨x₀, mem_reachUnion_self x₀⟩ := rfl
  rw [hup, e.apply_symm_apply]

private theorem card_code_le_theta : Cardinal.mk Code ≤ theta := by
  rw [Cardinal.mk_sigma]
  have hfib : ∀ i : kappaOrd.ToType,
      Cardinal.mk (i.toOrd.1.ToType × (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool)) ≤ theta := by
    intro i
    set μ : Cardinal.{0} := i.toOrd.1.card with hμ_def
    have hμ_lt : μ < kappa := Cardinal.lt_ord.1 i.toOrd.2
    have hμ_le_θ : μ ≤ theta := hμ_lt.le.trans kappa_le_theta
    have hmul_lt : μ * μ < kappa := by
      have hmax_lt : max Cardinal.aleph0 μ < kappa := max_lt aleph0_lt_kappa hμ_lt
      have hle : μ * μ ≤ max Cardinal.aleph0 μ := by
        calc μ * μ
            ≤ max Cardinal.aleph0 μ * max Cardinal.aleph0 μ :=
              mul_le_mul' (le_max_right _ _) (le_max_right _ _)
          _ = max Cardinal.aleph0 μ := Cardinal.mul_eq_self (le_max_left _ _)
      exact lt_of_le_of_lt hle hmax_lt
    have hrel : Cardinal.mk (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool) ≤ theta := by
      calc Cardinal.mk (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool)
          = ((2 : Cardinal.{0}) ^ μ) ^ μ := by
            simp [Cardinal.mk_toType, hμ_def]
        _ = (2 : Cardinal.{0}) ^ (μ * μ) := Cardinal.power_mul.symm
        _ ≤ theta := two_pow_le_theta_of_lt_kappa hmul_lt
    calc Cardinal.mk (i.toOrd.1.ToType × (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool))
        = μ * Cardinal.mk (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_toType]
      _ ≤ theta * theta := mul_le_mul' hμ_le_θ hrel
      _ = theta := Cardinal.mul_eq_self aleph0_le_theta
  calc Cardinal.sum (fun i : kappaOrd.ToType =>
          Cardinal.mk (i.toOrd.1.ToType × (i.toOrd.1.ToType → i.toOrd.1.ToType → Bool)))
      ≤ Cardinal.sum (fun _ : kappaOrd.ToType => theta) := Cardinal.sum_le_sum _ _ hfib
    _ = kappa * theta := by simp [Cardinal.sum_const, Cardinal.mk_toType, Cardinal.card_ord]
    _ ≤ theta * theta := mul_le_mul' kappa_le_theta le_rfl
    _ = theta := Cardinal.mul_eq_self aleph0_le_theta

/-- `|Ω_G| ≤ θ` (tree-free proof via `< κ`-sized pointed binary relation codes). -/
theorem card_boundedP_final_le_theta :
    Cardinal.mk boundedP_final.coalg.carrier ≤ Cardinal.lift.{1, 0} theta := by
  calc Cardinal.mk boundedP_final.coalg.carrier
      ≤ Cardinal.mk (ULift.{1, 0} Code) := Cardinal.mk_le_of_surjective evalCode_surjective
    _ = Cardinal.lift.{1, 0} (Cardinal.mk Code) := Cardinal.mk_uLift Code
    _ ≤ Cardinal.lift.{1, 0} theta := Cardinal.lift_le.2 card_code_le_theta

/-- `|Ω_G| < h = θ⁺`. -/
theorem card_boundedP_final_lt_hCard :
    Cardinal.mk boundedP_final.coalg.carrier < Cardinal.lift.{1, 0} hCard :=
  lt_of_le_of_lt card_boundedP_final_le_theta (Cardinal.lift_lt.2 theta_lt_hCard)

end ZfcAkpCounterexample.Base
