import ZfcAkpCounterexample.Shift.Blocks

/-!
# Main Theorems: Pure-ZFC Stabilization at `κ + ω² ∉ S_AKP` and `CH` Specialization

Formalizes Section 5 of the accompanying note
*An Accessible Set Functor Converging in `κ + ω²` Steps in `ZFC`*
using ONLY the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `topOrd_not_in_AKP`: `kappaOrd + ω * ω ∉ S_AKP` in pure ZFC.
2. `pure_zfc_refutation_of_general_AKP` (**Theorem 5.1**):
   In pure ZFC (no `CH`, no `GCH`, no large cardinals), `FShift` is `(2^ℵ₀)⁺⁺`-accessible,
   preserves all injections, is not finitely blind, does not preserve weak pullbacks,
   and satisfies `μ_fin(FShift) = κ < Mon(FShift) = Stab(FShift) = κ + ω² ∉ S_AKP`.
3. `omega1_add_omega_sq_in_Acc_omega3_of_CH` (**Section 5, Specialization under `CH`**):
   Under the explicit hypothesis `hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1`,
   `FShift` is `ℵ₃`-accessible and satisfies `Mon(FShift) = Stab(FShift) = ω₁ + ω² ∉ S_AKP`.
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump
open ZfcAkpCounterexample.Base ZfcAkpCounterexample.Shift

namespace ZfcAkpCounterexample

/-- Cardinality of `ω * ω` is `ℵ₀`. -/
theorem card_omega_mul_omega : (Ordinal.omega0 * Ordinal.omega0).card = Cardinal.aleph0 := by
  rw [Ordinal.card_mul, Ordinal.card_omega0, Cardinal.mul_eq_self le_rfl]

/-- Cardinality of `topOrd = kappaOrd + ω * ω` is `κ`. -/
theorem card_topOrd : topOrd.card = kappa := by
  dsimp only [topOrd]
  rw [Ordinal.card_add, Cardinal.card_ord, card_omega_mul_omega]
  exact Cardinal.add_eq_left kappa_isRegular.aleph0_le aleph0_lt_kappa.le

/-- `ω < ω * ω`. -/
theorem omega_lt_omega_mul_omega : Ordinal.omega0 < Ordinal.omega0 * Ordinal.omega0 := by
  calc Ordinal.omega0
      = Ordinal.omega0 * 1 := (mul_one _).symm
    _ < Ordinal.omega0 * Ordinal.omega0 :=
        mul_lt_mul_of_pos_left (Ordinal.lt_omega0.2 ⟨1, by simp⟩) Ordinal.omega0_pos

/-- `kappaOrd < topOrd`. -/
theorem kappaOrd_lt_topOrd : kappaOrd < topOrd := by
  have hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * Ordinal.omega0 :=
    Ordinal.omega0_pos.trans omega_lt_omega_mul_omega
  simp [topOrd, hpos]

/-- `topOrd = κ + ω²` is NOT in `S_AKP`! -/
theorem topOrd_not_in_AKP : ¬ InAKPSpectrum topOrd := by
  rintro (h0 | h1 | hreg | ⟨α, β, ⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, hμ₂, rfl⟩, hβα, hsum⟩)
  · have hpos : (0 : Ordinal.{0}) < topOrd := kappaOrd_pos.trans kappaOrd_lt_topOrd
    exact hpos.ne' h0
  · have h1lt : (1 : Ordinal.{0}) < topOrd :=
      (Ordinal.lt_omega0.2 ⟨1, by simp⟩).trans
        ((Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.2 aleph0_lt_kappa).trans kappaOrd_lt_topOrd)
    exact h1lt.ne' h1
  · rcases hreg with ⟨μ, _, hμ_eq⟩
    have hμ_card : μ = kappa := by
      have := congrArg Ordinal.card hμ_eq
      rw [card_topOrd, Cardinal.card_ord] at this
      exact this.symm
    subst hμ_card
    exact kappaOrd_lt_topOrd.ne' hμ_eq
  · have hμ₂_le_μ₁ : μ₂ ≤ μ₁ := Cardinal.ord_le_ord.1 hβα
    have hμ₁_eq : μ₁ = kappa := by
      have hcard := congrArg Ordinal.card hsum
      rw [card_topOrd, Ordinal.card_add, Cardinal.card_ord, Cardinal.card_ord,
          Cardinal.add_eq_left hμ₁.aleph0_le hμ₂_le_μ₁] at hcard
      exact hcard.symm
    subst hμ₁_eq
    have hβ_eq : Ordinal.omega0 * Ordinal.omega0 = μ₂.ord :=
      add_left_cancel hsum
    have hμ₂_eq : μ₂ = Cardinal.aleph0 := by
      have hcard := congrArg Ordinal.card hβ_eq
      rw [card_omega_mul_omega, Cardinal.card_ord] at hcard
      exact hcard.symm
    subst hμ₂_eq
    rw [Cardinal.ord_aleph0] at hβ_eq
    exact omega_lt_omega_mul_omega.ne' hβ_eq

/-- **Theorem 5.1**: In pure ZFC (no `CH`, no `GCH`, no large cardinals),
there exists a `(2^ℵ₀)⁺⁺`-accessible set endofunctor `F` (preserving all injections,
not finitely blind, failing weak pullbacks) and an ordinal `γ = κ + ω²` such that
`μ_fin(F) = κ < Mon(F) = Stab(F) = γ ∉ S_AKP`. -/
theorem pure_zfc_refutation_of_general_AKP :
    ∃ (F : SetFunctor) (γ : Ordinal.{0}),
      γ = kappaOrd + Ordinal.omega0 * Ordinal.omega0 ∧
      F.IsAccessible (Order.succ (Order.succ Cardinal.continuum.{0})) ∧
      (∀ {X Y : Type 1} {g : X → Y}, Function.Injective g → Function.Injective (F.map g)) ∧
      (¬ Function.Bijective (F.map (fun _ : ULift.{1, 0} Bool => PUnit.unit))) ∧
      (¬ PreservesWeakPullbacks F) ∧
      (∃ Ω : FinalCoalgebra F, MuFinIs F Ω kappaOrd ∧ kappaOrd < γ) ∧
      MonIs F γ ∧
      Stabilizes F γ ∧
      ¬ InAKPSpectrum γ :=
  ⟨FShift, topOrd,
    rfl,
    FShift_isAccessible,
    fun hg => FShift_preserves_injective hg,
    FShift_not_finitely_blind,
    FShift_not_preservesWeakPullbacks,
    ⟨FShift_final, FShift_muFin, kappaOrd_lt_topOrd⟩,
    FShift_monIs,
    FShift_stabilizes,
    topOrd_not_in_AKP⟩

/-- **Specialization under `CH`** (Section 5 of the note):
under the explicit hypothesis `hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1`,
`FShift` is `ℵ₃`-accessible (preserving all injections, non-finitely-blind, non-`wp`) and
achieves `μ_fin = ω₁ < Mon = Stab = ω₁ + ω² ∉ S_AKP`. -/
theorem omega1_add_omega_sq_in_Acc_omega3_of_CH
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) :
    FShift.IsAccessible (Cardinal.aleph.{0} 3) ∧
    (∀ {X Y : Type 1} {g : X → Y}, Function.Injective g → Function.Injective (FShift.map g)) ∧
    (¬ Function.Bijective (FShift.map (fun _ : ULift.{1, 0} Bool => PUnit.unit))) ∧
    (¬ PreservesWeakPullbacks FShift) ∧
    MuFinIs FShift FShift_final (Cardinal.aleph.{0} 1).ord ∧
    MonIs FShift ((Cardinal.aleph.{0} 1).ord + Ordinal.omega0 * Ordinal.omega0) ∧
    Stabilizes FShift ((Cardinal.aleph.{0} 1).ord + Ordinal.omega0 * Ordinal.omega0) ∧
    ¬ InAKPSpectrum ((Cardinal.aleph.{0} 1).ord + Ordinal.omega0 * Ordinal.omega0) := by
  have hκ : kappaOrd = (Cardinal.aleph.{0} 1).ord :=
    congrArg Cardinal.ord (kappa_eq_aleph1_of_CH hCH)
  have htop : topOrd = (Cardinal.aleph.{0} 1).ord + Ordinal.omega0 * Ordinal.omega0 := by
    dsimp only [topOrd]
    rw [hκ]
  have hacc : FShift.IsAccessible (Cardinal.aleph.{0} 3) := by
    rw [← hSucc_eq_aleph3_of_CH hCH]
    exact FShift_isAccessible
  refine ⟨hacc, fun hg => FShift_preserves_injective hg, FShift_not_finitely_blind,
    FShift_not_preservesWeakPullbacks, ?_, ?_, ?_, ?_⟩
  · rw [← hκ]; exact FShift_muFin
  · rw [← htop]; exact FShift_monIs
  · rw [← htop]; exact FShift_stabilizes
  · rw [← htop]; exact topOrd_not_in_AKP

end ZfcAkpCounterexample
