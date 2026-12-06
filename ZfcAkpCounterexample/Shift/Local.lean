import ZfcAkpCounterexample.Shift.Def

/-!
# Local Properties of `F_shift`

Proves:
1. `FShift_preserves_injective`: `F_shift` preserves ALL monomorphisms (including out of empty sets).
2. `FShift_isAccessible`: `F_shift` is `h⁺`-accessible (`IsAccessible hSucc FShift`), i.e. `(2^ℵ₀)⁺⁺`-accessible.
3. `FShift_not_finitely_blind`: `F_shift` has a binary essential element `{0, 1}` (not finitely blind).
4. `FShift_not_preservesWeakPullbacks`: `F_shift` does NOT preserve weak pullbacks (via `h → 1 ← ∅`).
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump
open ZfcAkpCounterexample.Base

namespace ZfcAkpCounterexample.Shift

/-- For any injective `g : X → Y` and `A : HSeq X`, `GoodTail g A` holds with threshold `0`. -/
theorem goodTail_of_injective {X Y : Type 1} {g : X → Y} (hg : Function.Injective g) (A : HSeq X) :
    GoodTail g A := by
  refine ⟨0, fun n _ => ?_⟩
  rw [Cardinal.mk_image_eq hg]
  exact A.2 n

/-- `F_shift` preserves ALL monomorphisms. -/
theorem FShift_preserves_injective {X Y : Type 1} {g : X → Y} (hg : Function.Injective g) :
    Function.Injective (FShift.map g) := by
  intro u₁ u₂ hEq
  rcases u₁ with s₁ | q₁ <;> rcases u₂ with s₂ | q₂
  · exact congrArg Sum.inl (boundedP_preserves_injective hg (Sum.inl.inj hEq))
  · refine Quotient.inductionOn q₂ (fun A₂ h => ?_) hEq
    rw [FShift_map_inl, FShift_map_inr_of_good g A₂ (goodTail_of_injective hg A₂)] at h
    exact absurd h Sum.inl_ne_inr
  · refine Quotient.inductionOn q₁ (fun A₁ h => ?_) hEq
    rw [FShift_map_inl, FShift_map_inr_of_good g A₁ (goodTail_of_injective hg A₁)] at h
    exact absurd h Sum.inr_ne_inl
  · refine Quotient.inductionOn₂ q₁ q₂ (fun A₁ A₂ h => ?_) hEq
    have hg₁ := goodTail_of_injective hg A₁
    have hg₂ := goodTail_of_injective hg A₂
    rw [FShift_map_inr_of_good g A₁ hg₁, FShift_map_inr_of_good g A₂ hg₂] at h
    rcases Quotient.exact (Sum.inr.inj h) with ⟨M, hM⟩
    congr 1
    apply Quotient.sound
    refine ⟨max M (max (Classical.choose hg₁) (Classical.choose hg₂)), fun n hn => ?_⟩
    have h1 : M ≤ n := (le_max_left _ _).trans hn
    have h2 : Classical.choose hg₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h3 : Classical.choose hg₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have himg := hM n h1
    rw [repairSeq_eq_of_ge g A₁ hg₁ h2, repairSeq_eq_of_ge g A₂ hg₂ h3] at himg
    exact Set.image_injective.2 hg himg

/-- `F_shift` is `h⁺`-accessible (`IsAccessible hSucc FShift`). -/
theorem FShift_isAccessible : FShift.IsAccessible hSucc := by
  intro X u
  rcases u with s | q
  · refine ⟨s.1, lt_trans s.2 (Cardinal.lift_lt.2 (kappa_lt_hCard.trans (Order.lt_succ hCard))),
      Sum.inl ⟨Set.univ, by simpa [Cardinal.mk_univ] using s.2⟩, ?_⟩
    apply congrArg Sum.inl
    apply Subtype.ext
    change Subtype.val '' (Set.univ : Set ↥s.1) = s.1
    simp
  · refine Quotient.inductionOn q fun A => ?_
    let S : Set X := ⋃ n : ULift.{1, 0} ℕ, A.1 n.down
    have hS_card : Cardinal.mk S < Cardinal.lift.{1, 0} hSucc := by
      have hle : Cardinal.mk S ≤ Cardinal.sum (fun n : ULift.{1, 0} ℕ => Cardinal.mk (A.1 n.down)) :=
        Cardinal.mk_iUnion_le_sum_mk
      have hsum : Cardinal.sum (fun n : ULift.{1, 0} ℕ => Cardinal.mk (A.1 n.down)) =
          Cardinal.lift.{1, 0} hCard := by
        have h1 : (fun n : ULift.{1, 0} ℕ => Cardinal.mk (A.1 n.down)) =
            (fun _ : ULift.{1, 0} ℕ => Cardinal.lift.{1, 0} hCard) := funext fun n => A.2 n.down
        rw [h1, Cardinal.sum_const, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
        calc Cardinal.lift.{1, 0} Cardinal.aleph0 * Cardinal.lift.{1, 0} hCard
            = Cardinal.lift.{1, 0} (Cardinal.aleph0 * hCard) := (Cardinal.lift_mul _ _).symm
          _ = Cardinal.lift.{1, 0} hCard := by
              rw [Cardinal.mul_eq_right aleph0_lt_hCard.le aleph0_lt_hCard.le (by exact Cardinal.aleph0_ne_zero)]
      exact lt_of_le_of_lt (hle.trans hsum.le) (Cardinal.lift_lt.2 (Order.lt_succ hCard))
    let A' : HSeq ↥S :=
      ⟨fun n => Subtype.val ⁻¹' (A.1 n), fun n => by
        have himg : Subtype.val '' (Subtype.val ⁻¹' (A.1 n) : Set ↥S) = A.1 n := by
          ext x
          simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Set.mem_iUnion.2 ⟨ULift.up n, hx⟩, hx⟩⟩
        rw [← Cardinal.mk_image_eq Subtype.val_injective, himg]
        exact A.2 n⟩
    have hg : GoodTail (SetFunctor.inc S) A' := goodTail_of_injective Subtype.val_injective A'
    refine ⟨S, hS_card, Sum.inr (Quotient.mk (eqFinSetoid ↥S) A'), ?_⟩
    rw [FShift_map_inr_of_good (SetFunctor.inc S) A' hg]
    congr 1
    apply Quotient.sound
    refine ⟨Classical.choose hg, fun n hn => ?_⟩
    rw [repairSeq_eq_of_ge (SetFunctor.inc S) A' hg hn]
    ext x
    simp only [SetFunctor.inc, A', Set.mem_image, Set.mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Set.mem_iUnion.2 ⟨ULift.up n, hx⟩, hx⟩⟩

/-- `F_shift` is NOT finitely blind (in fact `F_shift(!_2)` is not injective). -/
theorem FShift_not_finitely_blind :
    ¬ Function.Bijective (FShift.map (fun _ : ULift.{1, 0} Bool => PUnit.unit)) := by
  intro hbij
  have hEq :
      FShift.map (fun _ : ULift.{1, 0} Bool => PUnit.unit)
        (Sum.inl (boundedP_singleton (ULift.up true))) =
      FShift.map (fun _ : ULift.{1, 0} Bool => PUnit.unit)
        (Sum.inl (boundedP_singleton (ULift.up false))) := by
    rw [FShift_map_inl, FShift_map_inl, boundedP_map_singleton, boundedP_map_singleton]
  have h1 := boundedP_singleton_injective (ULift.{1, 0} Bool) (Sum.inl.inj (hbij.1 hEq))
  exact Bool.noConfusion (congrArg ULift.down h1)

/-- `F_shift` does NOT preserve weak pullbacks (witnessed by `h → 1 ← ∅`). -/
theorem FShift_not_preservesWeakPullbacks : ¬ PreservesWeakPullbacks FShift := by
  intro hwp
  let X₁ : Type 1 := ULift.{1, 0} hCard.ord.ToType
  let X₂ : Type 1 := PEmpty.{2}
  let Z : Type 1 := PUnit.{2}
  let g₁ : X₁ → Z := fun _ => PUnit.unit
  let g₂ : X₂ → Z := PEmpty.elim
  let A : HSeq X₁ :=
    ⟨fun _ => Set.univ, fun _ => by
      rw [Cardinal.mk_univ, Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]⟩
  have hnot_good : ¬ GoodTail g₁ A := by
    rintro ⟨N, hN⟩
    have hle : Cardinal.mk (g₁ '' A.1 N) ≤ 1 := by
      have h1 : Cardinal.mk (g₁ '' A.1 N) ≤ Cardinal.mk Z := Cardinal.mk_subtype_le _
      simpa [Z] using h1
    rw [hN N le_rfl] at hle
    have h1lt : (1 : Cardinal.{1}) < Cardinal.lift.{1, 0} hCard :=
      lt_trans Cardinal.one_lt_aleph0 (Cardinal.aleph0_lt_lift.2 aleph0_lt_hCard)
    exact not_lt_of_ge hle h1lt
  let u₁ : FShift.obj X₁ := Sum.inr (Quotient.mk (eqFinSetoid X₁) A)
  let u₂ : FShift.obj X₂ := Sum.inl (boundedP_empty X₂)
  have hcomm : FShift.map g₁ u₁ = FShift.map g₂ u₂ := by
    rw [FShift_map_inr_of_not_good g₁ A hnot_good, FShift_map_inl, boundedP_map_empty]
  obtain ⟨w, hw₁, _⟩ := hwp g₁ g₂ u₁ u₂ hcomm
  let P := { p : X₁ × X₂ // g₁ p.1 = g₂ p.2 }
  have hP_empty : IsEmpty P := ⟨fun p => p.1.2.elim⟩
  have hP_card : Cardinal.mk P < Cardinal.lift.{1, 0} hCard := by
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_lift.2 aleph0_lt_hCard.le)
  have hK_empty : IsEmpty (KShift P) := isEmpty_KShift_of_card_lt hP_card
  rcases w with s | q
  · rw [FShift_map_inl] at hw₁
    exact Sum.inl_ne_inr hw₁
  · exact hK_empty.false q

end ZfcAkpCounterexample.Shift
