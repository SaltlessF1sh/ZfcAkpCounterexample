import ZfcAkpCounterexample.Abstract.CoalgebraObs
import ZfcAkpCounterexample.Jump.Cardinal

/-!
# The Bounded Powerset Base Functor `G = P_{<κ}` and Ordinal Predecessor Test Coalgebra

Defines:
- `kappaOrd : Ordinal.{0} := kappa.ord`
- `boundedP : SetFunctor` (`X ↦ { s : Set X // #s < lift κ }`)
- `boundedP_empty`, `boundedP_singleton`, `boundedP_isAccessible`, `boundedP_preserves_injective`
- `ordTestCoalg : Coalgebra boundedP` on carrier `ULift.{1, 0} kappaOrd.ToType`
- `ordTestCoalg_obs_eq_iff`: exact kernel characterization
  `obs ordTestCoalg α x = obs ordTestCoalg α y ↔ min x.down.toOrd.1 α = min y.down.toOrd.1 α`
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump

namespace ZfcAkpCounterexample.Base

/-- Initial ordinal `k := κ.ord` of Bukovský's jump cardinal `κ`. -/
abbrev kappaOrd : Ordinal.{0} := kappa.ord

theorem kappaOrd_isSuccLimit : Order.IsSuccLimit kappaOrd :=
  Cardinal.isSuccLimit_ord kappa_isRegular.aleph0_le

theorem kappaOrd_pos : (0 : Ordinal.{0}) < kappaOrd :=
  kappa_isRegular.ord_pos

/-- The bounded powerset set functor `G(X) = P_{<κ}(X)` on `Type 1`. -/
def boundedP : SetFunctor where
  obj X := { s : Set X // Cardinal.mk s < Cardinal.lift.{1, 0} kappa }
  map f s := ⟨f '' s.1, lt_of_le_of_lt Cardinal.mk_image_le s.2⟩
  map_id s := Subtype.ext (Set.image_id s.1)
  map_comp g h s := Subtype.ext (Set.image_comp g h s.1)

/-- The empty set as an element of `boundedP.obj X`. -/
def boundedP_empty (X : Type 1) : boundedP.obj X :=
  ⟨∅, by
    simpa using lt_of_lt_of_le Cardinal.aleph0_pos (kappa_isRegular.lift.{1, 0}.aleph0_le)⟩

/-- A singleton `{x}` as an element of `boundedP.obj X`. -/
def boundedP_singleton {X : Type 1} (x : X) : boundedP.obj X :=
  ⟨{x}, by
    rw [Cardinal.mk_singleton]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 kappa_isRegular.lift.aleph0_le⟩

@[simp]
theorem boundedP_map_empty {X Y : Type 1} (g : X → Y) :
    boundedP.map g (boundedP_empty X) = boundedP_empty Y :=
  Subtype.ext (Set.image_empty g)

@[simp]
theorem boundedP_map_singleton {X Y : Type 1} (g : X → Y) (x : X) :
    boundedP.map g (boundedP_singleton x) = boundedP_singleton (g x) :=
  Subtype.ext (Set.image_singleton)

theorem boundedP_singleton_injective (X : Type 1) :
    Function.Injective (boundedP_singleton (X := X)) := by
  intro x y h
  have hset : ({x} : Set X) = {y} := congrArg Subtype.val h
  exact Set.singleton_eq_singleton_iff.1 hset

theorem boundedP_preserves_injective {X Y : Type 1} {g : X → Y} (hg : Function.Injective g) :
    Function.Injective (boundedP.map g) := by
  intro s₁ s₂ h
  apply Subtype.ext
  exact Set.image_injective.2 hg (congrArg Subtype.val h)

theorem boundedP_isAccessible : boundedP.IsAccessible kappa := by
  intro X s
  refine ⟨s.1, s.2, ⟨Set.univ, ?_⟩, Subtype.ext ?_⟩
  · simpa [Cardinal.mk_univ] using s.2
  · change Subtype.val '' (Set.univ : Set ↥s.1) = s.1
    simp

instance instNonemptyBoundedPOne : Nonempty (A boundedP 1) := by
  have h1 : Order.succ (0 : Ordinal.{0}) = 1 := by simp
  exact ⟨cast (congrArg (A boundedP) h1) ((succEquiv boundedP 0).symm (boundedP_empty (A boundedP 0)))⟩

/-- Ordinal predecessor coalgebra `(κ, ξ ↦ {ζ < ξ})` for `G = P_{<κ}`. -/
def ordTestCoalg : Coalgebra boundedP where
  carrier := ULift.{1, 0} kappaOrd.ToType
  str x := ⟨{ y : ULift.{1, 0} kappaOrd.ToType | y.down.toOrd.1 < x.down.toOrd.1 }, by
    let S := { y : ULift.{1, 0} kappaOrd.ToType | y.down.toOrd.1 < x.down.toOrd.1 }
    have hinj : Function.Injective
        (fun y : ↥S => ULift.up.{1, 0} (Ordinal.ToType.mk ⟨y.1.down.toOrd.1, y.2⟩ : x.down.toOrd.1.ToType)) := by
      intro y₁ y₂ h
      have hord : y₁.1.down.toOrd.1 = y₂.1.down.toOrd.1 := by
        simpa using congrArg (fun z => z.down.toOrd.1) h
      exact Subtype.ext (congrArg ULift.up (toType_ext hord))
    have hle : Cardinal.mk S ≤ Cardinal.mk (ULift.{1, 0} x.down.toOrd.1.ToType) :=
      Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_uLift, Cardinal.mk_toType] at hle
    exact lt_of_le_of_lt hle (Cardinal.lift_lt.2 (Cardinal.lt_ord.1 x.down.toOrd.2))⟩

/-- Exact kernel characterization of observations on `ordTestCoalg`:
`obs ordTestCoalg α x = obs ordTestCoalg α y ↔ min x α = min y α`. -/
theorem ordTestCoalg_obs_eq_iff :
    ∀ (α : Ordinal.{0}) (x y : ordTestCoalg.carrier),
      obs ordTestCoalg α x = obs ordTestCoalg α y ↔
        min x.down.toOrd.1 α = min y.down.toOrd.1 α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro x y
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · simp [Subsingleton.elim (obs ordTestCoalg 0 x) (obs ordTestCoalg 0 y)]
    · have hiff_img :
          obs ordTestCoalg (Order.succ δ) x = obs ordTestCoalg (Order.succ δ) y ↔
            obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < x.down.toOrd.1 } =
            obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < y.down.toOrd.1 } := by
        constructor
        · intro h
          have h1 := congrArg (succEquiv boundedP δ) h
          rw [obs_succ ordTestCoalg δ x, obs_succ ordTestCoalg δ y] at h1
          exact congrArg Subtype.val h1
        · intro h
          apply (succEquiv boundedP δ).injective
          rw [obs_succ ordTestCoalg δ x, obs_succ ordTestCoalg δ y]
          exact Subtype.ext h
      rw [hiff_img]
      constructor
      · intro himg
        have hstep : ∀ (u v : ordTestCoalg.carrier),
            obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < u.down.toOrd.1 } =
            obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < v.down.toOrd.1 } →
            min u.down.toOrd.1 (Order.succ δ) < min v.down.toOrd.1 (Order.succ δ) → False := by
          intro u v huv hlt
          set a : Ordinal.{0} := min u.down.toOrd.1 (Order.succ δ) with ha_def
          have ha_lt_v : a < v.down.toOrd.1 := lt_of_lt_of_le hlt (min_le_left _ _)
          have ha_lt_succ : a < Order.succ δ := lt_of_lt_of_le hlt (min_le_right _ _)
          have ha_le_δ : a ≤ δ := Order.lt_succ_iff.1 ha_lt_succ
          have ha_eq_u : a = u.down.toOrd.1 := by
            rcases min_choice u.down.toOrd.1 (Order.succ δ) with hmin | hmin
            · exact ha_def.trans hmin
            · exact absurd ha_lt_succ (by rw [ha_def, hmin]; exact lt_irrefl _)
          have ha_lt_κ : a < kappaOrd := ha_lt_v.trans v.down.toOrd.2
          let z₀ : ordTestCoalg.carrier := ULift.up (Ordinal.ToType.mk ⟨a, ha_lt_κ⟩)
          have hz₀_ord : z₀.down.toOrd.1 = a := by simp [z₀]
          have hmem : obs ordTestCoalg δ z₀ ∈
              obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < u.down.toOrd.1 } := by
            rw [huv]
            refine ⟨z₀, ?_, rfl⟩
            change z₀.down.toOrd.1 < v.down.toOrd.1
            rw [hz₀_ord]
            exact ha_lt_v
          rcases hmem with ⟨z₁, hz₁_lt, hz₁_eq⟩
          have hmin_eq := (IH δ (Order.lt_succ δ) z₁ z₀).1 hz₁_eq
          rw [hz₀_ord, min_eq_left ha_le_δ] at hmin_eq
          have hz₁_lt_a : z₁.down.toOrd.1 < a := ha_eq_u.symm ▸ hz₁_lt
          have hmin_le : min z₁.down.toOrd.1 δ ≤ z₁.down.toOrd.1 := min_le_left _ _
          exact not_lt_of_ge (hmin_eq ▸ hmin_le) hz₁_lt_a
        rcases lt_trichotomy (min x.down.toOrd.1 (Order.succ δ)) (min y.down.toOrd.1 (Order.succ δ)) with hlt | heq | hgt
        · exact absurd hlt (hstep x y himg)
        · exact heq
        · exact absurd hgt (hstep y x himg.symm)
      · intro hmin
        have hsub : ∀ (u v : ordTestCoalg.carrier),
            min u.down.toOrd.1 (Order.succ δ) = min v.down.toOrd.1 (Order.succ δ) →
            obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < u.down.toOrd.1 } ⊆
            obs ordTestCoalg δ '' { z : ordTestCoalg.carrier | z.down.toOrd.1 < v.down.toOrd.1 } := by
          intro u v huv a ha
          rcases ha with ⟨z, hz_lt, rfl⟩
          by_cases hzδ : z.down.toOrd.1 < δ
          · have hz_lt_min : z.down.toOrd.1 < min u.down.toOrd.1 (Order.succ δ) :=
              lt_min hz_lt (hzδ.trans (Order.lt_succ δ))
            have hz_lt_v : z.down.toOrd.1 < v.down.toOrd.1 :=
              lt_of_lt_of_le (huv ▸ hz_lt_min) (min_le_left _ _)
            exact ⟨z, hz_lt_v, rfl⟩
          · have hδ_le_z : δ ≤ z.down.toOrd.1 := not_lt.1 hzδ
            have hsucc_le_u : Order.succ δ ≤ u.down.toOrd.1 :=
              Order.succ_le_of_lt (lt_of_le_of_lt hδ_le_z hz_lt)
            have hmin_u : min u.down.toOrd.1 (Order.succ δ) = Order.succ δ := min_eq_right hsucc_le_u
            have hsucc_le_v : Order.succ δ ≤ v.down.toOrd.1 := by
              have : Order.succ δ = min v.down.toOrd.1 (Order.succ δ) := hmin_u.symm.trans huv
              exact this.le.trans (min_le_left _ _)
            have hδ_lt_v : δ < v.down.toOrd.1 := lt_of_lt_of_le (Order.lt_succ δ) hsucc_le_v
            have hδ_lt_κ : δ < kappaOrd := hδ_lt_v.trans v.down.toOrd.2
            let w : ordTestCoalg.carrier := ULift.up (Ordinal.ToType.mk ⟨δ, hδ_lt_κ⟩)
            have hw_ord : w.down.toOrd.1 = δ := by simp [w]
            refine ⟨w, ?_, ?_⟩
            · change w.down.toOrd.1 < v.down.toOrd.1
              rw [hw_ord]
              exact hδ_lt_v
            · rw [IH δ (Order.lt_succ δ) w z, hw_ord, min_self, min_eq_right hδ_le_z]
        exact Set.Subset.antisymm (hsub x y hmin) (hsub y x hmin.symm)
    · constructor
      · intro heq
        have hall : ∀ β < α, min x.down.toOrd.1 β = min y.down.toOrd.1 β := by
          intro β hβ
          rw [← IH β hβ]
          rw [← f_obs ordTestCoalg hβ.le x, ← f_obs ordTestCoalg hβ.le y, heq]
        have hstep : ∀ (u v : ordTestCoalg.carrier),
            (∀ β < α, min u.down.toOrd.1 β = min v.down.toOrd.1 β) →
            min u.down.toOrd.1 α < min v.down.toOrd.1 α → False := by
          intro u v hβeq hlt
          have hu_lt_α : u.down.toOrd.1 < α := by
            rcases min_choice u.down.toOrd.1 α with hm | hm
            · exact hm ▸ lt_of_lt_of_le hlt (min_le_right _ _)
            · exact absurd (lt_of_lt_of_le hlt (min_le_right _ _)) (by rw [hm]; exact lt_irrefl _)
          have hu_lt_v : u.down.toOrd.1 < v.down.toOrd.1 := by
            have : min u.down.toOrd.1 α = u.down.toOrd.1 := min_eq_left hu_lt_α.le
            exact this ▸ lt_of_lt_of_le hlt (min_le_left _ _)
          have hs_lt : Order.succ u.down.toOrd.1 < α := hlim.succ_lt hu_lt_α
          have h1 := hβeq (Order.succ u.down.toOrd.1) hs_lt
          rw [min_eq_left (Order.le_succ _)] at h1
          have h2 : Order.succ u.down.toOrd.1 ≤ min v.down.toOrd.1 (Order.succ u.down.toOrd.1) :=
            le_min (Order.succ_le_of_lt hu_lt_v) le_rfl
          rw [← h1] at h2
          exact not_lt_of_ge h2 (Order.lt_succ _)
        rcases lt_trichotomy (min x.down.toOrd.1 α) (min y.down.toOrd.1 α) with hlt | heq' | hgt
        · exact absurd hlt (hstep x y hall)
        · exact heq'
        · exact absurd hgt (hstep y x (fun β hβ => (hall β hβ).symm))
      · intro hmin
        apply (limitEquiv boundedP hlim).injective
        apply Subtype.ext
        funext i
        rw [limitEquiv_proj, limitEquiv_proj, f_obs ordTestCoalg i.toOrd.2.le x,
            f_obs ordTestCoalg i.toOrd.2.le y, IH i.toOrd.1 i.toOrd.2]
        have hi : i.toOrd.1 ≤ α := i.toOrd.2.le
        calc min x.down.toOrd.1 i.toOrd.1
            = min (min x.down.toOrd.1 α) i.toOrd.1 := by rw [min_assoc, min_eq_right hi]
          _ = min (min y.down.toOrd.1 α) i.toOrd.1 := by rw [hmin]
          _ = min y.down.toOrd.1 i.toOrd.1 := by rw [min_assoc, min_eq_right hi]

end ZfcAkpCounterexample.Base
