import ZfcAkpCounterexample.Abstract.Stabilization

/-!
# Weak Pullbacks, Intersections, Coalgebra Observations, Finality, and AKP Spectrum

Adds:
1. `PreservesWeakPullbacks F` and `PreservesLtKappaIntersections κ F`
2. `Coalgebra F`, `CoalgebraHom`, `FinalCoalgebra F`
3. Canonical observation cone `obs C α : C.carrier → A F α` with `f_obs`
4. `finalCoalgebraOfStabilizesAt`: stabilization at `γ` produces the final coalgebra
   `(A F γ, ...)` whose observations satisfy `b_α = f_α^γ` for `α ≤ γ`
5. `MonIs F α`, `MuFinIs F Ω α`, `InAKPSpectrum γ`, and `omega_mul_three_not_in_AKP`
-/

noncomputable section

open Classical Ordinal Cardinal

namespace ZfcAkpCounterexample.Abstract

section FunctorProperties

/-- Weak pullback preservation for a `SetFunctor` on `Type 1`. -/
def PreservesWeakPullbacks (F : SetFunctor) : Prop :=
  ∀ {X₁ X₂ Z : Type 1} (g₁ : X₁ → Z) (g₂ : X₂ → Z)
    (u₁ : F.obj X₁) (u₂ : F.obj X₂),
    F.map g₁ u₁ = F.map g₂ u₂ →
    ∃ w : F.obj { p : X₁ × X₂ // g₁ p.1 = g₂ p.2 },
      F.map (fun p => p.1.1) w = u₁ ∧ F.map (fun p => p.1.2) w = u₂

/-- Preservation of all nonempty `< κ`-indexed intersections of subsets. -/
def PreservesLtKappaIntersections (κ : Cardinal.{0}) (F : SetFunctor) : Prop :=
  ∀ {X : Type 1} {I : Type 0} (S : I → Set X),
    Cardinal.mk I < κ →
    (⋂ i, S i).Nonempty →
    ∀ u : F.obj X,
      (∀ i, u ∈ Set.range (F.map (SetFunctor.inc (S i)))) →
      u ∈ Set.range (F.map (SetFunctor.inc (⋂ i, S i)))

end FunctorProperties

section Coalgebras

/-- An `F`-coalgebra `(carrier, str)` in `Type 1`. -/
structure Coalgebra (F : SetFunctor) : Type 2 where
  carrier : Type 1
  str : carrier → F.obj carrier

/-- A coalgebra homomorphism `h : C → D`. -/
structure CoalgebraHom {F : SetFunctor} (C D : Coalgebra F) : Type 1 where
  toFun : C.carrier → D.carrier
  comm : ∀ x : C.carrier, D.str (toFun x) = F.map toFun (C.str x)

/-- A final `F`-coalgebra. -/
structure FinalCoalgebra (F : SetFunctor) : Type 2 where
  coalg : Coalgebra F
  toFinal : ∀ C : Coalgebra F, CoalgebraHom C coalg
  unique : ∀ (C : Coalgebra F) (h₁ h₂ : CoalgebraHom C coalg), h₁.toFun = h₂.toFun

/-- Predicate characterizing the canonical observation cone `obs C α : C.carrier → A F α`
up to stage `α`. -/
def IsObsPrefix {F : SetFunctor} (C : Coalgebra F) (α : Ordinal.{0})
    (e : ∀ β ≤ α, C.carrier → A F β) : Prop :=
  (∀ (β γ : Ordinal.{0}) (hβγ : β ≤ γ) (hγα : γ ≤ α) (x : C.carrier),
    f (F := F) hβγ (e γ hγα x) = e β (hβγ.trans hγα) x) ∧
  (∀ (δ : Ordinal.{0}) (hδ : Order.succ δ ≤ α) (x : C.carrier),
    succEquiv F δ (e (Order.succ δ) hδ x) =
      F.map (e δ ((Order.lt_succ δ).le.trans hδ)) (C.str x))

private theorem isObsPrefix_unique {F : SetFunctor} (C : Coalgebra F)
    {α₁ α₂ : Ordinal.{0}}
    {e₁ : ∀ β ≤ α₁, C.carrier → A F β} {e₂ : ∀ β ≤ α₂, C.carrier → A F β}
    (h₁ : IsObsPrefix C α₁ e₁) (h₂ : IsObsPrefix C α₂ e₂) :
    ∀ (β : Ordinal.{0}) (hβ₁ : β ≤ α₁) (hβ₂ : β ≤ α₂) (x : C.carrier),
      e₁ β hβ₁ x = e₂ β hβ₂ x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β IH =>
    intro hβ₁ hβ₂ x
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hlim
    · exact Subsingleton.elim _ _
    · apply (succEquiv F δ).injective
      rw [h₁.2 δ hβ₁ x, h₂.2 δ hβ₂ x]
      have hfun : e₁ δ ((Order.lt_succ δ).le.trans hβ₁) =
          e₂ δ ((Order.lt_succ δ).le.trans hβ₂) :=
        funext fun y => IH δ (Order.lt_succ δ) _ _ y
      rw [hfun]
    · apply (limitEquiv F hlim).injective
      apply Subtype.ext
      funext i
      rw [limitEquiv_proj, limitEquiv_proj]
      rw [h₁.1 i.toOrd.1 β i.toOrd.2.le hβ₁ x, h₂.1 i.toOrd.1 β i.toOrd.2.le hβ₂ x]
      exact IH i.toOrd.1 i.toOrd.2 _ _ x

private theorem exists_isObsPrefix {F : SetFunctor} (C : Coalgebra F) :
    ∀ α : Ordinal.{0}, ∃ e : ∀ β ≤ α, C.carrier → A F β, IsObsPrefix C α e := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · refine ⟨fun β hβ _ => ?_, ?_, ?_⟩
      · have hβ0 : β = 0 := le_antisymm hβ bot_le
        subst hβ0
        exact (zeroEquiv F).symm PUnit.unit
      · intro β γ hβγ hγ0 x
        have hβ0 : β = 0 := le_antisymm (hβγ.trans hγ0) bot_le
        have hγ0' : γ = 0 := le_antisymm hγ0 bot_le
        subst hβ0; subst hγ0'
        exact Subsingleton.elim _ _
      · intro δ hδ
        exact absurd hδ (not_le_of_gt (lt_of_le_of_lt bot_le (Order.lt_succ δ)))
    · obtain ⟨eδ, heδ⟩ := IH δ (Order.lt_succ δ)
      let eTop : C.carrier → A F (Order.succ δ) :=
        fun x => (succEquiv F δ).symm (F.map (eδ δ le_rfl) (C.str x))
      let e : ∀ β ≤ Order.succ δ, C.carrier → A F β := fun β hβ x =>
        if hlt : β ≤ δ then eδ β hlt x
        else cast (congrArg (A F) (le_antisymm hβ (Order.succ_le_of_lt (lt_of_not_ge hlt))).symm) (eTop x)
      have he_le : ∀ β (hβ : β ≤ δ) x, e β (hβ.trans (Order.le_succ δ)) x = eδ β hβ x := by
        intro β hβ x; simp [e, hβ]
      have he_top : ∀ x, e (Order.succ δ) le_rfl x = eTop x := by
        intro x
        simp [e]
      have hf_top_step : ∀ x, f (F := F) (Order.le_succ δ) (eTop x) = eδ δ le_rfl x := by
        intro x
        rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨δ', rfl⟩ | hdl
        · exact Subsingleton.elim _ _
        · apply (succEquiv F δ').injective
          rw [succEquiv_f_succ (Order.le_succ δ') (eTop x)]
          dsimp only [eTop]
          rw [(succEquiv F (Order.succ δ')).apply_symm_apply]
          rw [← F.map_comp_apply, heδ.2 δ' le_rfl x]
          have hfun : f (F := F) (Order.le_succ δ') ∘ eδ (Order.succ δ') le_rfl =
              eδ δ' (Order.le_succ δ') :=
            funext fun y => heδ.1 δ' (Order.succ δ') (Order.le_succ δ') le_rfl y
          rw [hfun]
        · apply (limitEquiv F hdl).injective
          apply Subtype.ext
          funext i
          rw [limitEquiv_proj, limitEquiv_proj]
          rw [← f_comp i.toOrd.2.le (Order.le_succ δ) (eTop x)]
          have hs_i : Order.succ i.toOrd.1 ≤ δ := (hdl.succ_lt i.toOrd.2).le
          rw [f_comp (Order.le_succ i.toOrd.1) (Order.succ_le_succ i.toOrd.2.le) (eTop x)]
          have hstep : f (F := F) (Order.succ_le_succ i.toOrd.2.le) (eTop x) =
              eδ (Order.succ i.toOrd.1) hs_i x := by
            apply (succEquiv F i.toOrd.1).injective
            rw [succEquiv_f_succ i.toOrd.2.le (eTop x)]
            dsimp only [eTop]
            rw [(succEquiv F δ).apply_symm_apply, ← F.map_comp_apply, heδ.2 i.toOrd.1 hs_i x]
            have hfun : f (F := F) i.toOrd.2.le ∘ eδ δ le_rfl = eδ i.toOrd.1 i.toOrd.2.le :=
              funext fun y => heδ.1 i.toOrd.1 δ i.toOrd.2.le le_rfl y
            rw [hfun]
          rw [hstep, heδ.1 i.toOrd.1 (Order.succ i.toOrd.1) (Order.le_succ _) hs_i x,
            heδ.1 i.toOrd.1 δ i.toOrd.2.le le_rfl x]
      refine ⟨e, ?_, ?_⟩
      · intro β γ hβγ hγ x
        by_cases hγδ : γ ≤ δ
        · have hβδ : β ≤ δ := hβγ.trans hγδ
          rw [he_le γ hγδ x, he_le β hβδ x]
          exact heδ.1 β γ hβγ hγδ x
        · have hγeq : γ = Order.succ δ :=
            le_antisymm hγ (Order.succ_le_of_lt (lt_of_not_ge hγδ))
          subst hγeq
          rw [he_top x]
          by_cases hβδ : β ≤ δ
          · rw [he_le β hβδ x, f_comp hβδ (Order.le_succ δ) (eTop x), hf_top_step x]
            exact heδ.1 β δ hβδ le_rfl x
          · have hβeq : β = Order.succ δ :=
              le_antisymm hβγ (Order.succ_le_of_lt (lt_of_not_ge hβδ))
            subst hβeq
            rw [he_top x, f_id]
      · intro δ' hδ' x
        by_cases hle : Order.succ δ' ≤ δ
        · have hδ'δ : δ' ≤ δ := (Order.lt_succ δ').le.trans hle
          rw [he_le (Order.succ δ') hle x]
          have hfun : e δ' ((Order.lt_succ δ').le.trans hδ') = eδ δ' hδ'δ :=
            funext fun y => he_le δ' hδ'δ y
          rw [hfun]
          exact heδ.2 δ' hle x
        · have hseq : Order.succ δ' = Order.succ δ :=
            le_antisymm hδ' (Order.succ_le_of_lt (lt_of_not_ge hle))
          have hdeq : δ' = δ := Order.succ_injective hseq
          subst δ'
          rw [he_top x]
          have hfun : e δ (Order.le_succ δ) = eδ δ le_rfl :=
            funext fun y => he_le δ le_rfl y
          rw [hfun]
          exact (succEquiv F δ).apply_symm_apply _
    · choose eFam heFam using fun i : α.ToType => IH i.toOrd.1 i.toOrd.2
      let eTop : C.carrier → A F α := fun x =>
        (limitEquiv F hlim).symm ⟨fun i => eFam i i.toOrd.1 le_rfl x, fun i j hij => by
          rw [(heFam j).1 i.toOrd.1 j.toOrd.1 hij le_rfl x]
          exact isObsPrefix_unique C (heFam j) (heFam i) i.toOrd.1 hij le_rfl x⟩
      let e : ∀ β ≤ α, C.carrier → A F β := fun β hβ x =>
        if hlt : β < α then
          let i : α.ToType := Ordinal.ToType.mk ⟨β, hlt⟩
          cast (congrArg (A F) (by simp [i])) (eFam i i.toOrd.1 le_rfl x)
        else
          cast (congrArg (A F) (le_antisymm hβ (not_lt.1 hlt)).symm) (eTop x)
      have he_lt : ∀ (i : α.ToType) x,
          e i.toOrd.1 i.toOrd.2.le x = eFam i i.toOrd.1 le_rfl x := by
        intro i x
        dsimp only [e]
        have hi_lt : i.toOrd.1 < α := i.toOrd.2
        rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
        let j : α.ToType := Ordinal.ToType.mk ⟨i.toOrd.1, hi_lt⟩
        have hj : j.toOrd.1 = i.toOrd.1 := by simp [j]
        have hcast : ∀ (b : Ordinal.{0}) (hb : j.toOrd.1 = b) (hle : b ≤ j.toOrd.1),
            cast (congrArg (A F) hb) (eFam j j.toOrd.1 le_rfl x) = eFam j b hle x := by
          rintro b rfl _; rfl
        rw [hcast i.toOrd.1 hj (le_of_eq hj.symm)]
        exact isObsPrefix_unique C (heFam j) (heFam i) i.toOrd.1 (le_of_eq hj.symm) le_rfl x
      have he_top : ∀ x, e α le_rfl x = eTop x := by
        intro x; simp [e]
      have hf_top : ∀ (i : α.ToType) x,
          f (F := F) i.toOrd.2.le (eTop x) = eFam i i.toOrd.1 le_rfl x := by
        intro i x
        rw [← limitEquiv_proj F hlim]
        dsimp only [eTop]
        rw [(limitEquiv F hlim).apply_symm_apply]
      refine ⟨e, ?_, ?_⟩
      · intro β γ hβγ hγ x
        by_cases hγlt : γ < α
        · have hβlt : β < α := lt_of_le_of_lt hβγ hγlt
          let iβ : α.ToType := Ordinal.ToType.mk ⟨β, hβlt⟩
          let iγ : α.ToType := Ordinal.ToType.mk ⟨γ, hγlt⟩
          have hβeq : iβ.toOrd.1 = β := by simp [iβ]
          have hγeq : iγ.toOrd.1 = γ := by simp [iγ]
          have htrans : ∀ (b c : Ordinal.{0}) (hbc : b ≤ c) (hc : c ≤ α)
              (ib ic : α.ToType) (hb_eq : ib.toOrd.1 = b) (hc_eq : ic.toOrd.1 = c),
              f (F := F) hbc (e c hc x) = e b (hbc.trans hc) x := by
            rintro b c hbc hc ib ic rfl rfl
            rw [he_lt ic x, he_lt ib x, (heFam ic).1 ib.toOrd.1 ic.toOrd.1 hbc le_rfl x]
            exact isObsPrefix_unique C (heFam ic) (heFam ib) ib.toOrd.1 hbc le_rfl x
          exact htrans β γ hβγ hγ iβ iγ hβeq hγeq
        · have hγeq : γ = α := le_antisymm hγ (not_lt.1 hγlt)
          subst γ
          rw [he_top x]
          by_cases hβlt : β < α
          · let iβ : α.ToType := Ordinal.ToType.mk ⟨β, hβlt⟩
            have htrans : ∀ (b : Ordinal.{0}) (hb : b ≤ α) (ib : α.ToType)
                (hb_eq : ib.toOrd.1 = b),
                f (F := F) hb (eTop x) = e b hb x := by
              rintro b hb ib rfl
              rw [hf_top ib x, he_lt ib x]
            exact htrans β hβγ iβ (by simp [iβ])
          · have hβeq : β = α := le_antisymm hβγ (not_lt.1 hβlt)
            subst β
            rw [he_top x, f_id]
      · intro δ hδ x
        have hδs_lt : Order.succ δ < α := by
          rcases eq_or_lt_of_le hδ with heq | hlt
          · exact absurd (hlim.succ_lt (heq ▸ Order.lt_succ δ)) (by rw [heq]; exact lt_irrefl _)
          · exact hlt
        let iS : α.ToType := Ordinal.ToType.mk ⟨Order.succ δ, hδs_lt⟩
        have htrans : ∀ (d : Ordinal.{0}) (hd : Order.succ d ≤ α) (is_ : α.ToType)
            (hseq : is_.toOrd.1 = Order.succ d),
            succEquiv F d (e (Order.succ d) hd x) =
              F.map (e d ((Order.lt_succ d).le.trans hd)) (C.str x) := by
          intro d hd is_ hseq
          have h1 : e (Order.succ d) hd x = cast (congrArg (A F) hseq) (eFam is_ is_.toOrd.1 le_rfl x) := by
            have haux : ∀ (s : Ordinal.{0}) (hs : s ≤ α) (heq : is_.toOrd.1 = s),
                e s hs x = cast (congrArg (A F) heq) (eFam is_ is_.toOrd.1 le_rfl x) := by
              rintro s hs rfl
              exact he_lt is_ x
            exact haux (Order.succ d) hd hseq
          have h_eFam_d : eFam is_ (Order.succ d) (le_of_eq hseq.symm) x =
              cast (congrArg (A F) hseq) (eFam is_ is_.toOrd.1 le_rfl x) := by
            have haux : ∀ (s : Ordinal.{0}) (hs : s ≤ is_.toOrd.1) (heq : is_.toOrd.1 = s),
                eFam is_ s hs x = cast (congrArg (A F) heq) (eFam is_ is_.toOrd.1 le_rfl x) := by
              rintro s hs rfl; rfl
            exact haux (Order.succ d) (le_of_eq hseq.symm) hseq
          rw [h1, ← h_eFam_d, (heFam is_).2 d (le_of_eq hseq.symm) x]
          have hfun : eFam is_ d ((Order.lt_succ d).le.trans (le_of_eq hseq.symm)) =
              e d ((Order.lt_succ d).le.trans hd) := by
            funext y
            let iD : α.ToType := Ordinal.ToType.mk ⟨d, lt_of_lt_of_le (Order.lt_succ d) (hseq ▸ is_.toOrd.2.le)⟩
            have haux2 : ∀ (b : Ordinal.{0}) (hb : b ≤ α) (hb' : b ≤ is_.toOrd.1)
                (ib : α.ToType) (heq : ib.toOrd.1 = b),
                eFam is_ b hb' y = e b hb y := by
              rintro b hb hb' ib rfl
              rw [he_lt ib y]
              exact isObsPrefix_unique C (heFam is_) (heFam ib) ib.toOrd.1 hb' le_rfl y
            exact haux2 d ((Order.lt_succ d).le.trans hd)
              ((Order.lt_succ d).le.trans (le_of_eq hseq.symm)) iD (by simp [iD])
          rw [hfun]
        exact htrans δ hδ iS (by simp [iS])

/-- Canonical observation map `obs C α : C.carrier → A F α` of a coalgebra `C`. -/
def obs {F : SetFunctor} (C : Coalgebra F) (α : Ordinal.{0}) : C.carrier → A F α :=
  (exists_isObsPrefix C α).choose α le_rfl

theorem f_obs {F : SetFunctor} (C : Coalgebra F) {α β : Ordinal.{0}} (h : α ≤ β)
    (x : C.carrier) :
    f (F := F) h (obs C β x) = obs C α x := by
  have hβ := (exists_isObsPrefix C β).choose_spec
  have hα := (exists_isObsPrefix C α).choose_spec
  rw [obs, hβ.1 α β h le_rfl x]
  exact isObsPrefix_unique C hβ hα α h le_rfl x

theorem obs_succ {F : SetFunctor} (C : Coalgebra F) (α : Ordinal.{0}) (x : C.carrier) :
    succEquiv F α (obs C (Order.succ α) x) = F.map (obs C α) (C.str x) := by
  have hS := (exists_isObsPrefix C (Order.succ α)).choose_spec
  have hA := (exists_isObsPrefix C α).choose_spec
  rw [obs, hS.2 α le_rfl x]
  have hfun : (exists_isObsPrefix C (Order.succ α)).choose α (Order.le_succ α) = obs C α :=
    funext fun y => isObsPrefix_unique C hS hA α (Order.le_succ α) le_rfl y
  rw [hfun]

theorem obs_hom {F : SetFunctor} {C D : Coalgebra F} (h : CoalgebraHom C D) :
    ∀ (α : Ordinal.{0}) (x : C.carrier), obs D α (h.toFun x) = obs C α x := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro x
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · exact Subsingleton.elim _ _
    · apply (succEquiv F δ).injective
      rw [obs_succ, obs_succ, h.comm x, ← F.map_comp_apply]
      have hfun : obs D δ ∘ h.toFun = obs C δ := funext (IH δ (Order.lt_succ δ))
      rw [hfun]
    · apply (limitEquiv F hlim).injective
      apply Subtype.ext
      funext i
      rw [limitEquiv_proj, limitEquiv_proj, f_obs, f_obs]
      exact IH i.toOrd.1 i.toOrd.2 x

/-- Adámek's finality theorem: if `F` stabilizes at `γ`, then `A F γ` with structure map
`(succEquiv F γ) ∘ (f_γ^{γ+1})⁻¹` is a final `F`-coalgebra, and its observations satisfy
`obs Ω α = f_α^γ` for all `α ≤ γ`. -/
def finalCoalgebraOfStabilizesAt {F : SetFunctor} {γ : Ordinal.{0}}
    (hγ : StabilizesAt F γ) : FinalCoalgebra F :=
  let e : A F (Order.succ γ) ≃ A F γ := Equiv.ofBijective _ hγ
  let Ω : Coalgebra F :=
    { carrier := A F γ
      str := fun x => succEquiv F γ (e.symm x) }
  have hobs_le : ∀ (α : Ordinal.{0}) (hαγ : α ≤ γ) (x : A F γ),
      obs Ω α x = f (F := F) hαγ x := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α IH =>
      intro hαγ x
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
      · exact Subsingleton.elim _ _
      · apply (succEquiv F δ).injective
        rw [obs_succ]
        have hδγ : δ ≤ γ := (Order.lt_succ δ).le.trans hαγ
        have hfun : obs Ω δ = f (F := F) hδγ := funext (IH δ (Order.lt_succ δ) hδγ)
        rw [hfun]
        dsimp only [Ω]
        rw [← succEquiv_f_succ hδγ (e.symm x)]
        have hstep : f (F := F) (Order.succ_le_succ hδγ) (e.symm x) = f (F := F) hαγ x := by
          rw [f_comp hαγ (Order.le_succ γ) (e.symm x)]
          have he : f (F := F) (Order.le_succ γ) (e.symm x) = x := e.apply_symm_apply x
          rw [he]
        rw [hstep]
      · apply (limitEquiv F hlim).injective
        apply Subtype.ext
        funext i
        rw [limitEquiv_proj, limitEquiv_proj, f_obs, ← f_comp i.toOrd.2.le hαγ x]
        exact IH i.toOrd.1 i.toOrd.2 (i.toOrd.2.le.trans hαγ) x
  { coalg := Ω
    toFinal := fun C =>
      { toFun := obs C γ
        comm := fun x => by
          dsimp only [Ω]
          have hpre : e.symm (obs C γ x) = obs C (Order.succ γ) x := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact (f_obs C (Order.le_succ γ) x).symm
          rw [hpre, obs_succ] }
    unique := fun C h₁ h₂ => by
      funext x
      have h1 : h₁.toFun x = obs C γ x := by
        have := obs_hom h₁ γ x
        rw [hobs_le γ le_rfl, f_id] at this
        exact this
      have h2 : h₂.toFun x = obs C γ x := by
        have := obs_hom h₂ γ x
        rw [hobs_le γ le_rfl, f_id] at this
        exact this
      exact h1.trans h2.symm }

theorem obs_finalOfStabilizesAt {F : SetFunctor} {γ : Ordinal.{0}}
    (hγ : StabilizesAt F γ) {α : Ordinal.{0}} (hαγ : α ≤ γ) (x : A F γ) :
    obs (finalCoalgebraOfStabilizesAt hγ).coalg α x = f (F := F) hαγ x := by
  have h := obs_hom ((finalCoalgebraOfStabilizesAt hγ).toFinal (finalCoalgebraOfStabilizesAt hγ).coalg) α x
  have hid : ((finalCoalgebraOfStabilizesAt hγ).toFinal (finalCoalgebraOfStabilizesAt hγ).coalg).toFun = id := by
    exact (finalCoalgebraOfStabilizesAt hγ).unique _ _ ⟨id, fun y => by simp⟩
  have hobs_id : obs (finalCoalgebraOfStabilizesAt hγ).coalg γ x = x := by
    exact congrFun hid x
  rw [← f_obs (finalCoalgebraOfStabilizesAt hγ).coalg hαγ x, hobs_id]

/-- Lambek's Lemma: the structure map `Ω.coalg.str : Ω.coalg.carrier → F.obj Ω.coalg.carrier`
of any final `F`-coalgebra is an equivalence. -/
def lambekEquiv {F : SetFunctor} (Ω : FinalCoalgebra F) :
    Ω.coalg.carrier ≃ F.obj Ω.coalg.carrier :=
  let FΩ : Coalgebra F :=
    { carrier := F.obj Ω.coalg.carrier
      str := F.map Ω.coalg.str }
  let invHom : CoalgebraHom FΩ Ω.coalg := Ω.toFinal FΩ
  let compHom : CoalgebraHom Ω.coalg Ω.coalg :=
    { toFun := invHom.toFun ∘ Ω.coalg.str
      comm := fun x => by
        dsimp only [Function.comp_def]
        rw [invHom.comm (Ω.coalg.str x)]
        dsimp only [FΩ]
        rw [← F.map_comp_apply]
        rfl }
  let idHom : CoalgebraHom Ω.coalg Ω.coalg :=
    { toFun := id
      comm := fun x => by simp }
  have hleft : invHom.toFun ∘ Ω.coalg.str = id := Ω.unique Ω.coalg compHom idHom
  { toFun := Ω.coalg.str
    invFun := invHom.toFun
    left_inv := fun x => congrFun hleft x
    right_inv := fun u => by
      have hc := invHom.comm u
      dsimp only [FΩ] at hc
      rw [hc, ← F.map_comp_apply, hleft, F.map_id_apply] }

@[simp]
theorem lambekEquiv_apply {F : SetFunctor} (Ω : FinalCoalgebra F) (x : Ω.coalg.carrier) :
    lambekEquiv Ω x = Ω.coalg.str x := rfl

theorem obs_succ_lambekSymm {F : SetFunctor} (Ω : FinalCoalgebra F) (α : Ordinal.{0})
    (u : F.obj Ω.coalg.carrier) :
    succEquiv F α (obs Ω.coalg (Order.succ α) ((lambekEquiv Ω).symm u)) =
      F.map (obs Ω.coalg α) u := by
  rw [obs_succ]
  have h : Ω.coalg.str ((lambekEquiv Ω).symm u) = u := (lambekEquiv Ω).apply_symm_apply u
  rw [h]

end Coalgebras

section SpectrumInvariants

/-- `α` is the first stage where `f_α^{α+1}` is injective (`Mon(F) = α`). -/
def MonIs (F : SetFunctor) (α : Ordinal.{0}) : Prop :=
  Function.Injective (f (F := F) (Order.le_succ α)) ∧
  ∀ β < α, ¬ Function.Injective (f (F := F) (Order.le_succ β))

/-- `α` is the first stage where the final-coalgebra observation `b_α : Ω → A F α` is injective
(`μ_fin(F) = α`). -/
def MuFinIs (F : SetFunctor) (Ω : FinalCoalgebra F) (α : Ordinal.{0}) : Prop :=
  Function.Injective (obs Ω.coalg α) ∧
  ∀ β < α, ¬ Function.Injective (obs Ω.coalg β)

/-- The conjectured Adámek–Koubek–Palm (2016) / Adámek–Milius–Moss (2025) stabilization spectrum:
`S_AKP = {0, 1} ∪ Reg ∪ {α + β | α, β ∈ Reg, β ≤ α}` (where `Reg` consists of initial ordinals
`κ.ord` of infinite regular cardinals `κ`). -/
def IsRegOrdinal (α : Ordinal.{0}) : Prop :=
  ∃ κ : Cardinal.{0}, κ.IsRegular ∧ α = κ.ord

def InAKPSpectrum (γ : Ordinal.{0}) : Prop :=
  γ = 0 ∨ γ = 1 ∨ IsRegOrdinal γ ∨
    ∃ α β : Ordinal.{0}, IsRegOrdinal α ∧ IsRegOrdinal β ∧ β ≤ α ∧ γ = α + β

/-- `ω * 3` is NOT in `S_AKP`! -/
theorem omega_mul_three_not_in_AKP : ¬ InAKPSpectrum (Ordinal.omega0 * 3) := by
  have hω_pos : (0 : Ordinal.{0}) < Ordinal.omega0 := Ordinal.omega0_pos
  have h3_eq : (3 : Ordinal.{0}) = 1 + 1 + 1 := by
    rw [← Nat.cast_ofNat (R := Ordinal.{0}) (n := 3)]
    have hnat : (3 : ℕ) = 1 + 1 + 1 := rfl
    rw [hnat, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have h3 : Ordinal.omega0 * 3 = Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 := by
    rw [h3_eq, mul_add, mul_add, mul_one]
  have hcard : (Ordinal.omega0 * 3).card ≤ Cardinal.aleph0 := by
    rw [Ordinal.card_mul, Ordinal.card_omega0]
    have h3c : (3 : Ordinal.{0}).card = 3 := by simp
    rw [h3c]
    exact (Cardinal.mul_le_max Cardinal.aleph0 3).trans (by simp)
  have hreg_eq_omega : ∀ {α : Ordinal.{0}}, IsRegOrdinal α → α ≤ Ordinal.omega0 * 3 →
      α = Ordinal.omega0 := by
    rintro α ⟨κ, hκ, rfl⟩ hle
    have hκ_ge : Cardinal.aleph0 ≤ κ := hκ.aleph0_le
    have hκ_le : κ ≤ Cardinal.aleph0 := by
      calc κ = κ.ord.card := (Cardinal.card_ord κ).symm
        _ ≤ (Ordinal.omega0 * 3).card := Ordinal.card_le_card hle
        _ ≤ Cardinal.aleph0 := hcard
    have hκ_eq : κ = Cardinal.aleph0 := le_antisymm hκ_le hκ_ge
    subst hκ_eq
    exact Cardinal.ord_aleph0
  rintro (h0 | h1 | hreg | ⟨α, β, hα, hβ, _, hsum⟩)
  · have hpos : (0 : Ordinal.{0}) < Ordinal.omega0 * 3 := by
      rw [h3]
      exact lt_of_lt_of_le hω_pos (le_self_add.trans le_self_add)
    exact ne_of_gt hpos h0
  · have hgt : (1 : Ordinal.{0}) < Ordinal.omega0 * 3 := by
      have h1ω : (1 : Ordinal.{0}) < Ordinal.omega0 := by simp
      rw [h3]
      exact lt_of_lt_of_le h1ω (le_self_add.trans le_self_add)
    exact ne_of_gt hgt h1
  · have heq := hreg_eq_omega hreg le_rfl
    have hlt : Ordinal.omega0 < Ordinal.omega0 * 3 := by
      rw [h3]
      have h1 : Ordinal.omega0 < Ordinal.omega0 + Ordinal.omega0 :=
        lt_add_of_pos_right _ hω_pos
      exact lt_of_lt_of_le h1 le_self_add
    exact ne_of_gt hlt heq
  · have hαle : α ≤ Ordinal.omega0 * 3 := by rw [hsum]; exact le_self_add
    have hβle : β ≤ Ordinal.omega0 * 3 := by rw [hsum]; exact le_add_self
    have hαeq := hreg_eq_omega hα hαle
    have hβeq := hreg_eq_omega hβ hβle
    rw [hαeq, hβeq] at hsum
    have hlt : Ordinal.omega0 + Ordinal.omega0 < Ordinal.omega0 * 3 := by
      rw [h3]
      exact lt_add_of_pos_right _ hω_pos
    exact ne_of_gt hlt hsum

end SpectrumInvariants

end ZfcAkpCounterexample.Abstract
