import ZfcAkpCounterexample.Base.SmallCodes

/-!
# The Shifting Large-Support Quotient Functor `F_shift = G ⊔ K_shift`

Defines:
- `HSeq X := { A : ℕ → Set X // ∀ n, #(A n) = lift hCard }`
- `eqFinSetoid X` (`∃ N, ∀ n ≥ N, A.1 n = B.1 n`), `KShift X := Quotient (eqFinSetoid X)`
- `FShift : SetFunctor` (`X ↦ boundedP.obj X ⊕ KShift X`), with cofinite good-tail repair and
  infinite bad-index collapse to `Sum.inl (boundedP_empty Y)`
- Canonical natural inclusion `inclG : boundedP ⇒ FShift` and natural retraction
  `retractG : FShift ⇒ boundedP`
- Induced terminal-sequence chain maps `inclChain α : A boundedP α → A FShift α` and
  `retractChain α : A FShift α → A boundedP α` with `retractChain α (inclChain α x) = x`
- Exact agreement `inclChain_bijective_of_le_kappaOrd` for all `α ≤ kappaOrd`
-/

noncomputable section

open Classical Cardinal Ordinal ZfcAkpCounterexample.Abstract ZfcAkpCounterexample.Jump
open ZfcAkpCounterexample.Base

namespace ZfcAkpCounterexample.Shift

/-- A sequence of `h`-sized subsets of `X`. -/
abbrev HSeq (X : Type 1) : Type 1 :=
  { A : ℕ → Set X // ∀ n : ℕ, Cardinal.mk (A n) = Cardinal.lift.{1, 0} hCard }

/-- Eventual equality (`=_fin`) on `HSeq X`. -/
def eqFinRel {X : Type 1} (A B : HSeq X) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A.1 n = B.1 n

theorem eqFinRel_equivalence (X : Type 1) : Equivalence (@eqFinRel X) where
  refl _ := ⟨0, fun _ _ => rfl⟩
  symm := fun ⟨N, hN⟩ => ⟨N, fun n hn => (hN n hn).symm⟩
  trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ =>
    ⟨max N₁ N₂, fun n hn =>
      (h₁ n ((le_max_left N₁ N₂).trans hn)).trans (h₂ n ((le_max_right N₁ N₂).trans hn))⟩

def eqFinSetoid (X : Type 1) : Setoid (HSeq X) :=
  ⟨eqFinRel, eqFinRel_equivalence X⟩

/-- The quotient `K_shift(X) = HSeq(X) / =_fin`. -/
abbrev KShift (X : Type 1) : Type 1 :=
  Quotient (eqFinSetoid X)

/-- A map `g : X → Y` has a cofinite good tail on `A : HSeq X` iff `g '' A n` has cardinality `h`
for all sufficiently large `n`. -/
def GoodTail {X Y : Type 1} (g : X → Y) (A : HSeq X) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Cardinal.mk (g '' A.1 n) = Cardinal.lift.{1, 0} hCard

theorem goodTail_congr {X Y : Type 1} (g : X → Y) {A B : HSeq X} (hAB : eqFinRel A B) :
    GoodTail g A ↔ GoodTail g B := by
  rcases hAB with ⟨M, hM⟩
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨max M N, fun n hn => ?_⟩
    rw [← hM n ((le_max_left M N).trans hn)]
    exact hN n ((le_max_right M N).trans hn)
  · rintro ⟨N, hN⟩
    refine ⟨max M N, fun n hn => ?_⟩
    rw [hM n ((le_max_left M N).trans hn)]
    exact hN n ((le_max_right M N).trans hn)

/-- Repair a sequence with a cofinite good tail under `g` into an element of `HSeq Y`. -/
def repairSeq {X Y : Type 1} (g : X → Y) (A : HSeq X) (hg : GoodTail g A) : HSeq Y :=
  let N := Classical.choose hg
  have hN := Classical.choose_spec hg
  ⟨fun n => if N ≤ n then g '' A.1 n else g '' A.1 N, fun n => by
    by_cases hn : N ≤ n
    · simp only [hn, ↓reduceIte]; exact hN n hn
    · simp only [hn, ↓reduceIte]; exact hN N le_rfl⟩

theorem repairSeq_eq_of_ge {X Y : Type 1} (g : X → Y) (A : HSeq X) (hg : GoodTail g A)
    {n : ℕ} (hn : Classical.choose hg ≤ n) :
    (repairSeq g A hg).1 n = g '' A.1 n := by
  dsimp only [repairSeq]
  simp only [hn, ↓reduceIte]

/-- Action of `F_shift` on morphisms. -/
def fShiftMap {X Y : Type 1} (g : X → Y) : Sum (boundedP.obj X) (KShift X) → Sum (boundedP.obj Y) (KShift Y)
  | Sum.inl s => Sum.inl (boundedP.map g s)
  | Sum.inr q =>
    Quotient.liftOn q
      (fun A =>
        if hg : GoodTail g A then Sum.inr (Quotient.mk (eqFinSetoid Y) (repairSeq g A hg))
        else Sum.inl (boundedP_empty Y))
      (fun A B hAB => by
        have hiff : GoodTail g A ↔ GoodTail g B := goodTail_congr g hAB
        by_cases hgA : GoodTail g A
        · have hgB : GoodTail g B := hiff.1 hgA
          simp only [hgA, hgB, ↓reduceDIte]
          congr 1
          apply Quotient.sound
          rcases hAB with ⟨M, hM⟩
          refine ⟨max M (max (Classical.choose hgA) (Classical.choose hgB)), fun n hn => ?_⟩
          have h1 : M ≤ n := (le_max_left _ _).trans hn
          have h2 : Classical.choose hgA ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
          have h3 : Classical.choose hgB ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
          rw [repairSeq_eq_of_ge g A hgA h2, repairSeq_eq_of_ge g B hgB h3, hM n h1]
        · have hgB : ¬ GoodTail g B := fun h => hgA (hiff.2 h)
          simp only [hgA, hgB, ↓reduceDIte])

theorem fShiftMap_id {X : Type 1} (u : Sum (boundedP.obj X) (KShift X)) :
    fShiftMap id u = u := by
  rcases u with s | q
  · exact congrArg Sum.inl (boundedP.map_id s)
  · refine Quotient.inductionOn q fun A => ?_
    have hgood : GoodTail (id : X → X) A := ⟨0, fun n _ => by simpa using A.2 n⟩
    change (if hg : GoodTail id A then Sum.inr (Quotient.mk (eqFinSetoid X) (repairSeq id A hg))
      else Sum.inl (boundedP_empty X)) = Sum.inr (Quotient.mk (eqFinSetoid X) A)
    simp only [hgood, ↓reduceDIte]
    congr 1
    apply Quotient.sound
    refine ⟨Classical.choose hgood, fun n hn => ?_⟩
    rw [repairSeq_eq_of_ge id A hgood hn]
    exact Set.image_id (A.1 n)

theorem fShiftMap_comp {X Y Z : Type 1} (g₂ : Y → Z) (g₁ : X → Y)
    (u : Sum (boundedP.obj X) (KShift X)) :
    fShiftMap (g₂ ∘ g₁) u = fShiftMap g₂ (fShiftMap g₁ u) := by
  rcases u with s | q
  · exact congrArg Sum.inl (boundedP.map_comp g₂ g₁ s)
  · refine Quotient.inductionOn q fun A => ?_
    change (if hg : GoodTail (g₂ ∘ g₁) A then Sum.inr (Quotient.mk (eqFinSetoid Z) (repairSeq (g₂ ∘ g₁) A hg))
      else Sum.inl (boundedP_empty Z)) =
      fShiftMap g₂ (if hg₁ : GoodTail g₁ A then Sum.inr (Quotient.mk (eqFinSetoid Y) (repairSeq g₁ A hg₁))
        else Sum.inl (boundedP_empty Y))
    by_cases hg₁ : GoodTail g₁ A
    · simp only [hg₁, ↓reduceDIte]
      let A' : HSeq Y := repairSeq g₁ A hg₁
      have hiff : GoodTail (g₂ ∘ g₁) A ↔ GoodTail g₂ A' := by
        constructor
        · rintro ⟨N, hN⟩
          refine ⟨max N (Classical.choose hg₁), fun n hn => ?_⟩
          have h1 : N ≤ n := (le_max_left _ _).trans hn
          have h2 : Classical.choose hg₁ ≤ n := (le_max_right _ _).trans hn
          rw [repairSeq_eq_of_ge g₁ A hg₁ h2, ← Set.image_comp]
          exact hN n h1
        · rintro ⟨N, hN⟩
          refine ⟨max N (Classical.choose hg₁), fun n hn => ?_⟩
          have h1 : N ≤ n := (le_max_left _ _).trans hn
          have h2 : Classical.choose hg₁ ≤ n := (le_max_right _ _).trans hn
          have := hN n h1
          rw [repairSeq_eq_of_ge g₁ A hg₁ h2, ← Set.image_comp] at this
          exact this
      by_cases hg12 : GoodTail (g₂ ∘ g₁) A
      · have hg₂ : GoodTail g₂ A' := hiff.1 hg12
        simp only [hg12, ↓reduceDIte]
        change Sum.inr (Quotient.mk (eqFinSetoid Z) (repairSeq (g₂ ∘ g₁) A hg12)) =
          if hg : GoodTail g₂ A' then Sum.inr (Quotient.mk (eqFinSetoid Z) (repairSeq g₂ A' hg))
          else Sum.inl (boundedP_empty Z)
        simp only [hg₂, ↓reduceDIte]
        congr 1
        apply Quotient.sound
        refine ⟨max (Classical.choose hg₁) (max (Classical.choose hg₂) (Classical.choose hg12)), fun n hn => ?_⟩
        have h1 : Classical.choose hg₁ ≤ n := (le_max_left _ _).trans hn
        have h2 : Classical.choose hg₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have h3 : Classical.choose hg12 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        rw [repairSeq_eq_of_ge (g₂ ∘ g₁) A hg12 h3, repairSeq_eq_of_ge g₂ A' hg₂ h2,
            repairSeq_eq_of_ge g₁ A hg₁ h1, Set.image_comp]
      · have hg₂ : ¬ GoodTail g₂ A' := fun h => hg12 (hiff.2 h)
        simp only [hg12, ↓reduceDIte]
        change Sum.inl (boundedP_empty Z) =
          if hg : GoodTail g₂ A' then Sum.inr (Quotient.mk (eqFinSetoid Z) (repairSeq g₂ A' hg))
          else Sum.inl (boundedP_empty Z)
        simp only [hg₂, ↓reduceDIte]
    · simp only [hg₁, ↓reduceDIte]
      have hg12 : ¬ GoodTail (g₂ ∘ g₁) A := by
        rintro ⟨N, hN⟩
        apply hg₁
        refine ⟨N, fun n hn => ?_⟩
        apply le_antisymm
        · exact Cardinal.mk_image_le.trans (A.2 n).le
        · have hle : Cardinal.mk ((g₂ ∘ g₁) '' A.1 n) ≤ Cardinal.mk (g₁ '' A.1 n) := by
            rw [Set.image_comp]
            exact Cardinal.mk_image_le
          exact (hN n hn).symm.le.trans hle
      simp only [hg12, ↓reduceDIte]
      exact congrArg Sum.inl (boundedP_map_empty g₂).symm

/-- The shifting large-support quotient functor `F_shift = G ⊔ K_shift`. -/
def FShift : SetFunctor where
  obj X := Sum (boundedP.obj X) (KShift X)
  map g := fShiftMap g
  map_id := fShiftMap_id
  map_comp := fShiftMap_comp

@[simp]
theorem FShift_map_inl {X Y : Type 1} (g : X → Y) (s : boundedP.obj X) :
    FShift.map g (Sum.inl s) = Sum.inl (boundedP.map g s) := rfl

theorem FShift_map_inr_of_good {X Y : Type 1} (g : X → Y) (A : HSeq X) (hg : GoodTail g A) :
    FShift.map g (Sum.inr (Quotient.mk (eqFinSetoid X) A)) =
      Sum.inr (Quotient.mk (eqFinSetoid Y) (repairSeq g A hg)) := by
  change (if h : GoodTail g A then Sum.inr (Quotient.mk (eqFinSetoid Y) (repairSeq g A h))
    else Sum.inl (boundedP_empty Y)) = _
  simp only [hg, ↓reduceDIte]

theorem FShift_map_inr_of_not_good {X Y : Type 1} (g : X → Y) (A : HSeq X) (hg : ¬ GoodTail g A) :
    FShift.map g (Sum.inr (Quotient.mk (eqFinSetoid X) A)) = Sum.inl (boundedP_empty Y) := by
  change (if h : GoodTail g A then Sum.inr (Quotient.mk (eqFinSetoid Y) (repairSeq g A h))
    else Sum.inl (boundedP_empty Y)) = _
  simp only [hg, ↓reduceDIte]

/-- If `#X < lift hCard`, then `KShift X` is empty. -/
theorem isEmpty_KShift_of_card_lt {X : Type 1} (hX : Cardinal.mk X < Cardinal.lift.{1, 0} hCard) :
    IsEmpty (KShift X) := by
  refine ⟨fun q => Quotient.inductionOn q fun A => ?_⟩
  have hle : Cardinal.mk (A.1 0) ≤ Cardinal.mk X := Cardinal.mk_subtype_le _
  rw [A.2 0] at hle
  exact not_lt_of_ge hle hX

/-- Natural inclusion `inclG : G ⇒ F_shift`. -/
def inclG (X : Type 1) (s : boundedP.obj X) : FShift.obj X := Sum.inl s

/-- Natural retraction `retractG : F_shift ⇒ G` sending `K_shift` to `∅`. -/
def retractG (X : Type 1) : FShift.obj X → boundedP.obj X
  | Sum.inl s => s
  | Sum.inr _ => boundedP_empty X

@[simp]
theorem retractG_inclG {X : Type 1} (s : boundedP.obj X) :
    retractG X (inclG X s) = s := rfl

theorem inclG_natural {X Y : Type 1} (g : X → Y) (s : boundedP.obj X) :
    FShift.map g (inclG X s) = inclG Y (boundedP.map g s) := rfl

theorem retractG_natural {X Y : Type 1} (g : X → Y) (u : FShift.obj X) :
    boundedP.map g (retractG X u) = retractG Y (FShift.map g u) := by
  rcases u with s | q
  · rfl
  · refine Quotient.inductionOn q fun A => ?_
    by_cases hg : GoodTail g A
    · rw [FShift_map_inr_of_good g A hg]
      exact boundedP_map_empty g
    · rw [FShift_map_inr_of_not_good g A hg]
      exact boundedP_map_empty g

theorem inclG_bijective_of_card_lt {X : Type 1} (hX : Cardinal.mk X < Cardinal.lift.{1, 0} hCard) :
    Function.Bijective (inclG X) := by
  have : IsEmpty (KShift X) := isEmpty_KShift_of_card_lt hX
  refine ⟨fun s₁ s₂ h => Sum.inl.inj h, fun u => ?_⟩
  rcases u with s | q
  · exact ⟨s, rfl⟩
  · exact isEmptyElim q

section ChainComparison

/-- Induced chain map between terminal sequences from a natural transformation `η : F₁ ⇒ F₂`. -/
private def IsNatChainPrefix {F₁ F₂ : SetFunctor}
    (η : ∀ X : Type 1, F₁.obj X → F₂.obj X) (α : Ordinal.{0})
    (φ : ∀ β ≤ α, A F₁ β → A F₂ β) : Prop :=
  (∀ (β γ : Ordinal.{0}) (hβγ : β ≤ γ) (hγα : γ ≤ α) (x : A F₁ γ),
    f (F := F₂) hβγ (φ γ hγα x) = φ β (hβγ.trans hγα) (f (F := F₁) hβγ x)) ∧
  (∀ (δ : Ordinal.{0}) (hδ : Order.succ δ ≤ α) (x : A F₁ (Order.succ δ)),
    succEquiv F₂ δ (φ (Order.succ δ) hδ x) =
      F₂.map (φ δ ((Order.lt_succ δ).le.trans hδ)) (η (A F₁ δ) (succEquiv F₁ δ x)))

private theorem isNatChainPrefix_unique {F₁ F₂ : SetFunctor}
    (η : ∀ X : Type 1, F₁.obj X → F₂.obj X)
    {α₁ α₂ : Ordinal.{0}}
    {φ₁ : ∀ β ≤ α₁, A F₁ β → A F₂ β} {φ₂ : ∀ β ≤ α₂, A F₁ β → A F₂ β}
    (h₁ : IsNatChainPrefix η α₁ φ₁) (h₂ : IsNatChainPrefix η α₂ φ₂) :
    ∀ (β : Ordinal.{0}) (hβ₁ : β ≤ α₁) (hβ₂ : β ≤ α₂) (x : A F₁ β),
      φ₁ β hβ₁ x = φ₂ β hβ₂ x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β IH =>
    intro hβ₁ hβ₂ x
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hlim
    · exact Subsingleton.elim _ _
    · apply (succEquiv F₂ δ).injective
      rw [h₁.2 δ hβ₁ x, h₂.2 δ hβ₂ x]
      have hfun : φ₁ δ ((Order.lt_succ δ).le.trans hβ₁) = φ₂ δ ((Order.lt_succ δ).le.trans hβ₂) :=
        funext fun y => IH δ (Order.lt_succ δ) _ _ y
      rw [hfun]
    · apply (limitEquiv F₂ hlim).injective
      apply Subtype.ext
      funext i
      rw [limitEquiv_proj, limitEquiv_proj]
      rw [h₁.1 i.toOrd.1 β i.toOrd.2.le hβ₁ x, h₂.1 i.toOrd.1 β i.toOrd.2.le hβ₂ x]
      exact IH i.toOrd.1 i.toOrd.2 _ _ _

private theorem exists_isNatChainPrefix {F₁ F₂ : SetFunctor}
    (η : ∀ X : Type 1, F₁.obj X → F₂.obj X)
    (hη : ∀ {X Y : Type 1} (g : X → Y) (u : F₁.obj X), F₂.map g (η X u) = η Y (F₁.map g u)) :
    ∀ α : Ordinal.{0}, ∃ φ : ∀ β ≤ α, A F₁ β → A F₂ β, IsNatChainPrefix η α φ := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · refine ⟨fun β hβ _ => ?_, ?_, ?_⟩
      · have hβ0 : β = 0 := le_antisymm hβ bot_le
        subst hβ0
        exact (zeroEquiv F₂).symm PUnit.unit
      · intro β γ hβγ hγ0 _
        have hβ0 : β = 0 := le_antisymm (hβγ.trans hγ0) bot_le
        subst hβ0
        exact Subsingleton.elim _ _
      · intro δ hδ
        exact absurd hδ (not_le_of_gt (lt_of_le_of_lt bot_le (Order.lt_succ δ)))
    · obtain ⟨φδ, hφδ⟩ := IH δ (Order.lt_succ δ)
      let φTop : A F₁ (Order.succ δ) → A F₂ (Order.succ δ) :=
        fun x => (succEquiv F₂ δ).symm (F₂.map (φδ δ le_rfl) (η (A F₁ δ) (succEquiv F₁ δ x)))
      let φ : ∀ β ≤ Order.succ δ, A F₁ β → A F₂ β := fun β hβ x =>
        if hlt : β ≤ δ then φδ β hlt x
        else cast (congrArg (A F₂) (le_antisymm hβ (Order.succ_le_of_lt (lt_of_not_ge hlt))).symm)
          (φTop (cast (congrArg (A F₁) (le_antisymm hβ (Order.succ_le_of_lt (lt_of_not_ge hlt)))) x))
      have hφ_le : ∀ β (hβ : β ≤ δ) x, φ β (hβ.trans (Order.le_succ δ)) x = φδ β hβ x := by
        intro β hβ x; simp [φ, hβ]
      have hφ_top : ∀ x, φ (Order.succ δ) le_rfl x = φTop x := by
        intro x; simp [φ]
      have hf_top_step : ∀ x, f (F := F₂) (Order.le_succ δ) (φTop x) =
          φδ δ le_rfl (f (F := F₁) (Order.le_succ δ) x) := by
        intro x
        rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨δ', rfl⟩ | hdl
        · exact Subsingleton.elim _ _
        · apply (succEquiv F₂ δ').injective
          rw [succEquiv_f_succ (Order.le_succ δ') (φTop x)]
          dsimp only [φTop]
          rw [(succEquiv F₂ (Order.succ δ')).apply_symm_apply, ← F₂.map_comp_apply]
          have hfun : f (F := F₂) (Order.le_succ δ') ∘ φδ (Order.succ δ') le_rfl =
              φδ δ' (Order.le_succ δ') ∘ f (F := F₁) (Order.le_succ δ') :=
            funext fun y => hφδ.1 δ' (Order.succ δ') (Order.le_succ δ') le_rfl y
          rw [hfun, F₂.map_comp_apply, hη, ← succEquiv_f_succ (Order.le_succ δ') x]
          exact (hφδ.2 δ' le_rfl (f (F := F₁) (Order.le_succ (Order.succ δ')) x)).symm
        · apply (limitEquiv F₂ hdl).injective
          apply Subtype.ext
          funext i
          rw [limitEquiv_proj, limitEquiv_proj]
          rw [← f_comp i.toOrd.2.le (Order.le_succ δ) (φTop x)]
          have hs_i : Order.succ i.toOrd.1 ≤ δ := (hdl.succ_lt i.toOrd.2).le
          rw [f_comp (Order.le_succ i.toOrd.1) (Order.succ_le_succ i.toOrd.2.le) (φTop x)]
          have hstep : f (F := F₂) (Order.succ_le_succ i.toOrd.2.le) (φTop x) =
              φδ (Order.succ i.toOrd.1) hs_i (f (F := F₁) (Order.succ_le_succ i.toOrd.2.le) x) := by
            apply (succEquiv F₂ i.toOrd.1).injective
            rw [succEquiv_f_succ i.toOrd.2.le (φTop x)]
            dsimp only [φTop]
            rw [(succEquiv F₂ δ).apply_symm_apply, ← F₂.map_comp_apply]
            have hfun : f (F := F₂) i.toOrd.2.le ∘ φδ δ le_rfl =
                φδ i.toOrd.1 i.toOrd.2.le ∘ f (F := F₁) i.toOrd.2.le :=
              funext fun y => hφδ.1 i.toOrd.1 δ i.toOrd.2.le le_rfl y
            rw [hfun, F₂.map_comp_apply, hη, ← succEquiv_f_succ i.toOrd.2.le x]
            exact (hφδ.2 i.toOrd.1 hs_i _).symm
          rw [hstep, hφδ.1 i.toOrd.1 (Order.succ i.toOrd.1) (Order.le_succ _) hs_i,
              hφδ.1 i.toOrd.1 δ i.toOrd.2.le le_rfl]
          rw [← f_comp (Order.le_succ i.toOrd.1) (Order.succ_le_succ i.toOrd.2.le) x,
              ← f_comp i.toOrd.2.le (Order.le_succ δ) x]
      refine ⟨φ, ?_, ?_⟩
      · intro β γ hβγ hγ x
        by_cases hγδ : γ ≤ δ
        · have hβδ : β ≤ δ := hβγ.trans hγδ
          rw [hφ_le γ hγδ x, hφ_le β hβδ, hφδ.1 β γ hβγ hγδ x]
        · have hγeq : γ = Order.succ δ := le_antisymm hγ (Order.succ_le_of_lt (lt_of_not_ge hγδ))
          subst hγeq
          rw [hφ_top x]
          by_cases hβδ : β ≤ δ
          · rw [hφ_le β hβδ, f_comp hβδ (Order.le_succ δ) (φTop x), hf_top_step x,
                hφδ.1 β δ hβδ le_rfl, ← f_comp hβδ (Order.le_succ δ) x]
          · have hβeq : β = Order.succ δ := le_antisymm hβγ (Order.succ_le_of_lt (lt_of_not_ge hβδ))
            subst hβeq
            rw [hφ_top, f_id, f_id]
      · intro δ' hδ' x
        by_cases hle : Order.succ δ' ≤ δ
        · have hδ'δ : δ' ≤ δ := (Order.lt_succ δ').le.trans hle
          rw [hφ_le (Order.succ δ') hle x]
          have hfun : φ δ' ((Order.lt_succ δ').le.trans hδ') = φδ δ' hδ'δ :=
            funext fun y => hφ_le δ' hδ'δ y
          rw [hfun]
          exact hφδ.2 δ' hle x
        · have hseq : Order.succ δ' = Order.succ δ :=
            le_antisymm hδ' (Order.succ_le_of_lt (lt_of_not_ge hle))
          have hdeq : δ' = δ := Order.succ_injective hseq
          subst δ'
          rw [hφ_top x]
          have hfun : φ δ (Order.le_succ δ) = φδ δ le_rfl :=
            funext fun y => hφ_le δ le_rfl y
          rw [hfun]
          exact (succEquiv F₂ δ).apply_symm_apply _
    · choose φFam hφFam using fun i : α.ToType => IH i.toOrd.1 i.toOrd.2
      let φTop : A F₁ α → A F₂ α := fun x =>
        (limitEquiv F₂ hlim).symm
          ⟨fun i => φFam i i.toOrd.1 le_rfl (f (F := F₁) i.toOrd.2.le x),
           fun i j hij => by
            rw [(hφFam j).1 i.toOrd.1 j.toOrd.1 hij le_rfl, ← f_comp hij j.toOrd.2.le x]
            exact isNatChainPrefix_unique η (hφFam j) (hφFam i) i.toOrd.1 hij le_rfl _⟩
      let φ : ∀ β ≤ α, A F₁ β → A F₂ β := fun β hβ x =>
        if hlt : β < α then
          let i : α.ToType := Ordinal.ToType.mk ⟨β, hlt⟩
          have hi : i.toOrd.1 = β := by simp [i]
          cast (congrArg (A F₂) hi) (φFam i i.toOrd.1 le_rfl (cast (congrArg (A F₁) hi.symm) x))
        else
          have hEq : α = β := (le_antisymm hβ (not_lt.1 hlt)).symm
          cast (congrArg (A F₂) hEq) (φTop (cast (congrArg (A F₁) hEq.symm) x))
      have hφ_lt : ∀ (i : α.ToType) x,
          φ i.toOrd.1 i.toOrd.2.le x = φFam i i.toOrd.1 le_rfl x := by
        intro i x
        dsimp only [φ]
        have hi_lt : i.toOrd.1 < α := i.toOrd.2
        simp only [hi_lt, ↓reduceDIte]
        let j : α.ToType := Ordinal.ToType.mk ⟨i.toOrd.1, i.toOrd.2⟩
        have hj : j.toOrd.1 = i.toOrd.1 := by simp [j]
        have haux : ∀ (b : Ordinal.{0}) (hb : j.toOrd.1 = b) (hle : b ≤ j.toOrd.1) (y : A F₁ b),
            cast (congrArg (A F₂) hb) (φFam j j.toOrd.1 le_rfl (cast (congrArg (A F₁) hb.symm) y)) =
              φFam j b hle y := by
          rintro b rfl _ y; rfl
        rw [haux i.toOrd.1 hj (le_of_eq hj.symm) x]
        exact isNatChainPrefix_unique η (hφFam j) (hφFam i) i.toOrd.1 (le_of_eq hj.symm) le_rfl x
      have hφ_top : ∀ x, φ α le_rfl x = φTop x := by
        intro x; simp [φ]
      have hf_top : ∀ (i : α.ToType) x,
          f (F := F₂) i.toOrd.2.le (φTop x) = φFam i i.toOrd.1 le_rfl (f (F := F₁) i.toOrd.2.le x) := by
        intro i x
        rw [← limitEquiv_proj F₂ hlim]
        dsimp only [φTop]
        rw [(limitEquiv F₂ hlim).apply_symm_apply]
      refine ⟨φ, ?_, ?_⟩
      · intro β γ hβγ hγ x
        by_cases hγlt : γ < α
        · have hβlt : β < α := lt_of_le_of_lt hβγ hγlt
          let iβ : α.ToType := Ordinal.ToType.mk ⟨β, hβlt⟩
          let iγ : α.ToType := Ordinal.ToType.mk ⟨γ, hγlt⟩
          have htrans : ∀ (b c : Ordinal.{0}) (hbc : b ≤ c) (hc : c ≤ α)
              (ib ic : α.ToType) (hb_eq : ib.toOrd.1 = b) (hc_eq : ic.toOrd.1 = c) (y : A F₁ c),
              f (F := F₂) hbc (φ c hc y) = φ b (hbc.trans hc) (f (F := F₁) hbc y) := by
            rintro b c hbc hc ib ic rfl rfl y
            rw [hφ_lt ic y, hφ_lt ib, (hφFam ic).1 ib.toOrd.1 ic.toOrd.1 hbc le_rfl y]
            exact isNatChainPrefix_unique η (hφFam ic) (hφFam ib) ib.toOrd.1 hbc le_rfl _
          exact htrans β γ hβγ hγ iβ iγ (by simp [iβ]) (by simp [iγ]) x
        · have hγeq : γ = α := le_antisymm hγ (not_lt.1 hγlt)
          subst γ
          rw [hφ_top x]
          by_cases hβlt : β < α
          · let iβ : α.ToType := Ordinal.ToType.mk ⟨β, hβlt⟩
            have htrans : ∀ (b : Ordinal.{0}) (hb : b ≤ α) (ib : α.ToType) (hb_eq : ib.toOrd.1 = b),
                f (F := F₂) hb (φTop x) = φ b hb (f (F := F₁) hb x) := by
              rintro b hb ib rfl
              rw [hf_top ib x, hφ_lt ib]
            exact htrans β hβγ iβ (by simp [iβ])
          · have hβeq : β = α := le_antisymm hβγ (not_lt.1 hβlt)
            subst β
            rw [hφ_top, f_id, f_id]
      · intro δ hδ x
        have hδs_lt : Order.succ δ < α := by
          rcases eq_or_lt_of_le hδ with heq | hlt
          · exact absurd (heq ▸ hlim) (Order.not_isSuccLimit_succ δ)
          · exact hlt
        let iS : α.ToType := Ordinal.ToType.mk ⟨Order.succ δ, hδs_lt⟩
        have htrans : ∀ (d : Ordinal.{0}) (hd : Order.succ d ≤ α) (is_ : α.ToType)
            (hseq : is_.toOrd.1 = Order.succ d) (y : A F₁ (Order.succ d)),
            succEquiv F₂ d (φ (Order.succ d) hd y) =
              F₂.map (φ d ((Order.lt_succ d).le.trans hd)) (η (A F₁ d) (succEquiv F₁ d y)) := by
          rintro d hd is_ hseq y
          have h1 : φ (Order.succ d) hd y =
              cast (congrArg (A F₂) hseq) (φFam is_ is_.toOrd.1 le_rfl (cast (congrArg (A F₁) hseq.symm) y)) := by
            have haux : ∀ (s : Ordinal.{0}) (hs : s ≤ α) (heq : is_.toOrd.1 = s) (z : A F₁ s),
                φ s hs z = cast (congrArg (A F₂) heq) (φFam is_ is_.toOrd.1 le_rfl (cast (congrArg (A F₁) heq.symm) z)) := by
              rintro s hs rfl z
              exact hφ_lt is_ z
            exact haux (Order.succ d) hd hseq y
          have h2 : φFam is_ (Order.succ d) (le_of_eq hseq.symm) y =
              cast (congrArg (A F₂) hseq) (φFam is_ is_.toOrd.1 le_rfl (cast (congrArg (A F₁) hseq.symm) y)) := by
            have haux : ∀ (s : Ordinal.{0}) (hs : s ≤ is_.toOrd.1) (heq : is_.toOrd.1 = s) (z : A F₁ s),
                φFam is_ s hs z = cast (congrArg (A F₂) heq) (φFam is_ is_.toOrd.1 le_rfl (cast (congrArg (A F₁) heq.symm) z)) := by
              rintro s hs rfl z; rfl
            exact haux (Order.succ d) (le_of_eq hseq.symm) hseq y
          rw [h1, ← h2, (hφFam is_).2 d (le_of_eq hseq.symm) y]
          have hfun : φFam is_ d ((Order.lt_succ d).le.trans (le_of_eq hseq.symm)) =
              φ d ((Order.lt_succ d).le.trans hd) := by
            funext z
            let iD : α.ToType := Ordinal.ToType.mk ⟨d, lt_of_lt_of_le (Order.lt_succ d) (hseq ▸ is_.toOrd.2.le)⟩
            have haux2 : ∀ (b : Ordinal.{0}) (hb : b ≤ α) (hb' : b ≤ is_.toOrd.1)
                (ib : α.ToType) (heq : ib.toOrd.1 = b) (w : A F₁ b),
                φFam is_ b hb' w = φ b hb w := by
              rintro b hb hb' ib rfl w
              rw [hφ_lt ib w]
              exact isNatChainPrefix_unique η (hφFam is_) (hφFam ib) ib.toOrd.1 hb' le_rfl w
            exact haux2 d ((Order.lt_succ d).le.trans hd)
              ((Order.lt_succ d).le.trans (le_of_eq hseq.symm)) iD (by simp [iD]) z
          rw [hfun]
        exact htrans δ hδ iS (by simp [iS]) x

/-- Chain map `natChain η hη α : A F₁ α → A F₂ α` induced by a natural transformation `η : F₁ ⇒ F₂`. -/
def natChain {F₁ F₂ : SetFunctor}
    (η : ∀ X : Type 1, F₁.obj X → F₂.obj X)
    (hη : ∀ {X Y : Type 1} (g : X → Y) (u : F₁.obj X), F₂.map g (η X u) = η Y (F₁.map g u))
    (α : Ordinal.{0}) : A F₁ α → A F₂ α :=
  (exists_isNatChainPrefix η hη α).choose α le_rfl

theorem f_natChain {F₁ F₂ : SetFunctor}
    (η : ∀ X : Type 1, F₁.obj X → F₂.obj X)
    (hη : ∀ {X Y : Type 1} (g : X → Y) (u : F₁.obj X), F₂.map g (η X u) = η Y (F₁.map g u))
    {α β : Ordinal.{0}} (h : α ≤ β) (x : A F₁ β) :
    f (F := F₂) h (natChain η hη β x) = natChain η hη α (f (F := F₁) h x) := by
  have hβ := (exists_isNatChainPrefix η hη β).choose_spec
  have hα := (exists_isNatChainPrefix η hη α).choose_spec
  rw [natChain, hβ.1 α β h le_rfl x]
  exact isNatChainPrefix_unique η hβ hα α h le_rfl _

theorem succEquiv_natChain {F₁ F₂ : SetFunctor}
    (η : ∀ X : Type 1, F₁.obj X → F₂.obj X)
    (hη : ∀ {X Y : Type 1} (g : X → Y) (u : F₁.obj X), F₂.map g (η X u) = η Y (F₁.map g u))
    (α : Ordinal.{0}) (x : A F₁ (Order.succ α)) :
    succEquiv F₂ α (natChain η hη (Order.succ α) x) =
      F₂.map (natChain η hη α) (η (A F₁ α) (succEquiv F₁ α x)) := by
  have hS := (exists_isNatChainPrefix η hη (Order.succ α)).choose_spec
  have hA := (exists_isNatChainPrefix η hη α).choose_spec
  rw [natChain, hS.2 α le_rfl x]
  have hfun : (exists_isNatChainPrefix η hη (Order.succ α)).choose α (Order.le_succ α) =
      natChain η hη α :=
    funext fun y => isNatChainPrefix_unique η hS hA α (Order.le_succ α) le_rfl y
  rw [hfun]

/-- Chain inclusion `inclChain α : A boundedP α → A FShift α`. -/
def inclChain (α : Ordinal.{0}) : A boundedP α → A FShift α :=
  natChain inclG (fun g u => inclG_natural g u) α

/-- Chain retraction `retractChain α : A FShift α → A boundedP α`. -/
def retractChain (α : Ordinal.{0}) : A FShift α → A boundedP α :=
  natChain retractG (fun g u => retractG_natural g u) α

theorem f_inclChain {α β : Ordinal.{0}} (h : α ≤ β) (x : A boundedP β) :
    f (F := FShift) h (inclChain β x) = inclChain α (f (F := boundedP) h x) :=
  f_natChain inclG (fun g u => inclG_natural g u) h x

theorem f_retractChain {α β : Ordinal.{0}} (h : α ≤ β) (x : A FShift β) :
    f (F := boundedP) h (retractChain β x) = retractChain α (f (F := FShift) h x) :=
  f_natChain retractG (fun g u => retractG_natural g u) h x

theorem succEquiv_inclChain (α : Ordinal.{0}) (x : A boundedP (Order.succ α)) :
    succEquiv FShift α (inclChain (Order.succ α) x) =
      Sum.inl (boundedP.map (inclChain α) (succEquiv boundedP α x)) :=
  succEquiv_natChain inclG (fun g u => inclG_natural g u) α x

theorem succEquiv_retractChain (α : Ordinal.{0}) (x : A FShift (Order.succ α)) :
    succEquiv boundedP α (retractChain (Order.succ α) x) =
      boundedP.map (retractChain α) (retractG (A FShift α) (succEquiv FShift α x)) :=
  succEquiv_natChain retractG (fun g u => retractG_natural g u) α x

/-- `retractChain α ∘ inclChain α = id` for EVERY ordinal `α`. -/
theorem retractChain_inclChain :
    ∀ (α : Ordinal.{0}) (x : A boundedP α), retractChain α (inclChain α x) = x := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro x
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · exact Subsingleton.elim _ _
    · apply (succEquiv boundedP δ).injective
      rw [succEquiv_retractChain, succEquiv_inclChain]
      change boundedP.map (retractChain δ) (boundedP.map (inclChain δ) (succEquiv boundedP δ x)) =
        succEquiv boundedP δ x
      rw [← boundedP.map_comp_apply]
      have hfun : retractChain δ ∘ inclChain δ = id := funext (IH δ (Order.lt_succ δ))
      rw [hfun, boundedP.map_id_apply]
    · apply (limitEquiv boundedP hlim).injective
      apply Subtype.ext
      funext i
      rw [limitEquiv_proj, limitEquiv_proj, f_retractChain, f_inclChain]
      exact IH i.toOrd.1 i.toOrd.2 _

theorem inclChain_injective (α : Ordinal.{0}) : Function.Injective (inclChain α) :=
  Function.LeftInverse.injective (retractChain_inclChain α)

/-- For every `α ≤ kappaOrd`, `inclChain α : A boundedP α → A FShift α` is BIJECTIVE! -/
theorem inclChain_bijective_of_le_kappaOrd :
    ∀ {α : Ordinal.{0}}, α ≤ kappaOrd → Function.Bijective (inclChain α) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro hα
    refine ⟨inclChain_injective α, ?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨δ, rfl⟩ | hlim
    · intro y
      exact ⟨(zeroEquiv boundedP).symm PUnit.unit, Subsingleton.elim _ _⟩
    · have hδ_lt : δ < kappaOrd := lt_of_lt_of_le (Order.lt_succ δ) hα
      have hbij_δ : Function.Bijective (inclChain δ) := IH δ (Order.lt_succ δ) hδ_lt.le
      have hcard_δ : Cardinal.mk (A boundedP δ) < Cardinal.lift.{1, 0} hCard :=
        lt_of_le_of_lt (card_stage_boundedP_le_theta hδ_lt) (Cardinal.lift_lt.2 theta_lt_hCard)
      have hcard_Fδ : Cardinal.mk (A FShift δ) < Cardinal.lift.{1, 0} hCard := by
        rw [← Cardinal.mk_congr (Equiv.ofBijective _ hbij_δ)]
        exact hcard_δ
      have hbij_G : Function.Bijective (inclG (A FShift δ)) := inclG_bijective_of_card_lt hcard_Fδ
      intro y
      obtain ⟨s', hs'⟩ := hbij_G.2 (succEquiv FShift δ y)
      obtain ⟨s, hs⟩ := (boundedP.map_bijective hbij_δ).2 s'
      refine ⟨(succEquiv boundedP δ).symm s, ?_⟩
      apply (succEquiv FShift δ).injective
      rw [succEquiv_inclChain, (succEquiv boundedP δ).apply_symm_apply, hs]
      exact hs'
    · intro y
      let pre (i : α.ToType) : A boundedP i.toOrd.1 :=
        (Equiv.ofBijective _ (IH i.toOrd.1 i.toOrd.2 (i.toOrd.2.le.trans hα))).symm
          (f (F := FShift) i.toOrd.2.le y)
      have hpre_eq : ∀ i, inclChain i.toOrd.1 (pre i) = f (F := FShift) i.toOrd.2.le y :=
        fun i => (Equiv.ofBijective _ (IH i.toOrd.1 i.toOrd.2 (i.toOrd.2.le.trans hα))).apply_symm_apply _
      have hcompat : ∀ (i j : α.ToType) (hij : i.toOrd.1 ≤ j.toOrd.1),
          f (F := boundedP) hij (pre j) = pre i := by
        intro i j hij
        apply inclChain_injective i.toOrd.1
        rw [← f_inclChain hij (pre j), hpre_eq j, hpre_eq i, ← f_comp hij j.toOrd.2.le y]
      refine ⟨(limitEquiv boundedP hlim).symm ⟨pre, hcompat⟩, ?_⟩
      apply (limitEquiv FShift hlim).injective
      apply Subtype.ext
      funext i
      rw [limitEquiv_proj, limitEquiv_proj, f_inclChain]
      have hproj := limitEquiv_proj boundedP hlim i ((limitEquiv boundedP hlim).symm ⟨pre, hcompat⟩)
      rw [(limitEquiv boundedP hlim).apply_symm_apply] at hproj
      rw [← hproj, hpre_eq i]

theorem inclChain_retractChain_kappaOrd (x : A FShift kappaOrd) :
    inclChain kappaOrd (retractChain kappaOrd x) = x := by
  obtain ⟨y, rfl⟩ := (inclChain_bijective_of_le_kappaOrd le_rfl).2 x
  rw [retractChain_inclChain]

theorem hCard_le_card_stage_FShift_kappaOrd :
    Cardinal.lift.{1, 0} hCard ≤ Cardinal.mk (A FShift kappaOrd) := by
  rw [← Cardinal.mk_congr (Equiv.ofBijective _ (inclChain_bijective_of_le_kappaOrd le_rfl))]
  exact hCard_le_card_stage_boundedP_kappaOrd

end ChainComparison

end ZfcAkpCounterexample.Shift
