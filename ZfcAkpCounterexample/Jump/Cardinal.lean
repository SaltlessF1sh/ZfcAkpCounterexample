import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Bukovský's Jump Cardinal in Pure ZFC

Defines in pure ZFC (no `CH`, no `GCH`, no large cardinals):
- `theta := Cardinal.continuum.{0} = 2 ^ ℵ₀`
- `kappa := sInf { c : Cardinal.{0} | theta < 2 ^ c }` (Bukovský's jump cardinal)
- `hCard := Order.succ theta = (2 ^ ℵ₀)⁺`
- `hSucc := Order.succ hCard = (2 ^ ℵ₀)⁺⁺`

Proves:
- `aleph0_lt_kappa`, `aleph1_le_kappa`, `kappa_le_theta`, `theta_lt_two_pow_kappa`
- `two_pow_le_theta_of_lt_kappa`, `theta_pow_le_theta_of_lt_kappa`
- `kappa_isRegular : kappa.IsRegular`
- `hCard_le_two_pow_kappa`, `hCard_isRegular`, `hSucc_isRegular`
- Explicit `CH` specializations: under `hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1`,
  `kappa = Cardinal.aleph.{0} 1`, `hCard = Cardinal.aleph.{0} 2`, `hSucc = Cardinal.aleph.{0} 3`.
-/

noncomputable section

open Classical Cardinal Ordinal

namespace ZfcAkpCounterexample.Jump

/-- The continuum `θ = 2 ^ ℵ₀` in `Cardinal.{0}`. -/
abbrev theta : Cardinal.{0} := Cardinal.continuum.{0}

/-- Bukovský's jump cardinal `κ = min { λ | 2 ^ ℵ₀ < 2 ^ λ }`. -/
def kappa : Cardinal.{0} :=
  sInf { c : Cardinal.{0} | theta < (2 : Cardinal.{0}) ^ c }

/-- The cardinal `h = θ⁺ = (2 ^ ℵ₀)⁺`. -/
abbrev hCard : Cardinal.{0} := Order.succ theta

/-- The accessibility bound `h⁺ = (2 ^ ℵ₀)⁺⁺`. -/
abbrev hSucc : Cardinal.{0} := Order.succ hCard

theorem aleph0_lt_theta : Cardinal.aleph0 < theta :=
  Cardinal.aleph0_lt_continuum

theorem aleph0_le_theta : Cardinal.aleph0 ≤ theta :=
  aleph0_lt_theta.le

theorem theta_lt_two_pow_kappa : theta < (2 : Cardinal.{0}) ^ kappa := by
  have hne : ({ c : Cardinal.{0} | theta < (2 : Cardinal.{0}) ^ c }).Nonempty :=
    ⟨theta, Cardinal.cantor theta⟩
  exact csInf_mem hne

theorem kappa_le_theta : kappa ≤ theta :=
  csInf_le (OrderBot.bddBelow _) (Cardinal.cantor theta)

theorem two_pow_le_theta_of_lt_kappa {c : Cardinal.{0}} (hc : c < kappa) :
    (2 : Cardinal.{0}) ^ c ≤ theta := by
  by_contra hlt
  have hmem : c ∈ { d : Cardinal.{0} | theta < (2 : Cardinal.{0}) ^ d } := lt_of_not_ge hlt
  exact not_le_of_gt hc (csInf_le (OrderBot.bddBelow _) hmem)

theorem aleph0_lt_kappa : Cardinal.aleph0 < kappa := by
  by_contra hle
  have hκ : kappa ≤ Cardinal.aleph0 := le_of_not_gt hle
  have h2 : (2 : Cardinal.{0}) ≠ 0 := by
    intro h
    have : (0 : Cardinal.{0}) < 2 := two_pos
    exact this.ne' h
  have hpow : (2 : Cardinal.{0}) ^ kappa ≤ theta := by
    calc (2 : Cardinal.{0}) ^ kappa
        ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := Cardinal.power_le_power_left h2 hκ
      _ = theta := Cardinal.two_power_aleph0
  exact not_lt_of_ge hpow theta_lt_two_pow_kappa

theorem aleph1_le_kappa : Cardinal.aleph.{0} 1 ≤ kappa :=
  Cardinal.aleph_one_le_iff.2 aleph0_lt_kappa

theorem theta_pow_le_theta_of_lt_kappa {c : Cardinal.{0}} (hc : c < kappa) :
    theta ^ c ≤ theta := by
  have hmul_lt : Cardinal.aleph0 * c < kappa := by
    have hmax_lt : max Cardinal.aleph0 c < kappa := max_lt aleph0_lt_kappa hc
    have hle : Cardinal.aleph0 * c ≤ max Cardinal.aleph0 c := by
      calc Cardinal.aleph0 * c
          ≤ max Cardinal.aleph0 c * max Cardinal.aleph0 c :=
            mul_le_mul' (le_max_left _ _) (le_max_right _ _)
        _ = max Cardinal.aleph0 c := Cardinal.mul_eq_self (le_max_left _ _)
    exact lt_of_le_of_lt hle hmax_lt
  calc theta ^ c
      = ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ^ c := by rw [Cardinal.two_power_aleph0]
    _ = (2 : Cardinal.{0}) ^ (Cardinal.aleph0 * c) := Cardinal.power_mul.symm
    _ ≤ theta := two_pow_le_theta_of_lt_kappa hmul_lt

/-- Extensionality for `α.ToType` via `.toOrd.1`. -/
theorem toType_ext {α : Ordinal.{0}} {i j : α.ToType} (h : i.toOrd.1 = j.toOrd.1) : i = j := by
  have heq : i.toOrd = j.toOrd := Subtype.ext h
  simpa using congrArg Ordinal.ToType.mk heq

/-- Bukovský's jump cardinal `κ` is regular in pure ZFC. -/
theorem kappa_isRegular : kappa.IsRegular := by
  refine ⟨aleph0_lt_kappa.le, ?_⟩
  by_contra hlt_cof
  have hcof_lt : kappa.ord.cof < kappa := lt_of_not_ge hlt_cof
  obtain ⟨fs, hfs⟩ := Ordinal.exists_isFundamentalSeq (o := kappa.ord) (a := kappa.ord.cof.ord) rfl
  let I : Type 0 := kappa.ord.cof.ord.ToType
  let g : I → Ordinal.{0} := fun i => (fs i.toOrd).1
  have hg_lt : ∀ i : I, g i < kappa.ord := fun i => (fs i.toOrd).2
  have hg_cof : ∀ ρ < kappa.ord, ∃ i : I, ρ ≤ g i := by
    intro ρ hρ
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hfs.isCofinal_range ⟨ρ, hρ⟩
    exact ⟨Ordinal.ToType.mk c, by simpa [g] using Subtype.mk_le_mk.1 hc⟩
  -- Embed `kappa.ord.ToType` into `Σ i : I, (Order.succ (g i)).ToType`
  have hlim : Order.IsSuccLimit kappa.ord := Cardinal.isSuccLimit_ord aleph0_lt_kappa.le
  have hsucc_lt : ∀ i : I, Order.succ (g i) < kappa.ord := fun i => hlim.succ_lt (hg_lt i)
  let emb : kappa.ord.ToType → Σ i : I, (Order.succ (g i)).ToType := fun x =>
    let i := Classical.choose (hg_cof x.toOrd.1 x.toOrd.2)
    have hi : x.toOrd.1 < Order.succ (g i) := Order.lt_succ_of_le (Classical.choose_spec (hg_cof x.toOrd.1 x.toOrd.2))
    ⟨i, Ordinal.ToType.mk ⟨x.toOrd.1, hi⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have hfst : (emb x).1 = (emb y).1 := congrArg Sigma.fst hxy
    have hord : (emb x).2.toOrd.1 = (emb y).2.toOrd.1 := by
      rcases h1 : emb x with ⟨i₁, a₁⟩
      rcases h2 : emb y with ⟨i₂, a₂⟩
      rw [h1, h2] at hxy
      cases hxy
      rfl
    have hx : (emb x).2.toOrd.1 = x.toOrd.1 := by simp [emb]
    have hy : (emb y).2.toOrd.1 = y.toOrd.1 := by simp [emb]
    have hord_xy : x.toOrd.1 = y.toOrd.1 := hx.symm.trans (hord.trans hy)
    exact toType_ext hord_xy
  have hκ_le : kappa ≤ Cardinal.mk (Σ i : I, (Order.succ (g i)).ToType) := by
    have h1 := Cardinal.mk_le_of_injective hemb_inj
    rwa [Cardinal.mk_toType, Cardinal.card_ord] at h1
  have h2ne : (2 : Cardinal.{0}) ≠ 0 := (two_pos : (0 : Cardinal.{0}) < 2).ne'
  let eCurry : ((Σ i : I, (Order.succ (g i)).ToType) → Bool) ≃
      (∀ i : I, (Order.succ (g i)).ToType → Bool) :=
    { toFun := fun f i a => f ⟨i, a⟩
      invFun := fun f p => f p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpow_le : (2 : Cardinal.{0}) ^ kappa ≤ theta := by
    calc (2 : Cardinal.{0}) ^ kappa
        ≤ (2 : Cardinal.{0}) ^ Cardinal.mk (Σ i : I, (Order.succ (g i)).ToType) :=
          Cardinal.power_le_power_left h2ne hκ_le
      _ = Cardinal.mk ((Σ i : I, (Order.succ (g i)).ToType) → Bool) := by
          rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_id, Cardinal.lift_id]
      _ = Cardinal.mk (∀ i : I, (Order.succ (g i)).ToType → Bool) :=
          Cardinal.mk_congr eCurry
      _ = Cardinal.prod (fun i : I => Cardinal.mk ((Order.succ (g i)).ToType → Bool)) :=
          Cardinal.mk_pi _
      _ ≤ Cardinal.prod (fun _ : I => theta) := by
          apply Cardinal.prod_le_prod
          intro i
          rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_toType, Cardinal.lift_id, Cardinal.lift_id]
          exact two_pow_le_theta_of_lt_kappa (Cardinal.lt_ord.1 (hsucc_lt i))
      _ = theta ^ Cardinal.mk I := by simp [Cardinal.prod_const]
      _ = theta ^ kappa.ord.cof := by simp [I, Cardinal.mk_toType, Cardinal.card_ord]
      _ ≤ theta := theta_pow_le_theta_of_lt_kappa hcof_lt
  exact not_lt_of_ge hpow_le theta_lt_two_pow_kappa

theorem theta_lt_hCard : theta < hCard :=
  Order.lt_succ theta

theorem aleph0_lt_hCard : Cardinal.aleph0 < hCard :=
  aleph0_lt_theta.trans theta_lt_hCard

theorem kappa_lt_hCard : kappa < hCard :=
  lt_of_le_of_lt kappa_le_theta theta_lt_hCard

theorem hCard_le_two_pow_kappa : hCard ≤ (2 : Cardinal.{0}) ^ kappa :=
  Order.succ_le_of_lt theta_lt_two_pow_kappa

theorem hCard_isRegular : hCard.IsRegular :=
  Cardinal.isRegular_succ aleph0_le_theta

theorem hSucc_isRegular : hSucc.IsRegular :=
  Cardinal.isRegular_succ (aleph0_le_theta.trans theta_lt_hCard.le)

theorem kappa_eq_aleph1_of_CH (hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) :
    kappa = Cardinal.aleph.{0} 1 :=
  le_antisymm (kappa_le_theta.trans hCH.le) aleph1_le_kappa

theorem hCard_eq_aleph2_of_CH (hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) :
    hCard = Cardinal.aleph.{0} 2 := by
  change Order.succ Cardinal.continuum.{0} = Cardinal.aleph.{0} 2
  rw [hCH, Cardinal.succ_aleph]
  congr 1
  simpa using (Nat.cast_add (R := Ordinal.{0}) 1 1).symm

theorem hSucc_eq_aleph3_of_CH (hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1) :
    hSucc = Cardinal.aleph.{0} 3 := by
  change Order.succ hCard = Cardinal.aleph.{0} 3
  rw [hCard_eq_aleph2_of_CH hCH, Cardinal.succ_aleph]
  rfl

end ZfcAkpCounterexample.Jump
