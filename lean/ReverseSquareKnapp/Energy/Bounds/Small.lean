-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # Thresholds for small `h` -/
@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology

namespace BoundsAux

lemma exists_threshold {p : ℝ → Prop} (hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), p h) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ h, 0 < h → h < h₀ → p h := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp
  have hu' : (0 : ℝ) < u := hu
  refine ⟨min u (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun h h1 h2 => ?_⟩
  exact hsub ⟨h1, h2.trans_le (min_le_left _ _)⟩

lemma tendsto_log_inv : Tendsto (fun h : ℝ => Real.log h⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

lemma eventually_le_log_inv (C : ℝ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), C ≤ Real.log h⁻¹ :=
  tendsto_log_inv.eventually_ge_atTop C

lemma eventually_le_inv (C : ℝ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), C ≤ h⁻¹ :=
  tendsto_inv_nhdsGT_zero.eventually_ge_atTop C

lemma eventually_pos_lt_one : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 := by
  have h1 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  exact h1

lemma eventually_const_mul_pow_inv_le (C : ℝ) {m n : ℕ} (hmn : m < n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), C * h⁻¹ ^ m ≤ h⁻¹ ^ n := by
  filter_upwards [eventually_le_inv C, eventually_pos_lt_one] with h h1 h2
  have h3 : 1 ≤ h⁻¹ := (one_le_inv₀ h2.1).2 h2.2.le
  calc C * h⁻¹ ^ m ≤ h⁻¹ * h⁻¹ ^ m := by gcongr
    _ = h⁻¹ ^ (m + 1) := by ring
    _ ≤ h⁻¹ ^ n := pow_le_pow_right₀ h3 hmn

lemma eventually_const_mul_pow_le (C : ℝ) {m n : ℕ} (hmn : m < n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), C * h ^ n ≤ h ^ m := by
  filter_upwards [eventually_le_inv C, eventually_pos_lt_one] with h h1 h2
  have h3 : 0 < h := h2.1
  calc C * h ^ n ≤ h⁻¹ * h ^ n := by gcongr
    _ ≤ h⁻¹ * h ^ (m + 1) := by
        gcongr h⁻¹ * ?_
        exact pow_le_pow_of_le_one h3.le h2.2.le hmn
    _ = h ^ m := by
        rw [pow_succ]
        field_simp

lemma tendsto_rpow_mul_log_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun h : ℝ => h ^ a * Real.log h⁻¹ ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < a / (k + 1) := by positivity
  have h1 : Tendsto (fun h : ℝ => Real.log h⁻¹ * h ^ (a / (k + 1))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tendsto_log_mul_rpow_nhdsGT_zero hb).neg
    simpa [Real.log_inv] using h2
  have h3 : Tendsto (fun h : ℝ => h ^ (a / (k + 1))) (𝓝[>] 0) (𝓝 0) := by
    have h4 : ContinuousAt (fun h : ℝ => h ^ (a / (k + 1))) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr hb.le)
    have h5 := h4.tendsto
    rw [Real.zero_rpow hb.ne'] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have h6 := (h1.pow k).mul h3
  rw [mul_zero] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (0 : ℝ) < h := hh
  rw [mul_pow, mul_assoc, ← Real.rpow_natCast (h ^ (a / (k + 1))) k, ← Real.rpow_mul hh'.le,
    ← Real.rpow_add hh', mul_comm]
  congr 2
  field_simp

lemma eventually_rpow_mul_log_pow_le {a : ℝ} (ha : 0 < a) (k : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), C * (h ^ a * Real.log h⁻¹ ^ k) ≤ c := by
  have h1 := (tendsto_rpow_mul_log_pow ha k).const_mul C
  rw [mul_zero] at h1
  exact (h1.eventually_lt_const hc).mono fun _ => le_of_lt

lemma eventually_mul_rpow_le {a : ℝ} (ha : 0 < a) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), C * h ^ a ≤ c := by
  simpa using eventually_rpow_mul_log_pow_le ha 0 C hc

lemma eventually_lt_small {c : ℝ} (hc : 0 < c) : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < c :=
  (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds

lemma pow_eq_exp_neg_mul_log_inv {h : ℝ} (hh : 0 < h) (N : ℕ) :
    h ^ N = Real.exp (-(N * Real.log h⁻¹)) := by
  rw [Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hh]

lemma inv_pow_eq_exp {h : ℝ} (hh : 0 < h) (N : ℕ) :
    h⁻¹ ^ N = Real.exp (N * Real.log h⁻¹) := by
  rw [Real.exp_nat_mul, Real.exp_log (inv_pos.2 hh)]

end BoundsAux

end ReverseSquareKnapp
