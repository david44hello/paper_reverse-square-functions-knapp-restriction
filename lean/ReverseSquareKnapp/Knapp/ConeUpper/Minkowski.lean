-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # Minkowski's integral inequality and the embedding of `ℓ^1` into `ℓ^s` -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MeasureTheory

section Minkowski

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- An inequality `I ≤ J I^{1/q}` with finite `I` gives `I ≤ J^p`, for conjugate exponents. -/
theorem le_rpow_of_le_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {I J : ℝ≥0∞} (hI : I ≠ ⊤)
    (h : I ≤ J * I ^ (1 / q)) : I ≤ J ^ p := by
  rcases eq_or_ne I 0 with rfl | hI0
  · exact zero_le
  have hq : I ^ (1 / q) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hI0, hI]
  have hq' : I ^ (1 / q) ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, hI0, hI]
  have h1 : I ^ (1 / p) ≤ J := by
    have h2 : I ^ (1 / p) * I ^ (1 / q) = I := by
      rw [← ENNReal.rpow_add _ _ hI0 hI, one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    rw [← ENNReal.mul_le_mul_iff_left hq hq', h2]
    exact h
  calc I = (I ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one]
    _ ≤ J ^ p := ENNReal.rpow_le_rpow h1 hpq.nonneg

/-- Minkowski's inequality tested on a minorant with finite norm. -/
theorem lintegral_rpow_le_of_minorant [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 < p)
    {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {h : β → ℝ≥0∞} (hh : Measurable h)
    (hle : ∀ y, h y ≤ ∫⁻ x, f x y ∂μ) (hfin : ∫⁻ y, h y ^ p ∂ν ≠ ⊤) :
    ∫⁻ y, h y ^ p ∂ν ≤ (∫⁻ x, (∫⁻ y, f x y ^ p ∂ν) ^ (1 / p) ∂μ) ^ p := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  set q := p.conjExponent
  refine le_rpow_of_le_mul_rpow hpq hfin ?_
  have hfx : ∀ x, Measurable (f x) := fun x => hf.comp measurable_prodMk_left
  have hfy : ∀ y, Measurable fun x => f x y := fun y => hf.comp measurable_prodMk_right
  have hexp : (p - 1) * q = p := hpq.sub_one_mul_conj
  calc ∫⁻ y, h y ^ p ∂ν = ∫⁻ y, h y * h y ^ (p - 1) ∂ν := by
        refine lintegral_congr fun y => ?_
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
    _ ≤ ∫⁻ y, (∫⁻ x, f x y ∂μ) * h y ^ (p - 1) ∂ν := by
        gcongr with y
        exact hle y
    _ = ∫⁻ y, ∫⁻ x, f x y * h y ^ (p - 1) ∂μ ∂ν := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ (hfy y)]
    _ = ∫⁻ x, ∫⁻ y, f x y * h y ^ (p - 1) ∂ν ∂μ := by
        refine (lintegral_lintegral_swap ?_).symm
        exact (hf.mul ((hh.comp measurable_snd).pow_const _)).aemeasurable
    _ ≤ ∫⁻ x, (∫⁻ y, f x y ^ p ∂ν) ^ (1 / p) * (∫⁻ y, h y ^ p ∂ν) ^ (1 / q) ∂μ := by
        refine lintegral_mono fun x => ?_
        have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hfx x).aemeasurable
          (hh.pow_const (p - 1)).aemeasurable
        simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, hexp] using this
    _ = (∫⁻ x, (∫⁻ y, f x y ^ p ∂ν) ^ (1 / p) ∂μ) * (∫⁻ y, h y ^ p ∂ν) ^ (1 / q) := by
        refine lintegral_mul_const _ ?_
        exact ((hf.pow_const p).lintegral_prod_right').pow_const _

/-- **Minkowski's integral inequality** for functions with values in `[0, ∞]`. -/
theorem lintegral_lintegral_rpow_le [SFinite μ] [SigmaFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ y, (∫⁻ x, f x y ∂μ) ^ p ∂ν ≤ (∫⁻ x, (∫⁻ y, f x y ^ p ∂ν) ^ (1 / p) ∂μ) ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap hf.aemeasurable).symm.le
  have hp0 : 0 < p := by linarith
  set Φ : β → ℝ≥0∞ := fun y => ∫⁻ x, f x y ∂μ
  have hΦ : Measurable Φ := hf.lintegral_prod_left'
  set h : ℕ → β → ℝ≥0∞ := fun m => (spanningSets ν m).indicator fun y => min (Φ y) m
  have hh : ∀ m, Measurable (h m) := fun m =>
    (hΦ.min measurable_const).indicator (measurableSet_spanningSets ν m)
  have hle : ∀ m y, h m y ≤ Φ y := fun m y =>
    indicator_apply_le' (fun _ => min_le_left _ _) fun _ => zero_le
  have hfin : ∀ m, ∫⁻ y, h m y ^ p ∂ν ≠ ⊤ := fun m => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := ν)
      (g := (spanningSets ν m).indicator fun _ => (m : ℝ≥0∞) ^ p) fun y => ?_)
    · rw [lintegral_indicator_const (measurableSet_spanningSets ν m)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top m))
        (measure_spanningSets_lt_top ν m).ne
    · by_cases hy : y ∈ spanningSets ν m
      · simp only [h, indicator_of_mem hy]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      · simp [h, indicator_of_notMem hy, hp0]
  have hlim : ∀ y, Tendsto (fun m => h m y) atTop (𝓝 (Φ y)) := fun y => by
    have h1 : Tendsto (fun m : ℕ => min (Φ y) (m : ℝ≥0∞)) atTop (𝓝 (Φ y)) := by
      have := (tendsto_const_nhds (x := Φ y)).min ENNReal.tendsto_nat_nhds_top
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (spanningSetsIndex ν y)] with m hm
    simp only [h]
    rw [indicator_of_mem]
    exact monotone_spanningSets ν hm (mem_spanningSetsIndex ν y)
  calc ∫⁻ y, Φ y ^ p ∂ν = ∫⁻ y, liminf (fun m => h m y ^ p) atTop ∂ν := by
        refine lintegral_congr fun y => ?_
        exact (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp (hlim y)).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ y, h m y ^ p ∂ν) atTop :=
        lintegral_liminf_le fun m => (hh m).pow_const p
    _ ≤ (∫⁻ x, (∫⁻ y, f x y ^ p ∂ν) ^ (1 / p) ∂μ) ^ p := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨m, hm⟩ := hb.exists
        exact hm.trans (lintegral_rpow_le_of_minorant hp hf (hh m) (hle m) (hfin m))

end Minkowski

/-- `∑ b_k^q ≤ (∑ b_k^a)^{q/a}` for `0 < a ≤ q`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (b : ι → ℝ≥0∞) {a q : ℝ} (ha : 0 < a) (haq : a ≤ q) :
    ∑' k, b k ^ q ≤ (∑' k, b k ^ a) ^ (q / a) := by
  have hs : 0 ≤ q / a - 1 := by
    rw [sub_nonneg, le_div_iff₀ ha]
    linarith
  have hsplit : ∀ y : ℝ≥0∞, y ^ (q / a) = y * y ^ (q / a - 1) := fun y => by
    conv_lhs => rw [show q / a = 1 + (q / a - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hs, ENNReal.rpow_one]
  calc ∑' k, b k ^ q = ∑' k, b k ^ a * (b k ^ a) ^ (q / a - 1) := by
        refine tsum_congr fun k => ?_
        rw [← hsplit, ← ENNReal.rpow_mul, mul_div_cancel₀ _ ha.ne']
    _ ≤ ∑' k, b k ^ a * (∑' j, b j ^ a) ^ (q / a - 1) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        gcongr
        exact ENNReal.le_tsum (f := fun j => b j ^ a) k
    _ = (∑' k, b k ^ a) ^ (q / a) := by rw [ENNReal.tsum_mul_right, ← hsplit]

end ReverseSquareKnapp
