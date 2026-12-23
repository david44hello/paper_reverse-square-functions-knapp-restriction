-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation.Sums

/-! # Level sets of a sum of pieces with geometric bounds at two exponents -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Hölder's inequality on a set. -/
lemma setLIntegral_enorm_le_eLpNorm_mul {G : β → ℂ} (hG : AEStronglyMeasurable G ν) (E : Set β)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ y in E, ‖G y‖ₑ ∂ν ≤ eLpNorm G (ENNReal.ofReal r) ν * ν E ^ (1 - 1 / r) := by
  rw [← eLpNorm_one_eq_lintegral_enorm hG.restrict]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1 hG.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one,
    div_one]
  gcongr
  exact Measure.restrict_le_self

lemma ofReal_two_rpow_mul (x y : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ x) * ENNReal.ofReal ((2 : ℝ) ^ y)
      = ENNReal.ofReal ((2 : ℝ) ^ (x + y)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]

lemma ofReal_two_rpow_rpow (x y : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ x) ^ y = ENNReal.ofReal ((2 : ℝ) ^ (x * y)) := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num)]

/-- One piece, with the bound at a single exponent `r`. -/
lemma piece_le_of_exponent {G : β → ℂ} (hG : AEStronglyMeasurable G ν) {E : Set β} {r q s x ε : ℝ}
    {b : ℝ≥0∞} (hr : 1 ≤ r) (hE : ν E = ENNReal.ofReal ((2 : ℝ) ^ s))
    (hb : eLpNorm G (ENNReal.ofReal r) ν ≤ b * ENNReal.ofReal ((2 : ℝ) ^ (x * (1 / q - 1 / r))))
    (hε : (x + s) * (1 / q - 1 / r) ≤ -(ε * |x + s|)) :
    ∫⁻ y in E, ‖G y‖ₑ ∂ν
      ≤ geomWeight ε (x + s) * b * ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - 1 / q))) := by
  refine (setLIntegral_enorm_le_eLpNorm_mul hG E hr).trans ?_
  calc eLpNorm G (ENNReal.ofReal r) ν * ν E ^ (1 - 1 / r)
      ≤ b * ENNReal.ofReal ((2 : ℝ) ^ (x * (1 / q - 1 / r))) *
          ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - 1 / r))) := by
        rw [hE, ofReal_two_rpow_rpow]
        gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((x + s) * (1 / q - 1 / r))) * b *
          ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - 1 / q))) := by
        rw [mul_assoc, ofReal_two_rpow_mul, mul_comm _ b, mul_assoc b, ofReal_two_rpow_mul]
        congr 3
        ring
    _ ≤ _ := by
        gcongr
        unfold geomWeight
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hε)

/-- The decay exponent of the weights. -/
noncomputable def decayExponent (q₀ q q₁ : ℝ) : ℝ := min (1 / q₀ - 1 / q) (1 / q - 1 / q₁)

lemma decayExponent_pos {q₀ q q₁ : ℝ} (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁) :
    0 < decayExponent q₀ q q₁ := by
  unfold decayExponent
  apply lt_min
  · exact sub_pos.2 (one_div_lt_one_div_of_lt (by linarith) h₀)
  · exact sub_pos.2 (one_div_lt_one_div_of_lt (by linarith) h₁)

/-- One piece, with the better of the two bounds. -/
lemma piece_le {G : β → ℂ} (hG : AEStronglyMeasurable G ν) {E : Set β} {q₀ q q₁ s x : ℝ}
    {b : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    (hE : ν E = ENNReal.ofReal ((2 : ℝ) ^ s))
    (hb₀ : eLpNorm G (ENNReal.ofReal q₀) ν
      ≤ b * ENNReal.ofReal ((2 : ℝ) ^ (x * (1 / q - 1 / q₀))))
    (hb₁ : eLpNorm G (ENNReal.ofReal q₁) ν
      ≤ b * ENNReal.ofReal ((2 : ℝ) ^ (x * (1 / q - 1 / q₁)))) :
    ∫⁻ y in E, ‖G y‖ₑ ∂ν ≤ geomWeight (decayExponent q₀ q q₁) (x + s) * b *
      ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - 1 / q))) := by
  have hε₀ : decayExponent q₀ q q₁ ≤ 1 / q₀ - 1 / q := min_le_left _ _
  have hε₁ : decayExponent q₀ q q₁ ≤ 1 / q - 1 / q₁ := min_le_right _ _
  rcases le_total 0 (x + s) with h | h
  · refine piece_le_of_exponent hG hq₀ hE hb₀ ?_
    rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_right hε₀ h]
  · refine piece_le_of_exponent hG (by linarith) hE hb₁ ?_
    rw [abs_of_nonpos h]
    linarith [mul_le_mul_of_nonneg_right hε₁ (neg_nonneg.2 h)]

/-- The hypotheses on the pieces: measurability and geometric bounds at `q₀` and `q₁`. -/
structure HasPieceBounds (ν : Measure β) (q₀ q q₁ γ : ℝ) (F : ℤ → β → ℂ) (c : ℤ → ℝ≥0∞) :
    Prop where
  meas : ∀ k, AEStronglyMeasurable (F k) ν
  left : ∀ k, eLpNorm (F k) (ENNReal.ofReal q₀) ν
    ≤ c k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ * (1 / q - 1 / q₀)))
  right : ∀ k, eLpNorm (F k) (ENNReal.ofReal q₁) ν
    ≤ c k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ * (1 / q - 1 / q₁)))

/-- The basic estimate on a set of measure `2^s` where the sum of the pieces is at least `t`. -/
lemma HasPieceBounds.level_le {q₀ q q₁ γ : ℝ} {F : ℤ → β → ℂ} {c : ℤ → ℝ≥0∞}
    (hF : HasPieceBounds ν q₀ q q₁ γ F c) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    {E : Set β} {s : ℝ} {t : ℝ≥0∞} (hE : ν E = ENNReal.ofReal ((2 : ℝ) ^ s))
    (ht : ∀ᵐ y ∂(ν.restrict E), t ≤ ∑' k, ‖F k y‖ₑ) :
    t * ENNReal.ofReal ((2 : ℝ) ^ (s / q))
      ≤ ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) * c k := by
  have h1 : t * ENNReal.ofReal ((2 : ℝ) ^ s)
      ≤ (∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) * c k) *
        ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - 1 / q))) := by
    calc t * ENNReal.ofReal ((2 : ℝ) ^ s) = ∫⁻ _ in E, t ∂ν := by rw [setLIntegral_const, hE]
      _ ≤ ∫⁻ y in E, ∑' k, ‖F k y‖ₑ ∂ν := lintegral_mono_ae ht
      _ = ∑' k, ∫⁻ y in E, ‖F k y‖ₑ ∂ν :=
          lintegral_tsum fun k => (hF.meas k).restrict.enorm
      _ ≤ _ := by
          rw [← ENNReal.tsum_mul_right]
          exact ENNReal.tsum_le_tsum fun k =>
            piece_le (hF.meas k) hq₀ h₀ h₁ hE (hF.left k) (hF.right k)
  calc t * ENNReal.ofReal ((2 : ℝ) ^ (s / q))
      = t * ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal ((2 : ℝ) ^ (-(s * (1 - 1 / q)))) := by
        rw [mul_assoc, ofReal_two_rpow_mul]
        congr 3
        ring
    _ ≤ (∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) * c k) *
        ENNReal.ofReal ((2 : ℝ) ^ (s * (1 - 1 / q))) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(s * (1 - 1 / q)))) := by gcongr
    _ = _ := by
        rw [mul_assoc, ofReal_two_rpow_mul]
        simp

lemma exists_eq_two_rpow {m : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) :
    ∃ s : ℝ, m = ENNReal.ofReal ((2 : ℝ) ^ s) := by
  refine ⟨Real.logb 2 m.toReal, ?_⟩
  rw [Real.rpow_logb (by norm_num) (by norm_num) (ENNReal.toReal_pos h0 ht),
    ENNReal.ofReal_toReal ht]

/-- The weak type bound on a set of finite measure. -/
lemma HasPieceBounds.weak_le_of_ne_top {q₀ q q₁ γ : ℝ} {F : ℤ → β → ℂ} {c : ℤ → ℝ≥0∞}
    (hF : HasPieceBounds ν q₀ q q₁ γ F c) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    {W : ℝ≥0∞} (hW : ∀ s : ℝ, ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) ≤ W)
    {E : Set β} {t : ℝ≥0∞} (hE : ν E ≠ ⊤) (ht : ∀ᵐ y ∂(ν.restrict E), t ≤ ∑' k, ‖F k y‖ₑ) :
    t * ν E ^ (1 / q) ≤ W * ⨆ k, c k := by
  have hq : 0 < q := by linarith
  by_cases h0 : ν E = 0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact zero_le
  · obtain ⟨s, hs⟩ := exists_eq_two_rpow h0 hE
    rw [hs, ofReal_two_rpow_rpow, mul_one_div]
    refine (hF.level_le hq₀ h₀ h₁ hs ht).trans ?_
    calc ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) * c k
        ≤ ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) * ⨆ k, c k :=
          ENNReal.tsum_le_tsum fun k => by gcongr; exact le_iSup c k
      _ ≤ W * ⨆ k, c k := by
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact hW s

/-- A finite sum of functions of finite `L^r` norm has level sets of finite measure. -/
lemma measure_lt_sum_enorm_lt_top {F : ℤ → β → ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hF : ∀ k, MemLp (F k) (ENNReal.ofReal r) ν) (s : Finset ℤ) {t : ℝ≥0∞} (ht : t ≠ 0) :
    ν {y | t < ∑ k ∈ s, ‖F k y‖ₑ} < ⊤ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    linarith
  have h1 : MemLp (fun y => ∑ k ∈ s, ‖F k y‖) (ENNReal.ofReal r) ν :=
    memLp_finsetSum s fun k _ => (hF k).norm
  have h2 : ∀ y, ‖∑ k ∈ s, ‖F k y‖‖ₑ = ∑ k ∈ s, ‖F k y‖ₑ := by
    intro y
    rw [Real.enorm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
    simp
  refine lt_of_le_of_lt (measure_mono ?_)
    (h1.meas_ge_lt_top'_enorm hr0 ENNReal.ofReal_ne_top ht (by simp))
  intro y hy
  simp only [mem_ofPred_eq, h2] at hy ⊢
  exact hy.le

/-- The weak type bound for the level sets of the sum of the pieces. In particular these sets have
finite measure if the coefficients are bounded. -/
lemma HasPieceBounds.weak_le {q₀ q q₁ γ : ℝ} {F : ℤ → β → ℂ} {c : ℤ → ℝ≥0∞}
    (hF : HasPieceBounds ν q₀ q q₁ γ F c) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    {W : ℝ≥0∞} (hW : ∀ s : ℝ, ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) ≤ W)
    (hc : ∀ k, c k ≠ ⊤) (t : ℝ≥0∞) :
    t * ν {y | t < ∑' k, ‖F k y‖ₑ} ^ (1 / q) ≤ W * ⨆ k, c k := by
  have hq : 0 < q := by linarith
  by_cases ht : t = 0
  · simp [ht]
  have hmem : ∀ k, MemLp (F k) (ENNReal.ofReal q₀) ν := fun k =>
    (hF.left k).trans_lt (ENNReal.mul_lt_top (hc k).lt_top ENNReal.ofReal_lt_top)
  have hU : {y | t < ∑' k, ‖F k y‖ₑ} = ⋃ s : Finset ℤ, {y | t < ∑ k ∈ s, ‖F k y‖ₑ} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff]
  have hmono : Monotone fun s : Finset ℤ => {y | t < ∑ k ∈ s, ‖F k y‖ₑ} := by
    intro s s' hss y hy
    have hy' : t < ∑ k ∈ s, ‖F k y‖ₑ := hy
    exact lt_of_lt_of_le hy' (Finset.sum_le_sum_of_subset hss)
  have hpow : ν {y | t < ∑' k, ‖F k y‖ₑ} ^ (1 / q)
      = ⨆ s : Finset ℤ, ν {y | t < ∑ k ∈ s, ‖F k y‖ₑ} ^ (1 / q) := by
    rw [hU, hmono.measure_iUnion]
    exact (ENNReal.orderIsoRpow (1 / q) (by positivity)).map_iSup _
  rw [hpow, ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  have hnull : NullMeasurableSet {y | t < ∑ k ∈ s, ‖F k y‖ₑ} ν :=
    nullMeasurableSet_lt aemeasurable_const
      (Finset.aemeasurable_fun_sum s fun k _ => (hF.meas k).enorm)
  refine hF.weak_le_of_ne_top hq₀ h₀ h₁ hW (measure_lt_sum_enorm_lt_top hq₀ hmem s ht).ne ?_
  filter_upwards [ae_restrict_mem₀ hnull] with y hy
  exact hy.le.trans (ENNReal.sum_le_tsum s)

end ReverseSquareKnapp
