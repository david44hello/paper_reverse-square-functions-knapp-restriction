-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation.Pieces

/-! # The Lorentz norm of a sum of pieces with geometric bounds at two exponents -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Shifting the measure exponent `s` to the next integer costs a fixed factor. -/
lemma geomWeight_shift_le {ε x s : ℝ} (hε : 0 ≤ ε) :
    geomWeight ε (x + s) ≤ ENNReal.ofReal ((2 : ℝ) ^ ε) * geomWeight ε (x + ⌈s⌉) := by
  have h := geomWeight_le_of_abs_sub_le (s := x + s) (t := x + ⌈s⌉) (r := 1) hε ?_
  · rwa [mul_one] at h
  · have h1 : x + (⌈s⌉ : ℝ) = (x + s) + (⌈s⌉ - s) := by ring
    have h2 : |(⌈s⌉ : ℝ) - s| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [Int.le_ceil s]
      · linarith [Int.ceil_lt_add_one s]
    rw [h1]
    exact (abs_add_le _ _).trans (by linarith)

/-- The set of positive reals below an extended nonnegative number. -/
def belowSet (T : ℝ≥0∞) : Set ℝ := {t | 0 < t ∧ ENNReal.ofReal t ≤ T}

lemma measurableSet_belowSet (T : ℝ≥0∞) : MeasurableSet (belowSet T) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le ENNReal.measurable_ofReal measurable_const)

lemma volume_belowSet_le (T : ℝ≥0∞) : volume (belowSet T) ≤ T := by
  by_cases hT : T = ⊤
  · simp [hT]
  · have h1 : belowSet T ⊆ Ioc 0 T.toReal := fun t ht =>
      ⟨ht.1, (ENNReal.ofReal_le_iff_le_toReal hT).1 ht.2⟩
    refine (measure_mono h1).trans ?_
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hT]

/-- The Lorentz integrand at `t` is at most a constant for `t ≤ T`. -/
lemma lorentz_integrand_le {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : 1 ≤ u) {M D T : ℝ≥0∞}
    (hM : M ≤ D) (hT : ENNReal.ofReal t ≤ T) :
    (ENNReal.ofReal t * M) ^ u * ENNReal.ofReal t⁻¹ ≤ D ^ u * T ^ (u - 1) := by
  have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have h1 : (ENNReal.ofReal t) ^ u * ENNReal.ofReal t⁻¹ = (ENNReal.ofReal t) ^ (u - 1) := by
    rw [ENNReal.rpow_sub _ _ ht0 ENNReal.ofReal_ne_top, ENNReal.rpow_one,
      ENNReal.ofReal_inv_of_pos ht, div_eq_mul_inv]
  calc (ENNReal.ofReal t * M) ^ u * ENNReal.ofReal t⁻¹
      = M ^ u * ((ENNReal.ofReal t) ^ u * ENNReal.ofReal t⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        ring
    _ ≤ D ^ u * T ^ (u - 1) := by
        rw [h1]
        gcongr

lemma rpow_sub_one_mul_self (T : ℝ≥0∞) {u : ℝ} (hu : 1 ≤ u) : T ^ (u - 1) * T = T ^ u := by
  nth_rewrite 2 [← ENNReal.rpow_one T]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
  congr 1
  ring

/-- If at each `t > 0` the Lorentz function is controlled by one of countably many constants, then
the Lorentz integral is controlled by the sum of their powers. -/
lemma lorentz_integral_le {M : ℝ → ℝ≥0∞} {D T : ℤ → ℝ≥0∞} {u : ℝ} (hu : 1 ≤ u)
    (h : ∀ t : ℝ, 0 < t → M t = 0 ∨ ∃ j, M t ≤ D j ∧ ENNReal.ofReal t ≤ T j) :
    ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t * M t) ^ u * ENNReal.ofReal t⁻¹
      ≤ ∑' j, (D j * T j) ^ u := by
  calc ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t * M t) ^ u * ENNReal.ofReal t⁻¹
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∑' j, (belowSet (T j)).indicator
          (fun _ => D j ^ u * T j ^ (u - 1)) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        rcases h t ht with h0 | ⟨j, hj, hjT⟩
        · rw [h0, mul_zero, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
          exact zero_le
        · refine le_trans ?_ (ENNReal.le_tsum j)
          rw [indicator_of_mem (show t ∈ belowSet (T j) from ⟨ht, hjT⟩)]
          exact lorentz_integrand_le ht hu hj hjT
    _ ≤ ∫⁻ t, ∑' j, (belowSet (T j)).indicator (fun _ => D j ^ u * T j ^ (u - 1)) t :=
        setLIntegral_le_lintegral _ _
    _ = ∑' j, D j ^ u * T j ^ (u - 1) * volume (belowSet (T j)) := by
        rw [lintegral_tsum fun j =>
          (measurable_const.indicator (measurableSet_belowSet (T j))).aemeasurable]
        congr 1
        ext j
        rw [lintegral_indicator_const (measurableSet_belowSet (T j))]
    _ ≤ ∑' j, (D j * T j) ^ u := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← rpow_sub_one_mul_self (T j) hu,
          ← mul_assoc]
        gcongr
        exact volume_belowSet_le _

/-- The level sets of the sum of the pieces, grouped by the dyadic size of their measure. -/
lemma HasPieceBounds.exists_level_index {q₀ q q₁ γ : ℝ} {F : ℤ → β → ℂ} {c : ℤ → ℝ≥0∞}
    (hF : HasPieceBounds ν q₀ q q₁ γ F c) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    {t : ℝ≥0∞} (hfin : ν {y | t < ∑' k, ‖F k y‖ₑ} ≠ ⊤) :
    ν {y | t < ∑' k, ‖F k y‖ₑ} ^ (1 / q) = 0 ∨
      ∃ j : ℤ, ν {y | t < ∑' k, ‖F k y‖ₑ} ^ (1 / q) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) / q)) ∧
        t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((j : ℝ) - 1) / q))) *
          (ENNReal.ofReal ((2 : ℝ) ^ decayExponent q₀ q q₁) *
            ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + j) * c k) := by
  have hq : 0 < q := by linarith
  have hε := (decayExponent_pos hq₀ h₀ h₁).le
  by_cases h0 : ν {y | t < ∑' k, ‖F k y‖ₑ} = 0
  · left
    rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
  right
  obtain ⟨s, hs⟩ := exists_eq_two_rpow h0 hfin
  refine ⟨⌈s⌉, ?_, ?_⟩
  · rw [hs, ofReal_two_rpow_rpow, mul_one_div]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
    exact Int.le_ceil s
  · have hnull : NullMeasurableSet {y | t < ∑' k, ‖F k y‖ₑ} ν :=
      nullMeasurableSet_lt aemeasurable_const
        (AEMeasurable.tsum fun k => (hF.meas k).enorm)
    have h2 : ∀ᵐ y ∂(ν.restrict {y | t < ∑' k, ‖F k y‖ₑ}), t ≤ ∑' k, ‖F k y‖ₑ := by
      filter_upwards [ae_restrict_mem₀ hnull] with y hy
      exact hy.le
    have h3 := hF.level_le hq₀ h₀ h₁ hs h2
    calc t = ENNReal.ofReal ((2 : ℝ) ^ (-(s / q))) * (t * ENNReal.ofReal ((2 : ℝ) ^ (s / q))) := by
          rw [mul_comm t, ← mul_assoc, ofReal_two_rpow_mul]
          simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((⌈s⌉ : ℝ) - 1) / q))) *
          ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ decayExponent q₀ q q₁) *
            (geomWeight (decayExponent q₀ q q₁) (k * γ + ⌈s⌉) * c k) := by
          gcongr
          · norm_num
          · linarith [Int.ceil_lt_add_one s]
          · refine h3.trans (ENNReal.tsum_le_tsum fun k => ?_)
            rw [← mul_assoc]
            gcongr
            exact geomWeight_shift_le hε
      _ = _ := by rw [ENNReal.tsum_mul_left]

/-- The Lorentz integral of the sum of the pieces. -/
lemma HasPieceBounds.lorentz_integral_le {q₀ q q₁ γ : ℝ} {F : ℤ → β → ℂ} {c : ℤ → ℝ≥0∞}
    (hF : HasPieceBounds ν q₀ q q₁ γ F c) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    {W : ℝ≥0∞} (hW : ∀ s : ℝ, ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) ≤ W)
    (hW' : ∀ s : ℝ, ∑' j : ℤ, geomWeight (decayExponent q₀ q q₁) (s + j) ≤ W)
    (hfin : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < ∑' k, ‖F k y‖ₑ} ≠ ⊤)
    {u : ℝ} (hu : 1 ≤ u) :
    ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t *
        ν {y | ENNReal.ofReal t < ∑' k, ‖F k y‖ₑ} ^ (1 / q)) ^ u * ENNReal.ofReal t⁻¹
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 / q + decayExponent q₀ q q₁)) * W) ^ u * ∑' k, c k ^ u := by
  have hu0 : 0 ≤ u := by linarith
  refine (ReverseSquareKnapp.lorentz_integral_le hu
    (D := fun j : ℤ => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) / q)))
    (T := fun j : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-(((j : ℝ) - 1) / q))) *
          (ENNReal.ofReal ((2 : ℝ) ^ decayExponent q₀ q q₁) *
            ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + j) * c k))
    fun t ht => hF.exists_level_index hq₀ h₀ h₁ (hfin t ht)).trans ?_
  have h1 : ∀ j : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) / q)) *
      (ENNReal.ofReal ((2 : ℝ) ^ (-(((j : ℝ) - 1) / q))) *
          (ENNReal.ofReal ((2 : ℝ) ^ decayExponent q₀ q q₁) *
            ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + j) * c k))) ^ u
      = ENNReal.ofReal ((2 : ℝ) ^ (1 / q + decayExponent q₀ q q₁)) ^ u *
        (∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + j) * c k) ^ u := by
    intro j
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hu0, ← mul_assoc, ← mul_assoc, ofReal_two_rpow_mul,
      ofReal_two_rpow_mul]
    congr 5
    ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hu0, mul_assoc]
  gcongr
  exact tsum_tsum_mul_rpow_le hu
    (fun j k : ℤ => geomWeight (decayExponent q₀ q q₁) (k * γ + j)) c
    (fun j => hW j) (fun k => hW' (k * γ))

/-- The Lorentz norm is monotone in the level sets. -/
lemma eLorentzNorm_le_of_measure_le {f : β → ℂ} {S : β → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hf : ∀ᵐ y ∂ν, ‖f y‖ₑ ≤ S y) (t : ℝ≥0∞) :
    t * ν {y | t < ‖f y‖ₑ} ^ (1 / q) ≤ t * ν {y | t < S y} ^ (1 / q) := by
  gcongr 1
  refine ENNReal.rpow_le_rpow (measure_mono_ae ?_) (by positivity)
  filter_upwards [hf] with y hy hty
  exact lt_of_lt_of_le hty hy

/-- The interpolation bound for a sum of pieces, with explicit constants. -/
lemma HasPieceBounds.eLorentzNorm_le {q₀ q q₁ γ : ℝ} {F : ℤ → β → ℂ} {c : ℤ → ℝ≥0∞}
    (hF : HasPieceBounds ν q₀ q q₁ γ F c) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁)
    {W : ℝ≥0∞} (hWtop : W ≠ ⊤)
    (hW : ∀ s : ℝ, ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) ≤ W)
    (hW' : ∀ s : ℝ, ∑' j : ℤ, geomWeight (decayExponent q₀ q q₁) (s + j) ≤ W)
    {f : β → ℂ} (hf : ∀ᵐ y ∂ν, ‖f y‖ₑ ≤ ∑' k, ‖F k y‖ₑ) {u : ℝ≥0∞} (hu : 1 ≤ u)
    (hc : seqNorm c u ≠ ⊤) :
    eLorentzNorm f q u ν ≤ (W + ENNReal.ofReal q ^ (1 / u.toReal) *
      (ENNReal.ofReal ((2 : ℝ) ^ (1 / q + decayExponent q₀ q q₁)) * W)) * seqNorm c u := by
  have hq : 0 < q := by linarith
  have hck : ∀ k, c k ≠ ⊤ := fun k => ne_top_of_le_ne_top hc (le_seqNorm c hu k)
  have hsup : ⨆ k, c k ≤ seqNorm c u := iSup_le fun k => le_seqNorm c hu k
  have hweak := hF.weak_le hq₀ h₀ h₁ hW hck
  unfold eLorentzNorm
  split_ifs with hut
  · refine iSup_le fun t => ?_
    refine (eLorentzNorm_le_of_measure_le hq hf t).trans ((hweak t).trans ?_)
    gcongr
    exact le_self_add
  · have hu1 : 1 ≤ u.toReal := one_le_toReal hu hut
    have hu0 : 0 < u.toReal := by linarith
    have hfin : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < ∑' k, ‖F k y‖ₑ} ≠ ⊤ := by
      intro t ht htop
      have h1 := hweak (ENNReal.ofReal t)
      rw [htop, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (by simpa using ht)] at h1
      exact ENNReal.mul_ne_top hWtop (ne_top_of_le_ne_top hc hsup) (top_le_iff.1 h1)
    have hint := hF.lorentz_integral_le hq₀ h₀ h₁ hW hW' hfin hu1
    calc (ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * ν {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q)) ^ u.toReal *
            ENNReal.ofReal t⁻¹) ^ (1 / u.toReal)
        ≤ (ENNReal.ofReal q * ((ENNReal.ofReal ((2 : ℝ) ^ (1 / q + decayExponent q₀ q q₁)) * W)
            ^ u.toReal * ∑' k, c k ^ u.toReal)) ^ (1 / u.toReal) := by
          gcongr
          refine le_trans (lintegral_mono fun t => ?_) hint
          gcongr ?_ ^ _ * _
          exact eLorentzNorm_le_of_measure_le hq hf _
      _ = ENNReal.ofReal q ^ (1 / u.toReal) *
          (ENNReal.ofReal ((2 : ℝ) ^ (1 / q + decayExponent q₀ q q₁)) * W) * seqNorm c u := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hu0.ne', ENNReal.rpow_one, seqNorm, ite_eq_right hut]
          ring
      _ ≤ _ := by
          gcongr
          exact le_add_self

end ReverseSquareKnapp
