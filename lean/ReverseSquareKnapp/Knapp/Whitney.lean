-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.BlockSum
public import ReverseSquareKnapp.Knapp.Whitney.Series
public import ReverseSquareKnapp.Knapp.Whitney.Level

/-! # Whitney decomposition and summation over scales -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- Only the values of the phase on the domain matter. -/
theorem graphExtension_indicator_phase {d : ℕ} (ψ : Space d → ℝ) {D : Set (Space d)}
    (hD : MeasurableSet D) (g : Space d → ℂ) :
    graphExtension (D.indicator ψ) D g = graphExtension ψ D g := by
  funext z
  refine setIntegral_congr_fun hD fun v hv => ?_
  simp only [indicator_of_mem hv]

/-- Shrinking the domain does not change the extension of a function supported in the smaller
domain. -/
theorem graphExtension_mono_domain {d : ℕ} (ψ : Space d → ℝ) {D D' : Set (Space d)}
    (hD : MeasurableSet D) (hDD : D' ⊆ D) {g : Space d → ℂ} (hg : ∀ v ∉ D', g v = 0) :
    graphExtension ψ D' g = graphExtension ψ D g := by
  funext z
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hDD fun v hv => ?_).symm
  rw [hg v hv.2, mul_zero]

theorem measurable_indicator_phase_whitney {d : ℕ} {ψ : Space d → ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (hψ : ContinuousOn ψ D) : Measurable (D.indicator ψ) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hψ.measurable_piecewise continuousOn_const hD

/-- The `L^q` norm of a function from the `L^{q/2}` norm of its square. -/
theorem eLpNorm_mul_self {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : AEStronglyMeasurable F μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm F (ENNReal.ofReal q) μ =
      eLpNorm (fun z => F z * F z) (ENNReal.ofReal (q / 2)) μ ^ (1 / 2 : ℝ) := by
  have h1 : eLpNorm (fun z => F z * F z) (ENNReal.ofReal (q / 2)) μ =
      eLpNorm (fun z => ‖F z‖ ^ (2 : ℝ)) (ENNReal.ofReal (q / 2)) μ := by
    have hF2 : AEStronglyMeasurable (fun z => ‖F z‖ ^ (2 : ℝ)) μ :=
      (hF.norm.aemeasurable.pow_const _).aestronglyMeasurable
    refine eLpNorm_congr_norm_ae (hF.mul hF) hF2 (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.rpow_two, sq]
  rw [h1, eLpNorm_norm_rpow F hF two_pos, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.rpow_mul]
  norm_num

/-- The bilinear gain at all scales implies the restricted bound on the scaling line. -/
theorem graphRestrictedOn_of_bilinearGain {d : ℕ} (hd : 1 ≤ d) {q a x η : ℝ}
    (hq : 2 * ((d : ℝ) + 1) / d < q) (hq4 : q < 4) (hqa : 1 / a = 1 - ((d : ℝ) + 2) / (d * q))
    (hx : 1 - ((d : ℝ) + 2) / (d * q) < x) (hx1 : x ≤ 1) (hη : 0 < η) {ψ : Space d → ℝ}
    (hψ : ContinuousOn ψ (Metric.closedBall 0 η)) (h : BilinearGain ψ η q x) :
    ∃ η', 0 < η' ∧ η' < η ∧ GraphRestrictedOn ψ η' q a := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set κ : ℝ := 1 - ((d : ℝ) + 2) / (d * q) with hκ
  have hqd : 2 * ((d : ℝ) + 1) < q * d := (div_lt_iff₀ hd0).1 hq
  have hq2 : 2 < q := by nlinarith
  have hq0 : 0 < q := by linarith
  have hκq : 1 < κ * q := by
    have h1 : κ * q * d = q * d - (d + 2) := by
      rw [hκ]
      field_simp
    have h2 : 1 * (d : ℝ) < κ * q * d := by rw [h1]; linarith
    exact lt_of_mul_lt_mul_right h2 hd0.le
  have hκ0 : 0 < κ := by
    by_contra hneg
    nlinarith
  have hxq : 0 ≤ 2 * x * (q / 2) - 1 := by nlinarith
  have hκs : 1 / (q / 2) < 2 * κ := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  set D : Set (Space d) := Metric.closedBall 0 η with hDdef
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDfin : volume D < ⊤ := measure_closedBall_lt_top
  set φ : Space d → ℝ := D.indicator ψ with hφ
  have hφm : Measurable φ := measurable_indicator_phase_whitney hDm hψ
  have hgain : BilinearGain φ η q x := by
    obtain ⟨C, hC⟩ := h
    have hE : ∀ g, graphExtension φ (Metric.closedBall 0 η) g =
        graphExtension ψ (Metric.closedBall 0 η) g := graphExtension_indicator_phase ψ hDm
    refine ⟨C, ?_⟩
    simp only [hE]
    exact hC
  set ρ : ℝ := η / (d + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρη : ρ ≤ η := div_le_self hη.le (by linarith)
  have hdρ : d * ρ < η := by
    rw [hρdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C₁, hC₁⟩ := exists_whitneyPart_le hφm hq2 hq4 hxq hgain
  obtain ⟨C₂, hC₂⟩ := exists_scale_sum_le hd hρ (by linarith : (0 : ℝ) < q / 2) hxq hx hκs
  refine ⟨ρ / 2, by positivity, by linarith, (C₁ * C₂) ^ (1 / 2 : ℝ), ?_⟩
  intro A g hA hAsub hg hgA
  have hgsupp : ∀ v ∉ A, g v = 0 := fun v hv => by simpa [hv] using hgA v
  have hAfin : volume A < ⊤ := (measure_mono hAsub).trans_lt measure_closedBall_lt_top
  have hb : ∀ v, ‖g v‖ ≤ 1 := fun v => (hgA v).trans (indicator_le_self' (by simp) v)
  rw [graphExtension_mono_domain ψ hDm (Metric.closedBall_subset_closedBall (by linarith))
    (fun v hv => hgsupp v fun h => hv (hAsub h)), ← graphExtension_indicator_phase ψ hDm, hqa]
  set F := graphExtension φ D g
  have hFm : StronglyMeasurable F := stronglyMeasurable_graphExtension hφm D hg
  rcases eq_or_ne (volume A) 0 with hA0 | hA0
  · have : F = fun _ => 0 := by
      funext z
      have := enorm_graphExtension_le (ψ := φ) (D := D) hA hgA z
      rw [hA0] at this
      simpa using this
    rw [this]
    simp
  have hm : 0 < (volume A).toReal := ENNReal.toReal_pos hA0 hAfin.ne
  have hsupp : ∀ (k : ℕ) (v), g v ≠ 0 → gridIdx (ρ * 2⁻¹ ^ k) v ∈ gridBox d k := by
    intro k v hv
    refine gridIdx_mem_box (by positivity) fun i => ?_
    have h1 : (2⁻¹ : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc, h1, mul_one]
    have hvA : v ∈ A := by
      by_contra hvA
      exact hv (hgsupp v hvA)
    have h2 : ‖v‖ ≤ ρ / 2 := mem_closedBall_zero_iff.1 (hAsub hvA)
    have h3 := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs] at h3
    linarith
  set t : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (((ρ * (2 : ℝ)⁻¹ ^ k) ^ d) ^ (2 * (κ - x)) *
    ((volume A).toReal * min (volume A).toReal ((ρ * (2 : ℝ)⁻¹ ^ k) ^ d) ^
      (2 * x * (q / 2) - 1)) ^ (1 / (q / 2)))
  have hlevel : ∀ k : ℕ, eLpNorm (whitneyPart φ D g (ρ * 2⁻¹ ^ (k + 1)) k)
      (ENNReal.ofReal (q / 2)) volume ≤ C₁ * t (k + 1) := by
    intro k
    refine hC₁ A g hA hAfin hg hgA k (ρ * 2⁻¹ ^ (k + 1)) (by positivity) ?_
    have h1 : (2⁻¹ : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc ρ, h1, mul_one]
    exact hdρ
  have hpartial : ∀ N : ℕ, eLpNorm (fun z => ∑ k ∈ Finset.range N,
      whitneyPart φ D g (ρ * 2⁻¹ ^ (k + 1)) k z) (ENNReal.ofReal (q / 2)) volume ≤
      C₁ * (C₂ * ENNReal.ofReal ((volume A).toReal ^ (2 * κ))) := by
    intro N
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
      rw [ENNReal.one_le_ofReal]; linarith
    have h2 : (fun z => ∑ k ∈ Finset.range N, whitneyPart φ D g (ρ * 2⁻¹ ^ (k + 1)) k z) =
        ∑ k ∈ Finset.range N, whitneyPart φ D g (ρ * 2⁻¹ ^ (k + 1)) k := by
      funext z; simp
    rw [h2]
    calc _ ≤ ∑ k ∈ Finset.range N, eLpNorm (whitneyPart φ D g (ρ * 2⁻¹ ^ (k + 1)) k)
          (ENNReal.ofReal (q / 2)) volume := eLpNorm_sum_le h1
      _ ≤ ∑ k ∈ Finset.range N, C₁ * t (k + 1) := Finset.sum_le_sum fun k _ => hlevel k
      _ = C₁ * ∑ k ∈ Finset.range N, t (k + 1) := by rw [Finset.mul_sum]
      _ ≤ C₁ * ∑' k, t (k + 1) := by gcongr; exact ENNReal.sum_le_tsum _
      _ ≤ C₁ * ∑' k, t k :=
          mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) t) _
      _ ≤ _ := by gcongr; exact hC₂ _ hm
  have hsq : eLpNorm (fun z => F z * F z) (ENNReal.ofReal (q / 2)) volume ≤
      C₁ * (C₂ * ENNReal.ofReal ((volume A).toReal ^ (2 * κ))) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun N => ?_) _
      (hFm.mul hFm).aestronglyMeasurable (Eventually.of_forall fun z =>
        tendsto_whitney_sum hd hφm hDfin hg hb hρ hsupp z)).trans ?_
    · exact (Finset.measurable_fun_sum _ fun k _ =>
        measurable_whitneyPart hφm D hg _ k).aestronglyMeasurable
    · refine (liminf_le_liminf (Eventually.of_forall hpartial)).trans ?_
      simp
  rw [eLpNorm_mul_self hFm.aestronglyMeasurable hq0]
  calc _ ≤ ((C₁ : ℝ≥0∞) * (C₂ * ENNReal.ofReal ((volume A).toReal ^ (2 * κ)))) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
          ENNReal.ofReal_toReal hAfin.ne, ← ENNReal.rpow_mul,
          ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_mul]
        congr 2
        ring

end ReverseSquareKnapp
