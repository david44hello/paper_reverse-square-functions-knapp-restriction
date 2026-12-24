-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Drift
public import ReverseSquareKnapp.Energy.SmoothEnergy
public import ReverseSquareKnapp.Energy.EnergyDrift
public import ReverseSquareKnapp.Energy.Middle
public import ReverseSquareKnapp.Energy.Initial
public import ReverseSquareKnapp.Energy.Final

/-! # The estimate on one chart for normalized data: the chain of Section 7 -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The area of the annulus with radii `2b` and `3b`. -/
theorem volume_real_annulus {b : ℝ} (hb : 0 < b) :
    volume.real {w : Fin 2 → ℝ | 2 * b < √(w 0 ^ 2 + w 1 ^ 2) ∧ √(w 0 ^ 2 + w 1 ^ 2) < 3 * b} =
      5 * Real.pi * b ^ 2 := by
  have h1 : (WithLp.ofLp ⁻¹' {w : Fin 2 → ℝ | 2 * b < √(w 0 ^ 2 + w 1 ^ 2) ∧
      √(w 0 ^ 2 + w 1 ^ 2) < 3 * b} : Set (Space 2)) =
      Metric.ball 0 (3 * b) \ Metric.closedBall 0 (2 * b) := by
    ext x
    have hx : √(x 0 ^ 2 + x 1 ^ 2) = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    simp only [mem_preimage, mem_setOf_eq, mem_diff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      not_le]
    rw [hx]
    exact and_comm
  have hm : MeasurableSet {w : Fin 2 → ℝ | 2 * b < √(w 0 ^ 2 + w 1 ^ 2) ∧
      √(w 0 ^ 2 + w 1 ^ 2) < 3 * b} := by
    have hc : Continuous fun w : Fin 2 → ℝ => √(w 0 ^ 2 + w 1 ^ 2) := by fun_prop
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet
  have hsub : Metric.closedBall (0 : Space 2) (2 * b) ⊆ Metric.ball 0 (3 * b) :=
    Metric.closedBall_subset_ball (by linarith)
  rw [measureReal_def, ← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet, h1, measure_diff hsub Metric.isClosed_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne, EuclideanSpace.volume_ball_fin_two,
    EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_ofReal]
  · ring
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos (pow_pos hb 2)]

/-- Integrals of functions of `T` over the shell `|T| ≤ 1`, `2b < s < 3b`. -/
theorem setIntegral_shell {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ z in {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, g (z 0) =
      5 * Real.pi * b ^ 2 * ∫ T in Icc (-1 : ℝ) 1, g T := by
  set E : Space 3 ≃ᵐ ℝ × (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) with hE
  have hEp : MeasurePreserving E volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  set A : Set (Fin 2 → ℝ) := {w | 2 * b < √(w 0 ^ 2 + w 1 ^ 2) ∧ √(w 0 ^ 2 + w 1 ^ 2) < 3 * b}
    with hA
  have h1 : {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b} =
      E ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ A) := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, mem_prod, abs_le, mem_Icc]
    rfl
  have h2 := hEp.setIntegral_preimage_emb E.measurableEmbedding (fun p => g p.1 * 1)
    (Icc (-1 : ℝ) 1 ×ˢ A)
  rw [setIntegral_prod_mul g (fun _ => (1 : ℝ)), setIntegral_const, smul_eq_mul, mul_one,
    volume_real_annulus hb] at h2
  rw [h1, mul_comm, ← h2]
  exact integral_congr_ae (Eventually.of_forall fun z => (mul_one (g (z 0))).symm)

theorem isCompact_driftBand (σ : ℝ) : IsCompact (driftBand σ) :=
  isCompact_band σ (2 * σ) 2

theorem isCompact_closedShell (b : ℝ) :
    IsCompact {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b ≤ axisDist z ∧ axisDist z ≤ 3 * b} :=
  isCompact_band (2 * b) (3 * b) 1

theorem continuous_axisDist : Continuous axisDist := by
  unfold axisDist
  fun_prop

/-- A positive power of a small number is small. -/
theorem exists_rpow_lt {e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ h, 0 < h → h < h₀ → h ^ e < t := by
  refine ⟨min (1 / 2) (t ^ (1 / e)), by positivity,
    (min_le_left _ _).trans_lt (by norm_num), fun h h0 h1 => ?_⟩
  calc h ^ e < (t ^ (1 / e)) ^ e :=
        Real.rpow_lt_rpow h0.le (h1.trans_le (min_le_right _ _)) he
    _ = t := by rw [← Real.rpow_mul ht.le, one_div_mul_cancel he.ne', Real.rpow_one]

namespace Setup

variable {d : ℕ}

theorem Meets.mono {S : Setup d} {P : Params} {h₀ h₁ : ℝ} (hS : S.Meets P h₀) (h : h₀ ≤ h₁) :
    S.Meets P h₁ :=
  { hS with h_lt := hS.h_lt.trans_le h }

theorem Meets.diagonal {S : Setup d} {P : Params} {h₀ K : ℝ} (hS : S.Meets P h₀) (h1 : 1 ≤ K)
    (hK : K ≤ S.h⁻¹ ^ (d + 1)) : (S.diagonal K).Meets P h₀ where
  w₀_eq := hS.w₀_eq
  ε_eq := hS.ε_eq
  ρ_eq := hS.ρ_eq
  ℓ_eq := hS.ℓ_eq
  h_pos := hS.h_pos
  h_lt := hS.h_lt
  chart := hS.chart
  lattice := hS.lattice
  height_mem := hS.height_mem
  slope_le := hS.slope_le
  mass := hS.mass
  one_le_K := h1
  K_le := hK

/-- The chain of comparisons for one setup, with all estimates as hypotheses. -/
theorem chain_bound {b α ζ A B C₁ c₁ I : ℝ} {σ C : ℝ} {F₁ F₂ : Space 3 → ℝ} {J : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hbσ : b < σ) (hσ : σ < 1 / 4) (hA : 0 < A) (hc₁ : 0 < c₁)
    (hF₁ : ContinuousOn F₁ {z | b < axisDist z ∧ axisDist z < 3})
    (hF₂ : ContinuousOn F₂ {z | b < axisDist z ∧ axisDist z < 3})
    (hJ : ∀ T, 0 ≤ J T)
    (hout : b⁻¹ ^ 2 * ∫ z in {z | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, F₁ z
      ≤ A * b ^ (-α) * ∫ z in driftBand σ, F₁ z)
    (hin : ∫ z in driftBand σ, F₂ z ≤ A * b ^ (-(8 * α)) * B)
    (hmid : ∀ z ∈ driftBand σ, F₁ z ≤ 3 * F₂ z)
    (hfin : ∀ z, 2 * b < axisDist z → axisDist z < 3 * b → c₁ * b ^ 2 * J (z 0) ≤ F₁ z) :
    5 * Real.pi * c₁ * b ^ 2 * ∫ T in Icc (-1 : ℝ) 1, J T ≤ 3 * A ^ 2 * b ^ (-(9 * α)) * B := by
  have hband : driftBand σ ⊆ {z | b < axisDist z ∧ axisDist z < 3} := fun z hz =>
    ⟨hbσ.trans_le hz.2.1, hz.2.2.trans_lt (by linarith)⟩
  have hshell : {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b ≤ axisDist z ∧ axisDist z ≤ 3 * b} ⊆
      {z | b < axisDist z ∧ axisDist z < 3} := fun z hz =>
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hi₁ : IntegrableOn F₁ (driftBand σ) :=
    (hF₁.mono hband).integrableOn_compact (isCompact_driftBand σ)
  have hi₂ : IntegrableOn F₂ (driftBand σ) :=
    (hF₂.mono hband).integrableOn_compact (isCompact_driftBand σ)
  have hi₃ : IntegrableOn F₁ {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b} :=
    ((hF₁.mono hshell).integrableOn_compact (isCompact_closedShell b)).mono_set
      fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeas : MeasurableSet
      {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b} := by
    refine ((isClosed_le (f := fun z : Space 3 => |z 0|) (g := fun _ => 1) (by fun_prop)
      continuous_const).measurableSet).inter ?_
    exact ((isOpen_lt continuous_const continuous_axisDist).inter
      (isOpen_lt continuous_axisDist continuous_const)).measurableSet
  have h1 : c₁ * b ^ 2 * (5 * Real.pi * b ^ 2 * ∫ T in Icc (-1 : ℝ) 1, J T) ≤
      ∫ z in {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, F₁ z := by
    rw [← setIntegral_shell hb J, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) hi₃ ?_
    · exact mul_nonneg (by positivity) (hJ _)
    · exact (ae_restrict_mem hmeas).mono fun z hz => hfin z hz.2.1 hz.2.2
  have h2 : ∫ z in driftBand σ, F₁ z ≤ 3 * ∫ z in driftBand σ, F₂ z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi₁ (hi₂.const_mul 3) (isCompact_driftBand σ).measurableSet hmid
  have hbα : 0 < b ^ (-α) := Real.rpow_pos_of_pos hb _
  have h3 : b⁻¹ ^ 2 * (c₁ * b ^ 2 * (5 * Real.pi * b ^ 2 * ∫ T in Icc (-1 : ℝ) 1, J T)) ≤
      A * b ^ (-α) * (3 * (A * b ^ (-(8 * α)) * B)) :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans <| hout.trans <|
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hin (by norm_num)))
        (by positivity)
  have h4 : b ^ (-(9 * α)) = b ^ (-α) * b ^ (-(8 * α)) := by
    rw [← Real.rpow_add hb]; ring_nf
  calc 5 * Real.pi * c₁ * b ^ 2 * ∫ T in Icc (-1 : ℝ) 1, J T
      = b⁻¹ ^ 2 * (c₁ * b ^ 2 * (5 * Real.pi * b ^ 2 * ∫ T in Icc (-1 : ℝ) 1, J T)) := by
        field_simp
    _ ≤ A * b ^ (-α) * (3 * (A * b ^ (-(8 * α)) * B)) := h3
    _ = 3 * A ^ 2 * b ^ (-(9 * α)) * B := by rw [h4]; ring

end Setup

end ReverseSquareKnapp
