-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.HausdorffYoung

/-! # The Hausdorff-Young inequality in coordinates of the plane, and the square of an integral -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

theorem hausdorff_young_plane {Q : ℝ} (hQ : 2 < Q) :
    ∃ C : ℝ≥0, ∀ F : ℝ × ℝ → ℂ, Integrable F → MemLp F 2 →
      eLpNorm (fun z : ℝ × ℝ => ∫ y : ℝ × ℝ, cexp (I * (z.1 * y.1 + z.2 * y.2 : ℝ)) * F y)
        (ENNReal.ofReal Q) volume ≤ C * eLpNorm F (ENNReal.ofReal (Q / (Q - 1))) volume := by
  obtain ⟨C, hC⟩ := hausdorff_young (WithLp 2 (ℝ × ℝ)) hQ
  refine ⟨C, fun F hF hF2 => ?_⟩
  have hof := WithLp.volume_preserving_ofLp ℝ ℝ
  have hto := WithLp.volume_preserving_toLp ℝ ℝ
  have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (ℝ × ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  have h := hC (F ∘ WithLp.ofLp) (hof.integrable_comp_of_integrable hF)
    (hF2.comp_measurePreserving hof)
  rw [eLpNorm_comp_measurePreserving hF.1 hof] at h
  refine le_trans (le_of_eq ?_) h
  set T : WithLp 2 (ℝ × ℝ) → ℂ :=
    fun x => ∫ ξ, cexp (I * (⟪x, ξ⟫ : ℝ)) * (F ∘ WithLp.ofLp) ξ with hT
  have hTm : AEStronglyMeasurable T volume := aestronglyMeasurable_expFourier _
  rw [← eLpNorm_comp_measurePreserving hTm hto]
  congr 1
  funext z
  simp only [hT, Function.comp_apply]
  rw [← hof.integral_comp hemb]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  congr 3
  push_cast
  ring

/-- The square of an integral is twice the integral of the tensor square over `v < w`. -/
theorem sq_integral_eq {u : ℝ → ℂ} (hu : Integrable u) :
    (∫ s, u s) ^ 2 = 2 * ∫ p in {p : ℝ × ℝ | p.1 < p.2}, u p.1 * u p.2 := by
  have hU : Integrable (fun p : ℝ × ℝ => u p.1 * u p.2) := hu.mul_prod hu
  have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hdiag : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null
      (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    simp [this]
  have hcompl : ({p : ℝ × ℝ | p.1 < p.2}ᶜ : Set (ℝ × ℝ)) =ᵐ[volume] {p : ℝ × ℝ | p.2 < p.1} := by
    have hnd : ∀ᵐ p : ℝ × ℝ, p ∉ {p : ℝ × ℝ | p.1 = p.2} := measure_eq_zero_iff_ae_notMem.1 hdiag
    filter_upwards [hnd] with p hp
    refine propext ?_
    change ¬ (p.1 < p.2) ↔ p.2 < p.1
    rw [not_lt]
    exact ⟨fun h => lt_of_le_of_ne h fun h' => hp h'.symm, le_of_lt⟩
  have hswap : ∫ p in {p : ℝ × ℝ | p.2 < p.1}, u p.1 * u p.2 =
      ∫ p in {p : ℝ × ℝ | p.1 < p.2}, u p.1 * u p.2 := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ => u p.1 * u p.2) {p | p.1 < p.2}
    rw [← Measure.volume_eq_prod] at h
    rw [← h]
    simp [mul_comm]
  calc (∫ s, u s) ^ 2 = ∫ p : ℝ × ℝ, u p.1 * u p.2 := by
        rw [Measure.volume_eq_prod, integral_prod_mul, sq]
    _ = (∫ p in {p : ℝ × ℝ | p.1 < p.2}, u p.1 * u p.2) +
        ∫ p in {p : ℝ × ℝ | p.1 < p.2}ᶜ, u p.1 * u p.2 := (integral_add_compl hm1 hU).symm
    _ = _ := by rw [setIntegral_congr_set hcompl, hswap, two_mul]

/-- Truncation away from the diagonal. -/
theorem tendsto_sq_integral {u : ℝ → ℂ} (hu : Integrable u) {K : Set ℝ} (hK : MeasurableSet K)
    (hKu : ∀ s, s ∉ K → u s = 0) :
    Tendsto (fun n : ℕ => 2 * ∫ p in {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧
      p.1 + 1 / ((n : ℝ) + 1) < p.2}, u p.1 * u p.2) atTop (𝓝 ((∫ s, u s) ^ 2)) := by
  have hU : Integrable (fun p : ℝ × ℝ => u p.1 * u p.2) := hu.mul_prod hu
  rw [sq_integral_eq hu]
  refine Tendsto.const_mul _ ?_
  set D : ℕ → Set (ℝ × ℝ) := fun n => {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 + 1 / ((n : ℝ) + 1) < p.2}
    with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (measurable_fst hK).inter ((measurable_snd hK).inter
      (measurableSet_lt (measurable_fst.add_const _) measurable_snd))
  have hmono : Monotone D := fun n k hnk p hp => by
    refine ⟨hp.1, hp.2.1, lt_of_le_of_lt ?_ hp.2.2⟩
    gcongr
  have hUn : ⋃ n, D n = {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 < p.2} := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, h1, h2, h3⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3)
      exact ⟨n, h1, h2, by linarith⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume) hDm hmono hU.integrableOn
  rw [hUn] at h
  convert h using 2
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_lt measurable_fst measurable_snd) (fun p hp => hp.2.2) fun p hp => ?_)
  by_cases h1 : p.1 ∈ K
  · by_cases h2 : p.2 ∈ K
    · exact absurd ⟨h1, h2, hp.1⟩ hp.2
    · rw [hKu _ h2, mul_zero]
  · rw [hKu _ h1, zero_mul]

end ReverseSquareKnapp
