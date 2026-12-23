-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Charts
public import ReverseSquareKnapp.Knapp.Gluing.SmallScale

/-! # Uniform diagonal bounds for rescaled phases, by gluing -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex Gluing
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- One bound for all centers in a compact set and all small scales. -/
theorem uniform_small_scale {d : ℕ} (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1))
    {ψ : Space d → ℝ} {Ω Z : Set (Space d)} {ϱ : ℝ} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hpos : ∀ v ∈ Ω, ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 ψ v ![w, w])
    (hZ : IsCompact Z) (hϱ : 0 < ϱ) (hZΩ : Z ⊆ Ω) {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ z ∈ Z, ∀ r, 0 < r → r < δ →
      GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C := by
  refine hZ.induction_on (p := fun A => ∃ (C : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ z ∈ A, ∀ r, 0 < r → r < δ →
      GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C) ?_ ?_ ?_ ?_
  · exact ⟨0, 1, one_pos, fun z hz => hz.elim⟩
  · rintro A B hAB ⟨C, δ, hδ, h⟩
    exact ⟨C, δ, hδ, fun z hz => h z (hAB hz)⟩
  · rintro A B ⟨C₁, δ₁, hδ₁, h₁⟩ ⟨C₂, δ₂, hδ₂, h₂⟩
    refine ⟨max C₁ C₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz r hr hrδ => ?_⟩
    rw [lt_min_iff] at hrδ
    rcases hz with hz | hz
    · exact (h₁ z hz r hr hrδ.1).mono (le_max_left _ _)
    · exact (h₂ z hz r hr hrδ.2).mono (le_max_right _ _)
  · intro z₀ hz₀
    obtain ⟨C, δ, hδ, h⟩ :=
      local_small_scale hd hChen hΩ hψ (hZΩ hz₀) (hpos z₀ (hZΩ hz₀)) hϱ hs
    exact ⟨Metric.ball z₀ δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hδ), C, δ, hδ,
      fun z hz r hr hrδ => h z r hz hr hrδ⟩

/-- One bound for all centers in a compact set and all scales in `[δ, 1]`. -/
theorem uniform_large_scale {d : ℕ} (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1))
    {ψ : Space d → ℝ} {Ω Z : Set (Space d)} {ϱ : ℝ} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hpos : ∀ v ∈ Ω, ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 ψ v ![w, w])
    (hZ : IsCompact Z) (hϱ : 0 < ϱ) (hball : ∀ z ∈ Z, Metric.closedBall z ϱ ⊆ Ω)
    {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ z ∈ Z, ∀ r, δ ≤ r → r ≤ 1 →
      GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C := by
  have hK : IsCompact (Metric.cthickening ϱ Z) := hZ.cthickening
  have hKΩ : Metric.cthickening ϱ Z ⊆ Ω := by
    rw [hZ.cthickening_eq_biUnion_closedBall hϱ.le]
    exact iUnion₂_subset hball
  obtain ⟨C, hC⟩ := graphBound_of_chen hd hChen hΩ hK hKΩ hψ hpos hs
  refine ⟨(δ⁻¹ ^ d).toNNReal * C, fun z hz r hr hr1 => ?_⟩
  have hr0 : 0 < r := hδ.trans_le hr
  have h1 := hC.rescale (Φ := rescaledPhase ψ z r) (D := Metric.closedBall 0 ϱ)
    hK.measurableSet measurableSet_closedBall (p := z) hr0 hr1 (c := ψ z) (r • fderiv ℝ ψ z)
    (fun v hv => by
      rw [mem_closedBall_zero_iff] at hv
      refine Metric.mem_cthickening_of_dist_le _ z _ _ hz ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr1).trans hv)
    (fun v _ => by
      rw [rescaledPhase, smul_apply, smul_eq_mul]
      field_simp
      ring)
  refine h1.mono ?_
  gcongr

theorem uniform_diagonal {d : ℕ} (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1))
    {ψ : Space d → ℝ} {Ω Z : Set (Space d)} {ϱ : ℝ} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hpos : ∀ v ∈ Ω, ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 ψ v ![w, w])
    (hZ : IsCompact Z) (hϱ : 0 < ϱ) (hball : ∀ z ∈ Z, Metric.closedBall z ϱ ⊆ Ω)
    {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    ∃ C : ℝ≥0, ∀ z ∈ Z, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ g : Space d → ℂ,
      MemLp g (ENNReal.ofReal s) (volume.restrict (Metric.closedBall 0 ϱ)) →
      eLpNorm (graphExtension (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) g)
          (ENNReal.ofReal s) volume
        ≤ C * eLpNorm g (ENNReal.ofReal s) (volume.restrict (Metric.closedBall 0 ϱ)) := by
  have hZΩ : Z ⊆ Ω := fun z hz => hball z hz (Metric.mem_closedBall_self hϱ.le)
  obtain ⟨C₁, δ, hδ, h₁⟩ := uniform_small_scale hd hChen hΩ hψ hpos hZ hϱ hZΩ hs
  obtain ⟨C₂, h₂⟩ := uniform_large_scale hd hChen hΩ hψ hpos hZ hϱ hball hs hδ
  refine ⟨max C₁ C₂, fun z hz r hr => ?_⟩
  rcases lt_or_ge r δ with h | h
  · exact (h₁ z hz r hr.1 h).mono (le_max_left _ _)
  · exact (h₂ z hz r h hr.2).mono (le_max_right _ _)

end ReverseSquareKnapp
