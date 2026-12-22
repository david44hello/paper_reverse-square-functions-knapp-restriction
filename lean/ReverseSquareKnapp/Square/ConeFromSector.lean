-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.ExponentTwo
public import ReverseSquareKnapp.Square.ConeFromSector.Glue
public import ReverseSquareKnapp.Square.ConeFromSector.Sectors

/-! # General truncated cones from graph cones -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-! ### Rotation of the estimate -/

section Rotation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The rotated Schwartz function `g ∘ O⁻¹`. -/
noncomputable def rotate (O : E ≃ₗᵢ[ℝ] F) (g : 𝓢(E, ℂ)) : 𝓢(F, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.symm.toContinuousLinearEquiv g

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
theorem rotate_apply (O : E ≃ₗᵢ[ℝ] F) (g : 𝓢(E, ℂ)) (z : F) : rotate O g z = g (O.symm z) := rfl

theorem fourierSupportedIn_rotate (O : E ≃ₗᵢ[ℝ] F) {g : 𝓢(E, ℂ)} {P : Set E} {Q : Set F}
    (hg : FourierSupportedIn g P) (hPQ : ∀ ζ ∈ P, O ζ ∈ Q) : FourierSupportedIn (rotate O g) Q := by
  intro w hw
  have h1 : 𝓕 (⇑(rotate O g)) ((2 * Real.pi)⁻¹ • w)
      = 𝓕 (g : E → ℂ) ((2 * Real.pi)⁻¹ • O.symm w) := by
    rw [← map_smul]
    exact Real.fourier_comp_linearIsometry O.symm (g : E → ℂ) _
  rw [h1] at hw
  simpa using hPQ _ (hg _ hw)

theorem eLpNorm_comp_rotation {G : Type*} [NormedAddCommGroup G] (O : E ≃ₗᵢ[ℝ] F) {f : E → G}
    (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (fun z => f (O.symm z)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable O.symm.measurePreserving

end Rotation

/-! ### The estimate near a point of the cone -/

/-- The estimate for directions in one chart. -/
theorem coneEstimate_chart {n : ℕ} {Γ Q : Set (Space (n + 1))} {ζ₀ : Space (n + 1)}
    {O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (hc : IsConeChart Γ ζ₀ O φ Ω) {e₀ : Space n} {R₀ L M : ℝ} (hR₀ : 0 < R₀)
    (hB : IsChartBall φ Ω e₀ R₀ L M) {r γ : ℝ} (hγ : 0 < γ)
    (h : SectorEstimate φ (Metric.sphere (0 : Space n) 1 ∩ Metric.closedBall e₀ R₀) r γ)
    (hQ : ∀ θ ∈ Q, ‖θ‖ = 1 ∧ IsGraphPoint O φ Ω θ ∧ 1 / 2 ≤ ‖(O θ).fst‖ ∧
      ‖chartDirection O θ - e₀‖ ≤ R₀ / 2) : ConeEstimate Γ Q r γ := by
  refine coneEstimate_of_small hγ.le (fun θ hθ => (hQ θ hθ).1) ?_
  have hφ := hc.phase.toSmooth
  have hL := hB.L_nonneg
  intro c c₁ C₁ C₀ hc₀ hc₁
  obtain ⟨A, hA⟩ := h (c / (2 * (1 + L))) (c₁ / 4) C₁
    (chartConst L M C₁ C₀) (by positivity) (by positivity)
  let τ : ℝ := min (1 / 4) (R₀ / 8)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  refine ⟨(τ / (|C₀| + 1)) ^ 2, A, by positivity, fun h h0 h1 hsmall m θ ν g hθ hν hg => ?_⟩
  have hsqrt : C₀ * √h ≤ τ := by
    have h2 : √h < τ / (|C₀| + 1) := (Real.sqrt_lt' (by positivity)).2 hsmall
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [le_abs_self C₀, Real.sqrt_nonneg h]
  have hgr : ∀ j, IsGraphPoint O φ Ω (θ j) := fun j =>
    (hQ _ (hθ.mem j)).2.1
  have hhalf : ∀ j, 1 / 2 ≤ ‖(O (θ j)).fst‖ := fun j => (hQ _ (hθ.mem j)).2.2.1
  have hdir : ∀ j, ‖chartDirection O (θ j) - e₀‖ ≤ R₀ / 2 := fun j => (hQ _ (hθ.mem j)).2.2.2
  have hdirm : ∀ j, chartDirection O (θ j) ∈ Metric.closedBall e₀ R₀ := fun j => by
    rw [mem_closedBall_iff_norm]
    linarith [hdir j]
  have hsep : IsSeparatedFamily (Metric.sphere (0 : Space n) 1 ∩ Metric.closedBall e₀ R₀)
      (c / (2 * (1 + L)) * √h) fun j => chartDirection O (θ j) := by
    refine ⟨fun j => ⟨?_, hdirm j⟩, fun i j hij => ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      exact norm_direction (norm_pos_iff.1 (by linarith [hhalf j]))
    · have h2 := (hθ.separated i j hij).trans (norm_sub_le_of_isGraphPoint hφ hB
        (hQ _ (hθ.mem i)).1 (hQ _ (hθ.mem j)).1 (hgr i) (hgr j) (hdirm i) (hdirm j))
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  have key := hA h h0 h1 m (fun j => chartDirection O (θ j)) (fun j => rotate O (g j)) hsep
    fun j => fourierSupportedIn_rotate O (hg j) fun ζ hζ =>
      hc.sector_mem hB (hgr j) (hν j) (hhalf j) (hdir j) h0 hc₁ (hsqrt.trans (min_le_left _ _))
        (hsqrt.trans (min_le_right _ _)) hζ
  have e1 : eLpNorm (fun z => ∑ j, rotate O (g j) z) (ENNReal.ofReal r) volume
      = eLpNorm (fun z => ∑ j, g j z) (ENNReal.ofReal r) volume :=
    eLpNorm_comp_rotation O (f := fun z => ∑ j, g j z)
      (continuous_finsetSum _ fun j _ => (g j).continuous) _
  have e2 : eLpNorm (squareFunction fun j => ⇑(rotate O (g j))) (ENNReal.ofReal r) volume
      = eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume :=
    eLpNorm_comp_rotation O (f := squareFunction fun j => ⇑(g j)) (continuous_squareFunction g) _
  rwa [e1, e2] at key

theorem continuousAt_chartDirection {n : ℕ} (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ))
    {ζ₀ : Space (n + 1)} (h0 : (O ζ₀).fst ≠ 0) : ContinuousAt (chartDirection O) ζ₀ := by
  have c1 : ContinuousAt (fun ζ : Space (n + 1) => (O ζ).fst) ζ₀ := by fun_prop
  have c2 : ContinuousAt (fun ζ : Space (n + 1) => ‖(O ζ).fst‖⁻¹) ζ₀ :=
    c1.norm.inv₀ (norm_ne_zero_iff.2 h0)
  exact c2.smul c1

/-- The directions covered by one chart. -/
def chartNhd {n : ℕ} (Γ : Set (Space (n + 1))) (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ))
    (φ : Space n → ℝ) (Ω : Set (Space n)) (e₀ : Space n) (R₀ : ℝ) : Set (Space (n + 1)) :=
  {ζ | (ζ ∈ Γ → IsGraphPoint O φ Ω ζ) ∧ 1 / 2 < ‖(O ζ).fst‖ ∧ ‖chartDirection O ζ - e₀‖ < R₀ / 2}

theorem chartNhd_mem_nhds {n : ℕ} {Γ : Set (Space (n + 1))} {ζ₀ : Space (n + 1)}
    {O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (hc : IsConeChart Γ ζ₀ O φ Ω) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    chartNhd Γ O φ Ω (O ζ₀).fst R₀ ∈ 𝓝 ζ₀ := by
  have h0 : (O ζ₀).fst ≠ 0 := norm_pos_iff.1 (by rw [hc.norm_fst]; exact one_pos)
  have hdir₀ : chartDirection O ζ₀ = (O ζ₀).fst := by
    rw [chartDirection, hc.norm_fst, inv_one, one_smul]
  have c1 : ContinuousAt (fun ζ : Space (n + 1) => ‖(O ζ).fst‖) ζ₀ := by fun_prop
  have c2 : ContinuousAt (fun ζ : Space (n + 1) => ‖chartDirection O ζ - (O ζ₀).fst‖) ζ₀ :=
    ((continuousAt_chartDirection O h0).sub continuousAt_const).norm
  have e1 : ∀ᶠ ζ in 𝓝 ζ₀, 1 / 2 < ‖(O ζ).fst‖ :=
    continuousAt_const.eventually_lt c1 (by rw [hc.norm_fst]; norm_num)
  have e2 : ∀ᶠ ζ in 𝓝 ζ₀, ‖chartDirection O ζ - (O ζ₀).fst‖ < R₀ / 2 :=
    c2.eventually_lt continuousAt_const (by rw [hdir₀, sub_self, norm_zero]; positivity)
  filter_upwards [hc.graph, e1, e2] with ζ h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem isAngularPatch_ball {n : ℕ} {Ω : Set (Space n)} {e₀ : Space n} {R₀ : ℝ}
    (hball : Metric.closedBall e₀ R₀ ⊆ Ω) :
    IsAngularPatch (Metric.sphere (0 : Space n) 1 ∩ Metric.closedBall e₀ R₀) Ω :=
  ⟨(isCompact_sphere _ _).inter_right Metric.isClosed_closedBall,
    inter_subset_right.trans hball, fun _ hθ => mem_sphere_zero_iff_norm.1 hθ.1⟩

theorem coneEstimate_near {n : ℕ} {Γ K : Set (Space (n + 1))} (hΓ : IsEllipticCone Γ)
    (hK : IsAngularPatch K Γ) {r : ℝ}
    (h : ∀ (φ : Space n → ℝ) (Ω K' : Set (Space n)), IsHomogeneousPhase φ Ω →
      IsAngularPatch K' Ω → ∀ γ : ℝ, 0 < γ → SectorEstimate φ K' r γ) {γ : ℝ} (hγ : 0 < γ)
    {ζ₀ : Space (n + 1)} (hζ₀ : ζ₀ ∈ K) : ∃ V ∈ 𝓝 ζ₀, ConeEstimate Γ (K ∩ V) r γ := by
  obtain ⟨O, φ, Ω, hc⟩ := exists_cone_chart hΓ (hK.subset hζ₀) (hK.unit ζ₀ hζ₀)
  obtain ⟨R₀, hR₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hc.phase.isOpen.mem_nhds hc.fst_mem)
  obtain ⟨L, M, hB⟩ := hc.phase.toSmooth.exists_isChartBall hball
  have hE := h φ Ω _ hc.phase (isAngularPatch_ball hball) γ hγ
  refine ⟨chartNhd Γ O φ Ω (O ζ₀).fst R₀, chartNhd_mem_nhds hc hR₀,
    coneEstimate_chart hc hR₀ hB hγ hE ?_⟩
  rintro θ ⟨hθK, hθ1, hθ2, hθ3⟩
  exact ⟨hK.unit θ hθK, hθ1 (hK.subset hθK), hθ2.le, hθ3.le⟩

/-! ### The two theorems -/

theorem coneEstimate_two {n : ℕ} (hn : 2 ≤ n) {Γ K : Set (Space (n + 1))}
    (hΓ : IsEllipticCone Γ) (hK : IsAngularPatch K Γ) : ConeEstimate Γ K 2 0 := by
  intro c c₁ C₁ C₀ hc _
  obtain ⟨N, hN⟩ := exists_card_near_le (E := Space (n + 1)) hc C₀
  refine ⟨NNReal.sqrt N, fun h h0 _ m θ ν g hθ _ hg => ?_⟩
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat]
  exact eLpNorm_sum_schwartz_le g N <|
    card_fourier_ne_zero_le (hN (√h) (Real.sqrt_pos.2 h0) m θ hθ.separated)
      (fun ζ => ‖ζ‖⁻¹ • ζ) (fun j ζ hζ => hζ.2.2.1) hg

theorem coneEstimate_of_sector {n : ℕ} (hn : 2 ≤ n) {Γ K : Set (Space (n + 1))}
    (hΓ : IsEllipticCone Γ) (hK : IsAngularPatch K Γ) {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ (φ : Space n → ℝ) (Ω K' : Set (Space n)), IsHomogeneousPhase φ Ω →
      IsAngularPatch K' Ω → ∀ γ : ℝ, 0 < γ → SectorEstimate φ K' r γ) {γ : ℝ} (hγ : 0 < γ) :
    ConeEstimate Γ K r γ := by
  exact coneEstimate_of_locally (by linarith) hK.isCompact fun ζ₀ hζ₀ =>
    coneEstimate_near hΓ hK h hγ hζ₀

end ReverseSquareKnapp
