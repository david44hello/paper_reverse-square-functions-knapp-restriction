-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.SectorFromFree.Multiplier

/-! # The localized propagator

A globally smooth replacement of the phase, and the polynomial bound for the free wave on `L^r`. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap Manifold

variable {n : ℕ} {φ : Space n → ℝ} {Ω K : Set (Space n)}

/-- The spatial patch at unit scale. -/
def unitPatch (K : Set (Space n)) (c₁ C₁ : ℝ) : Set (Space n) :=
  {ξ | c₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C₁ ∧ ‖ξ‖⁻¹ • ξ ∈ K}

theorem smul_mem_unitPatch {h c₁ C₁ ϱ : ℝ} (h0 : 0 < h) {θ ξ : Space n}
    (hξ : ξ ∈ spatialCap K h c₁ C₁ ϱ θ) : h • ξ ∈ unitPatch K c₁ C₁ := by
  obtain ⟨h1, h2, h3, -⟩ := hξ
  have hn : ‖h • ξ‖ = h * ‖ξ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  refine ⟨hn ▸ h1, hn ▸ h2, ?_⟩
  rw [hn, smul_smul, mul_inv, mul_comm h⁻¹, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
  exact h3

theorem unitPatch_subset (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) : unitPatch K c₁ C₁ ⊆ Ω := by
  rintro ξ ⟨h1, -, h3⟩
  have hpos : 0 < ‖ξ‖ := hc₁.trans_le h1
  have := hφ.cone ‖ξ‖ hpos _ (hK.subset h3)
  rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

theorem isCompact_unitPatch (hK : IsAngularPatch K Ω) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) :
    IsCompact (unitPatch K c₁ C₁) := by
  have h1 : unitPatch K c₁ C₁ = (fun q : ℝ × Space n => q.1 • q.2) '' (Icc c₁ C₁ ×ˢ K) := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hpos : 0 < ‖ξ‖ := hc₁.trans_le h1
      exact ⟨(‖ξ‖, ‖ξ‖⁻¹ • ξ), ⟨⟨h1, h2⟩, h3⟩, by
        simp only [smul_smul]; rw [mul_inv_cancel₀ hpos.ne', one_smul]⟩
    · rintro ⟨⟨s, θ⟩, ⟨⟨hs1, hs2⟩, hθ⟩, rfl⟩
      have hs : 0 < s := hc₁.trans_le hs1
      have hn : ‖s • θ‖ = s := by
        rw [norm_smul, hK.unit θ hθ, mul_one, Real.norm_eq_abs, abs_of_pos hs]
      refine ⟨?_, ?_, ?_⟩
      · change c₁ ≤ ‖s • θ‖; rw [hn]; exact hs1
      · change ‖s • θ‖ ≤ C₁; rw [hn]; exact hs2
      · change ‖s • θ‖⁻¹ • s • θ ∈ K
        rw [hn, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]; exact hθ
  rw [h1]
  exact (isCompact_Icc.prod hK.isCompact).image (by fun_prop)

/-- A cutoff to the patch and a smooth compactly supported phase that agrees with `φ` on it. -/
theorem exists_smooth_phase (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) : ∃ (ψ p : Space n → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ (∀ ξ ∈ unitPatch K c₁ C₁, ψ ξ = 1) ∧
      ∀ ξ ∈ unitPatch K c₁ C₁, p ξ = φ ξ := by
  obtain ⟨L, hL, hPL, hLΩ⟩ := exists_compact_between (isCompact_unitPatch (C₁ := C₁) hK hc₁)
    hφ.isOpen (unitPatch_subset hφ hK hc₁)
  obtain ⟨ψ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, Space n) (isCompact_unitPatch (C₁ := C₁) hK hc₁).isClosed hPL
  have hψ : ContDiff ℝ ∞ ψ := ψ.contMDiff.contDiff
  have hψ1 : ∀ ξ ∈ unitPatch K c₁ C₁, ψ ξ = 1 := fun ξ hξ => h1.self_of_nhdsSet ξ hξ
  refine ⟨ψ, fun ξ => ψ ξ * φ ξ, hψ, HasCompactSupport.intro hL h0, ?_,
    HasCompactSupport.intro hL fun ξ hξ => by simp [h0 ξ hξ], hψ1, fun ξ hξ => by
      simp [hψ1 ξ hξ]⟩
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ ∈ Ω
  · exact hψ.contDiffAt.mul (hφ.smooth.contDiffAt (hφ.isOpen.mem_nhds hξ))
  · have hξL : ξ ∈ Lᶜ := fun hcon => hξ (hLΩ hcon)
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hξL] with x hx
    simp [h0 x hx]

/-- The free wave at time `u` on `L^r`, for data with frequencies in the patch at scale `h`. -/
theorem exists_propagator_bound (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) : ∃ p : Space n → ℝ, Continuous p ∧ (∀ ξ ∈ unitPatch K c₁ C₁, p ξ = φ ξ) ∧
      ∃ C : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∀ h : ℝ, 0 < h → ∀ (u : ℝ) (f : 𝓢(Space n, ℂ)),
        FourierSupportedIn f {ξ | h • ξ ∈ unitPatch K c₁ C₁} →
        ∫⁻ x, ‖freeWave φ u f x‖ₑ ^ r
          ≤ (C * ENNReal.ofReal ((1 + |u| / h) ^ (n + 1))) ^ r * ∫⁻ x, ‖f x‖ₑ ^ r := by
  obtain ⟨ψ, p, hψ, hψc, hp, hpc, hψ1, hpφ⟩ := exists_smooth_phase (C₁ := C₁) hφ hK hc₁
  refine ⟨p, hp.continuous, hpφ, ?_⟩
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := exists_lintegral_fourierInv_le (E := Space n) R
  obtain ⟨Q, hQ0, hQ⟩ := exists_phase_deriv_bound hψ hψc hp hpc (n + 1)
  refine ⟨C * Q.toNNReal, fun r hr h h0 u f hf => ?_⟩
  set τ : ℝ := u / h with hτ
  have hcs : HasCompactSupport fun ξ => (ψ ξ : ℂ) * cexp (-(I * (τ * p ξ : ℝ))) :=
    (hψc.comp_left Complex.ofReal_zero).mul_right
  have hcd : ContDiff ℝ ∞ fun ξ => (ψ ξ : ℂ) * cexp (-(I * (τ * p ξ : ℝ))) :=
    (Complex.ofRealCLM.contDiff.comp hψ).mul
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hp))).neg.cexp
  set Φ : 𝓢(Space n, ℂ) := hcs.toSchwartzMap hcd with hΦ
  have hc : 0 < h * (2 * Real.pi) := by positivity
  set F : 𝓢(Space n, ℂ) := (hcs.comp_smul hc.ne').toSchwartzMap
    (hcd.comp (contDiff_const_smul (h * (2 * Real.pi)))) with hF
  have hker : ∫⁻ x, ‖𝓕⁻ (F : Space n → ℂ) x‖ₑ
      ≤ (C * Q.toNNReal : ℝ≥0) * ENNReal.ofReal ((1 + |u| / h) ^ (n + 1)) := by
    have h1 : ∫⁻ x, ‖𝓕⁻ (F : Space n → ℂ) x‖ₑ = ∫⁻ x, ‖𝓕⁻ (Φ : Space n → ℂ) x‖ₑ :=
      lintegral_fourierInv_comp_smul Φ hc
    rw [h1]
    refine (hC Φ (Q * (1 + |τ|) ^ (n + 1)) (fun x hx => ?_) fun i hi x => ?_).trans (le_of_eq ?_)
    · have : ψ x = 0 := by
        by_contra hcon
        have := hR (subset_tsupport ψ hcon)
        rw [mem_closedBall_zero_iff] at this
        linarith
      change (ψ x : ℂ) * _ = 0
      simp [this]
    · rw [finrank_euclideanSpace_fin] at hi
      exact hQ τ i hi x
    · rw [ENNReal.ofReal_mul hQ0, hτ, abs_div, abs_of_pos h0, ENNReal.coe_mul, mul_assoc]
      rfl
  have hfw : freeWave φ u f = 𝓕⁻ (fun η => F η * 𝓕 (f : Space n → ℂ) η) := by
    funext x
    unfold freeWave
    refine congrArg (fun G : Space n → ℂ => 𝓕⁻ G x) ?_
    funext η
    by_cases hη : 𝓕 (f : Space n → ℂ) η = 0
    · simp [hη]
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    have hmem : h • (2 * Real.pi) • η ∈ unitPatch K c₁ C₁ := by
      refine hf ((2 * Real.pi) • η) ?_
      rwa [smul_smul, inv_mul_cancel₀ h2pi, one_smul]
    congr 1
    change _ = (ψ ((h * (2 * Real.pi)) • η) : ℂ)
      * cexp (-(I * (τ * p ((h * (2 * Real.pi)) • η) : ℝ)))
    have hsm : (h * (2 * Real.pi)) • η = h • (2 * Real.pi) • η := mul_smul _ _ _
    rw [hsm, hψ1 _ hmem, hpφ _ hmem]
    have hΩ : (2 * Real.pi) • η ∈ Ω := by
      have := hφ.cone h⁻¹ (inv_pos.2 h0) _ (unitPatch_subset hφ hK hc₁ hmem)
      rwa [smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at this
    rw [hφ.homogeneous h h0 _ hΩ, hτ, Complex.ofReal_one, one_mul]
    congr 4
    field_simp
  rw [hfw]
  exact (lintegral_multiplier_rpow_le hr F f).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow hker (by linarith)) _)

end ReverseSquareKnapp
