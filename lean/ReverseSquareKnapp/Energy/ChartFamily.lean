-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart
public import ReverseSquareKnapp.Energy.ChartFamily.Class
public import ReverseSquareKnapp.Energy.ChartFamily.Coef

/-! # Section 2: charts for the rotated phases, with uniform constants -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- For a homogeneous phase `φ` and a compact angular patch `K` there is one class of charts such that,
for every rotation `R` that maps the last axis into `K`, the function `v ↦ φ(R(v, 1))` agrees with an
affine function plus the phase of a chart of the class, up to `Cm |v|^{m+1}`. -/
theorem exists_chart_family {d : ℕ} (hd : 1 ≤ d) {φ : Space (d + 1) → ℝ} {Ω K : Set (Space (d + 1))}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) (m : ℕ) (hm : 3 ≤ m) :
    ∃ (r₀ ϱ w₀ c₀ Cm : ℝ) (C : ℕ → ℝ), 0 < r₀ ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧ 2 * w₀ ≤ ϱ ∧ 0 < c₀ ∧ 0 < Cm ∧
      ∀ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), R (EuclideanSpace.single (Fin.last d) 1) ∈ K →
      ∃ (f : Space d → ℝ) (L : CSpace d → ℂ) (a₀ : ℝ) (a₁ : Space d),
        (∀ ε ρ ℓ κ₁ κ₂ Cv, IsChart ⟨r₀, ϱ, w₀, c₀, C, ε, ρ, ℓ, κ₁, κ₂, Cv⟩ f L) ∧
        ∀ v, ‖v‖ ≤ r₀ → R (ofSlope 1 v) ∈ Ω ∧
          |φ (R (ofSlope 1 v)) - a₀ - ⟪a₁, v⟫ - f v| ≤ Cm * ‖v‖ ^ (m + 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 2 := ⟨m - 2, by omega⟩
  obtain ⟨c₁, hc₁, hlow⟩ := ChartFam.exists_hessian_lower hφ hK
  obtain ⟨M, hM⟩ := ChartFam.exists_coefT_bound (d := d) hφ.isOpen hφ.smooth hK.isCompact hK.subset
    (N + 1)
  obtain ⟨r₃, Cm, hr₃, hCm, hT⟩ := ChartFam.exists_taylor_uniform hφ.isOpen hφ.smooth hK.isCompact
    hK.subset (N + 2)
  obtain ⟨r₀, ϱ, w₀, C, hr₀, hr₀3, hw₀, hw₀1, hw₀ϱ, hclass⟩ := ChartFam.exists_class
    (ChartFam.isCompact_coeffs (N := N + 1) (d := d) M c₁) hc₁ (fun c hc => hc.2) hr₃
  refine ⟨r₀, ϱ, w₀, c₁, Cm, C, hr₀, hw₀, hw₀1, hw₀ϱ, hc₁, hCm, fun R hR => ?_⟩
  set θ := R (EuclideanSpace.single (Fin.last d) 1) with hθ
  set J : Space d →ₗᵢ[ℝ] Space (d + 1) := R.toLinearIsometry.comp (ChartFam.baseEmb d) with hJ
  have hJR : ∀ v, R (ofSlope 1 v) = θ + J v := fun v => by
    rw [ChartFam.ofSlope_one, map_add]; rfl
  have hθJ : ∀ v, ⟪θ, J v⟫ = 0 := fun v =>
    (R.inner_map_map _ _).trans (ChartFam.inner_last_baseEmb v)
  have hmem : ChartFam.coefT φ θ J (N + 1) ∈ {c : ChartFam.Idx (N + 1) d → ℝ | ‖c‖ ≤ M ∧
      ∀ w : Space d, 2 * c₁ * ‖w‖ ^ 2 ≤
        iteratedFDeriv ℝ 2 (fun v => ChartFam.polyR (c, v)) 0 (fun _ => w)} := by
    refine ⟨hM θ hR J, fun w => ?_⟩
    rw [ChartFam.hessian_coefT]
    have h1 := hlow θ hR (J w) (hθJ w)
    rwa [J.norm_map] at h1
  obtain ⟨L, hL⟩ := hclass _ hmem
  refine ⟨fun v => ChartFam.polyR (ChartFam.coefT φ θ J (N + 1), v), L, φ θ,
    gradient (fun v => φ (θ + J v)) 0, hL, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hT θ hR (J v) (by rw [J.norm_map]; exact hv.trans hr₀3)
  rw [hJR]
  refine ⟨h1, ?_⟩
  have h3 : ⟪gradient (fun v => φ (θ + J v)) 0, v⟫ = fderiv ℝ φ θ (J v) := by
    rw [ChartFam.inner_gradient_cf]
    have h4 : HasFDerivAt φ (fderiv ℝ φ θ) (θ + J 0) := by
      rw [map_zero, add_zero]
      exact ((hφ.smooth.contDiffAt (hφ.isOpen.mem_nhds (hK.subset hR))).differentiableAt
        (by simp)).hasFDerivAt
    have h5 : HasFDerivAt (fun v => θ + J v) J.toContinuousLinearMap (0 : Space d) :=
      J.toContinuousLinearMap.hasFDerivAt.const_add θ
    have h7 : HasFDerivAt (fun v => φ (θ + J v)) (fderiv ℝ φ θ ∘L J.toContinuousLinearMap)
        (0 : Space d) := h4.comp (0 : Space d) h5
    rw [h7.fderiv]
    rfl
  rw [J.norm_map] at h2
  have h6 : ∑ k ∈ Finset.range (N + 2 + 1),
      ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k φ θ (fun _ => J v)
      = ChartFam.polyR (ChartFam.coefT φ θ J (N + 1), v) + fderiv ℝ φ θ (J v) + φ θ := by
    rw [ChartFam.polyR_coefT, Fin.sum_univ_eq_sum_range (fun k => ((k + 2).factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ (k + 2) φ θ (fun _ => J v)), Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  rw [h6] at h2
  rw [h3]
  convert h2 using 2
  ring

end ReverseSquareKnapp
