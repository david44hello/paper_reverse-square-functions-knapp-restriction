-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.ChartFamily.Poly

/-! # A compact set of polynomials with positive Hessian gives one class of charts -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ContDiff RealInnerProductSpace

namespace ChartFam

variable {N d : ℕ}

theorem iteratedFDeriv_polyR (c : Idx N d → ℝ) (k : ℕ) (v w : Space d) :
    iteratedFDeriv ℝ k (fun v => polyR (c, v)) v (fun _ => w)
      = iteratedFDeriv ℝ k polyR (c, v) (fun _ => ((0 : Idx N d → ℝ), w)) := by
  rw [iteratedFDeriv_slice (H := polyR) isOpen_univ contDiff_polyR.contDiffOn k (mem_univ _)]
  rfl

theorem continuous_iteratedFDeriv_polyR (k : ℕ) :
    Continuous (iteratedFDeriv ℝ k (polyR : (Idx N d → ℝ) × Space d → ℝ)) :=
  contDiff_polyR.continuous_iteratedFDeriv (natCast_le_infty_cf k)

/-- The Hessians stay positive on a common ball. -/
theorem exists_hessian_radius {𝒦 : Set (Idx N d → ℝ)} (h𝒦 : IsCompact 𝒦) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hess : ∀ c ∈ 𝒦, ∀ w : Space d,
      2 * c₁ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v => polyR (c, v)) 0 (fun _ => w)) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ 𝒦, ∀ v : Space d, ‖v‖ ≤ r → ∀ w,
      c₁ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v => polyR (c, v)) v ![w, w] := by
  have hcont := continuous_iteratedFDeriv_polyR (N := N) (d := d) 2
  have hg : Continuous fun p : (Idx N d → ℝ) × Space d =>
      ‖iteratedFDeriv ℝ 2 polyR p - iteratedFDeriv ℝ 2 polyR (p.1, (0 : Space d))‖ :=
    (hcont.sub (hcont.comp (by fun_prop : Continuous
      fun p : (Idx N d → ℝ) × Space d => (p.1, (0 : Space d))))).norm
  obtain ⟨r, hr, h⟩ := exists_uniform_radius h𝒦 hg (fun c _ => by simp) hc₁
  refine ⟨r, hr, fun c hc v hv w => ?_⟩
  have h1 := hess c hc w
  have h2 := h c hc v hv
  rw [vec_eta]
  rw [iteratedFDeriv_polyR] at h1 ⊢
  have h3 := (iteratedFDeriv ℝ 2 polyR (c, v) - iteratedFDeriv ℝ 2 polyR (c, (0 : Space d))).le_opNorm
    (fun _ => ((0 : Idx N d → ℝ), w))
  have h4 : ‖((0 : Idx N d → ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h4,
    _root_.sub_apply, Real.norm_eq_abs] at h3
  have h5 := (abs_le.1 (h3.trans (mul_le_mul_of_nonneg_right h2.le (sq_nonneg ‖w‖)))).1
  linarith

/-- The compact set of coefficients of size at most `M` with Hessian at the origin at least `2 c₁`. -/
theorem isCompact_coeffs (M c₁ : ℝ) :
    IsCompact {c : Idx N d → ℝ | ‖c‖ ≤ M ∧ ∀ w : Space d,
      2 * c₁ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v => polyR (c, v)) 0 (fun _ => w)} := by
  have h1 : IsClosed {c : Idx N d → ℝ | ∀ w : Space d,
      2 * c₁ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v => polyR (c, v)) 0 (fun _ => w)} := by
    simp only [Set.ofPred_forall, iteratedFDeriv_polyR]
    refine isClosed_iInter fun w => isClosed_le continuous_const ?_
    have h2 := (continuous_iteratedFDeriv_polyR (N := N) (d := d) 2).comp
      (by fun_prop : Continuous fun c : Idx N d → ℝ => (c, (0 : Space d)))
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => (Idx N d → ℝ) × Space d) ℝ
      (fun _ => ((0 : Idx N d → ℝ), w))).continuous.comp h2
  have h3 := (isCompact_closedBall (0 : Idx N d → ℝ) M).inter_right h1
  convert h3 using 1
  ext c
  simp

/-- One class of charts for a compact set of polynomials with positive Hessian. -/
theorem exists_class {𝒦 : Set (Idx N d → ℝ)} (h𝒦 : IsCompact 𝒦) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hess : ∀ c ∈ 𝒦, ∀ w : Space d,
      2 * c₁ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v => polyR (c, v)) 0 (fun _ => w))
    {r₃ : ℝ} (hr₃ : 0 < r₃) :
    ∃ (r₀ ϱ w₀ : ℝ) (C : ℕ → ℝ), 0 < r₀ ∧ r₀ ≤ r₃ ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧ 2 * w₀ ≤ ϱ ∧
      ∀ c ∈ 𝒦, ∃ L : CSpace d → ℂ, ∀ ε ρ ℓ κ₁ κ₂ Cv,
        IsChart ⟨r₀, ϱ, w₀, c₁, C, ε, ρ, ℓ, κ₁, κ₂, Cv⟩ (fun v => polyR (c, v)) L := by
  have h0C : toC (0 : Space d) = 0 := (toCL d).map_zero
  -- the Legendre transforms
  have hG0 : ∀ c : Idx N d → ℝ, gradC polyC (coefC c, (0 : CSpace d)) = 0 := fun c => by
    rw [← h0C, gradC_real, gradient_polyR_zero]
  obtain ⟨ϱ, r, CL, hϱ, hr, hL⟩ := exists_legendre_compact (contDiff_polyC (N := N) (d := d))
    (h𝒦.image continuous_coefC) (by rintro _ ⟨c, _, rfl⟩; exact hG0 c)
    (by
      rintro _ ⟨c, hc, rfl⟩ v hv
      exact gradC_injective c (c₁ := 2 * c₁) (by positivity) (hess c hc) v hv)
  -- the radius for the Hessian
  obtain ⟨r₁, hr₁, hH⟩ := exists_hessian_radius h𝒦 hc₁ hess
  -- the radius for the gradient
  have hgc : Continuous fun p : (Idx N d → ℝ) × Space d => ‖gradC polyC (coefC p.1, toC p.2)‖ := by
    have h1 : Continuous (gradC (polyC : (Idx N d → ℂ) × CSpace d → ℂ)) :=
      (contDiff_gradC contDiff_polyC).continuous
    exact (h1.comp ((continuous_coefC.comp continuous_fst).prodMk
      ((toCL d).continuous.comp continuous_snd))).norm
  obtain ⟨r₂, hr₂, hGr⟩ := exists_uniform_radius h𝒦 hgc
    (fun c _ => by simp only [h0C, hG0, norm_zero]) hϱ
  set r₀ := min (min r r₁) (min r₂ r₃) with hr₀
  have hr₀pos : 0 < r₀ := lt_min (lt_min hr hr₁) (lt_min hr₂ hr₃)
  have hr₀r : r₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀1 : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀2 : r₀ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀3 : r₀ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  -- the bounds for the polynomials
  have hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ c v, (c, v) ∈ 𝒦 ×ˢ Metric.closedBall (0 : Space d) r₀ →
      ‖iteratedFDeriv ℝ k (fun w => polyR (c, w)) v‖ ≤ C := fun k =>
    exists_slice_bound isOpen_univ contDiff_polyR.contDiffOn
      (h𝒦.prod (isCompact_closedBall _ _)) (subset_univ _) k
  choose Cf hCf using hbd
  refine ⟨r₀, ϱ, min 1 (min (ϱ / 2) (c₁ * r₀ / 8)), fun k => max (Cf k) (CL k), hr₀pos, hr₀3,
    by positivity, min_le_left _ _, ?_, fun c hc => ?_⟩
  · have : min 1 (min (ϱ / 2) (c₁ * r₀ / 8)) ≤ ϱ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  obtain ⟨L, hLc⟩ := hL _ (mem_image_of_mem _ hc)
  refine ⟨L, fun ε ρ ℓ κ₁ κ₂ Cv => ?_⟩
  have hgrad : ∀ v : Space d, ‖v‖ ≤ r₀ → ‖gradC polyC (coefC c, toC v)‖ < ϱ :=
    fun v hv => hGr c hc v (hv.trans hr₀2)
  have hnv : ∀ v : Space d, ‖v‖ ≤ r₀ → ‖toC v‖ ≤ r := fun v hv => by
    rw [norm_toC]; exact hv.trans hr₀r
  exact
    { smooth := contDiff_polyR_right c
      bound := fun k v hv => (hCf k c v ⟨hc, by simpa using hv⟩).trans (le_max_left _ _)
      zero := polyR_zero c
      gradient_zero := gradient_polyR_zero c
      hessian := fun v hv w => hH c hc v (hv.trans hr₀1) w
      holomorphic := hLc.holo
      bound_L := fun k W hW => (hLc.bound k W hW).trans (le_max_right _ _)
      gradient_mem := fun v hv => by
        have h1 := hgrad v hv
        rwa [gradC_real, norm_toC] at h1
      legendre := fun v hv => by
        have h1 := hLc.value (toC v) (hnv v hv) (hgrad v hv)
        rw [gradC_real, polyC_real, bdot_toC] at h1
        rw [h1]; push_cast; rfl
      legendre_deriv := fun v hv w => by
        have h1 := hLc.deriv (toC v) (hnv v hv) (hgrad v hv) w
        rwa [gradC_real] at h1
      surjective := fun y hy => exists_gradient_eq (contDiff_polyR_right c) (polyR_zero c)
        (gradient_polyR_zero c) hr₀pos hc₁ (fun v hv w => hH c hc v (hv.trans hr₀1) w)
        (hy.trans ((min_le_right _ _).trans (min_le_right _ _))) }

end ChartFam

end ReverseSquareKnapp
