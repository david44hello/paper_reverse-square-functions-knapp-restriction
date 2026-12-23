-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart

/-! # Taylor expansion with uniform remainder, and gradients of convex functions -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ContDiff RealInnerProductSpace

namespace ChartFam

theorem natCast_le_infty_cf (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by
  have h : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact h

/-- Taylor expansion on a compact subset of an open set, with uniform radius and remainder. -/
theorem exists_taylor_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} {Ω K : Set E} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ θ ∈ K, ∀ u, ‖u‖ ≤ r → θ + u ∈ Ω ∧
      |φ (θ + u) - ∑ k ∈ Finset.range (m + 1),
        ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k φ θ (fun _ => u)| ≤ M * ‖u‖ ^ (m + 1) := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcont : ContinuousOn (iteratedFDeriv ℝ (m + 1) φ) Ω :=
    (hφ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hΩ.uniqueDiffOn).congr
      fun x hx => (iteratedFDerivWithin_of_isOpen _ hΩ hx).symm
  obtain ⟨B, hB⟩ := (hK.cthickening (r := r)).exists_bound_of_continuousOn (hcont.mono hrΩ)
  have hmem : ∀ θ ∈ K, ∀ u, ‖u‖ ≤ r → θ + u ∈ Metric.cthickening r K := fun θ hθ u hu =>
    Metric.mem_cthickening_of_dist_le _ θ r K hθ (by simpa using hu)
  refine ⟨r, |B| + 1, hr, by positivity, fun θ hθ u hu => ⟨hrΩ (hmem θ hθ u hu), ?_⟩⟩
  have hmt : ∀ t ∈ Icc (0 : ℝ) 1, θ + t • u ∈ Metric.cthickening r K := fun t ht => by
    refine hmem θ hθ _ ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := φ) (x := θ) (y := u) (n := m)
    (fun t ht => ((hφ.contDiffAt (hΩ.mem_nhds (hrΩ (hmt t ht)))).of_le (by exact_mod_cast le_top)))
  simp only [smul_eq_mul] at hT
  rw [hT, add_sub_cancel_left, abs_mul]
  have h1 : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) φ (θ + t • u) (fun _ => u)‖
      ≤ (|B| + 1) * ‖u‖ ^ (m + 1) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_mul]
    have h2 : ‖(1 - t) ^ m‖ ≤ 1 := by
      rw [norm_pow, Real.norm_of_nonneg (by linarith [ht.2])]
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    have h3 := (iteratedFDeriv ℝ (m + 1) φ (θ + t • u)).le_opNorm (fun _ => u)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    have h4 : ‖iteratedFDeriv ℝ (m + 1) φ (θ + t • u)‖ ≤ |B| + 1 :=
      ((hB _ (hmt t ht')).trans (le_abs_self B)).trans (by linarith)
    calc _ ≤ 1 * ((|B| + 1) * ‖u‖ ^ (m + 1)) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = _ := one_mul _
  have h5 : |((m.factorial : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast m.factorial_pos)
  rw [Real.norm_eq_abs] at h1
  calc _ ≤ 1 * ((|B| + 1) * ‖u‖ ^ (m + 1) * |1 - 0|) := by gcongr
    _ = _ := by simp

/-- The second derivative along a line. -/
theorem iteratedFDeriv_two_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (y : E) :
    iteratedFDeriv ℝ 2 f 0 (fun _ => y) = deriv (deriv fun s : ℝ => f (s • y)) 0 := by
  have h1 : deriv (fun s : ℝ => f (s • y))
      = fun s : ℝ => iteratedFDeriv ℝ 1 f (0 + s • y) (fun _ => y) := by
    funext s
    have := DifferentiableAt.deriv_comp_add_smul (𝕜 := ℝ) (f := f) (x := 0) (y := y) (t := s)
      (hf.differentiable (by simp)).differentiableAt
    simpa using this
  rw [h1]
  have := ContDiffAt.deriv_fderiv_add_smul (𝕜 := ℝ) (f := f) (x := 0) (y := y) (t := 0) (n := 1)
    ((hf.of_le (natCast_le_infty_cf 2)).contDiffAt)
  rw [this]
  simp

/-- The first derivative along a line. -/
theorem fderiv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (y : E) : fderiv ℝ f 0 y = deriv (fun s : ℝ => f (s • y)) 0 := by
  have := DifferentiableAt.deriv_comp_add_smul (𝕜 := ℝ) (f := f) (x := 0) (y := y) (t := 0)
    (hf.differentiable (by simp)).differentiableAt
  simpa using this.symm

variable {d : ℕ}

theorem inner_gradient_cf (f : Space d → ℝ) (v w : Space d) :
    ⟪gradient f v, w⟫ = fderiv ℝ f v w := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

theorem vec_eta {E : Type*} (w : E) : (![w, w] : Fin 2 → E) = fun _ => w := by
  funext i; fin_cases i <;> rfl

/-- A function that vanishes to second order at the origin, with Hessian at least `c₀`. -/
theorem quadratic_lower {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg0 : gradient f 0 = 0) {r₀ c₀ : ℝ}
    (hess : ∀ v, ‖v‖ ≤ r₀ → ∀ w, c₀ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f v ![w, w])
    {v : Space d} (hv : ‖v‖ ≤ r₀) : c₀ / 2 * ‖v‖ ^ 2 ≤ f v := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := 0) (y := v) (n := 1)
    (fun t _ => (hf.contDiffAt.of_le (natCast_le_infty_cf 2)))
  have hd0 : fderiv ℝ f 0 v = 0 := by rw [← inner_gradient_cf, hg0, inner_zero_left]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul, zero_add,
    iteratedFDeriv_zero_apply, h0, iteratedFDeriv_one_apply, hd0, mul_zero, pow_one,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Nat.reduceAdd] at hT
  rw [hT]
  have hcont : Continuous fun t : ℝ => (1 - t) * iteratedFDeriv ℝ 2 f (t • v) (fun _ => v) := by
    have h1 : Continuous (iteratedFDeriv ℝ 2 f) :=
      hf.continuous_iteratedFDeriv (natCast_le_infty_cf 2)
    have h2 : Continuous fun t : ℝ => iteratedFDeriv ℝ 2 f (t • v) := h1.comp (by fun_prop)
    have h3 : Continuous fun t : ℝ => iteratedFDeriv ℝ 2 f (t • v) (fun _ => v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space d) ℝ
        (fun _ => v)).continuous.comp h2
    fun_prop
  have hi : ∫ t in (0 : ℝ)..1, (1 - t) * (c₀ * ‖v‖ ^ 2) = c₀ / 2 * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← hi]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hcont.intervalIntegrable _ _) fun t ht => ?_
  have h4 : ‖t • v‖ ≤ r₀ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  have h5 := hess _ h4 v
  rw [vec_eta] at h5
  exact mul_le_mul_of_nonneg_left h5 (by linarith [ht.2])

/-- Small vectors are gradients of a uniformly convex function. -/
theorem exists_gradient_eq {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg0 : gradient f 0 = 0) {r₀ c₀ : ℝ} (hr : 0 < r₀) (hc : 0 < c₀)
    (hess : ∀ v, ‖v‖ ≤ r₀ → ∀ w, c₀ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f v ![w, w])
    {y : Space d} (hy : ‖y‖ ≤ c₀ * r₀ / 8) : ∃ v, ‖v‖ ≤ r₀ / 2 ∧ gradient f v = y := by
  have hcont : Continuous fun v => f v - ⟪y, v⟫ := by
    have := hf.continuous
    fun_prop
  obtain ⟨v, hv, hmin⟩ := (isCompact_closedBall (0 : Space d) (r₀ / 2)).exists_isMinOn
    ⟨0, by simp; positivity⟩ hcont.continuousOn
  have hvn : ‖v‖ ≤ r₀ / 2 := by simpa using hv
  have h1 : f v - ⟪y, v⟫ ≤ 0 := by
    have := hmin (show (0 : Space d) ∈ Metric.closedBall 0 (r₀ / 2) by simp; positivity)
    simpa [h0] using this
  have h2 := quadratic_lower hf h0 hg0 hess (hvn.trans (by linarith))
  have h3 : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := real_inner_le_norm y v
  have h4 : ‖v‖ ≤ r₀ / 4 := by
    by_contra hcon
    push Not at hcon
    have hvpos : 0 < ‖v‖ := lt_trans (by positivity) hcon
    have h5 : c₀ / 2 * ‖v‖ * ‖v‖ ≤ c₀ * r₀ / 8 * ‖v‖ := by nlinarith
    have h6 := le_of_mul_le_mul_right h5 hvpos
    nlinarith
  refine ⟨v, hvn, ?_⟩
  have hloc : IsLocalMin (fun v => f v - ⟪y, v⟫) v := by
    refine hmin.isLocalMin (Metric.closedBall_mem_nhds_of_mem ?_)
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hd : HasFDerivAt (fun v => f v - ⟪y, v⟫) (fderiv ℝ f v - innerSL ℝ y) v :=
    ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).sub (innerSL ℝ y).hasFDerivAt
  have hz := hloc.hasFDerivAt_eq_zero hd
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_cf]
  have := congrArg (fun T : Space d →L[ℝ] ℝ => T w) hz
  simpa [sub_eq_zero] using this

end ChartFam

end ReverseSquareKnapp
