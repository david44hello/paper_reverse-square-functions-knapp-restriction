-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Rescaled phases converge smoothly to a quadratic form -/

@[expose] public section

namespace ReverseSquareKnapp.Gluing

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-- The second derivative of `ψ`, as a bilinear form. -/
noncomputable def hessian (ψ : Space d → ℝ) : Space d → Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ ψ)

/-- Half the second derivative of `ψ` at `z₀`, as a quadratic form. -/
noncomputable def halfHessian (ψ : Space d → ℝ) (z₀ v : Space d) : ℝ := hessian ψ z₀ v v / 2

/-- The difference between a rescaled phase and the quadratic form at `z₀`. -/
noncomputable def phaseError (ψ : Space d → ℝ) (z₀ z : Space d) (r : ℝ) (v : Space d) : ℝ :=
  rescaledPhase ψ z r v - halfHessian ψ z₀ v

theorem contDiff_hessian {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (hessian ψ) :=
  (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)

theorem hessian_symm {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z v w : Space d) :
    hessian ψ z v w = hessian ψ z w v :=
  (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) v w

theorem contDiff_halfHessian (ψ : Space d → ℝ) (z₀ : Space d) :
    ContDiff ℝ ∞ (halfHessian ψ z₀) :=
  ((hessian ψ z₀).contDiff.clm_apply contDiff_id).div_const 2

theorem contDiff_rescaledPhase {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : Space d) (r : ℝ) :
    ContDiff ℝ ∞ (rescaledPhase ψ z r) :=
  contDiff_const.mul (((hψ.comp (contDiff_const.add (contDiff_const_smul r))).sub
    contDiff_const).sub (contDiff_const.mul (fderiv ℝ ψ z).contDiff))

theorem contDiff_phaseError {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ z : Space d) (r : ℝ) :
    ContDiff ℝ ∞ (phaseError ψ z₀ z r) :=
  (contDiff_rescaledPhase hψ z r).sub (contDiff_halfHessian ψ z₀)

theorem hasFDerivAt_halfHessian {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ v : Space d) :
    HasFDerivAt (halfHessian ψ z₀) (hessian ψ z₀ v) v := by
  have h1 := (((hessian ψ z₀).hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)).mul_const
    (2⁻¹ : ℝ)
  have h2 : (fun y => hessian ψ z₀ y (id y) * 2⁻¹) = halfHessian ψ z₀ := by
    funext y; simp [halfHessian, div_eq_mul_inv]
  rw [h2] at h1
  convert h1 using 1
  ext w
  have := hessian_symm hψ z₀ w v
  simp [this]
  ring

theorem hasFDerivAt_rescaledPhase {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : Space d) {r : ℝ}
    (hr : r ≠ 0) (v : Space d) :
    HasFDerivAt (rescaledPhase ψ z r) (r⁻¹ • (fderiv ℝ ψ (z + r • v) - fderiv ℝ ψ z)) v := by
  have h1 : HasFDerivAt (fun v : Space d => z + r • v) (r • ContinuousLinearMap.id ℝ (Space d)) v :=
    ((hasFDerivAt_id v).const_smul r).const_add z
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (z + r • v)) (z + r • v) :=
    (hψ.differentiable (by simp) _).hasFDerivAt
  have h3 := (((h2.comp v h1).sub_const (ψ z)).sub
    ((fderiv ℝ ψ z).hasFDerivAt.const_mul r)).const_mul (r⁻¹ ^ 2)
  refine h3.congr_fderiv ?_
  ext w
  simp
  field_simp

theorem fderiv_phaseError {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ z : Space d) {r : ℝ}
    (hr : r ≠ 0) :
    fderiv ℝ (phaseError ψ z₀ z r) = fun v =>
      r⁻¹ • (fderiv ℝ ψ (z + r • v) - fderiv ℝ ψ z) - hessian ψ z₀ v :=
  funext fun v => ((hasFDerivAt_rescaledPhase hψ z hr v).sub (hasFDerivAt_halfHessian hψ z₀ v)).fderiv

theorem fderiv_fderiv_phaseError {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ z : Space d) {r : ℝ}
    (hr : r ≠ 0) :
    fderiv ℝ (fderiv ℝ (phaseError ψ z₀ z r)) = fun v => hessian ψ (z + r • v) - hessian ψ z₀ := by
  funext v
  rw [fderiv_phaseError hψ z₀ z hr]
  have h1 : HasFDerivAt (fun v : Space d => z + r • v) (r • ContinuousLinearMap.id ℝ (Space d)) v :=
    ((hasFDerivAt_id v).const_smul r).const_add z
  have h2 : HasFDerivAt (fderiv ℝ ψ) (hessian ψ (z + r • v)) (z + r • v) :=
    ((hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt
  have h3 := (((h2.comp v h1).sub_const (fderiv ℝ ψ z)).const_smul r⁻¹).sub
    (hessian ψ z₀).hasFDerivAt
  refine (h3.congr_fderiv ?_).fderiv
  ext w u
  simp [hr]

/-! ### Uniform smallness -/

theorem eventually_shift_small {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Space d → F} (hH : ContDiff ℝ ∞ H) (z₀ : Space d) (R : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), ∀ v ∈ Metric.closedBall (0 : Space d) R,
      ‖iteratedFDeriv ℝ m (fun v => H (p.1 + p.2 • v) - H z₀) v‖ ≤ ε := by
  have key : ∀ Q : (Space d × ℝ) × Space d → ℝ, Continuous Q → (∀ v, Q ((z₀, 0), v) = 0) →
      ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), ∀ v ∈ Metric.closedBall (0 : Space d) R, Q (p, v) ≤ ε := by
    intro Q hQ hQ0
    refine (isCompact_closedBall (0 : Space d) R).eventually_forall_of_forall_eventually
      fun v _ => ?_
    have h1 : Tendsto Q (𝓝 ((z₀, 0), v)) (𝓝 0) := by
      have := hQ.tendsto ((z₀, 0), v)
      rwa [hQ0 v] at this
    exact h1.eventually_le_const hε
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 := key (fun x => ‖H (x.1.1 + x.1.2 • x.2) - H z₀‖)
      ((hH.continuous.comp (by fun_prop)).sub continuous_const).norm (fun v => by simp)
    simpa [norm_iteratedFDeriv_zero] using h1
  · have h1 := key (fun x => ‖x.1.2 ^ m • iteratedFDeriv ℝ m H (x.1.1 + x.1.2 • x.2)‖)
      (((by fun_prop : Continuous fun x : (Space d × ℝ) × Space d => x.1.2 ^ m)).smul
        ((hH.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (by fun_prop))).norm
      (fun v => by simp [hm.ne'])
    filter_upwards [h1] with p hp v hv
    have hsh : ContDiff ℝ ∞ fun u => H (p.1 + u) :=
      hH.comp (contDiff_const.add contDiff_id)
    have h2 : iteratedFDeriv ℝ m (fun v => H (p.1 + p.2 • v) - H z₀) v
        = p.2 ^ m • iteratedFDeriv ℝ m H (p.1 + p.2 • v) := by
      have h3 : iteratedFDeriv ℝ m (fun v => H (p.1 + p.2 • v)) v
          = p.2 ^ m • iteratedFDeriv ℝ m H (p.1 + p.2 • v) := by
        have h4 := congrFun (iteratedFDeriv_comp_const_smul (i := m) p.2
          (hsh.of_le (by exact_mod_cast le_top))) v
        simp only [iteratedFDeriv_comp_add_left] at h4
        exact h4
      have h5 : ContDiff ℝ m fun v : Space d => H (p.1 + p.2 • v) :=
        (hsh.comp (contDiff_const_smul p.2)).of_le (by exact_mod_cast le_top)
      have h6 := iteratedFDeriv_sub_apply (x := v) h5.contDiffAt
        (contDiff_const (c := H z₀)).contDiffAt
      rw [iteratedFDeriv_const_of_ne hm.ne', h3] at h6
      exact h6.trans (sub_zero _)
    rw [h2]
    exact hp v hv

theorem norm_le_of_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space d → F} (hf : Differentiable ℝ f) (h0 : f 0 = 0) {R ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ v ∈ Metric.closedBall (0 : Space d) R, ‖fderiv ℝ f v‖ ≤ ε) :
    ∀ v ∈ Metric.closedBall (0 : Space d) R, ‖f v‖ ≤ ε * R := by
  intro v hv
  have hv' : ‖v‖ ≤ R := by simpa using hv
  have hR : 0 ≤ R := (norm_nonneg v).trans hv'
  have h1 := (convex_closedBall (0 : Space d) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) hb (Metric.mem_closedBall_self hR) hv
  rw [h0, sub_zero, sub_zero] at h1
  exact h1.trans (by gcongr)

theorem eventually_phaseError_small {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ : Space d) {R : ℝ}
    (hR : 0 < R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), 0 < p.2 → ∀ v ∈ Metric.closedBall (0 : Space d) R,
      ‖iteratedFDeriv ℝ m (phaseError ψ z₀ p.1 p.2) v‖ ≤ ε := by
  have second : ∀ (m : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), 0 < p.2 →
      ∀ v ∈ Metric.closedBall (0 : Space d) R,
      ‖iteratedFDeriv ℝ (m + 2) (phaseError ψ z₀ p.1 p.2) v‖ ≤ ε := by
    intro m ε hε
    filter_upwards [eventually_shift_small (contDiff_hessian hψ) z₀ R m hε] with p hp hp2 v hv
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      fderiv_fderiv_phaseError hψ z₀ p.1 hp2.ne']
    exact hp v hv
  have first : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), 0 < p.2 →
      ∀ v ∈ Metric.closedBall (0 : Space d) R,
      ‖fderiv ℝ (phaseError ψ z₀ p.1 p.2) v‖ ≤ ε := by
    intro ε hε
    filter_upwards [second 0 (div_pos hε hR)] with p hp hp2 v hv
    have h1 := norm_le_of_fderiv_le (R := R) (ε := ε / R)
      (((contDiff_phaseError hψ z₀ p.1 p.2).fderiv_right (m := ∞) (by simp)).differentiable
        (by simp)) (by simp [fderiv_phaseError hψ z₀ p.1 hp2.ne']) (by positivity)
      (fun u hu => by
        have := hp hp2 u hu
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this) v hv
    rwa [div_mul_cancel₀ _ hR.ne'] at h1
  match m with
  | 0 =>
    filter_upwards [first (div_pos hε hR)] with p hp hp2 v hv
    have h1 := norm_le_of_fderiv_le (R := R) (ε := ε / R)
      ((contDiff_phaseError hψ z₀ p.1 p.2).differentiable (by simp))
      (by simp [phaseError, rescaledPhase, halfHessian]) (by positivity) (hp hp2) v hv
    rw [div_mul_cancel₀ _ hR.ne'] at h1
    rwa [norm_iteratedFDeriv_zero]
  | 1 =>
    filter_upwards [first hε] with p hp hp2 v hv
    rw [norm_iteratedFDeriv_one]
    exact hp hp2 v hv
  | m + 2 => exact second m hε

/-- The phase error, cut off smoothly. -/
noncomputable def cutError (χ ψ : Space d → ℝ) (z₀ z : Space d) (r : ℝ) (v : Space d) : ℝ :=
  χ v * phaseError ψ z₀ z r v

theorem contDiff_cutError {χ ψ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (z₀ z : Space d) (r : ℝ) : ContDiff ℝ ∞ (cutError χ ψ z₀ z r) :=
  hχ.mul (contDiff_phaseError hψ z₀ z r)

theorem eventually_cutError_small {χ ψ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hψ : ContDiff ℝ ∞ ψ) (z₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), 0 < p.2 → ∀ v,
      ‖iteratedFDeriv ℝ m (cutError χ ψ z₀ p.1 p.2) v‖ ≤ ε := by
  have hcs : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport χ) hsupp
  have hbd : ∀ i : ℕ, ∃ M : ℝ, ∀ v, ‖iteratedFDeriv ℝ i χ v‖ ≤ M := fun i =>
    (hcs.iteratedFDeriv i).exists_bound_of_continuous
      (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose M hM using hbd
  set T : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |M i| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => by positivity
  have hε' : 0 < ε / (T + 1) := by positivity
  have h1 : ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), ∀ j ∈ Finset.range (m + 1), 0 < p.2 →
      ∀ v ∈ Metric.closedBall (0 : Space d) R,
      ‖iteratedFDeriv ℝ j (phaseError ψ z₀ p.1 p.2) v‖ ≤ ε / (T + 1) := by
    rw [eventually_all_finset]
    exact fun j _ => eventually_phaseError_small hψ z₀ hR j hε'
  filter_upwards [h1] with p hp hp2 v
  by_cases hv : v ∈ Metric.closedBall (0 : Space d) R
  · have h2 := norm_iteratedFDeriv_mul_le (n := m) (N := ∞) hχ (contDiff_phaseError hψ z₀ p.1 p.2) v
      (by exact_mod_cast le_top)
    refine h2.trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |M i| * (ε / (T + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          · exact (hM i v).trans (le_abs_self _)
          · exact hp (m - i) (Finset.mem_range.2 (by omega)) hp2 v hv
      _ = T * (ε / (T + 1)) := by rw [hT, Finset.sum_mul]
      _ ≤ (T + 1) * (ε / (T + 1)) := by gcongr; simp
      _ = ε := by field_simp
  · have h3 : v ∉ tsupport (cutError χ ψ z₀ p.1 p.2) := fun h =>
      hv (hsupp (tsupport_mul_subset_left h))
    have h4 : iteratedFDeriv ℝ m (cutError χ ψ z₀ p.1 p.2) v = 0 := by
      by_contra hne
      exact h3 (support_iteratedFDeriv_subset m hne)
    rw [h4, norm_zero]
    exact hε.le

end ReverseSquareKnapp.Gluing
