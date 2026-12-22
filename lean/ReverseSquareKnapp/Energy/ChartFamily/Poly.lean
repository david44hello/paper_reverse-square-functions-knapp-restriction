-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.ChartFamily.Local
public import ReverseSquareKnapp.Energy.ChartFamily.Taylor

/-! # Polynomials without constant and linear part, with real and complex coefficients -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ContDiff RealInnerProductSpace

namespace ChartFam

/-- The monomials of degrees `2, …, N + 1` in `d` variables, with repetitions. -/
abbrev Idx (N d : ℕ) : Type := Σ k : Fin N, (Fin (k + 2) → Fin d)

variable {N d : ℕ}

/-- The polynomial with complex coefficients, jointly in the coefficients and the variable. -/
noncomputable def polyC (p : (Idx N d → ℂ) × CSpace d) : ℂ := ∑ i, p.1 i * ∏ j, p.2 (i.2 j)

/-- The polynomial with real coefficients, jointly in the coefficients and the variable. -/
noncomputable def polyR (p : (Idx N d → ℝ) × Space d) : ℝ := ∑ i, p.1 i * ∏ j, p.2 (i.2 j)

/-- Real coefficients as complex coefficients. -/
noncomputable def coefC (c : Idx N d → ℝ) : Idx N d → ℂ := fun i => (c i : ℂ)

theorem continuous_coefC : Continuous (coefC : (Idx N d → ℝ) → Idx N d → ℂ) := by
  unfold coefC; fun_prop

theorem contDiff_polyC : ContDiff ℂ ω (polyC : (Idx N d → ℂ) × CSpace d → ℂ) := by
  unfold polyC
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_prod fun j _ => ?_)
  · exact contDiff_pi.1 contDiff_fst i
  · exact (contDiff_euclidean.1 contDiff_id _).comp contDiff_snd

theorem contDiff_polyR : ContDiff ℝ ∞ (polyR : (Idx N d → ℝ) × Space d → ℝ) := by
  unfold polyR
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_prod fun j _ => ?_)
  · exact contDiff_pi.1 contDiff_fst i
  · exact (contDiff_euclidean.1 contDiff_id _).comp contDiff_snd

theorem contDiff_polyR_right (c : Idx N d → ℝ) : ContDiff ℝ ∞ (fun v => polyR (c, v)) :=
  contDiff_polyR.comp (contDiff_const.prodMk contDiff_id)

theorem polyC_real (c : Idx N d → ℝ) (v : Space d) : polyC (coefC c, toC v) = (polyR (c, v) : ℂ) := by
  simp [polyC, polyR, coefC, toC]

theorem polyR_zero (c : Idx N d → ℝ) : polyR (c, (0 : Space d)) = 0 := by
  simp [polyR]

theorem polyR_smul (c : Idx N d → ℝ) (t : ℝ) (v : Space d) :
    polyR (c, t • v) = ∑ i, c i * (t ^ ((i.1 : ℕ) + 2) * ∏ j, v (i.2 j)) := by
  simp [polyR, Finset.prod_mul_distrib]

/-! ### The inclusion of the real space -/

/-- `toC` as a real linear map. -/
noncomputable def toCL (d : ℕ) : Space d →L[ℝ] CSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun v w => by ext i; simp [toC]
      map_smul' := fun t v => by ext i; simp [toC] }

@[simp] theorem toCL_apply (v : Space d) : toCL d v = toC v := rfl

theorem norm_toC (v : Space d) : ‖toC v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, toC]

theorem toC_injective : Function.Injective (toC : Space d → CSpace d) := by
  intro v w h
  ext i
  have := congrArg (fun z : CSpace d => z i) h
  simpa [toC] using this

theorem toC_single (j : Fin d) :
    toC (EuclideanSpace.single j 1) = (EuclideanSpace.single j 1 : CSpace d) := by
  ext i
  by_cases h : i = j <;> simp [toC, h]

theorem bdot_toC (v w : Space d) : bdot (toC v) (toC w) = (⟪v, w⟫ : ℝ) := by
  simp [bdot, toC, PiLp.inner_apply, mul_comm]

/-- Every complex vector is `a + i b` with real `a`, `b`. -/
theorem exists_re_im (v : CSpace d) : ∃ a b : Space d, v = toC a + I • toC b := by
  refine ⟨WithLp.toLp 2 fun j => (v j).re, WithLp.toLp 2 fun j => (v j).im, ?_⟩
  ext i
  simp only [toC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

theorem toC_add_I_eq_zero {a b : Space d} (h : toC a + I • toC b = 0) : a = 0 ∧ b = 0 := by
  have h1 : ∀ i, a i = 0 ∧ b i = 0 := fun i => by
    have := congrArg (fun z : CSpace d => z i) h
    simp only [toC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
    have hr := congrArg Complex.re this
    have hi := congrArg Complex.im this
    simp at hr hi
    exact ⟨hr, hi⟩
  exact ⟨by ext i; exact (h1 i).1, by ext i; exact (h1 i).2⟩

/-! ### Gradients -/

/-- The complex gradient at a real point is the real gradient. -/
theorem gradC_real (c : Idx N d → ℝ) (v : Space d) :
    gradC polyC (coefC c, toC v) = toC (gradient (fun v => polyR (c, v)) v) := by
  have h1 : HasFDerivAt (polyC : (Idx N d → ℂ) × CSpace d → ℂ)
      ((fderiv ℂ polyC (coefC c, toC v)).restrictScalars ℝ) (coefC c, toC v) :=
    ((contDiff_polyC.differentiable (by simp)).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have h2 : HasFDerivAt (fun v : Space d => (coefC c, toC v))
      ((ContinuousLinearMap.inr ℝ (Idx N d → ℂ) (CSpace d)) ∘L toCL d) v :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (coefC c) (toC v)).comp v (toCL d).hasFDerivAt
  have h3 := h1.comp v h2
  have h4 : HasFDerivAt (fun v : Space d => ((polyR (c, v) : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L fderiv ℝ (fun v => polyR (c, v)) v) v :=
    Complex.ofRealCLM.hasFDerivAt.comp v
      ((contDiff_polyR_right c).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h5 : (polyC ∘ fun v : Space d => (coefC c, toC v)) =
      fun v : Space d => ((polyR (c, v) : ℝ) : ℂ) := funext fun v => polyC_real c v
  rw [h5] at h3
  have h6 := h3.unique h4
  ext j
  have h7 := congrArg (fun T : Space d →L[ℝ] ℂ => T (EuclideanSpace.single j 1)) h6
  simp only [ContinuousLinearMap.comp_apply, toCL_apply, toC_single,
    ContinuousLinearMap.inr_apply] at h7
  have h8 : gradient (fun v => polyR (c, v)) v j
      = fderiv ℝ (fun v => polyR (c, v)) v (EuclideanSpace.single j 1) := by
    rw [← inner_gradient_cf, EuclideanSpace.inner_single_right]
    simp
  simp only [gradC, toC]
  rw [h8]
  exact h7

theorem deriv_sum_pow (N : ℕ) (b : Fin N → ℝ) :
    deriv (fun t : ℝ => ∑ k, b k * t ^ ((k : ℕ) + 2)) =
      fun t : ℝ => ∑ k, b k * (((k : ℕ) + 2 : ℕ) * t ^ ((k : ℕ) + 1)) := by
  funext t
  have h : HasDerivAt (fun t : ℝ => ∑ k, b k * t ^ ((k : ℕ) + 2))
      (∑ k, b k * (((k : ℕ) + 2 : ℕ) * t ^ ((k : ℕ) + 1))) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow ((k : ℕ) + 2) t).const_mul (b k)
  exact h.deriv

theorem deriv_deriv_sum_pow (N : ℕ) (b : Fin (N + 1) → ℝ) :
    deriv (deriv (fun t : ℝ => ∑ k, b k * t ^ ((k : ℕ) + 2))) 0 = 2 * b 0 := by
  rw [deriv_sum_pow]
  have h : HasDerivAt (fun t : ℝ => ∑ k, b k * (((k : ℕ) + 2 : ℕ) * t ^ ((k : ℕ) + 1)))
      (∑ k : Fin (N + 1), b k * (((k : ℕ) + 2 : ℕ) * (((k : ℕ) + 1 : ℕ) * (0 : ℝ) ^ (k : ℕ)))) 0 :=
    HasDerivAt.fun_sum fun k _ =>
      ((hasDerivAt_pow ((k : ℕ) + 1) (0 : ℝ)).const_mul _).const_mul (b k)
  rw [h.deriv, Fin.sum_univ_succ]
  simp [mul_comm]

/-- The gradient of the polynomial vanishes at the origin. -/
theorem gradient_polyR_zero (c : Idx N d → ℝ) : gradient (fun v => polyR (c, v)) 0 = 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_cf, fderiv_line (contDiff_polyR_right c), inner_zero_left]
  simp only [polyR_smul]
  have h : HasDerivAt (fun t : ℝ => ∑ i, c i * (t ^ ((i.1 : ℕ) + 2) * ∏ j, w (i.2 j)))
      (∑ i : Idx N d, c i * ((((i.1 : ℕ) + 2 : ℕ) * (0 : ℝ) ^ ((i.1 : ℕ) + 1)) * ∏ j, w (i.2 j))) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      ((hasDerivAt_pow ((i.1 : ℕ) + 2) (0 : ℝ)).mul_const _).const_mul (c i)
  rw [h.deriv]
  simp

/-- If the Hessian at the origin is positive then the complex Hessian is invertible. -/
theorem gradC_injective (c : Idx N d → ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hess : ∀ w : Space d, c₁ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (fun v => polyR (c, v)) 0 (fun _ => w))
    (v : CSpace d) (hv : fderiv ℂ (fun v => gradC polyC (coefC c, v)) 0 v = 0) : v = 0 := by
  set f : Space d → ℝ := fun v => polyR (c, v) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_polyR_right c
  set A := fderiv ℂ (fun v => gradC polyC (coefC c, v)) 0 with hA
  have hAd : HasFDerivAt (fun v => gradC polyC (coefC c, v)) A (0 : CSpace d) := by
    have h1 : ContDiff ℂ ω (fun v : CSpace d => gradC polyC (coefC c, v)) :=
      (contDiff_gradC contDiff_polyC).comp (contDiff_const.prodMk contDiff_id)
    exact (h1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    ((hfs.fderiv_right (m := 1) (natCast_le_infty_cf 2)).differentiable
      (by simp)).differentiableAt
  -- the real Hessian as the derivative of the gradient
  have hGs : ContDiff ℝ 1 (gradient f) := by
    rw [contDiff_euclidean]
    intro j
    have h1 : (fun v => gradient f v j) = fun v => fderiv ℝ f v (EuclideanSpace.single j 1) := by
      funext v
      rw [← inner_gradient_cf, EuclideanSpace.inner_single_right]
      simp
    rw [h1]
    exact (hfs.fderiv_right (m := 1) (natCast_le_infty_cf 2)).clm_apply contDiff_const
  set H := fderiv ℝ (gradient f) 0 with hH
  have hGd : HasFDerivAt (gradient f) H 0 :=
    (hGs.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hHin : ∀ w, ⟪H w, w⟫ = iteratedFDeriv ℝ 2 f 0 (fun _ => w) := by
    intro w
    rw [iteratedFDeriv_two_apply]
    have h1 := hGd.inner ℝ (hasFDerivAt_const w (0 : Space d))
    have h2 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : Space d))
    have h3 : (fun v => ⟪gradient f v, w⟫) = fun v => fderiv ℝ f v w :=
      funext fun v => inner_gradient_cf f v w
    rw [h3] at h1
    have h4 := congrArg (fun T : Space d →L[ℝ] ℝ => T w) (h1.unique h2)
    simpa [real_inner_comm] using h4
  have hAH : ∀ w, A (toC w) = toC (H w) := by
    have h0 : toC (0 : Space d) = 0 := (toCL d).map_zero
    have h1 : HasFDerivAt (fun v : CSpace d => gradC polyC (coefC c, v))
        (A.restrictScalars ℝ) (toCL d 0) := by
      rw [toCL_apply, h0]; exact hAd.restrictScalars ℝ
    have h2 := h1.comp (0 : Space d) (toCL d).hasFDerivAt
    have h3 := (toCL d).hasFDerivAt.comp (0 : Space d) hGd
    have h4 : ((fun v : CSpace d => gradC polyC (coefC c, v)) ∘ toCL d) = toCL d ∘ gradient f :=
      funext fun v => gradC_real c v
    rw [h4] at h2
    intro w
    exact congrArg (fun T : Space d →L[ℝ] CSpace d => T w) (h2.unique h3)
  have hzero : ∀ w : Space d, H w = 0 → w = 0 := by
    intro w hw
    have h1 := hess w
    rw [← hHin, hw, inner_zero_left] at h1
    have h2 : ‖w‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (by positivity)))
  obtain ⟨a, b, rfl⟩ := exists_re_im v
  rw [map_add, map_smul, hAH, hAH] at hv
  obtain ⟨ha, hb⟩ := toC_add_I_eq_zero hv
  rw [hzero a ha, hzero b hb]
  have h0 : toC (0 : Space d) = 0 := (toCL d).map_zero
  simp [h0]

end ChartFam

end ReverseSquareKnapp
