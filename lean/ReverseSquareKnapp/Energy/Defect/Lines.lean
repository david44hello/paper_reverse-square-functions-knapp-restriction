-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Defect.Algebra

/-! # Derivatives of the modes along lines -/
@[expose] public section

namespace ReverseSquareKnapp.Defect

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {m d : ℕ}

/-! ### Lines in the space of the slots -/

/-- The direction with the auxiliary part `w` and no real part. -/
noncomputable def auxDir (w : Fin m → ℂ) : Slot m :=
  WithLp.toLp 2 fun p => ![0, (w p.1).re, (w p.1).im] p.2

@[simp] lemma auxPart_auxDir (w : Fin m → ℂ) : auxPart (auxDir w) = w := by
  ext μ
  simp [auxPart, auxDir]

@[simp] lemma auxDir_zero (w : Fin m → ℂ) (μ : Fin m) : auxDir w (μ, 0) = 0 := by
  simp [auxDir]

lemma auxDir_eq_sum (w : Fin m → ℂ) :
    auxDir w = ∑ μ, ((w μ).re • EuclideanSpace.single (μ, (1 : Fin 3)) (1 : ℝ) +
      (w μ).im • EuclideanSpace.single (μ, (2 : Fin 3)) (1 : ℝ)) := by
  ext ⟨ν, β⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, Prod.mk.injEq]
  fin_cases β <;> simp [auxDir]

lemma auxPart_add_smul (x v : Slot m) (t : ℝ) (μ : Fin m) :
    auxPart (x + t • v) μ = auxPart x μ + t * auxPart v μ := by
  apply Complex.ext <;> simp [auxPart]

lemma auxPart_single_real (μ : Fin m) :
    auxPart (EuclideanSpace.single (μ, (0 : Fin 3)) (1 : ℝ)) = 0 := by
  ext ν
  apply Complex.ext <;> simp [auxPart]

lemma auxPart_single_one (μ : Fin m) :
    auxPart (EuclideanSpace.single (μ, (1 : Fin 3)) (1 : ℝ)) = Pi.single μ 1 := by
  ext ν
  apply Complex.ext <;> by_cases h : ν = μ <;> simp [auxPart, h]

lemma auxPart_single_two (μ : Fin m) :
    auxPart (EuclideanSpace.single (μ, (2 : Fin 3)) (1 : ℝ)) = Pi.single μ I := by
  ext ν
  apply Complex.ext <;> by_cases h : ν = μ <;> simp [auxPart, h]

lemma hasDerivAt_auxPart_line (x v : Slot m) (μ : Fin m) :
    HasDerivAt (fun t : ℝ => auxPart (x + t • v) μ) (auxPart v μ) 0 := by
  simp only [auxPart_add_smul]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
    (auxPart v μ)).const_add (auxPart x μ)

lemma differentiable_auxPart (μ : Fin m) : Differentiable ℝ fun x : Slot m => auxPart x μ := by
  have h : (fun x : Slot m => auxPart x μ) = fun x => (x (μ, 1) : ℂ) + (x (μ, 2) : ℂ) * I := by
    funext x
    exact Complex.mk_eq_add_mul_I _ _
  rw [h]
  have h1 : ∀ p : Fin m × Fin 3, Differentiable ℝ fun x : Slot m => ((x p : ℝ) : ℂ) := fun p =>
    Complex.ofRealCLM.differentiable.comp (by fun_prop)
  exact (h1 _).add ((h1 _).mul_const I)

/-- A derivative along a line is a value of the total derivative. -/
lemma fderiv_eq_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Slot m → F}
    {x v : Slot m} {f' : F} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun t : ℝ => f (x + t • v)) f' 0) : fderiv ℝ f x v = f' := by
  rw [← hf.lineDeriv_eq_fderiv]
  exact h.deriv

/-! ### The variables `τ`, `|τ|`, `e`, `W` -/

lemma hasDerivAt_tauOf_line (x v : Slot (d + 2)) :
    HasDerivAt (fun t : ℝ => tauOf (x + t • v)) (tauOf v) 0 :=
  hasDerivAt_auxPart_line x v 0

lemma differentiable_tauOf : Differentiable ℝ (tauOf (d := d)) := differentiable_auxPart 0

lemma hasDerivAt_norm_tauOf_line {x : Slot (d + 2)} (hx : tauOf x ≠ 0) (v : Slot (d + 2)) :
    HasDerivAt (fun t : ℝ => ‖tauOf (x + t • v)‖) (‖tauOf x‖ * (tauOf v / tauOf x).re) 0 := by
  have h0 : ‖tauOf x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 := (hasDerivAt_tauOf_line x v).norm_sq
  have h2 := h1.sqrt (by simpa using hx)
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h2
  convert h2 using 1
  have h3 : tauOf v = tauOf x * (tauOf v / tauOf x) := by field_simp
  have h4 : ⟪tauOf x, tauOf v⟫ = ‖tauOf x‖ ^ 2 * (tauOf v / tauOf x).re := by
    rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nth_rewrite 1 [h3]
    generalize tauOf v / tauOf x = z
    simp
    ring
  rw [h4]
  field_simp

lemma unitOf_sq {x : Slot (d + 2)} (hx : tauOf x ≠ 0) :
    (unitOf x).re ^ 2 + (unitOf x).im ^ 2 = 1 := by
  have h0 : ‖tauOf x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ‖unitOf x‖ = 1 := by simp [unitOf, h0]
  have h2 := Complex.normSq_eq_norm_sq (unitOf x)
  rw [h1, Complex.normSq_apply] at h2
  linarith

lemma inv_tauOf {x : Slot (d + 2)} (hx : tauOf x ≠ 0) :
    (tauOf x)⁻¹ = ‖tauOf x‖⁻¹ • star (unitOf x) := by
  have h0 : (‖tauOf x‖ : ℂ) ≠ 0 := by simpa using hx
  have h1 : tauOf x * (starRingEnd ℂ) (tauOf x) = (‖tauOf x‖ : ℂ) ^ 2 := Complex.mul_conj' _
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Complex.real_smul, unitOf, Complex.star_def, map_div₀, Complex.conj_ofReal]
  push_cast
  field_simp
  rw [h1]

lemma hasDerivAt_unitOf_line {x : Slot (d + 2)} (hx : tauOf x ≠ 0) (v : Slot (d + 2)) :
    HasDerivAt (fun t : ℝ => unitOf (x + t • v))
      (unitOf x * (I * (tauOf v / tauOf x).im)) 0 := by
  have h0 : (‖tauOf x‖ : ℂ) ≠ 0 := by simpa using hx
  have h1 := (hasDerivAt_tauOf_line x v).fun_div (hasDerivAt_norm_tauOf_line hx v).ofReal_comp
    (by simpa using hx)
  refine h1.congr_deriv ?_
  rw [zero_smul, add_zero, unitOf]
  obtain ⟨z, hz⟩ : ∃ z, tauOf v = tauOf x * z := ⟨tauOf v / tauOf x, by field_simp⟩
  rw [hz, mul_div_cancel_left₀ _ hx]
  have h2 : (z.re : ℂ) + z.im * I = z := Complex.re_add_im z
  nth_rewrite 1 [← h2]
  push_cast
  field_simp
  ring

lemma differentiableAt_unitOf {x : Slot (d + 2)} (hx : tauOf x ≠ 0) :
    DifferentiableAt ℝ (unitOf (d := d)) x := by
  have h1 : DifferentiableAt ℝ (fun y : Slot (d + 2) => ‖tauOf y‖) x :=
    DifferentiableAt.norm ℝ differentiable_tauOf.differentiableAt hx
  have h2 : DifferentiableAt ℝ (fun y : Slot (d + 2) => (‖tauOf y‖ : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x h1
  have h3 : DifferentiableAt ℝ (fun y : Slot (d + 2) => tauOf y) x :=
    differentiable_tauOf.differentiableAt
  exact h3.fun_mul (h2.fun_inv (by simpa using hx))

/-- The rate of `W` in the direction `v`. -/
noncomputable def slopeRate (x v : Slot (d + 2)) : CSpace d :=
  WithLp.toLp 2 fun j => (auxPart v j.castSucc.succ - slopeVar x j * tauOf v) / tauOf x

lemma hasDerivAt_slopeVar_line {x : Slot (d + 2)} (hx : tauOf x ≠ 0) (v : Slot (d + 2)) :
    HasDerivAt (fun t : ℝ => slopeVar (x + t • v)) (slopeRate x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => fun j : Fin d =>
      auxPart (x + t • v) j.castSucc.succ / tauOf (x + t • v))
      (fun j => (auxPart v j.castSucc.succ - slopeVar x j * tauOf v) / tauOf x) 0 := by
    rw [hasDerivAt_pi]
    intro j
    have h2 := (hasDerivAt_auxPart_line x v j.castSucc.succ).fun_div (hasDerivAt_tauOf_line x v)
      (by simpa using hx)
    convert h2 using 1
    simp only [zero_smul, add_zero, slopeVar]
    field_simp
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ) h1

lemma differentiableAt_slopeVar {x : Slot (d + 2)} (hx : tauOf x ≠ 0) :
    DifferentiableAt ℝ (slopeVar (d := d)) x := by
  refine (differentiableAt_piLp 2).2 fun j => ?_
  have h2 : DifferentiableAt ℝ (fun y : Slot (d + 2) => auxPart y j.castSucc.succ) x :=
    (differentiable_auxPart _).differentiableAt
  have h3 : DifferentiableAt ℝ (fun y : Slot (d + 2) => tauOf y) x :=
    differentiable_tauOf.differentiableAt
  exact h2.fun_mul (h3.fun_inv hx)

/-! ### The Gaussian weight and the modes -/

/-- The mixed form `(W - ∇f(v'))·H(v')⁻¹(∇f(v) - ∇f(v'))`. -/
noncomputable def mixForm (f : Space d → ℝ) (v v' : Space d) (W : CSpace d) : ℂ :=
  ∑ i, ∑ j, (W i - (gradient f v' i : ℂ)) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
    ((gradient f v j - gradient f v' j : ℝ) : ℂ)

lemma mixForm_self (f : Space d → ℝ) (v : Space d) (W : CSpace d) : mixForm f v v W = 0 := by
  simp [mixForm]

lemma hessMat_inv_symm {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space d) (i j : Fin d) :
    (hessMat f v)⁻¹ i j = (hessMat f v)⁻¹ j i := by
  have h1 : (hessMat f v)ᵀ = hessMat f v := by
    ext i j
    simp only [Matrix.transpose_apply, hessMat, iteratedFDeriv_two_apply]
    exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  have h2 := Matrix.transpose_nonsing_inv (hessMat f v)
  rw [h1] at h2
  exact congrFun (congrFun h2 j) i

/-- The derivative of the form `y* H⁻¹ y` along a curve. -/
lemma hasDerivAt_invForm {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (v v' : Space d)
    {W : ℝ → CSpace d} {ζ : ℂ} (hW : HasDerivAt W ((ζ / 2) • (toC (gradient f v) - W 0)) 0) :
    HasDerivAt (fun t => invForm f v' (W t - toC (gradient f v')))
      ((ζ * star (mixForm f v v' (W 0))).re -
        ζ.re * invForm f v' (W 0 - toC (gradient f v'))) 0 := by
  have h1 : ∀ i, HasDerivAt (fun t => (W t - toC (gradient f v')) i)
      (ζ / 2 * ((gradient f v i : ℂ) - W 0 i)) 0 := fun i => by
    have h2 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (W 0) i).comp_hasDerivAt (0 : ℝ) hW
    exact (h2.sub_const ((gradient f v' i : ℝ) : ℂ)).congr_deriv (by simp [toC])
  have h3 : HasDerivAt (fun t => ∑ i, ∑ j, star ((W t - toC (gradient f v')) i) *
      (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * (W t - toC (gradient f v')) j) _ 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((h1 i).star.mul_const (((hessMat f v')⁻¹ i j : ℝ) : ℂ)).fun_mul (h1 j)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).congr_deriv ?_
  have hswap : ∀ p q : Fin d → ℂ, ∑ i, ∑ j, star (p i) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * q j =
      star (∑ i, ∑ j, star (q i) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * p j) := fun p q => by
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hessMat_inv_symm hf v' j i, star_mul', star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal]
    ring
  set y : Fin d → ℂ := fun i => (W 0 - toC (gradient f v')) i with hy
  set S : ℂ := ∑ i, ∑ j, star (y i) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * y j with hS
  have hSre : invForm f v' (W 0 - toC (gradient f v')) = S.re := rfl
  have hSim : S.im = 0 := by
    have h4 : S = star S := hswap y y
    have h5 := congrArg Complex.im h4
    simp only [Complex.star_def, Complex.conj_im] at h5
    linarith
  have hT : star (mixForm f v v' (W 0)) = ∑ i, ∑ j, star (y i) *
      (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * ((gradient f v j - gradient f v' j : ℝ) : ℂ) := by
    simp [mixForm, star_sum, hy, toC]
  have h6 : ∑ i, ∑ j, star (y i) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
      (ζ / 2 * ((gradient f v j : ℂ) - W 0 j)) =
      ζ / 2 * (star (mixForm f v v' (W 0)) - S) := by
    rw [hT, hS, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy, toC, PiLp.sub_apply]
    push_cast
    ring
  have h7 := hswap (fun j => ζ / 2 * ((gradient f v j : ℂ) - W 0 j)) y
  rw [h6] at h7
  simp only [Finset.sum_add_distrib]
  rw [Complex.reCLM_apply, hSre]
  refine (congrArg Complex.re (congrArg₂ (· + ·) h7 h6)).trans ?_
  generalize star (mixForm f v v' (W 0)) = T
  simp [hSim]
  ring

/-- The linear part of the phase of a mode. -/
noncomputable def modePhase (f : Space d → ℝ) (ξ : Space (d + 1)) (x : Slot (d + 2)) : ℝ :=
  ⟪posPart (fiberPart x), ξ⟫ - x (0, 0) * chartPhase f ξ

lemma modePhase_eq (f : Space d → ℝ) (ξ : Space (d + 1)) (x : Slot (d + 2)) :
    modePhase f ξ x = ∑ i, x (i.succ, 0) * ξ i - x (0, 0) * chartPhase f ξ := by
  simp [modePhase, PiLp.inner_apply, posPart, fiberPart, mul_comm]

lemma modePhase_line (f : Space d → ℝ) (ξ : Space (d + 1)) (x v : Slot (d + 2)) (t : ℝ) :
    modePhase f ξ (x + t • v) = modePhase f ξ x + t * modePhase f ξ v := by
  simp only [modePhase_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
  ring

lemma differentiable_modePhase (f : Space d → ℝ) (ξ : Space (d + 1)) :
    Differentiable ℝ (modePhase f ξ) := by
  have h : modePhase f ξ = fun x => ∑ i, x (i.succ, 0) * ξ i - x (0, 0) * chartPhase f ξ :=
    funext (modePhase_eq f ξ)
  rw [h]
  fun_prop

/-- The derivative of a weight along a line on which `W` moves in the direction `∇f(v) - W`. -/
lemma hasDerivAt_gaussWeight_line {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) {x : Slot (d + 2)}
    (hx : tauOf x ≠ 0) (v : Space d) {ξ : Space (d + 1)} (hξ : 0 < height ξ) {u : Slot (d + 2)}
    (hu : slopeRate x u = (tauOf u / tauOf x / 2) • (toC (gradient f v) - slopeVar x)) :
    HasDerivAt (fun t : ℝ => gaussWeight f ‖tauOf (x + t • u)‖ (slopeVar (x + t • u)) ξ)
      (gaussWeight f ‖tauOf x‖ (slopeVar x) ξ *
        (-(d / 2) * (tauOf u / tauOf x).re - height ξ / 2 * ‖tauOf x‖ *
          (tauOf u / tauOf x * star (mixForm f v (slope ξ) (slopeVar x))).re)) 0 := by
  have h0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 hx
  have h1 := hasDerivAt_norm_tauOf_line hx u
  have h2 : HasDerivAt (fun t : ℝ => slopeVar (x + t • u))
      ((tauOf u / tauOf x / 2) • (toC (gradient f v) - slopeVar (x + (0 : ℝ) • u))) 0 := by
    rw [zero_smul, add_zero, ← hu]
    exact hasDerivAt_slopeVar_line hx u
  have h3 := hasDerivAt_invForm hf v (slope ξ) h2
  have h4 := ((hasDerivAt_const (0 : ℝ) (height ξ)).fun_div h1 (by simpa using hx)).rpow_const
    (p := (d : ℝ) / 2) (Or.inl (by simpa using ⟨hξ.ne', hx⟩))
  have h5 := ((h1.const_mul (height ξ)).div_const 2).fun_neg.fun_mul h3
  refine (h4.fun_mul h5.exp).congr_deriv ?_
  have h6 : height ξ / ‖tauOf x‖ ≠ 0 := (div_pos hξ h0).ne'
  simp only [zero_smul, add_zero, gaussWeight, Real.rpow_sub_one h6]
  field_simp
  ring

lemma differentiableAt_gaussWeight (f : Space d → ℝ) {x : Slot (d + 2)}
    (hx : tauOf x ≠ 0) {ξ : Space (d + 1)} (hξ : 0 < height ξ) :
    DifferentiableAt ℝ (fun y : Slot (d + 2) => gaussWeight f ‖tauOf y‖ (slopeVar y) ξ) x := by
  have h0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 hx
  have h1 : DifferentiableAt ℝ (fun y : Slot (d + 2) => ‖tauOf y‖) x :=
    DifferentiableAt.norm ℝ differentiable_tauOf.differentiableAt hx
  have h2 : ∀ i, DifferentiableAt ℝ (fun y : Slot (d + 2) =>
      (slopeVar y - toC (gradient f (slope ξ))) i) x := fun i =>
    ((differentiableAt_piLp 2).1 (differentiableAt_slopeVar hx) i).sub_const _
  have h3 : DifferentiableAt ℝ (fun y : Slot (d + 2) =>
      ∑ i, ∑ j, star ((slopeVar y - toC (gradient f (slope ξ))) i) *
        (((hessMat f (slope ξ))⁻¹ i j : ℝ) : ℂ) *
        (slopeVar y - toC (gradient f (slope ξ))) j) x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((h2 i).star.mul_const _).fun_mul (h2 j)
  have h4 : DifferentiableAt ℝ (fun y : Slot (d + 2) =>
      invForm f (slope ξ) (slopeVar y - toC (gradient f (slope ξ)))) x :=
    Complex.reCLM.differentiableAt.comp x h3
  have h5 : DifferentiableAt ℝ (fun y : Slot (d + 2) => (height ξ / ‖tauOf y‖) ^ ((d : ℝ) / 2)) x :=
    ((h1.fun_inv h0.ne').const_mul (height ξ)).rpow_const (Or.inl (div_pos hξ h0).ne')
  exact h5.fun_mul (((((h1.const_mul (height ξ)).mul_const (2 : ℝ)⁻¹).fun_neg).fun_mul h4).exp)

/-- The derivative of a mode along such a line. -/
lemma hasDerivAt_modeB_line {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (a : Space (d + 1) → ℂ)
    {x : Slot (d + 2)} (hx : tauOf x ≠ 0) (v : Space d) {ξ : Space (d + 1)} (hξ : 0 < height ξ)
    {u : Slot (d + 2)}
    (hu : slopeRate x u = (tauOf u / tauOf x / 2) • (toC (gradient f v) - slopeVar x)) :
    HasDerivAt (fun t : ℝ => modeB f a (x + t • u) ξ)
      (modeB f a x ξ * ((-(d / 2) * (tauOf u / tauOf x).re - height ξ / 2 * ‖tauOf x‖ *
          (tauOf u / tauOf x * star (mixForm f v (slope ξ) (slopeVar x))).re : ℝ) +
        I * modePhase f ξ u)) 0 := by
  have h1 := (hasDerivAt_gaussWeight_line hf hx v hξ hu).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => modePhase f ξ (x + t • u)) (modePhase f ξ u) 0 := by
    simp only [modePhase_line]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (modePhase f ξ u)).const_add (modePhase f ξ x)
  have h3 := (h2.ofReal_comp.const_mul I).cexp.const_mul (a ξ)
  refine (h1.fun_mul h3).congr_deriv ?_
  simp only [zero_smul, add_zero]
  change _ = (gaussWeight f ‖tauOf x‖ (slopeVar x) ξ : ℂ) *
    (a ξ * cexp (I * (modePhase f ξ x : ℝ))) * _
  push_cast
  ring

lemma differentiableAt_modeB (f : Space d → ℝ) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : tauOf x ≠ 0) {ξ : Space (d + 1)} (hξ : 0 < height ξ) :
    DifferentiableAt ℝ (fun y : Slot (d + 2) => modeB f a y ξ) x := by
  have h1 : DifferentiableAt ℝ (fun y : Slot (d + 2) =>
      (gaussWeight f ‖tauOf y‖ (slopeVar y) ξ : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_gaussWeight f hx hξ)
  have h2 : DifferentiableAt ℝ (fun y : Slot (d + 2) => (modePhase f ξ y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (differentiable_modePhase f ξ).differentiableAt
  exact h1.fun_mul ((h2.const_mul I).cexp.const_mul (a ξ))

end ReverseSquareKnapp.Defect
