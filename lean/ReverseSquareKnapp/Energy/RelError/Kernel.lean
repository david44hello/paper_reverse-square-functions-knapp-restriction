-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds.Flux
public import ReverseSquareKnapp.Energy.DefectTwo

/-! # Polynomial bounds of the coefficients of both divergences -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace RelErrorAux

open CurrentAux BoundsAux

section

variable {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}

lemma abs_inv_hessMat_le (hP : P.Valid) (hf : IsChart P f L) {v : Space d} (hv : ‖v‖ ≤ P.r₀)
    (i j : Fin d) : |(hessMat f v)⁻¹ i j| ≤ P.c₀⁻¹ := by
  set z : Fin d → ℝ := (hessMat f v)⁻¹ *ᵥ Pi.single j 1 with hz
  have h1 : hessMat f v *ᵥ z = Pi.single j 1 := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_hessMat hP hf hv)), Matrix.one_mulVec]
  have h2 := le_hess_form hf hv z
  rw [h1, dotProduct_single, mul_one] at h2
  have h3 : ∀ k, z k ^ 2 ≤ ∑ i, z i ^ 2 := fun k =>
    Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h4 : z i = (hessMat f v)⁻¹ i j := by
    rw [hz, Matrix.mulVec_single_one]
    rfl
  have hc := hP.c₀_pos
  have h5 : P.c₀ * |z j| ≤ 1 := by
    by_contra h6
    push Not at h6
    have h7 : 0 < |z j| := by
      by_contra h8
      push Not at h8
      nlinarith
    have h8 : P.c₀ * |z j| ^ 2 ≤ |z j| := by
      rw [sq_abs]
      exact (mul_le_mul_of_nonneg_left (h3 j) hc.le).trans (h2.trans (le_abs_self _))
    nlinarith
  have h6 : (P.c₀ * |z i|) ^ 2 ≤ 1 := by
    calc (P.c₀ * |z i|) ^ 2 = P.c₀ * (P.c₀ * z i ^ 2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ P.c₀ * (P.c₀ * ∑ i, z i ^ 2) := by gcongr; exact h3 i
      _ ≤ P.c₀ * |z j| := by
          gcongr
          exact h2.trans (le_abs_self _)
      _ ≤ 1 := h5
  rw [← h4, ← one_div, le_div_iff₀ hc, mul_comm]
  exact (abs_le_of_sq_le_sq' (by simpa using h6) zero_le_one).2

lemma norm_bdot_le {v : Space d} (hv : ‖v‖ ≤ P.r₀) (z : CSpace d) :
    ‖bdot (toC v) z‖ ≤ d * P.r₀ * ‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖toC v j * z j‖ ≤ ∑ _j : Fin d, P.r₀ * ‖z‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, toC_apply, Complex.norm_real]
        exact mul_le_mul ((PiLp.norm_apply_le v j).trans hv) (PiLp.norm_apply_le z j)
          (norm_nonneg _) ((norm_nonneg _).trans hv)
    _ = d * P.r₀ * ‖z‖ := by simp [mul_assoc]

lemma differentiableAt_chart (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    DifferentiableAt ℂ L W :=
  (hf.holomorphic.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hW))).differentiableAt
    (by simp)

lemma differentiableAt_fderiv_chart_relError (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    DifferentiableAt ℂ (fderiv ℂ L) W :=
  ((hf.holomorphic.fderiv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hW))).differentiableAt (by simp)

lemma norm_fderiv_fderiv_chart_le_relError (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ)
    (y z : CSpace d) : ‖fderiv ℂ (fderiv ℂ L) W y z‖ ≤ P.C 2 * ‖y‖ * ‖z‖ := by
  let T := ContinuousLinearMap.restrictScalarsL ℂ (CSpace d) ℂ ℝ ℝ
  have h1 : fderiv ℝ L =ᶠ[𝓝 W] fun V => T (fderiv ℂ L V) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show W ∈ Metric.ball 0 P.ϱ by simpa using hW)]
      with V hV
    exact (differentiableAt_chart hf (by simpa using hV)).fderiv_restrictScalars ℝ
  have h2 : HasFDerivAt (fun V => T (fderiv ℂ L V))
      (T.comp ((fderiv ℂ (fderiv ℂ L) W).restrictScalars ℝ)) W :=
    T.hasFDerivAt.comp W
      ((differentiableAt_fderiv_chart_relError hf hW).hasFDerivAt.restrictScalars ℝ)
  have h3 : fderiv ℂ (fderiv ℂ L) W y z = fderiv ℝ (fderiv ℝ L) W y z := by
    rw [h1.fderiv_eq, h2.fderiv]
    rfl
  have h4 := (iteratedFDeriv ℝ 2 L W).le_opNorm ![y, z]
  rw [iteratedFDeriv_two_apply] at h4
  rw [h3]
  refine h4.trans ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc]
  gcongr
  exact hf.bound_L 2 W hW

/-- The derivative of `E(v, v'; ·)`. -/
lemma fderiv_cubicErr (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) (v v' : Space d) :
    DifferentiableAt ℂ (cubicErr f L v v') W ∧ ∀ y : CSpace d,
      fderiv ℂ (cubicErr f L v v') W y = bdot (toC v') y + 2 * fderiv ℂ L W y +
        (fderiv ℂ (fderiv ℂ L) W y (toC (gradient f v) - W) - fderiv ℂ L W y) +
        ∑ i, ∑ j, y i * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
          ((gradient f v j - gradient f v' j : ℝ) : ℂ) := by
  have hL := differentiableAt_chart hf hW
  have hL' := differentiableAt_fderiv_chart_relError hf hW
  have hdiff : DifferentiableAt ℂ (cubicErr f L v v') W := by
    unfold cubicErr bdot
    have h1 : DifferentiableAt ℂ (fun V => fderiv ℂ L V (toC (gradient f v) - V)) W :=
      hL'.clm_apply ((differentiableAt_const _).sub differentiableAt_id)
    have h2 : ∀ j : Fin d, DifferentiableAt ℂ (fun V : CSpace d => V j) W := fun j => by fun_prop
    refine (((((differentiableAt_const _).add ?_).add (hL.const_mul 2)).add h1).add ?_)
    · refine DifferentiableAt.fun_sum fun j _ => ?_
      simp only [PiLp.add_apply]
      exact ((h2 j).add_const _).const_mul _
    · refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
      exact (((h2 i).sub_const _).mul_const _).mul_const _
  refine ⟨hdiff, fun y => ?_⟩
  have hl : HasDerivAt (fun t : ℂ => W + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add W
  have hW0 : W + (0 : ℂ) • y = W := by simp
  have e1 : HasDerivAt (fun t : ℂ => cubicErr f L v v' (W + t • y))
      (fderiv ℂ (cubicErr f L v v') W y) 0 := by
    have := hdiff.hasFDerivAt
    rw [← hW0] at this
    have h3 := this.comp_hasDerivAt (0 : ℂ) hl
    rwa [hW0] at h3
  have e2 : HasDerivAt (fun t : ℂ => L (W + t • y)) (fderiv ℂ L W y) 0 := by
    have := hL.hasFDerivAt
    rw [← hW0] at this
    have h3 := this.comp_hasDerivAt (0 : ℂ) hl
    rwa [hW0] at h3
  have e3 : HasDerivAt (fun t : ℂ => fderiv ℂ L (W + t • y)) (fderiv ℂ (fderiv ℂ L) W y) 0 := by
    have := hL'.hasFDerivAt
    rw [← hW0] at this
    have h3 := this.comp_hasDerivAt (0 : ℂ) hl
    rwa [hW0] at h3
  have e4 : ∀ i, HasDerivAt (fun t : ℂ => (W + t • y) i) (y i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (y i)).const_add (W i)
  have e5 : HasDerivAt (fun t : ℂ => fderiv ℂ L (W + t • y) (toC (gradient f v) - (W + t • y)))
      (fderiv ℂ (fderiv ℂ L) W y (toC (gradient f v) - W) - fderiv ℂ L W y) 0 := by
    have h3 := e3.clm_apply (hl.const_sub (toC (gradient f v)))
    simpa [sub_eq_add_neg] using h3
  have e6 : HasDerivAt (fun t : ℂ => bdot (toC v') (W + t • y + toC (gradient f v)))
      (bdot (toC v') y) 0 := by
    unfold bdot
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((e4 j).add_const _).const_mul _
  have e7 : HasDerivAt (fun t : ℂ => ∑ i, ∑ j, ((W + t • y) i - (gradient f v' i : ℂ)) *
      (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * ((gradient f v j - gradient f v' j : ℝ) : ℂ))
      (∑ i, ∑ j, y i * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
          ((gradient f v j - gradient f v' j : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (((e4 i).sub_const _).mul_const _).mul_const _
  exact e1.unique ((((e6.const_add _).add (e2.const_mul 2)).add e5).add e7)

/-- A bound of `E` and of its derivative. -/
noncomputable def errBound (d : ℕ) (P : Params) : ℝ :=
  4 * P.C 0 + d * P.r₀ * (1 + 2 * P.ϱ) + P.C 1 * (3 + 2 * P.ϱ) + P.C 2 * (2 * P.ϱ) +
    d ^ 2 * (P.c₀⁻¹ * (2 * P.ϱ)) * (1 + 2 * P.ϱ)

lemma sum_sum_le {y : CSpace d} {m r : ℝ} {H : Fin d → Fin d → ℝ} {g : Fin d → ℝ}
    (hH : ∀ i j, |H i j| ≤ m) (hg : ∀ j, |g j| ≤ r) (hr : 0 ≤ r) (hm : 0 ≤ m) :
    ‖∑ i, ∑ j, y i * ((H i j : ℝ) : ℂ) * ((g j : ℝ) : ℂ)‖ ≤ d ^ 2 * (m * r) * ‖y‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖∑ j, y i * ((H i j : ℝ) : ℂ) * ((g j : ℝ) : ℂ)‖
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖y‖ * m * r := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        have := PiLp.norm_apply_le y i
        gcongr
        · exact hH i j
        · exact hg j
    _ = d ^ 2 * (m * r) * ‖y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma ϱ_pos (hP : P.Valid) : 0 < P.ϱ := by linarith [hP.w₀_ϱ, hP.w₀_pos]

lemma norm_cubicErr_le (hP : P.Valid) (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ)
    {v v' : Space d} (hv : ‖v‖ ≤ P.r₀) (hv' : ‖v'‖ ≤ P.r₀) :
    ‖cubicErr f L v v' W‖ ≤ errBound d P ∧
      ∀ y, ‖fderiv ℂ (cubicErr f L v v') W y‖ ≤ errBound d P * ‖y‖ := by
  have hϱ := ϱ_pos hP
  have h0 : 0 ≤ P.C 0 := C_nonneg hP hf 0
  have h1 : 0 ≤ P.C 1 := C_nonneg hP hf 1
  have h2 : 0 ≤ P.C 2 := C_nonneg hP hf 2
  have hc : 0 ≤ P.c₀⁻¹ := (inv_pos.2 hP.c₀_pos).le
  have hr := hP.r₀_pos
  have hu : ‖toC (gradient f v)‖ ≤ P.ϱ := by rw [norm_toC_bounds]; exact (hf.gradient_mem v hv).le
  have hu' : ‖toC (gradient f v')‖ ≤ P.ϱ := by
    rw [norm_toC_bounds]
    exact (hf.gradient_mem v' hv').le
  have hg : ∀ j, |gradient f v j - gradient f v' j| ≤ 2 * P.ϱ := by
    intro j
    have e1 := (PiLp.norm_apply_le (gradient f v) j).trans (hf.gradient_mem v hv).le
    have e2 := (PiLp.norm_apply_le (gradient f v') j).trans (hf.gradient_mem v' hv').le
    rw [Real.norm_eq_abs] at e1 e2
    refine (abs_sub _ _).trans ?_
    linarith
  have hL : ‖L W‖ ≤ P.C 0 := by
    have h4 := hf.bound_L 0 _ hW
    rwa [norm_iteratedFDeriv_zero] at h4
  have hfv : ‖(f v' : ℂ)‖ ≤ P.C 0 := by
    have h4 := hf.bound 0 _ hv'
    rwa [norm_iteratedFDeriv_zero, ← Complex.norm_real] at h4
  have hsub : ‖toC (gradient f v) - W‖ ≤ 2 * P.ϱ := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hsub' : ‖W - toC (gradient f v')‖ ≤ 2 * P.ϱ := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hD1 : ∀ y, ‖fderiv ℂ L W y‖ ≤ P.C 1 * ‖y‖ := fun y =>
    ((fderiv ℂ L W).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_chart_le_bounds hf hW) (norm_nonneg _))
  have hH := abs_inv_hessMat_le hP hf hv'
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have p1 : 0 ≤ d * P.r₀ := by positivity
  have p2 : 0 ≤ P.C 1 * P.ϱ := by positivity
  have p3 : 0 ≤ P.C 2 * (2 * P.ϱ) := by positivity
  have p4 : 0 ≤ (d : ℝ) ^ 2 * (P.c₀⁻¹ * (2 * P.ϱ)) := by positivity
  have p5 : 0 ≤ d * P.r₀ * (2 * P.ϱ) := by positivity
  have p6 : 0 ≤ (d : ℝ) ^ 2 * (P.c₀⁻¹ * (2 * P.ϱ)) * (2 * P.ϱ) := by positivity
  constructor
  · have t1 : ‖(-2 * (f v' : ℂ))‖ ≤ 2 * P.C 0 := by
      rw [norm_mul]
      have : ‖(-2 : ℂ)‖ = 2 := by simp
      rw [this]
      linarith
    have t2 : ‖bdot (toC v') (W + toC (gradient f v))‖ ≤ d * P.r₀ * (2 * P.ϱ) := by
      refine (norm_bdot_le hv' _).trans (mul_le_mul_of_nonneg_left ?_ p1)
      refine (norm_add_le _ _).trans ?_
      linarith
    have t3 : ‖2 * L W‖ ≤ 2 * P.C 0 := by
      rw [norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      linarith
    have t4 : ‖fderiv ℂ L W (toC (gradient f v) - W)‖ ≤ P.C 1 * (2 * P.ϱ) :=
      (hD1 _).trans (mul_le_mul_of_nonneg_left hsub h1)
    have t5 : ‖∑ i, ∑ j, (W i - (gradient f v' i : ℂ)) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
        ((gradient f v j - gradient f v' j : ℝ) : ℂ)‖ ≤
        d ^ 2 * (P.c₀⁻¹ * (2 * P.ϱ)) * (2 * P.ϱ) := by
      refine le_trans (sum_sum_le (y := W - toC (gradient f v')) hH hg (by positivity) hc) ?_
      exact mul_le_mul_of_nonneg_left hsub' p4
    unfold cubicErr errBound
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans ?_
    nlinarith
  · intro y
    rw [(fderiv_cubicErr hf hW v v').2 y]
    have t1 := norm_bdot_le hv' y
    have t2 : ‖2 * fderiv ℂ L W y‖ ≤ 2 * (P.C 1 * ‖y‖) := by
      rw [norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      linarith [hD1 y]
    have t3 : ‖fderiv ℂ (fderiv ℂ L) W y (toC (gradient f v) - W)‖ ≤
        P.C 2 * ‖y‖ * (2 * P.ϱ) :=
      (norm_fderiv_fderiv_chart_le_relError hf hW _ _).trans
        (mul_le_mul_of_nonneg_left hsub (by positivity))
    have t5 := sum_sum_le (y := y) hH hg (by positivity) hc
    unfold errBound
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) ((norm_sub_le _ _).trans (add_le_add t3 (hD1 y))))) t5).trans ?_
    have hy := norm_nonneg y
    have q1 := mul_nonneg p5 hy
    have q2 := mul_nonneg p6 hy
    have q3 := mul_nonneg h0 hy
    have q4 := mul_nonneg p2 hy
    linarith

lemma errBound_nonneg (hP : P.Valid) (hf : IsChart P f L) : 0 ≤ errBound d P :=
  (norm_nonneg _).trans (norm_cubicErr_le hP hf (W := 0) (v := 0) (v' := 0)
    (by simpa using ϱ_pos hP) (by simpa using hP.r₀_pos.le) (by simpa using hP.r₀_pos.le)).1

lemma norm_pairSym_le (hP : P.Valid) (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ)
    {ξ ξ' : Space (d + 1)} (hv : ‖slope ξ‖ ≤ P.r₀) (hv' : ‖slope ξ'‖ ≤ P.r₀) {H : ℝ}
    (hH : |height ξ| ≤ H) (hH' : |height ξ'| ≤ H) :
    ‖pairSym f L ξ ξ' W‖ ≤ 2 * H * errBound d P ∧
      ∀ y, ‖fderiv ℂ (pairSym f L ξ ξ') W y‖ ≤ 2 * H * errBound d P * ‖y‖ := by
  have h1 := norm_cubicErr_le hP hf hW hv hv'
  have h2 := norm_cubicErr_le hP hf hW hv hv
  have hE := errBound_nonneg hP hf
  have key : ∀ {p q : ℂ} {r : ℝ}, ‖p‖ ≤ errBound d P * r → ‖q‖ ≤ errBound d P * r → 0 ≤ r →
      ‖(height ξ' : ℂ) * p - (height ξ : ℂ) * q‖ ≤ 2 * H * errBound d P * r := by
    intro p q r hp hq hr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc |height ξ'| * ‖p‖ + |height ξ| * ‖q‖
        ≤ H * (errBound d P * r) + H * (errBound d P * r) := by
          have := (abs_nonneg _).trans hH
          gcongr
      _ = _ := by ring
  constructor
  · have h3 := key (p := cubicErr f L (slope ξ) (slope ξ') W)
      (q := cubicErr f L (slope ξ) (slope ξ) W) (r := 1) (by simpa using h1.1) (by simpa using h2.1)
      zero_le_one
    rw [mul_one] at h3
    exact h3
  · intro y
    have h3 : fderiv ℂ (pairSym f L ξ ξ') W y =
        height ξ' * fderiv ℂ (cubicErr f L (slope ξ) (slope ξ')) W y -
          height ξ * fderiv ℂ (cubicErr f L (slope ξ) (slope ξ)) W y := by
      have e1 := (fderiv_cubicErr hf hW (slope ξ) (slope ξ')).1.hasFDerivAt.const_mul
        (height ξ' : ℂ)
      have e2 := (fderiv_cubicErr hf hW (slope ξ) (slope ξ)).1.hasFDerivAt.const_mul
        (height ξ : ℂ)
      have e3 : HasFDerivAt (pairSym f L ξ ξ') _ W := e1.sub e2
      rw [e3.fderiv]
      simp
    rw [h3]
    exact key (h1.2 y) (h2.2 y) (norm_nonneg _)

/-- All coefficients are at most `C h⁻²`. -/
lemma exists_kernel_bound (hP : P.Valid) : ∃ C : ℝ, 0 < C ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ),
    IsChart P f L → ∀ (h s : ℝ) (W : CSpace d) (ξ ξ' : Space (d + 1)), 0 < h → h ≤ 1 → h ≤ s →
      ‖W‖ < P.ϱ → ‖slope ξ‖ ≤ P.r₀ → ‖slope ξ'‖ ≤ P.r₀ → 0 < height ξ → 0 < height ξ' →
      h * height ξ ≤ P.κ₂ → h * height ξ' ≤ P.κ₂ →
      |(pairSym f L ξ ξ' W).re| ≤ C * h⁻¹ ^ 2 ∧ |(pairSym f L ξ ξ' W).im| ≤ C * h⁻¹ ^ 2 ∧
        |pairSymTwo f L s ξ ξ' W| ≤ C * h⁻¹ ^ 2 := by
  set E : ℝ := |errBound d P| with hE
  set k : ℝ := 2 * |P.κ₂| * E with hk
  have hk0 : 0 ≤ k := by positivity
  have hϱ := ϱ_pos hP
  refine ⟨k ^ 2 + k * (1 + 2 * P.ϱ) + 1, by positivity,
    fun f L hf h s W ξ ξ' hh hh1 hs hW hv hv' hpos hpos' hκ hκ' => ?_⟩
  have hi1 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1
  have hH : ∀ {η : Space (d + 1)}, 0 < height η → h * height η ≤ P.κ₂ →
      |height η| ≤ |P.κ₂| * h⁻¹ := by
    intro η h1 h2
    rw [abs_of_pos h1, ← div_eq_mul_inv, le_div_iff₀ hh, mul_comm]
    exact h2.trans (le_abs_self _)
  have hEE : errBound d P = E := (abs_of_nonneg (errBound_nonneg hP hf)).symm
  obtain ⟨a1, a2⟩ := norm_pairSym_le hP hf hW hv hv' (hH hpos hκ) (hH hpos' hκ')
  obtain ⟨a3, -⟩ := norm_pairSym_le hP hf hW hv' hv (hH hpos' hκ') (hH hpos hκ)
  have hkk : 2 * (|P.κ₂| * h⁻¹) * errBound d P = k * h⁻¹ := by rw [hEE, hk]; ring
  rw [hkk] at a1 a2 a3
  have hsq : h⁻¹ ≤ h⁻¹ ^ 2 := le_self_pow₀ hi1 two_ne_zero
  have b0 : k * h⁻¹ ≤ (k ^ 2 + k * (1 + 2 * P.ϱ) + 1) * h⁻¹ ^ 2 := by
    refine mul_le_mul ?_ hsq (by positivity) (by positivity)
    nlinarith [mul_nonneg hk0 hϱ.le, sq_nonneg k]
  refine ⟨(Complex.abs_re_le_norm _).trans (a1.trans b0),
    (Complex.abs_im_le_norm _).trans (a1.trans b0), ?_⟩
  set y : CSpace d := toC (gradient f (slope ξ')) - W with hy
  have hy1 : ‖y‖ ≤ 2 * P.ϱ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_toC_bounds]
    linarith [hf.gradient_mem _ hv']
  have c1 : |(pairSym f L ξ' ξ W * star (pairSym f L ξ ξ' W)).re| ≤ (k * h⁻¹) * (k * h⁻¹) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul a3 a1 (norm_nonneg _) (by positivity)
  have c2 : |(pairSym f L ξ ξ' W + fderiv ℂ (pairSym f L ξ ξ') W y).re| ≤
      k * h⁻¹ + k * h⁻¹ * (2 * P.ϱ) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add a1 ?_))
    exact (a2 y).trans (mul_le_mul_of_nonneg_left hy1 (by positivity))
  have hs0 : 0 < s := hh.trans_le hs
  have c3 : |1 / (2 * s)| ≤ h⁻¹ := by
    rw [abs_of_pos (by positivity), one_div]
    exact inv_anti₀ hh (by linarith)
  unfold pairSymTwo
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc 1 / 4 * |(pairSym f L ξ' ξ W * star (pairSym f L ξ ξ' W)).re| +
        |1 / (2 * s)| * |(pairSym f L ξ ξ' W + fderiv ℂ (pairSym f L ξ ξ') W y).re|
      ≤ 1 / 4 * ((k * h⁻¹) * (k * h⁻¹)) + h⁻¹ * (k * h⁻¹ + k * h⁻¹ * (2 * P.ϱ)) := by gcongr
    _ = (1 / 4 * k ^ 2 + k * (1 + 2 * P.ϱ)) * h⁻¹ ^ 2 := by ring
    _ ≤ (k ^ 2 + k * (1 + 2 * P.ϱ) + 1) * h⁻¹ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg k]

end

end RelErrorAux

end ReverseSquareKnapp
