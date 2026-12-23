-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberAlgebra.Sums

/-! # The holomorphic map `(τ, P, Z) ↦ (W / w₀, 10 Q)` and its Jacobian -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace FiberAlg

variable {d : ℕ}

/-- `W = P / τ` as a function of the auxiliary variables. -/
noncomputable def slopeFn (w : Fin (d + 2) → ℂ) : CSpace d :=
  WithLp.toLp 2 fun j => w j.castSucc.succ / w 0

/-- `Φ` as a function of the auxiliary variables. -/
noncomputable def passiveFn (L : CSpace d → ℂ) (w : Fin (d + 2) → ℂ) : ℂ :=
  w (Fin.last d).succ - w 0 * L (slopeFn w)

lemma slopeVar_eq (x : Slot (d + 2)) : slopeVar x = slopeFn (auxPart x) := rfl

lemma passiveVar_eq (L : CSpace d → ℂ) (x : Slot (d + 2)) :
    passiveVar L x = passiveFn L (auxPart x) := rfl

/-- The map `(W / w₀, 10 Q)`. -/
noncomputable def chartFn (S : Setup d) : Fin (d + 1) → (Fin (d + 2) → ℂ) → ℂ :=
  Fin.snoc (α := fun _ => (Fin (d + 2) → ℂ) → ℂ)
    (fun j w => ((S.w₀⁻¹ : ℝ) : ℂ) * slopeFn w j)
    (fun w => ((10 / S.b : ℝ) : ℂ) * passiveFn S.L w)

@[simp] lemma chartFn_castSucc (S : Setup d) (j : Fin d) :
    chartFn S j.castSucc = fun w => ((S.w₀⁻¹ : ℝ) : ℂ) * slopeFn w j := by
  simp [chartFn]

@[simp] lemma chartFn_last (S : Setup d) :
    chartFn S (Fin.last d) = fun w => ((10 / S.b : ℝ) : ℂ) * passiveFn S.L w := by
  simp [chartFn]

lemma sum_norm_sq_chartFn (S : Setup d) (x : Slot (d + 2)) :
    ∑ ν, ‖chartFn S ν (auxPart x)‖ ^ 2 =
      ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖S.qVar x‖ ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [chartFn_castSucc, chartFn_last, norm_mul, mul_pow, Complex.norm_real, Setup.qVar,
    norm_div, EuclideanSpace.norm_sq_eq, slopeVar_eq, passiveVar_eq, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum, div_pow, inv_pow]
  ring

lemma wall_eq (S : Setup d) :
    S.wall = fun x => ∑ ν, ‖chartFn S ν (auxPart x)‖ ^ 2 + (-1) := by
  funext x
  rw [sum_norm_sq_chartFn, Setup.wall]
  ring

/-! ### Smoothness -/

lemma contDiffAt_coord (a : Fin (d + 2)) (w : Fin (d + 2) → ℂ) :
    ContDiffAt ℂ ∞ (fun w : Fin (d + 2) → ℂ => w a) w := by
  fun_prop

lemma contDiffAt_slopeFn {w : Fin (d + 2) → ℂ} (hw : w 0 ≠ 0) : ContDiffAt ℂ ∞ slopeFn w := by
  rw [contDiffAt_euclidean]
  intro j
  exact (contDiffAt_coord _ w).div (contDiffAt_coord 0 w) hw

lemma contDiffAt_passiveFn {L : CSpace d → ℂ} {ϱ : ℝ} (hL : ContDiffOn ℂ ∞ L (Metric.ball 0 ϱ))
    {w : Fin (d + 2) → ℂ} (hw : w 0 ≠ 0) (hW : ‖slopeFn w‖ < ϱ) :
    ContDiffAt ℂ ∞ (passiveFn L) w := by
  have h1 : ContDiffAt ℂ ∞ L (slopeFn w) :=
    hL.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hW))
  exact (contDiffAt_coord _ w).sub
    ((contDiffAt_coord 0 w).mul (h1.comp w (contDiffAt_slopeFn hw)))

lemma contDiffAt_chartFn {S : Setup d} {ϱ : ℝ} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ))
    {w : Fin (d + 2) → ℂ} (hw : w 0 ≠ 0) (hW : ‖slopeFn w‖ < ϱ) (ν : Fin (d + 1)) :
    ContDiffAt ℂ ∞ (chartFn S ν) w := by
  refine Fin.lastCases ?_ (fun j => ?_) ν
  · rw [chartFn_last]
    exact contDiffAt_const.mul (contDiffAt_passiveFn hL hw hW)
  · rw [chartFn_castSucc]
    exact contDiffAt_const.mul (contDiffAt_euclidean.1 (contDiffAt_slopeFn hw) j)

/-! ### Derivatives -/

lemma cderiv_eq_of_line {m : ℕ} {G : (Fin m → ℂ) → ℂ} {w : Fin m → ℂ}
    (hG : DifferentiableAt ℂ G w) {μ : Fin m} {c : ℂ}
    (h : HasDerivAt (fun t : ℂ => G (w + t • Pi.single μ 1)) c 0) : cderiv G w μ = c := by
  have h1 : HasLineDerivAt ℂ G (fderiv ℂ G w (Pi.single μ 1)) w (Pi.single μ 1) :=
    hG.hasFDerivAt.hasLineDerivAt _
  exact HasDerivAt.unique h1 h

lemma cderiv_const_mul {m : ℕ} {G : (Fin m → ℂ) → ℂ} {w : Fin m → ℂ}
    (hG : DifferentiableAt ℂ G w) (a : ℂ) (μ : Fin m) :
    cderiv (fun w => a * G w) w μ = a * cderiv G w μ := by
  rw [cderiv, fderiv_const_mul hG]
  rfl

lemma hasDerivAt_slope_line_fiberAlgebra (w v : Fin (d + 2) → ℂ) (hw : w 0 ≠ 0) (j : Fin d) :
    HasDerivAt (fun t : ℂ => slopeFn (w + t • v) j)
      ((v j.castSucc.succ - v 0 * slopeFn w j) / w 0) 0 := by
  have h1 : ∀ a, HasDerivAt (fun t : ℂ => (w + t • v) a) (v a) 0 := by
    intro a
    have := ((hasDerivAt_id (0 : ℂ)).mul_const (v a)).const_add (w a)
    simpa using this
  have h2 := (h1 j.castSucc.succ).div (h1 0) (by simpa using hw)
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero, slopeFn]
  field_simp

lemma hasDerivAt_slopeFn_line (w v : Fin (d + 2) → ℂ) (hw : w 0 ≠ 0) :
    HasDerivAt (fun t : ℂ => slopeFn (w + t • v))
      ((w 0)⁻¹ • ((WithLp.toLp 2 fun j => v j.castSucc.succ) - v 0 • slopeFn w)) 0 := by
  have h1 := hasDerivAt_pi.2 fun j => hasDerivAt_slope_line_fiberAlgebra w v hw j
  have h2 := (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℂ) h1
  refine h2.congr_deriv ?_
  ext j
  simp [div_eq_inv_mul]

lemma hasDerivAt_passiveFn_line {L : CSpace d → ℂ} {w : Fin (d + 2) → ℂ} (hw : w 0 ≠ 0)
    (hL : DifferentiableAt ℂ L (slopeFn w)) (v : Fin (d + 2) → ℂ) :
    HasDerivAt (fun t : ℂ => passiveFn L (w + t • v))
      (v (Fin.last d).succ - v 0 * L (slopeFn w) - fderiv ℂ L (slopeFn w)
        ((WithLp.toLp 2 fun j => v j.castSucc.succ) - v 0 • slopeFn w)) 0 := by
  have h1 : ∀ a, HasDerivAt (fun t : ℂ => (w + t • v) a) (v a) 0 := by
    intro a
    have := ((hasDerivAt_id (0 : ℂ)).mul_const (v a)).const_add (w a)
    simpa using this
  have h0 : slopeFn (w + (0 : ℂ) • v) = slopeFn w := by simp
  have h2 : HasDerivAt (fun t : ℂ => L (slopeFn (w + t • v))) _ 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℂ) (h0 ▸ hL.hasFDerivAt) (hasDerivAt_slopeFn_line w v hw)
  have h3 := (h1 (Fin.last d).succ).sub ((h1 0).mul h2)
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, map_smul, smul_eq_mul]
  field_simp
  ring

lemma cderiv_passiveFn {S : Setup d} {ϱ : ℝ} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ))
    {x : Slot (d + 2)} (hw : tauOf x ≠ 0) (hW : ‖slopeVar x‖ < ϱ) (μ : Fin (d + 2)) :
    cderiv (passiveFn S.L) (auxPart x) μ = passiveDiff S.L x μ := by
  have hd : DifferentiableAt ℂ S.L (slopeFn (auxPart x)) :=
    (hL.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hW))).differentiableAt
      (by simp)
  refine cderiv_eq_of_line ((contDiffAt_passiveFn hL hw hW).differentiableAt (by simp))
    ((hasDerivAt_passiveFn_line hw hd _).congr_deriv ?_)
  refine Fin.cases ?_ (fun i => ?_) μ
  · have h1 : (WithLp.toLp 2 fun j : Fin d => (Pi.single 0 1 : Fin (d + 2) → ℂ) j.castSucc.succ) =
        (0 : CSpace d) := by
      ext j
      simp [Fin.succ_ne_zero]
    rw [h1]
    simp [passiveDiff, slopeVar_eq]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · have h1 : (WithLp.toLp 2 fun j : Fin d =>
          (Pi.single (Fin.last d).succ 1 : Fin (d + 2) → ℂ) j.castSucc.succ) = (0 : CSpace d) := by
        ext j
        simp [Fin.castSucc_ne_last]
      rw [h1]
      simp [passiveDiff]
    · have h1 : (WithLp.toLp 2 fun j : Fin d =>
          (Pi.single k.castSucc.succ 1 : Fin (d + 2) → ℂ) j.castSucc.succ) =
            (EuclideanSpace.single k 1 : CSpace d) := by
        ext j
        simp [Pi.single_apply]
      rw [h1]
      simp [passiveDiff, slopeVar_eq, (Fin.succ_ne_zero _).symm]

lemma cderiv_slopeFn {w : Fin (d + 2) → ℂ} (hw : w 0 ≠ 0) (j : Fin d) (μ : Fin (d + 2)) :
    cderiv (fun w => slopeFn w j) w μ =
      ((Pi.single μ 1 : Fin (d + 2) → ℂ) j.castSucc.succ -
        (Pi.single μ 1 : Fin (d + 2) → ℂ) 0 * slopeFn w j) / w 0 :=
  cderiv_eq_of_line ((contDiffAt_euclidean.1 (contDiffAt_slopeFn hw) j).differentiableAt (by simp))
    (hasDerivAt_slope_line_fiberAlgebra w _ hw j)

/-! ### The Jacobian -/

/-- The quaternionic Jacobian of `(W / w₀, 10 Q)` at a point. -/
noncomputable def jac (S : Setup d) (x : Slot (d + 2)) : Matrix (Fin (d + 1)) (Fin (d + 2)) ℍ[ℝ] :=
  jacQ (chartFn S) (auxPart x)

/-- The Jacobian in the fiber variables. -/
noncomputable def fiberJac (S : Setup d) (x : Slot (d + 2)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℍ[ℝ] := fun ν i => jac S x ν i.succ

/-- The value of `(W / w₀, 10 Q)` times `i`. -/
noncomputable def chartVal (S : Setup d) (x : Slot (d + 2)) : Fin (d + 1) → ℍ[ℝ] :=
  fun ν => embK (chartFn S ν (auxPart x)) * qUnit 1

section

variable {S : Setup d} {ϱ : ℝ} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ)) {x : Slot (d + 2)}
  (hw : tauOf x ≠ 0) (hW : ‖slopeVar x‖ < ϱ)

include hw in
lemma jac_castSucc_zero (j : Fin d) :
    jac S x j.castSucc 0 = -embK (((S.w₀⁻¹ : ℝ) : ℂ) * (tauOf x)⁻¹ * slopeVar x j) := by
  have h := cderiv_const_mul ((contDiffAt_euclidean.1 (contDiffAt_slopeFn hw) j).differentiableAt
    (by simp)) ((S.w₀⁻¹ : ℝ) : ℂ) 0
  rw [jac, jacQ, chartFn_castSucc, h, cderiv_slopeFn hw]
  change _ = -embKHom _
  rw [← map_neg, embKHom_apply]
  congr 1
  simp [slopeVar_eq, Fin.succ_ne_zero, tauOf]
  ring

include hw in
lemma jac_castSucc_succ (j : Fin d) (i : Fin (d + 1)) :
    jac S x j.castSucc i.succ =
      if j.castSucc = i then embK (((S.w₀⁻¹ : ℝ) : ℂ) * (tauOf x)⁻¹) else 0 := by
  have h := cderiv_const_mul ((contDiffAt_euclidean.1 (contDiffAt_slopeFn hw) j).differentiableAt
    (by simp)) ((S.w₀⁻¹ : ℝ) : ℂ) i.succ
  rw [jac, jacQ, chartFn_castSucc, h, cderiv_slopeFn hw]
  have h1 : (Pi.single i.succ 1 : Fin (d + 2) → ℂ) 0 = 0 := by
    simp [(Fin.succ_ne_zero _).symm]
  rw [h1]
  split_ifs with hj
  · subst hj
    simp [tauOf]
  · have h2 : (Pi.single i.succ 1 : Fin (d + 2) → ℂ) j.castSucc.succ = 0 := by
      simp [hj]
    rw [h2]
    simp [embK_zero]

include hL hw hW in
lemma jac_last (μ : Fin (d + 2)) :
    jac S x (Fin.last d) μ = (10 / S.b) • embK (passiveDiff S.L x μ) := by
  have h := cderiv_const_mul ((contDiffAt_passiveFn hL hw hW).differentiableAt
    (by simp)) ((10 / S.b : ℝ) : ℂ) μ
  rw [jac, jacQ, chartFn_last, h, cderiv_passiveFn hL hw hW, embK_real_mul]

/-- The Jacobian annihilates the null direction. -/
lemma jac_mulVec_nullVec (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ)) (hw : tauOf x ≠ 0)
    (hW : ‖slopeVar x‖ < ϱ) : jac S x *ᵥ nullVec S.L x = 0 := by
  ext1 ν
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply]
  refine Fin.lastCases ?_ (fun j => ?_) ν
  · simp only [jac_last hL hw hW, smul_mul_assoc, ← Finset.smul_sum, ← smul_add, nullVec,
      ← embK_mul, ← embK_sum, ← embK_add]
    have h1 : slopeVar x = ∑ j, slopeVar x j • (EuclideanSpace.single j 1 : CSpace d) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : fderiv ℂ S.L (slopeVar x) (slopeVar x) =
        ∑ j, slopeVar x j * fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1) :=
      (congrArg (fderiv ℂ S.L (slopeVar x)) h1).trans (by simp)
    rw [Fin.sum_univ_castSucc]
    have h3 : (-fderiv ℂ S.L (slopeVar x) (slopeVar x) : ℂ) =
        ∑ j, -fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1) * slopeVar x j := by
      rw [h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [passiveDiff, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, ← h3]
    ring_nf
    rw [embK_zero, smul_zero]
  · simp only [jac_castSucc_zero hw, jac_castSucc_succ hw, ite_mul, zero_mul, nullVec]
    rw [Finset.sum_ite_eq]
    simp [embK_mul, embK_one]

include hw in
lemma fiberJac_mulVec_castSucc (y : Fin (d + 1) → ℍ[ℝ]) (j : Fin d) :
    (fiberJac S x *ᵥ y) j.castSucc =
      embK (((S.w₀⁻¹ : ℝ) : ℂ) * (tauOf x)⁻¹) * y j.castSucc := by
  simp only [Matrix.mulVec, dotProduct, fiberJac, jac_castSucc_succ hw, ite_mul, zero_mul]
  simp

include hL hw hW in
lemma fiberJac_mulVec_last (y : Fin (d + 1) → ℍ[ℝ]) :
    (fiberJac S x *ᵥ y) (Fin.last d) = (10 / S.b) • (y (Fin.last d) -
      ∑ j : Fin d, embK (fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1)) *
        y j.castSucc) := by
  simp only [Matrix.mulVec, dotProduct, fiberJac, jac_last hL hw hW, smul_mul_assoc,
    ← Finset.smul_sum]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [passiveDiff, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    ← embKHom_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
  rw [map_one, one_mul]
  abel

/-- The Jacobian in the fiber variables is injective. -/
lemma fiberJac_injective (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ)) (hw : tauOf x ≠ 0)
    (hW : ‖slopeVar x‖ < ϱ) (h₀ : S.w₀ ≠ 0) (hb : S.b ≠ 0) {y : Fin (d + 1) → ℍ[ℝ]}
    (h : fiberJac S x *ᵥ y = 0) : y = 0 := by
  have h1 : ∀ j : Fin d, y j.castSucc = 0 := by
    intro j
    have h2 := congrFun h j.castSucc
    rw [fiberJac_mulVec_castSucc hw, Pi.zero_apply] at h2
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
    rw [embK_eq_zero] at h3
    simp [h₀, hw] at h3
  have h2 := congrFun h (Fin.last d)
  rw [fiberJac_mulVec_last hL hw hW, Pi.zero_apply] at h2
  simp only [h1, mul_zero, Finset.sum_const_zero, sub_zero] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_left (by positivity)
  ext1 i
  exact Fin.lastCases h3 h1 i

include hL hw hW

lemma hessQ_wall : hessQ S.wall x = (4 : ℝ) • ((jac S x)ᴴ * jac S x) := by
  rw [wall_eq]
  exact hessQ_sum_norm_sq (fun ν => (contDiffAt_chartFn hL hw hW ν).of_le (by simp)) _

lemma gradQ_wall : gradQ S.wall x = (2 : ℝ) • ((jac S x)ᴴ *ᵥ chartVal S x) := by
  rw [wall_eq]
  exact gradQ_sum_norm_sq (fun ν => (contDiffAt_chartFn hL hw hW ν).of_le (by simp)) _

lemma fiberHess_wall :
    fiberHess S.wall x = (4 : ℝ) • ((fiberJac S x)ᴴ * fiberJac S x) := by
  funext i j
  rw [fiberHess, hessQ_wall hL hw hW]
  rfl

lemma fiberGrad_wall : fiberGrad S.wall x = (2 : ℝ) • ((fiberJac S x)ᴴ *ᵥ chartVal S x) := by
  funext i
  rw [fiberGrad, gradQ_wall hL hw hW]
  rfl

end

end FiberAlg

end ReverseSquareKnapp
