-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberAlgebra

/-! # Geometry of the fibers: the bounds (6.1) and the size of the background -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace FiberAlg

/-! ### Elementary estimates -/

lemma sq_sum_mul_le {n : ℕ} {a u : Fin n → ℝ} {A : ℝ} (ha : ∀ i, 0 ≤ a i) (hA : ∀ i, a i ≤ A)
    (hu : ∀ i, 0 ≤ u i) : (∑ i, a i * u i) ^ 2 ≤ n * A ^ 2 * ∑ i, u i ^ 2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a u).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  calc ∑ i, a i ^ 2 ≤ ∑ _i : Fin n, A ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i) (hA i) 2
    _ = n * A ^ 2 := by simp

/-- A matrix with entries of size at most `A` has the norm bound `√(k m) A`. -/
lemma sum_norm_sq_mulVec_le {k m : ℕ} {J : Matrix (Fin k) (Fin m) ℍ[ℝ]} {A : ℝ}
    (hJ : ∀ ν i, ‖J ν i‖ ≤ A) (y : Fin m → ℍ[ℝ]) :
    ∑ ν, ‖(J *ᵥ y) ν‖ ^ 2 ≤ k * (m * A ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  have h1 : ∀ ν, ‖(J *ᵥ y) ν‖ ^ 2 ≤ m * A ^ 2 * ∑ i, ‖y i‖ ^ 2 := by
    intro ν
    have h2 : ‖(J *ᵥ y) ν‖ ≤ ∑ i, ‖J ν i‖ * ‖y i‖ := by
      refine (norm_sum_le Finset.univ fun i => J ν i * y i).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      (sq_sum_mul_le (fun i => norm_nonneg (J ν i)) (hJ ν) fun i => norm_nonneg (y i))
  refine (Finset.sum_le_sum fun ν _ => h1 ν).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma norm_star_dotProduct_sq_le_fiber {n : ℕ} (v w : Fin n → ℍ[ℝ]) :
    ‖star v ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) fun i => ‖w i‖)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]

/-! ### The chart on the closed fibers -/

section

variable {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) {W : CSpace d} (hW : ‖W‖ < P.ϱ)

include hS hW

lemma norm_L_le : ‖S.L W‖ ≤ |P.C 0| := by
  have h := hS.chart.bound_L 0 W hW
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (le_abs_self _)

lemma norm_fderiv_L_le (v : CSpace d) : ‖fderiv ℂ S.L W v‖ ≤ |P.C 1| * ‖v‖ := by
  have hd : DifferentiableAt ℂ S.L W :=
    (hS.chart.holomorphic.contDiffAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hW))).differentiableAt (by simp)
  have h1 : fderiv ℂ S.L W v = fderiv ℝ S.L W v := by
    rw [hd.fderiv_restrictScalars ℝ]
    rfl
  have h2 := hS.chart.bound_L 1 W hW
  rw [norm_iteratedFDeriv_one] at h2
  rw [h1]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (h2.trans (le_abs_self _)) (norm_nonneg _))

lemma norm_fderiv_single_le (j : Fin d) :
    ‖fderiv ℂ S.L W (EuclideanSpace.single j 1)‖ ≤ |P.C 1| := by
  simpa using norm_fderiv_L_le hS hW (EuclideanSpace.single j 1)

end

lemma sum_norm_sq_chartVal (S : Setup d) (x : Slot (d + 2)) :
    ∑ ν, ‖chartVal S x ν‖ ^ 2 = S.wall x + 1 := by
  rw [wall_eq]
  simp only [chartVal, norm_mul, norm_qUnit_one, mul_one, norm_embK]
  ring

/-- `|y|² ≤ C s² |J y|²` for the Jacobian in the fiber variables. -/
lemma sum_norm_sq_le_fiberJac {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    (hw₀ : 0 < S.w₀) (hw₁ : S.w₀ ≤ 1) (hb : 0 < S.b) {x : Slot (d + 2)} (hx : x ∈ Setup.domain P)
    (hbs : S.b ≤ ‖tauOf x‖) (y : Fin (d + 1) → ℍ[ℝ]) :
    ∑ i, ‖y i‖ ^ 2 ≤ (3 + 2 * d * |P.C 1| ^ 2) * ‖tauOf x‖ ^ 2 *
      ∑ ν, ‖(fiberJac S x *ᵥ y) ν‖ ^ 2 := by
  have hL := hS.chart.holomorphic
  set s := ‖tauOf x‖ with hs
  set u := fiberJac S x *ᵥ y with hu
  have hs0 : 0 < s := norm_pos_iff.2 hx.1
  have h1 : ∀ j : Fin d, ‖y j.castSucc‖ ≤ s * ‖u j.castSucc‖ := by
    intro j
    have h2 : ‖u j.castSucc‖ = S.w₀⁻¹ * s⁻¹ * ‖y j.castSucc‖ := by
      rw [hu, fiberJac_mulVec_castSucc hx.1, norm_mul, norm_embK, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hw₀.le)]
    have h3 : s * ‖u j.castSucc‖ = S.w₀⁻¹ * ‖y j.castSucc‖ := by
      rw [h2]
      field_simp
    rw [h3]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hw₀).2 hw₁)
  have h2 : ‖y (Fin.last d)‖ ≤ s * ‖u (Fin.last d)‖ + ∑ j : Fin d, |P.C 1| * ‖y j.castSucc‖ := by
    have h3 : y (Fin.last d) = (S.b / 10) • u (Fin.last d) + ∑ j : Fin d,
        embK (fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1)) * y j.castSucc := by
      rw [hu, fiberJac_mulVec_last hL hx.1 hx.2, smul_smul,
        show S.b / 10 * (10 / S.b) = 1 by field_simp, one_smul, sub_add_cancel]
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)))
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · rw [norm_mul, norm_embK]
      exact mul_le_mul_of_nonneg_right (norm_fderiv_single_le hS hx.2 j) (norm_nonneg _)
  have h3 : ∑ j : Fin d, ‖y j.castSucc‖ ^ 2 ≤ s ^ 2 * ∑ j : Fin d, ‖u j.castSucc‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
  have h4 : (∑ j : Fin d, |P.C 1| * ‖y j.castSucc‖) ^ 2 ≤
      d * |P.C 1| ^ 2 * ∑ j : Fin d, ‖y j.castSucc‖ ^ 2 :=
    sq_sum_mul_le (fun _ => abs_nonneg _) (fun _ => le_rfl) fun j => norm_nonneg _
  have h5 : ‖y (Fin.last d)‖ ^ 2 ≤ 2 * (s ^ 2 * ‖u (Fin.last d)‖ ^ 2) +
      2 * (∑ j : Fin d, |P.C 1| * ‖y j.castSucc‖) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    nlinarith [sq_nonneg (s * ‖u (Fin.last d)‖ - ∑ j : Fin d, |P.C 1| * ‖y j.castSucc‖)]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  set A := ∑ j : Fin d, ‖y j.castSucc‖ ^ 2
  set B := ∑ j : Fin d, ‖u j.castSucc‖ ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ (d : ℝ) * |P.C 1| ^ 2 := by positivity
  have h6 : d * |P.C 1| ^ 2 * A ≤ d * |P.C 1| ^ 2 * (s ^ 2 * B) :=
    mul_le_mul_of_nonneg_left h3 hD0
  have h7 : 0 ≤ s ^ 2 * ‖u (Fin.last d)‖ ^ 2 := by positivity
  have h8 : 0 ≤ s ^ 2 * B := by positivity
  have h9 := mul_nonneg hD0 h7
  nlinarith

/-- The entries of the Jacobian are at most `C / b`. -/
lemma norm_jac_le {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) (hw₀ : 0 < S.w₀)
    (hw₁ : S.w₀ ≤ 1) (hb : 0 < S.b) {x : Slot (d + 2)} (hx : x ∈ Setup.domain P)
    (hbs : S.b ≤ ‖tauOf x‖) (hW : ‖slopeVar x‖ ≤ S.w₀) (ν : Fin (d + 1)) (μ : Fin (d + 2)) :
    ‖jac S x ν μ‖ ≤ (S.w₀⁻¹ + 10 * (1 + |P.C 0| + |P.C 1|)) * S.b⁻¹ := by
  have hL := hS.chart.holomorphic
  have hs0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 hx.1
  have hc0 := abs_nonneg (P.C 0)
  have hc1 := abs_nonneg (P.C 1)
  have hb' : 0 < S.b⁻¹ := inv_pos.2 hb
  have hw' : 0 < S.w₀⁻¹ := inv_pos.2 hw₀
  have hsb : ‖tauOf x‖⁻¹ ≤ S.b⁻¹ := inv_anti₀ hb hbs
  have hbase : ‖((S.w₀⁻¹ : ℝ) : ℂ) * (tauOf x)⁻¹‖ ≤ S.w₀⁻¹ * S.b⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw'.le]
    exact mul_le_mul_of_nonneg_left hsb hw'.le
  have hfin : S.w₀⁻¹ * S.b⁻¹ ≤ (S.w₀⁻¹ + 10 * (1 + |P.C 0| + |P.C 1|)) * S.b⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hb'.le
  refine Fin.lastCases ?_ (fun j => ?_) ν
  · have h1 : ‖passiveDiff S.L x μ‖ ≤ 1 + |P.C 0| + |P.C 1| := by
      refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) μ
      · rw [passiveDiff, Fin.cons_zero]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have h2 := norm_L_le hS hx.2
        have h3 := norm_fderiv_L_le hS hx.2 (slopeVar x)
        have h4 : |P.C 1| * ‖slopeVar x‖ ≤ |P.C 1| * 1 :=
          mul_le_mul_of_nonneg_left (hW.trans hw₁) hc1
        linarith
      · rw [passiveDiff, Fin.cons_succ, Fin.snoc_last, norm_one]
        linarith
      · rw [passiveDiff, Fin.cons_succ, Fin.snoc_castSucc, norm_neg]
        have h2 := norm_fderiv_single_le hS hx.2 j
        linarith
    rw [jac_last hL hx.1 hx.2, norm_smul, norm_embK, Real.norm_of_nonneg (by positivity)]
    calc 10 / S.b * ‖passiveDiff S.L x μ‖ ≤ 10 / S.b * (1 + |P.C 0| + |P.C 1|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 10 * (1 + |P.C 0| + |P.C 1|) * S.b⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hb'.le
  · refine Fin.cases ?_ (fun i => ?_) μ
    · rw [jac_castSucc_zero hx.1, norm_neg, norm_embK, norm_mul]
      have h2 : ‖slopeVar x j‖ ≤ 1 := (PiLp.norm_apply_le (slopeVar x) j).trans (hW.trans hw₁)
      exact ((mul_le_mul hbase h2 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)).trans hfin
    · rw [jac_castSucc_succ hx.1]
      split_ifs
      · rw [norm_embK]
        exact hbase.trans hfin
      · rw [norm_zero]
        positivity

lemma sum_norm_sq_passiveDiff (L : CSpace d → ℂ) (x : Slot (d + 2)) :
    ∑ i : Fin (d + 1), ‖passiveDiff L x i.succ‖ ^ 2 =
      ∑ j : Fin d, ‖fderiv ℂ L (slopeVar x) (EuclideanSpace.single j 1)‖ ^ 2 + 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [passiveDiff]

/-- The background Hessian on a fiber has rank one. -/
lemma fiberHess_back {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    fiberHess S.back x =
      qOuter fun i => (2 * √S.lam) • star (embK (passiveDiff S.L x i.succ)) := by
  have hlam := (lam_pos hS.h_pos).le
  funext i j
  rw [fiberHess, hessQ_back hS.chart.holomorphic hx.1 hx.2, (Setup.passive_calculus hS hx).2]
  simp only [Matrix.smul_apply, qOuter, Matrix.vecMulVec_apply, Pi.star_apply, star_smul_real,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  nlinarith [Real.mul_self_sqrt hlam]

end FiberAlg

namespace Setup

open FiberAlg

/-- The bounds (6.1) and the size of the background, with a constant independent of `h`. -/
theorem exists_fiber_bounds (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧
    ∀ S : Setup d, S.Meets P h₀ → ∀ x ∈ regionBody S.times S.wall,
      QPos (fiberHess S.wall x - (C * ‖tauOf x‖ ^ 2)⁻¹ • (1 : QMat (d + 1))) ∧
      mooreDet (d + 1) (fiberHess S.wall x) ≤ C * S.h⁻¹ ^ (2 * (d + 1)) ∧
      (∀ y : Fin (d + 1) → ℍ[ℝ], ‖star (fiberGrad S.wall x) ⬝ᵥ y‖ ^ 2 ≤
        qForm (fiberHess S.wall x) y) ∧
      ∑ μ, ‖gradQ S.wall x μ‖ ^ 2 ≤ C * S.b⁻¹ ^ 2 ∧
      ∃ v : Fin (d + 1) → ℍ[ℝ], fiberHess S.back x = qOuter v ∧
        S.lam ≤ ∑ i, ‖v i‖ ^ 2 ∧ ∑ i, ‖v i‖ ^ 2 ≤ C * S.lam := by
  have hw₀ := hP.w₀_pos
  have hc0 := abs_nonneg (P.C 0)
  have hc1 := abs_nonneg (P.C 1)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set A : ℝ := P.w₀⁻¹ + 10 * (1 + |P.C 0| + |P.C 1|) with hA
  have hA0 : 0 < A := by positivity
  set C₁ : ℝ := 3 + 2 * d * |P.C 1| ^ 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C₂ : ℝ := (4 * (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * A ^ 2))) ^ (d + 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₃ : ℝ := 4 * (((d + 2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * A ^ 2)) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set C₄ : ℝ := 4 * (d * |P.C 1| ^ 2 + 1) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨1 + C₁ + C₂ + C₃ + C₄, 1, by linarith, one_pos, fun S hS x hx => ?_⟩
  have hdom := body_subset hP hS hx
  have hL := hS.chart.holomorphic
  have hSw : 0 < S.w₀ := hS.w₀_eq ▸ hw₀
  have hSw1 : S.w₀ ≤ 1 := hS.w₀_eq ▸ hP.w₀_le
  have hb := b_pos hS.h_pos
  have hlam := lam_pos (S := S) hS.h_pos
  have hbs : S.b ≤ ‖tauOf x‖ := by
    rw [norm_tauOf]
    exact hx.1.1.le
  have hs0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 hdom.1
  have hwall : S.wall x ≤ 0 := hx.2
  have hW : ‖slopeVar x‖ ≤ S.w₀ := by
    have h1 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 ≤ 1 := by
      rw [wall] at hwall
      nlinarith [sq_nonneg ‖S.qVar x‖]
    rw [div_le_one (by positivity)] at h1
    exact (sq_le_sq₀ (norm_nonneg _) hSw.le).1 h1
  have hjac : ∀ ν μ, ‖jac S x ν μ‖ ≤ A * S.b⁻¹ := by
    have h1 := norm_jac_le hS hSw hSw1 hb hdom hbs hW
    rwa [hS.w₀_eq] at h1
  have hval : ∑ ν, ‖chartVal S x ν‖ ^ 2 ≤ 1 := by
    rw [sum_norm_sq_chartVal]
    linarith
  have hHform : ∀ y, qForm (fiberHess S.wall x) y = 4 * ∑ ν, ‖(fiberJac S x *ᵥ y) ν‖ ^ 2 := by
    intro y
    rw [fiberHess_wall hL hdom.1 hdom.2, qForm_smul, qForm_conjTranspose_mul_self]
  have hHpos : QPos (fiberHess S.wall x) := (null_line hP hS hdom).2.2.2.2.2.2.1.pos
  have hsub : ∀ c : ℝ, (fiberHess S.wall x - c • (1 : QMat (d + 1))).IsHermitian := fun c =>
    hHpos.1.sub (isHermitian_smul c Matrix.isHermitian_one)
  have hqsub : ∀ (B D : QMat (d + 1)) y, qForm (B - D) y = qForm B y - qForm D y := by
    intro B D y
    rw [eq_sub_iff_add_eq, ← qForm_add, sub_add_cancel]
  refine ⟨⟨hsub _, fun y => ?_⟩, ?_, fun y => ?_, ?_, ?_⟩
  · rw [hqsub, hHform, qForm_smul, qForm_one, qNormSq_eq_sum_norm, sub_nonneg]
    have h1 := sum_norm_sq_le_fiberJac hS hSw hSw1 hb hdom hbs y
    have h2 : 0 ≤ ∑ ν, ‖(fiberJac S x *ᵥ y) ν‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [inv_mul_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h3 : C₁ * ‖tauOf x‖ ^ 2 ≤ (1 + C₁ + C₂ + C₃ + C₄) * ‖tauOf x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 h2
    have h5 : 0 ≤ (1 + C₁ + C₂ + C₃ + C₄) * ‖tauOf x‖ ^ 2 *
        ∑ ν, ‖(fiberJac S x *ᵥ y) ν‖ ^ 2 := by positivity
    linarith
  · set c : ℝ := 4 * (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * (A * S.b⁻¹) ^ 2)) with hc
    have h1 : QPos (c • (1 : QMat (d + 1)) - fiberHess S.wall x) := by
      refine ⟨(isHermitian_smul c Matrix.isHermitian_one).sub hHpos.1, fun y => ?_⟩
      rw [hqsub, hHform, qForm_smul, qForm_one, qNormSq_eq_sum_norm, sub_nonneg]
      have h2 := sum_norm_sq_mulVec_le (J := fiberJac S x) (fun ν i => hjac ν i.succ) y
      rw [hc]
      linarith
    have h2 := mooreDet_mono hHpos h1
    rw [mooreDet_smul_one] at h2
    have h3 : c ^ (d + 1) = C₂ * S.b⁻¹ ^ (2 * (d + 1)) := by
      rw [hc, hC₂, pow_mul, ← mul_pow]
      ring
    have h4 : S.b⁻¹ ≤ S.h⁻¹ := by
      refine inv_anti₀ hS.h_pos ?_
      have h5 := Real.rpow_le_rpow_of_exponent_ge hS.h_pos hS.h_lt.le
        (show 1 - S.ε ≤ 1 by linarith [hS.ε_eq, hP.ε_pos])
      rwa [Real.rpow_one] at h5
    have h5 : S.b⁻¹ ^ (2 * (d + 1)) ≤ S.h⁻¹ ^ (2 * (d + 1)) :=
      pow_le_pow_left₀ (inv_pos.2 hb).le h4 _
    have h6 : 0 ≤ S.h⁻¹ ^ (2 * (d + 1)) := pow_nonneg (inv_pos.2 hS.h_pos).le _
    calc mooreDet (d + 1) (fiberHess S.wall x) ≤ C₂ * S.b⁻¹ ^ (2 * (d + 1)) := h3 ▸ h2
      _ ≤ C₂ * S.h⁻¹ ^ (2 * (d + 1)) := mul_le_mul_of_nonneg_left h5 hC₂0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h6
  · have h1 : star (fiberGrad S.wall x) ⬝ᵥ y =
        (2 : ℝ) • (star (chartVal S x) ⬝ᵥ (fiberJac S x *ᵥ y)) := by
      rw [fiberGrad_wall hL hdom.1 hdom.2, star_smul_vec, smul_dotProduct, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    have h2 := norm_star_dotProduct_sq_le_fiber (chartVal S x) (fiberJac S x *ᵥ y)
    have h3 : 0 ≤ ∑ ν, ‖(fiberJac S x *ᵥ y) ν‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 := mul_le_mul_of_nonneg_right hval h3
    rw [h1, hHform, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)]
    linarith
  · have h1 : ∑ μ, ‖gradQ S.wall x μ‖ ^ 2 =
        4 * ∑ μ, ‖((jac S x)ᴴ *ᵥ chartVal S x) μ‖ ^ 2 := by
      rw [gradQ_wall hL hdom.1 hdom.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have h2 := sum_norm_sq_mulVec_le (J := (jac S x)ᴴ) (A := A * S.b⁻¹)
      (fun μ ν => by rw [Matrix.conjTranspose_apply, norm_star]; exact hjac ν μ) (chartVal S x)
    have h3 : 0 ≤ ((d + 2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * (A * S.b⁻¹) ^ 2) := by positivity
    have h4 := h2.trans ((mul_le_mul_of_nonneg_left hval h3).trans_eq (mul_one _))
    have h5 : 4 * (((d + 2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * (A * S.b⁻¹) ^ 2)) =
        C₃ * S.b⁻¹ ^ 2 := by
      rw [hC₃]
      ring
    have h6 : C₃ * S.b⁻¹ ^ 2 ≤ (1 + C₁ + C₂ + C₃ + C₄) * S.b⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [h1]
    linarith
  · refine ⟨_, fiberHess_back hS hdom, ?_⟩
    have h1 : ∑ i : Fin (d + 1), ‖(2 * √S.lam) • star (embK (passiveDiff S.L x i.succ))‖ ^ 2 =
        4 * S.lam * (∑ j : Fin d,
          ‖fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1)‖ ^ 2 + 1) := by
      rw [← sum_norm_sq_passiveDiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_smul, norm_star, norm_embK, mul_pow, Real.norm_of_nonneg (by positivity), mul_pow,
        Real.sq_sqrt hlam.le]
      norm_num
    have h2 : ∑ j : Fin d, ‖fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1)‖ ^ 2 ≤
        d * |P.C 1| ^ 2 := by
      calc _ ≤ ∑ _j : Fin d, |P.C 1| ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_single_le hS hdom.2 j) 2
        _ = _ := by simp
    have h3 : 0 ≤ ∑ j : Fin d, ‖fderiv ℂ S.L (slopeVar x) (EuclideanSpace.single j 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h1]
    constructor
    · nlinarith
    · calc _ ≤ 4 * S.lam * (d * |P.C 1| ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = C₄ * S.lam := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlam.le

end Setup

end ReverseSquareKnapp
