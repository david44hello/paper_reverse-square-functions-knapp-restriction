-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Barrier

/-! # The center of a fiber, and integrability on fibers -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped NNReal ContDiff RealInnerProductSpace Quaternion

variable {n d : ℕ}

theorem norm_auxPart_le (Y : Slot n) (i : Fin n) : ‖auxPart Y i‖ ≤ ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ α, Y (i, α) ^ 2)
    (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg _) (Finset.mem_univ i))
  rw [Fin.sum_univ_three]
  simp only [auxPart]
  nlinarith [sq_nonneg (Y (i, 0))]

theorem norm_posPart_le (Y : Slot n) : ‖posPart Y‖ ≤ ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun α => Y (i, α) ^ 2)
    (fun α _ => sq_nonneg _) (Finset.mem_univ 0)

theorem norm_mk_eq_axisDist (z : Space 3) : ‖(⟨z 1, z 2⟩ : ℂ)‖ = axisDist z := by
  rw [Complex.norm_def, Complex.normSq_apply, axisDist]
  simp only [sq]

namespace Setup

/-- Points whose auxiliary variables are at most `c₀ b` lie in the fiber. -/
theorem exists_center_radius (d : ℕ) {P : Params} (hP : P.Valid) : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ (h₀ : ℝ) (S : Setup d), S.Meets P h₀ → ∀ z ∈ S.times, ∀ Y : Slot (d + 1),
      (∀ i, ‖auxPart Y i‖ ≤ c₀ * S.b) → S.wall (joinSlot z Y) < 0 := by
  set C₁ : ℝ := max (P.C 1) 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hw := hP.w₀_pos
  have hr₀ := hP.r₀_pos
  have hϱ := hP.w₀_ϱ
  have hd0 : (0 : ℝ) ≤ √d := Real.sqrt_nonneg _
  refine ⟨min 1 (min (P.w₀ / (2 * (√d + 1))) (20 * (1 + C₁ * √d))⁻¹), by positivity,
    min_le_left _ _, ?_⟩
  set c₀ : ℝ := min 1 (min (P.w₀ / (2 * (√d + 1))) (20 * (1 + C₁ * √d))⁻¹) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc1 : √d * c₀ ≤ P.w₀ / 2 := by
    have h1 : c₀ ≤ P.w₀ / (2 * (√d + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hc2 : c₀ * (1 + C₁ * √d) ≤ 1 / 20 := by
    have h1 : c₀ ≤ (20 * (1 + C₁ * √d))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < 1 + C₁ * √d := by positivity
    calc c₀ * (1 + C₁ * √d) ≤ (20 * (1 + C₁ * √d))⁻¹ * (1 + C₁ * √d) := by gcongr
      _ = 1 / 20 := by field_simp
  intro h₀ S hS z hz Y hY
  have hb0 : 0 < S.b := Real.rpow_pos_of_pos hS.h_pos _
  have hs0 : 0 < axisDist z := hb0.trans hz.1
  set x := joinSlot z Y with hx
  have hτ : ‖tauOf x‖ = axisDist z := norm_mk_eq_axisDist z
  have haux : ∀ i : Fin (d + 1), auxPart x i.succ = auxPart Y i := fun i => rfl
  have hbs : S.b / axisDist z ≤ 1 := (div_le_one hs0).2 hz.1.le
  have hWle : ‖slopeVar x‖ ≤ √d * (c₀ * (S.b / axisDist z)) := by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ j, ‖slopeVar x j‖ ^ 2) ≤ √(∑ _j : Fin d, (c₀ * (S.b / axisDist z)) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          change ‖auxPart x j.castSucc.succ / tauOf x‖ ≤ _
          rw [norm_div, hτ, haux, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hY _) hs0.le
      _ = √d * (c₀ * (S.b / axisDist z)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
  have hW1 : ‖slopeVar x‖ ≤ P.w₀ / 2 := by
    refine hWle.trans (le_trans ?_ hc1)
    have h1 : c₀ * (S.b / axisDist z) ≤ c₀ := mul_le_of_le_one_right hc₀0.le hbs
    gcongr
  have hWball : slopeVar x ∈ Metric.ball (0 : CSpace d) P.ϱ := by
    rw [mem_ball_zero_iff]
    linarith
  have h0ball : (0 : CSpace d) ∈ Metric.ball (0 : CSpace d) P.ϱ :=
    Metric.mem_ball_self (by linarith)
  have hL0 : S.L 0 = 0 := by
    have h1 := hS.chart.legendre 0 (by rw [norm_zero]; exact hr₀.le)
    have h2 : toC (0 : Space d) = 0 := by
      ext j
      simp [toC]
    rw [hS.chart.gradient_zero, hS.chart.zero, h2] at h1
    simpa using h1
  have hLW : ‖S.L (slopeVar x)‖ ≤ C₁ * ‖slopeVar x‖ := by
    have hdiff : ∀ w ∈ Metric.ball (0 : CSpace d) P.ϱ, DifferentiableAt ℝ S.L w := fun w hw' =>
      ((hS.chart.holomorphic.contDiffAt (Metric.isOpen_ball.mem_nhds hw')).differentiableAt
        (by simp)).restrictScalars ℝ
    have h1 := (convex_ball (0 : CSpace d) P.ϱ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      hdiff (C := C₁) (fun w hw' => by
        have h2 := hS.chart.bound_L 1 w (by simpa using hw')
        rw [norm_iteratedFDeriv_one] at h2
        exact h2.trans (le_max_left _ _)) h0ball hWball
    simpa [hL0] using h1
  have hq : ‖S.qVar x‖ ≤ 1 / 20 := by
    have h1 : ‖passiveVar S.L x‖ ≤ c₀ * (1 + C₁ * √d) * S.b := by
      calc ‖passiveVar S.L x‖ ≤ ‖auxPart x (Fin.last d).succ‖ + ‖tauOf x * S.L (slopeVar x)‖ :=
            norm_sub_le _ _
        _ ≤ c₀ * S.b + axisDist z * (C₁ * (√d * (c₀ * (S.b / axisDist z)))) := by
            rw [haux, norm_mul, hτ]
            have h2 := hLW.trans (mul_le_mul_of_nonneg_left hWle hC₁0)
            have h3 := hY (Fin.last d)
            gcongr
        _ = c₀ * (1 + C₁ * √d) * S.b := by field_simp
    rw [qVar, norm_div, Complex.norm_real, Real.norm_of_nonneg hb0.le, div_le_iff₀ hb0]
    exact h1.trans (mul_le_mul_of_nonneg_right hc2 hb0.le)
  have h1 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 ≤ 1 / 4 := by
    rw [hS.w₀_eq, div_le_iff₀ (by positivity)]
    calc ‖slopeVar x‖ ^ 2 ≤ (P.w₀ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW1 2
      _ = 1 / 4 * P.w₀ ^ 2 := by ring
  have h2 : ‖S.qVar x‖ ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [wall]
  linarith

end Setup

end ReverseSquareKnapp
