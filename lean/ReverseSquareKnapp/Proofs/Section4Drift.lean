-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace ReverseSquareKnapp.Proofs

/-! ### Section 4: Outward and Inward Drift Calculus & Lemma 4.1 -/

lemma outwardTimeWeight_hasDerivAt (T : ℝ) :
    HasDerivAt outwardTimeWeight
      (-(Real.pi / 2) * Real.cos (Real.pi * T / 4) * Real.sin (Real.pi * T / 4)) T := by
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / 4) (Real.pi / 4) T := by
    have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi T := by
      simpa using (hasDerivAt_id T).const_mul Real.pi
    simpa using hmul.div_const (4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t / 4))
      (-Real.sin (Real.pi * T / 4) * (Real.pi / 4)) T := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * T / 4)).comp T h1
  have h3 : HasDerivAt (fun t : ℝ => (Real.cos (Real.pi * t / 4)) ^ 2)
      (2 * (Real.cos (Real.pi * T / 4)) ^ (2 - 1) *
        (-Real.sin (Real.pi * T / 4) * (Real.pi / 4))) T :=
    h2.pow 2
  have hcoef :
      2 * (Real.cos (Real.pi * T / 4)) ^ (2 - 1) *
        (-Real.sin (Real.pi * T / 4) * (Real.pi / 4)) =
      -(Real.pi / 2) * Real.cos (Real.pi * T / 4) * Real.sin (Real.pi * T / 4) := by
    norm_num; ring
  rw [hcoef] at h3
  exact h3

lemma outwardTimeWeight_deriv_eq (T : ℝ) :
    deriv outwardTimeWeight T =
      -(Real.pi / 2) * Real.cos (Real.pi * T / 4) * Real.sin (Real.pi * T / 4) :=
  (outwardTimeWeight_hasDerivAt T).deriv

lemma outwardTimeWeight_second_deriv (T : ℝ) :
    deriv (deriv outwardTimeWeight) T = (Real.pi ^ 2 / 8) * (1 - 2 * outwardTimeWeight T) := by
  have hfun : deriv outwardTimeWeight =
      fun t : ℝ => -(Real.pi / 2) * (Real.cos (Real.pi * t / 4) * Real.sin (Real.pi * t / 4)) := by
    ext t
    rw [outwardTimeWeight_deriv_eq t]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / 4) (Real.pi / 4) T := by
    simpa using ((hasDerivAt_id T).const_mul Real.pi).div_const (4 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t / 4))
      (-Real.sin (Real.pi * T / 4) * (Real.pi / 4)) T := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * T / 4)).comp T h1
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t / 4))
      (Real.cos (Real.pi * T / 4) * (Real.pi / 4)) T := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * T / 4)).comp T h1
  have hprod : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t / 4) * Real.sin (Real.pi * t / 4))
      ((-Real.sin (Real.pi * T / 4) * (Real.pi / 4)) * Real.sin (Real.pi * T / 4) +
        Real.cos (Real.pi * T / 4) * (Real.cos (Real.pi * T / 4) * (Real.pi / 4))) T :=
    hcos.mul hsin
  have hfull := hprod.const_mul (-(Real.pi / 2))
  rw [hfull.deriv]
  unfold outwardTimeWeight
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * T / 4)
  nlinarith

lemma outwardTimeWeight_deriv_bound (T : ℝ) :
    |deriv outwardTimeWeight T| ≤ (Real.pi / 2) * Real.sqrt (outwardTimeWeight T) := by
  rw [outwardTimeWeight_deriv_eq]
  unfold outwardTimeWeight
  rw [Real.sqrt_sq_eq_abs]
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hsin : |Real.sin (Real.pi * T / 4)| ≤ 1 := Real.abs_sin_le_one _
  calc |-(Real.pi / 2) * Real.cos (Real.pi * T / 4) * Real.sin (Real.pi * T / 4)|
      = (Real.pi / 2) * |Real.cos (Real.pi * T / 4)| * |Real.sin (Real.pi * T / 4)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi]
    _ ≤ (Real.pi / 2) * |Real.cos (Real.pi * T / 4)| * 1 := by
          apply mul_le_mul_of_nonneg_left hsin
          exact mul_nonneg hpi (abs_nonneg _)
    _ = (Real.pi / 2) * |Real.cos (Real.pi * T / 4)| := mul_one _

lemma outward_pointwise_ineq (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) :
    ∃ sStar ζStar cα : ℝ, 0 < sStar ∧ sStar < 1 / 4 ∧ 0 < ζStar ∧ 0 < cα ∧
      ∀ b s T ζ : ℝ, 0 < b → b < sStar / 4 → 3 * b / 2 < s → s < sStar →
        |T| ≤ 2 → 0 ≤ ζ → ζ ≤ ζStar →
        cα * s ^ (α - 2) * outwardTimeWeight T ≤
          α ^ 2 * s ^ (α - 2) * outwardTimeWeight T
          + (Real.pi ^ 2 / 8) * outwardRadialFactor α b s * (1 - 2 * outwardTimeWeight T)
          - ζ * ((1 + α) * s ^ (α - 2) * outwardTimeWeight T
            + (Real.pi / 2) * (outwardRadialFactor α b s + s ^ (α - 2) * outwardTimeWeight T)) := by
  let sStar : ℝ := min (1 / 8) (α / Real.pi)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsStar0 : 0 < sStar := lt_min (by norm_num) (div_pos hα0 hpi_pos)
  have hsStar1 : sStar < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ζStar : ℝ := min (α ^ 2 / (4 * (1 + α + Real.pi / 2))) (Real.pi / 4)
  have hζStar0 : 0 < ζStar :=
    lt_min (div_pos (sq_pos_of_pos hα0) (by positivity)) (by positivity)
  refine ⟨sStar, ζStar, α ^ 2 / 2, hsStar0, hsStar1, hζStar0, by positivity, ?_⟩
  intro b s T ζ hb0 _ hbs hss _ hζ0 hζle
  have hs0 : 0 < s := lt_trans (by linarith) hbs
  have hw0 : 0 ≤ outwardTimeWeight T := sq_nonneg _
  have hg0 : 0 ≤ outwardRadialFactor α b s := by
    unfold outwardRadialFactor
    have : (3 * b / 2) ^ α ≤ s ^ α := Real.rpow_le_rpow (by linarith) hbs.le hα0.le
    linarith
  have hg_ub : outwardRadialFactor α b s ≤ s ^ α := by
    unfold outwardRadialFactor
    have : 0 ≤ (3 * b / 2) ^ α := Real.rpow_nonneg (by linarith) α
    linarith
  have hs_split : s ^ α = s ^ 2 * s ^ (α - 2) := by
    have : s ^ (2 : ℝ) * s ^ (α - 2) = s ^ α := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    rw [Real.rpow_two] at this
    exact this.symm
  have hs_sq_le : s ^ 2 ≤ α ^ 2 / Real.pi ^ 2 := by
    have hs_le : s ≤ α / Real.pi := le_trans hss.le (min_le_right _ _)
    calc s ^ 2 ≤ (α / Real.pi) ^ 2 := sq_le_sq' (by linarith [div_pos hα0 hpi_pos]) hs_le
      _ = α ^ 2 / Real.pi ^ 2 := div_pow α Real.pi 2
  have hg_w_bound :
      (Real.pi ^ 2 / 4) * outwardRadialFactor α b s * outwardTimeWeight T ≤
        (α ^ 2 / 4) * s ^ (α - 2) * outwardTimeWeight T := by
    have h1 : (Real.pi ^ 2 / 4) * outwardRadialFactor α b s ≤ (α ^ 2 / 4) * s ^ (α - 2) := by
      calc (Real.pi ^ 2 / 4) * outwardRadialFactor α b s
          ≤ (Real.pi ^ 2 / 4) * s ^ α := mul_le_mul_of_nonneg_left hg_ub (by positivity)
        _ = (Real.pi ^ 2 / 4) * (s ^ 2 * s ^ (α - 2)) := by rw [hs_split]
        _ ≤ (Real.pi ^ 2 / 4) * ((α ^ 2 / Real.pi ^ 2) * s ^ (α - 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hs_sq_le (Real.rpow_pos_of_pos hs0 _).le
        _ = (α ^ 2 / 4) * s ^ (α - 2) := by field_simp [hpi_pos.ne']
    exact mul_le_mul_of_nonneg_right h1 hw0
  have hζ_g : ζ * (Real.pi / 2) * outwardRadialFactor α b s ≤
      (Real.pi ^ 2 / 8) * outwardRadialFactor α b s := by
    have hζ1 : ζ ≤ Real.pi / 4 := le_trans hζle (min_le_right _ _)
    have h1 : ζ * (Real.pi / 2) ≤ Real.pi ^ 2 / 8 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hg0
  have hζ_w : ζ * (1 + α + Real.pi / 2) * s ^ (α - 2) * outwardTimeWeight T ≤
      (α ^ 2 / 4) * s ^ (α - 2) * outwardTimeWeight T := by
    have hζ2 : ζ ≤ α ^ 2 / (4 * (1 + α + Real.pi / 2)) := le_trans hζle (min_le_left _ _)
    have hdenom : 0 < 1 + α + Real.pi / 2 := by positivity
    have h1 : ζ * (1 + α + Real.pi / 2) ≤ α ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hζ2 hdenom.le
      have hsimp : α ^ 2 / (4 * (1 + α + Real.pi / 2)) * (1 + α + Real.pi / 2) = α ^ 2 / 4 := by
        field_simp [hdenom.ne']
      linarith
    have hsw : 0 ≤ s ^ (α - 2) * outwardTimeWeight T :=
      mul_nonneg (Real.rpow_pos_of_pos hs0 _).le hw0
    nlinarith
  linarith

lemma inward_pointwise_ineq (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) :
    ∃ C ζStar cα : ℝ, 4 < C ∧ 0 < ζStar ∧ 0 < cα ∧
      (∀ t m r ζ : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ m → m ≤ 1 / 2 → 0 ≤ r → r ≤ 1 →
        0 ≤ ζ → ζ ≤ ζStar →
        cα * (t ^ 2 + r ^ 2) ≤
          inwardLaplacianCoeff α (1 + 8 * α) t m r
          - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r) ∧
      (∀ t m r ζ : ℝ, 1 / 2 < t ^ 2 → t ≤ 1 → 1 / 2 < m → m ≤ 1 →
        0 ≤ r → r ≤ (2 : ℝ) ^ (1 / α) * (3 / 2) / C → 0 ≤ ζ → ζ ≤ ζStar →
        cα * (t ^ 2 + r ^ 2) ≤
          inwardLaplacianCoeff α (1 + 8 * α) t m r
          - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r) := by
  let l : ℝ := 1 + 8 * α
  have hl_pos : 0 < l := by dsimp [l]; linarith
  let B0 : ℝ := 1 + α + 3 * l / 2
  have hB0_pos : 0 < B0 := by dsimp [B0, l]; linarith
  let ζStar : ℝ := α ^ 2 / (8 * B0)
  have hζStar0 : 0 < ζStar := div_pos (sq_pos_of_pos hα0) (by positivity)
  let K : ℝ := (2 : ℝ) ^ (1 / α) * (3 / 2)
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  let C : ℝ := max 5 (K * (16 * l / α + 4))
  have hC4 : 4 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, ζStar, α ^ 2 / 4, hC4, hζStar0, by positivity, ?_, ?_⟩
  · -- Case 1: m ≤ 1/2
    intro t m r ζ _ _ _ hm _ _ hζ0 hζle
    unfold inwardLaplacianCoeff inwardDriftBoundCoeff
    have hrem : 0 ≤ l * (l + 1 + 2 * α) * r ^ 2 * (1 - t) ^ 2 := by positivity
    have hdrift : (1 + α) * t ^ 2 + 3 * l * r * t ≤ B0 * (t ^ 2 + r ^ 2) := by
      dsimp [B0]
      nlinarith [sq_nonneg (t - r)]
    have hζ_bound : ζ * ((1 + α) * t ^ 2 + 3 * l * r * t) ≤ (α ^ 2 / 8) * (t ^ 2 + r ^ 2) := by
      calc ζ * ((1 + α) * t ^ 2 + 3 * l * r * t)
          ≤ ζ * (B0 * (t ^ 2 + r ^ 2)) := mul_le_mul_of_nonneg_left hdrift hζ0
        _ = (ζ * B0) * (t ^ 2 + r ^ 2) := by ring
        _ ≤ (α ^ 2 / 8) * (t ^ 2 + r ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := mul_le_mul_of_nonneg_right hζle hB0_pos.le
            have hsimp : α ^ 2 / (8 * B0) * B0 = α ^ 2 / 8 := by field_simp [hB0_pos.ne']
            dsimp [ζStar] at this
            linarith
    have h2l : α ^ 2 ≤ l * α * (6 - 8 * m) := by
      dsimp [l]
      nlinarith
    have hlap : α ^ 2 * (t ^ 2 + r ^ 2) ≤
        α ^ 2 * t ^ 2 + l * α * r ^ 2 * (6 - 8 * m) + l * (l + 1 + 2 * α) * r ^ 2 * (1 - t) ^ 2 := by
      have : α ^ 2 * r ^ 2 ≤ l * α * r ^ 2 * (6 - 8 * m) := by
        have := mul_le_mul_of_nonneg_right h2l (sq_nonneg r)
        linarith
      linarith
    have htr : 0 ≤ α ^ 2 * (t ^ 2 + r ^ 2) := by positivity
    linarith
  · -- Case 2: m > 1/2, t^2 > 1/2, r ≤ K / C
    intro t m r ζ ht2 _ _ hm1 hr0 hrle hζ0 hζle
    unfold inwardLaplacianCoeff inwardDriftBoundCoeff
    have hrem : 0 ≤ l * (l + 1 + 2 * α) * r ^ 2 * (1 - t) ^ 2 := by positivity
    have hdrift : (1 + α) * t ^ 2 + 3 * l * r * t ≤ B0 * (t ^ 2 + r ^ 2) := by
      dsimp [B0]
      nlinarith [sq_nonneg (t - r)]
    have hζ_bound : ζ * ((1 + α) * t ^ 2 + 3 * l * r * t) ≤ (α ^ 2 / 8) * (t ^ 2 + r ^ 2) := by
      calc ζ * ((1 + α) * t ^ 2 + 3 * l * r * t)
          ≤ ζ * (B0 * (t ^ 2 + r ^ 2)) := mul_le_mul_of_nonneg_left hdrift hζ0
        _ = (ζ * B0) * (t ^ 2 + r ^ 2) := by ring
        _ ≤ (α ^ 2 / 8) * (t ^ 2 + r ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := mul_le_mul_of_nonneg_right hζle hB0_pos.le
            have hsimp : α ^ 2 / (8 * B0) * B0 = α ^ 2 / 8 := by field_simp [hB0_pos.ne']
            dsimp [ζStar] at this
            linarith
    have hr_small : r ≤ 1 / (16 * l / α + 4) := by
      have hC_ge : K * (16 * l / α + 4) ≤ C := le_max_right _ _
      have hdenom : 0 < 16 * l / α + 4 := by positivity
      calc r ≤ K / C := hrle
        _ ≤ K / (K * (16 * l / α + 4)) :=
            div_le_div_of_nonneg_left hK_pos.le (mul_pos hK_pos hdenom) hC_ge
        _ = 1 / (16 * l / α + 4) := by field_simp [hK_pos.ne', hdenom.ne']
    have hr_lt_half : r ≤ 1 / 4 := by
      have h1 : (4 : ℝ) ≤ 16 * l / α + 4 := by
        have : 0 ≤ 16 * l / α := by positivity
        linarith
      calc r ≤ 1 / (16 * l / α + 4) := hr_small
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h1
    have hr_sq_le_half : r ^ 2 ≤ 1 / 16 := by nlinarith
    have hr_sq_le_t2 : r ^ 2 ≤ t ^ 2 := by linarith
    have hr_le_alpha : r ≤ α / (16 * l) := by
      have h1 : 16 * l / α ≤ 16 * l / α + 4 := by linarith
      calc r ≤ 1 / (16 * l / α + 4) := hr_small
        _ ≤ 1 / (16 * l / α) := one_div_le_one_div_of_le (by positivity) h1
        _ = α / (16 * l) := by field_simp [hα0.ne', hl_pos.ne']
    have hr_sq_small : 2 * l * α * r ^ 2 ≤ α ^ 2 / 8 := by
      have h1 : r ^ 2 ≤ (α / (16 * l)) * (1 / 4) := by
        calc r ^ 2 = r * r := sq r
          _ ≤ (α / (16 * l)) * (1 / 4) := mul_le_mul hr_le_alpha hr_lt_half hr0 (by positivity)
      have h2 : 2 * l * α * ((α / (16 * l)) * (1 / 4)) = α ^ 2 / 32 := by
        field_simp [hl_pos.ne']; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * l * α)
      have hαsq : 0 ≤ α ^ 2 := sq_nonneg α
      linarith
    have hm_term : -(2 * l * α * r ^ 2) ≤ l * α * r ^ 2 * (6 - 8 * m) := by
      have h68 : -2 ≤ 6 - 8 * m := by linarith
      have hprod := mul_le_mul_of_nonneg_left h68 (by positivity : 0 ≤ l * α * r ^ 2)
      linarith
    have hα_t2_ge : α ^ 2 / 8 ≤ (α ^ 2 / 4) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left ht2.le (by positivity : 0 ≤ α ^ 2 / 4)
      linarith
    have hα_tr : (3 * α ^ 2 / 8) * (t ^ 2 + r ^ 2) ≤ (3 * α ^ 2 / 4) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr_sq_le_t2 (by positivity : 0 ≤ 3 * α ^ 2 / 8)
      linarith
    have hlap : (3 * α ^ 2 / 8) * (t ^ 2 + r ^ 2) ≤
        α ^ 2 * t ^ 2 + l * α * r ^ 2 * (6 - 8 * m) + l * (l + 1 + 2 * α) * r ^ 2 * (1 - t) ^ 2 := by
      linarith
    linarith

lemma inward_exponent_bound (α b : ℝ) (hα0 : 0 < α) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    1 + α - (1 + 8 * α) = -7 * α ∧ b ^ (-7 * α) ≤ b ^ (-8 * α) := by
  refine ⟨by ring, ?_⟩
  exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by linarith)

theorem section4_drift_laplacian_cores :
    (∀ T : ℝ,
      deriv (deriv outwardTimeWeight) T = (Real.pi ^ 2 / 8) * (1 - 2 * outwardTimeWeight T) ∧
      |deriv outwardTimeWeight T| ≤ (Real.pi / 2) * Real.sqrt (outwardTimeWeight T)) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 16 →
      ∃ sStar ζStar cα : ℝ, 0 < sStar ∧ sStar < 1 / 4 ∧ 0 < ζStar ∧ 0 < cα ∧
        ∀ b s T ζ : ℝ, 0 < b → b < sStar / 4 → 3 * b / 2 < s → s < sStar →
          |T| ≤ 2 → 0 ≤ ζ → ζ ≤ ζStar →
          cα * s ^ (α - 2) * outwardTimeWeight T ≤
            α ^ 2 * s ^ (α - 2) * outwardTimeWeight T
            + (Real.pi ^ 2 / 8) * outwardRadialFactor α b s * (1 - 2 * outwardTimeWeight T)
            - ζ * ((1 + α) * s ^ (α - 2) * outwardTimeWeight T
              + (Real.pi / 2) * (outwardRadialFactor α b s + s ^ (α - 2) * outwardTimeWeight T))) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 16 →
      ∃ C ζStar cα : ℝ, 4 < C ∧ 0 < ζStar ∧ 0 < cα ∧
        (∀ t m r ζ : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ m → m ≤ 1 / 2 → 0 ≤ r → r ≤ 1 →
          0 ≤ ζ → ζ ≤ ζStar →
          cα * (t ^ 2 + r ^ 2) ≤
            inwardLaplacianCoeff α (1 + 8 * α) t m r
            - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r) ∧
        (∀ t m r ζ : ℝ, 1 / 2 < t ^ 2 → t ≤ 1 → 1 / 2 < m → m ≤ 1 →
          0 ≤ r → r ≤ (2 : ℝ) ^ (1 / α) * (3 / 2) / C → 0 ≤ ζ → ζ ≤ ζStar →
          cα * (t ^ 2 + r ^ 2) ≤
            inwardLaplacianCoeff α (1 + 8 * α) t m r
            - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r)) ∧
    (∀ α b : ℝ, 0 < α → 0 < b → b ≤ 1 →
      1 + α - (1 + 8 * α) = -7 * α ∧ b ^ (-7 * α) ≤ b ^ (-8 * α)) :=
  ⟨fun T => ⟨outwardTimeWeight_second_deriv T, outwardTimeWeight_deriv_bound T⟩,
    outward_pointwise_ineq, inward_pointwise_ineq, inward_exponent_bound⟩

theorem lem_drift_outward (D : AnnulusDriftSystem)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) :
    ∃ sStar ζStar C_out b₀ : ℝ,
      0 < sStar ∧ sStar < 1 / 4 ∧ 0 < ζStar ∧ 0 < C_out ∧ 0 < b₀ ∧
      ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → D.WeakDrift b ζ F →
        b ^ (-2 : ℝ) * D.obsIntegral b F ≤ C_out * b ^ (-α) * D.bandIntegral sStar F := by
  obtain ⟨sStar, ζStar, cα, hs0, hs1, hζ0, hc0, hpt⟩ := outward_pointwise_ineq α hα0 hα1
  obtain ⟨C_out, b₀, hCout, hb₀, hout⟩ :=
    D.h_outward_test α sStar ζStar cα hα0 hα1 hs0 hs1 hζ0 hc0 hpt
  exact ⟨sStar, ζStar, C_out, b₀, hs0, hs1, hζ0, hCout, hb₀, hout⟩

theorem lem_drift_inward (D : AnnulusDriftSystem)
    (α sStar : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) (hs0 : 0 < sStar) (hs1 : sStar < 1 / 4) :
    ∃ C ζStar C_in b₀ : ℝ,
      4 < C ∧ 0 < ζStar ∧ 0 < C_in ∧ 0 < b₀ ∧
      ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → D.WeakDrift b ζ F →
        D.bandIntegral sStar F ≤ C_in * b ^ (-8 * α) * D.initSup b C F := by
  obtain ⟨C, ζStar, cα, hC4, hζ0, hc0, hcase1, hcase2⟩ := inward_pointwise_ineq α hα0 hα1
  obtain ⟨C_in, b₀, hCin, hb₀, hin⟩ :=
    D.h_inward_test α sStar C ζStar cα hα0 hα1 hs0 hs1 hC4 hζ0 hc0 hcase1 hcase2
  refine ⟨C, ζStar, C_in, min b₀ 1, hC4, hζ0, hCin, lt_min hb₀ zero_lt_one, ?_⟩
  intro b ζ F hb0 hble hζ_nn hζ_le hwd
  have hble0 : b ≤ b₀ := le_trans hble (min_le_left _ _)
  have hble1 : b ≤ 1 := le_trans hble (min_le_right _ _)
  have h1 := hin b ζ F hb0 hble0 hζ_nn hζ_le hwd
  have hexp := inward_exponent_bound α b hα0 hb0 hble1
  rw [hexp.1] at h1
  calc D.bandIntegral sStar F
      ≤ C_in * b ^ (-7 * α) * D.initSup b C F := h1
    _ ≤ C_in * b ^ (-8 * α) * D.initSup b C F :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp.2 hCin.le)
          (D.h_sup_nonneg b C F)

end ReverseSquareKnapp.Proofs
