-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction

/-! # The number of separated directions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- A family of unit vectors in `ℝⁿ` separated by `c √h` has at most `O(h^{-n})` members. -/
theorem exists_card_mul_pow_le {n : ℕ} {K : Set (Space n)} (hK : ∀ θ ∈ K, ‖θ‖ = 1) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n),
      IsSeparatedFamily K (c * √h) θ → (m : ℝ) * h ^ n ≤ C := by
  refine ⟨((1 + c / 2) / (c / 2)) ^ n, by positivity, fun h h0 h1 m θ hθ => ?_⟩
  set δ : ℝ := c * √h / 2 with hδ
  have hs0 : 0 < √h := Real.sqrt_pos.2 h0
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 h1.le
  have hδ0 : 0 < δ := by positivity
  have hdisj : Pairwise (Function.onFun Disjoint fun j => ball (θ j) δ) := by
    intro i j hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    refine le_trans (le_of_eq ?_) (hθ.separated i j hij)
    rw [hδ]; ring
  have hsub : (⋃ j, ball (θ j) δ) ⊆ ball 0 (1 + δ) := by
    refine iUnion_subset fun j => ball_subset_ball' ?_
    rw [dist_zero_right, hK _ (hθ.mem j)]
    linarith
  have hvol := measure_mono (μ := (volume : Measure (Space n))) hsub
  rw [measure_iUnion hdisj fun j => measurableSet_ball, tsum_fintype] at hvol
  simp_rw [Measure.addHaar_ball_of_pos (volume : Measure (Space n)) _ hδ0] at hvol
  rw [Measure.addHaar_ball_of_pos (volume : Measure (Space n)) _ (by positivity : 0 < 1 + δ),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    finrank_euclideanSpace_fin] at hvol
  have hv0 : volume (ball (0 : Space n) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hvt : volume (ball (0 : Space n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hv0 hvt).1 hvol
  have h3 : (m : ℝ≥0∞) = ENNReal.ofReal m := (ENNReal.ofReal_natCast m).symm
  rw [h3, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h4 : h ≤ √h := by
    nlinarith [Real.mul_self_sqrt h0.le]
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc (m : ℝ) * h ^ n * (c / 2) ^ n = m * (c / 2 * h) ^ n := by rw [mul_pow]; ring
    _ ≤ m * δ ^ n := by
        gcongr
        rw [hδ]
        nlinarith
    _ ≤ (1 + δ) ^ n := h2
    _ ≤ (1 + c / 2) ^ n := by
        gcongr
        rw [hδ]
        nlinarith

end ReverseSquareKnapp
