-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Exponents on the finite scaling line, and dyadic shells of the half line -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MeasureTheory

namespace IsKnappPair

variable {n : ℕ} {q a : ℝ}

theorem two_lt_coneUpper (h : IsKnappPair n q a) (hn : 2 ≤ n) : 2 < q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine lt_trans ?_ h.critical_lt
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem critical_mul (h : IsKnappPair n q a) (hn : 2 ≤ n) : 2 * (n : ℝ) < ((n : ℝ) - 1) * q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).1 h.critical_lt
  linarith

/-- The value of `1/a` in terms of `1/q`: `d (1 - 1/a) = (d + 2)/q`. -/
theorem line_mul (h : IsKnappPair n q a) (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * (1 - 1 / a) = ((n : ℝ) + 1) * (1 / q) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := h.two_lt_coneUpper hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [h.line]
  field_simp
  ring

theorem inv_q_lt_inv_a (h : IsKnappPair n q a) (hn : 2 ≤ n) : 1 / q < 1 / a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := h.two_lt_coneUpper hn
  have h1 := h.critical_mul hn
  have h2 := h.line_mul hn
  have h3 : 2 * (n : ℝ) * (1 / q) < (n : ℝ) - 1 := by
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    exact h1
  nlinarith

theorem pos (h : IsKnappPair n q a) (hn : 2 ≤ n) : 0 < a := by
  have hq := h.two_lt_coneUpper hn
  have : 0 < 1 / a := lt_trans (by positivity) (h.inv_q_lt_inv_a hn)
  exact one_div_pos.1 this

theorem lt_coneUpper (h : IsKnappPair n q a) (hn : 2 ≤ n) : a < q := by
  have hq := h.two_lt_coneUpper hn
  exact (one_div_lt_one_div (by linarith) (h.pos hn)).1 (h.inv_q_lt_inv_a hn)

/-- `1/a < 1/q'`. -/
theorem inv_a_lt (h : IsKnappPair n q a) (hn : 2 ≤ n) : 1 / a < 1 - 1 / q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := h.two_lt_coneUpper hn
  have h2 := h.line_mul hn
  have h3 : 0 < 1 / q := by positivity
  nlinarith

theorem one_lt_coneUpper (h : IsKnappPair n q a) (hn : 2 ≤ n) : 1 < a := by
  have hq := h.two_lt_coneUpper hn
  have h3 : 0 < 1 / q := by positivity
  have h4 : 1 / a < 1 := by linarith [h.inv_a_lt hn]
  rwa [div_lt_one (h.pos hn)] at h4

/-- The power of `r` on the shells: `n - 2 - n/q = (n - 2)/a - (1/q' - 1/a)`. -/
theorem power_eq (h : IsKnappPair n q a) (hn : 2 ≤ n) :
    ((n : ℝ) - 2) - n * (1 / q) = ((n : ℝ) - 2) * (1 / a) - (1 - 1 / q - 1 / a) := by
  linarith [h.line_mul hn]

/-- There is an exponent `Q₀ < q` with `2 < Q₀` and `1/a < 1/Q₀'`. -/
theorem exists_lower (h : IsKnappPair n q a) (hn : 2 ≤ n) :
    ∃ Q : ℝ, 2 < Q ∧ Q < q ∧ 1 / a < 1 - 1 / Q := by
  have hq := h.two_lt_coneUpper hn
  have h1 := h.inv_a_lt hn
  have h2 : 1 / a < 1 := by linarith [show 0 < 1 / q by positivity]
  have h3 : 1 / (1 - 1 / a) < q := by
    rw [one_div_lt (by linarith) (by linarith)]
    linarith
  obtain ⟨Q, hQ, hQq⟩ := exists_between (max_lt hq h3)
  refine ⟨Q, (le_max_left _ _).trans_lt hQ, hQq, ?_⟩
  have h4 : 1 / (1 - 1 / a) < Q := (le_max_right _ _).trans_lt hQ
  rw [one_div_lt (by linarith) (by linarith [(le_max_left _ _).trans_lt hQ])] at h4
  linarith

end IsKnappPair

/-! ### Dyadic shells -/

/-- The dyadic interval `[2^k, 2^{k+1})`. -/
def dyadicShell (k : ℤ) : Set ℝ := Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))

theorem measurableSet_dyadicShell (k : ℤ) : MeasurableSet (dyadicShell k) := measurableSet_Ico

theorem iUnion_dyadicShell : ⋃ k, dyadicShell k = Ioi (0 : ℝ) := by
  ext r
  simp only [mem_iUnion, mem_Ioi, dyadicShell]
  constructor
  · rintro ⟨k, hk⟩
    exact lt_of_lt_of_le (by positivity) hk.1
  · intro hr
    exact exists_mem_Ico_zpow hr one_lt_two

theorem pairwise_disjoint_dyadicShell :
    Pairwise (Function.onFun Disjoint dyadicShell) := by
  intro j k hjk
  have key : ∀ {j k : ℤ}, j < k → Disjoint (dyadicShell j) (dyadicShell k) := fun {j k} h => by
    refine Set.disjoint_left.2 fun r hj hk => ?_
    have h1 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by lia)
    exact absurd (hj.2.trans_le h1) (not_lt.2 hk.1)
  rcases hjk.lt_or_gt with h | h
  · exact key h
  · exact (key h).symm

theorem dyadicShell_subset (k : ℤ) : dyadicShell k ⊆ Ioi (0 : ℝ) := by
  rw [← iUnion_dyadicShell]
  exact subset_iUnion _ k

theorem volume_dyadicShell (k : ℤ) :
    volume (dyadicShell k) = ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ)) := by
  rw [dyadicShell, Real.volume_Ico, zpow_add_one₀ two_ne_zero, Real.rpow_intCast]
  congr 1
  ring

end ReverseSquareKnapp
