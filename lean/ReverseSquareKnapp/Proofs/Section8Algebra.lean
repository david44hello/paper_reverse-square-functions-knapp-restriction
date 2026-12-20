-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

namespace ReverseSquareKnapp.Proofs

open ReverseSquareKnapp

/-- Basic positivity and range facts for the critical exponent `p_c = 2n / (n - 1)` when `n ≥ 2`. -/
lemma criticalExp_gt_two (n : ℕ) (hn : 2 ≤ n) : (2 : ℝ) < criticalExp n := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold criticalExp
  rw [lt_div_iff₀ hd]
  linarith

/-- Cast identity `(transverseDim n : ℝ) = (n : ℝ) - 1` for `n ≥ 2`. -/
lemma transverseDim_cast (n : ℕ) (hn : 2 ≤ n) :
    (transverseDim n : ℝ) = (n : ℝ) - 1 := by
  have h1 : 1 ≤ n := by omega
  unfold transverseDim
  rw [Nat.cast_sub h1, Nat.cast_one]

/-- Reciprocal input exponent `1 / a` lies strictly in `(0, 1)` on the finite Knapp line `q > p_c`. -/
lemma knappInputInv_mem_Ioo (n : ℕ) (hn : 2 ≤ n) (q : ℝ) (hq : criticalExp n < q) :
    0 < knappInputInv n q ∧ knappInputInv n q < 1 := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hq2 : (2 : ℝ) < q := lt_trans (criticalExp_gt_two n hn) hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hden : (0 : ℝ) < ((n : ℝ) - 1) * q := mul_pos hd hq0
  have hnq : 2 * (n : ℝ) < ((n : ℝ) - 1) * q := by
    unfold criticalExp at hq
    have h1 := (div_lt_iff₀ hd).mp hq
    linarith
  unfold knappInputInv
  constructor
  · have hlt : ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) < 1 := by
      rw [div_lt_one hden]
      linarith
    linarith
  · have hpos : 0 < ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) := by
      exact div_pos (by linarith) hden
    linarith

/-- Explicit formula for the Hölder conjugate `a' = (n - 1) q / (n + 1)` on the Knapp line. -/
lemma holderConj_knappInputExp (n : ℕ) (hn : 2 ≤ n) (q : ℝ) (hq : criticalExp n < q) :
    holderConj (knappInputExp n q) = ((n : ℝ) - 1) * q / ((n : ℝ) + 1) := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hq0 : (0 : ℝ) < q := lt_trans (by norm_num) (lt_trans (criticalExp_gt_two n hn) hq)
  have hinv := knappInputInv_mem_Ioo n hn q hq
  have hinv_ne : knappInputInv n q ≠ 0 := ne_of_gt hinv.1
  have h1sub : 1 - knappInputInv n q = ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) := by
    unfold knappInputInv
    ring
  have h1sub_ne : 1 - knappInputInv n q ≠ 0 := by linarith [hinv.2]
  have h_a_sub_ne : (knappInputInv n q)⁻¹ - 1 ≠ 0 := by
    have : 1 < (knappInputInv n q)⁻¹ := (one_lt_inv₀ hinv.1).2 hinv.2
    linarith
  unfold holderConj knappInputExp
  have hstep : (knappInputInv n q)⁻¹ / ((knappInputInv n q)⁻¹ - 1) =
      (1 - knappInputInv n q)⁻¹ := by
    field_simp [hinv_ne, h_a_sub_ne, h1sub_ne]
  rw [hstep, h1sub, inv_div]

/-- `dyadicTheta q > 1` whenever `q > 2`. -/
lemma dyadicTheta_gt_one (q : ℝ) (hq : 2 < q) : 1 < dyadicTheta q := by
  unfold dyadicTheta holderConj
  have hq2 : 1 < q / 2 := by linarith
  have hden : 0 < q / 2 - 1 := by linarith
  refine lt_min hq2 ?_
  rw [one_lt_div hden]
  linarith

/-- Section 8 unconditional algebra core: Knapp scaling identities (`1 < a < q`,
`q = (n+1) a' / (n-1)`, `d / a' = (d+2) / q`), Lemma 8.2 rescaling invariance and dyadic
lattice exponent decay, TVV bilinear excess `1 / (2 n (n - 1)) > 0`, `2 θ x_K(2/q) > 1`, and
Nicola slicing exponent identities `1/α = 1/q' - 1/a > 0` and `n - 2 - n/q = (n-2)/a - 1/α`. -/
theorem section8_knapp_and_tvv_algebra (n : ℕ) (hn : 2 ≤ n) (q : ℝ) (hq : criticalExp n < q) :
    1 < knappInputExp n q ∧
    knappInputExp n q < q ∧
    q = ((n : ℝ) + 1) * holderConj (knappInputExp n q) / ((n : ℝ) - 1) ∧
    (transverseDim n : ℝ) / holderConj (knappInputExp n q) = ((transverseDim n : ℝ) + 2) / q ∧
    (-(transverseDim n : ℝ) + ((transverseDim n : ℝ) + 2) / criticalExp n
      + (transverseDim n : ℝ) / criticalExp n = 0) ∧
    (∃ γ : ℝ, 0 < γ ∧ -1 + holderConj q * (1 / holderConj (criticalExp n) + γ) < 0) ∧
    (tvvPoint n).1 - knappLineX n (tvvPoint n).2 = 1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) ∧
    1 < 2 * dyadicTheta q * knappLineX n (2 / q) ∧
    0 < 1 / holderConj q - 1 / knappInputExp n q ∧
    ((n : ℝ) - 2 - (n : ℝ) / q =
      ((n : ℝ) - 2) / knappInputExp n q - (1 / holderConj q - 1 / knappInputExp n q)) := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hd_ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hd_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
  have hp2 : (2 : ℝ) < criticalExp n := criticalExp_gt_two n hn
  have hq2 : (2 : ℝ) < q := lt_trans hp2 hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hinv := knappInputInv_mem_Ioo n hn q hq
  have hinv_ne : knappInputInv n q ≠ 0 := ne_of_gt hinv.1
  have ha_conj := holderConj_knappInputExp n hn q hq
  have hd_cast := transverseDim_cast n hn
  have hnq : 2 * (n : ℝ) < ((n : ℝ) - 1) * q := by
    unfold criticalExp at hq
    have h1 := (div_lt_iff₀ hd_pos).mp hq
    linarith
  have hq_inv_lt : q⁻¹ < knappInputInv n q := by
    unfold knappInputInv
    have hden : 0 < ((n : ℝ) - 1) * q := mul_pos hd_pos hq0
    have hsum : q⁻¹ + ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) =
        (2 * (n : ℝ)) / (((n : ℝ) - 1) * q) := by
      field_simp [hd_ne, hq_ne]
      ring
    have hlt : (2 * (n : ℝ)) / (((n : ℝ) - 1) * q) < 1 := (div_lt_one hden).2 hnq
    linarith
  have ha_gt_one : 1 < knappInputExp n q := by
    unfold knappInputExp
    exact (one_lt_inv₀ hinv.1).2 hinv.2
  have ha_lt_q : knappInputExp n q < q := by
    unfold knappInputExp
    have h := (inv_lt_inv₀ hinv.1 (inv_pos.2 hq0)).2 hq_inv_lt
    rwa [inv_inv] at h
  have h_q_eq : q = ((n : ℝ) + 1) * holderConj (knappInputExp n q) / ((n : ℝ) - 1) := by
    rw [ha_conj]
    field_simp [hd_ne, hn1_ne]
  have h_da' : (transverseDim n : ℝ) / holderConj (knappInputExp n q) =
      ((transverseDim n : ℝ) + 2) / q := by
    rw [hd_cast, ha_conj]
    field_simp [hd_ne, hn1_ne, hq_ne]
    ring
  have h_rescale : -(transverseDim n : ℝ) + ((transverseDim n : ℝ) + 2) / criticalExp n +
      (transverseDim n : ℝ) / criticalExp n = 0 := by
    rw [hd_cast]
    unfold criticalExp
    field_simp [hd_ne, hn_ne]
    ring
  have h_dyadic_lat : ∃ γ : ℝ, 0 < γ ∧
      -1 + holderConj q * (1 / holderConj (criticalExp n) + γ) < 0 := by
    have hp_sub : 0 < criticalExp n - 1 := by linarith
    have hq_sub : 0 < q - 1 := by linarith
    have hconj_q_pos : 0 < holderConj q := by
      unfold holderConj
      exact div_pos hq0 hq_sub
    have hprod_lt : holderConj q * (1 / holderConj (criticalExp n)) < 1 := by
      unfold holderConj
      have hp0 : 0 < criticalExp n := by linarith
      have h1 : 1 / (criticalExp n / (criticalExp n - 1)) = (criticalExp n - 1) / criticalExp n := by
        field_simp [ne_of_gt hp0, ne_of_gt hp_sub]
      rw [h1]
      rw [div_mul_div_comm, div_lt_one (mul_pos hq_sub hp0)]
      nlinarith
    refine ⟨(1 - holderConj q * (1 / holderConj (criticalExp n))) / (2 * holderConj q), ?_, ?_⟩
    · exact div_pos (by linarith) (by linarith)
    · have hc_ne : holderConj q ≠ 0 := ne_of_gt hconj_q_pos
      have hcalc : -1 + holderConj q * (1 / holderConj (criticalExp n) +
          (1 - holderConj q * (1 / holderConj (criticalExp n))) / (2 * holderConj q)) =
          -(1 - holderConj q * (1 / holderConj (criticalExp n))) / 2 := by
        field_simp [hc_ne]
        ring
      rw [hcalc]
      linarith
  have h_tvv : (tvvPoint n).1 - knappLineX n (tvvPoint n).2 =
      1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
    unfold tvvPoint knappLineX
    dsimp only
    field_simp [hd_ne, hn_ne]
    ring
  have h_xK_eq : knappLineX n (2 / q) = knappInputInv n q := by
    unfold knappLineX knappInputInv
    field_simp [hd_ne, hq_ne]
  have h_2theta_xK : 1 < 2 * dyadicTheta q * knappLineX n (2 / q) := by
    rw [h_xK_eq]
    unfold dyadicTheta holderConj
    have h1 : 1 < 2 * (q / 2) * knappInputInv n q := by
      unfold knappInputInv
      have hcalc : 2 * (q / 2) * (1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q)) =
          (((n : ℝ) - 1) * q - ((n : ℝ) + 1)) / ((n : ℝ) - 1) := by
        field_simp [hd_ne, hq_ne]
      rw [hcalc, one_lt_div hd_pos]
      linarith
    have h2 : 1 < 2 * ((q / 2) / (q / 2 - 1)) * knappInputInv n q := by
      unfold knappInputInv
      have hq2sub : 0 < q - 2 := by linarith
      have hq2_half : q / 2 - 1 ≠ 0 := by linarith
      have hcalc : 2 * ((q / 2) / (q / 2 - 1)) * (1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q)) =
          (2 * ((n : ℝ) - 1) * q - 2 * ((n : ℝ) + 1)) / (((n : ℝ) - 1) * (q - 2)) := by
        field_simp [hd_ne, hq_ne, hq2_half, ne_of_gt hq2sub]
      rw [hcalc, one_lt_div (mul_pos hd_pos hq2sub)]
      nlinarith
    rcases le_total (q / 2) ((q / 2) / (q / 2 - 1)) with hle | hle
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right hle]; exact h2
  have h_alpha_eq : 1 / holderConj q - 1 / knappInputExp n q = 2 / (((n : ℝ) - 1) * q) := by
    have hq_sub : q - 1 ≠ 0 := by linarith
    unfold holderConj knappInputExp knappInputInv
    rw [div_inv_eq_mul, one_mul]
    field_simp [hd_ne, hq_ne, hq_sub]
    ring
  have h_alpha_pos : 0 < 1 / holderConj q - 1 / knappInputExp n q := by
    rw [h_alpha_eq]
    exact div_pos (by norm_num) (mul_pos hd_pos hq0)
  have h_nicola : (n : ℝ) - 2 - (n : ℝ) / q =
      ((n : ℝ) - 2) / knappInputExp n q - (1 / holderConj q - 1 / knappInputExp n q) := by
    rw [h_alpha_eq]
    unfold knappInputExp knappInputInv
    rw [div_inv_eq_mul]
    field_simp [hd_ne, hq_ne]
    ring
  exact ⟨ha_gt_one, ha_lt_q, h_q_eq, h_da', h_rescale, h_dyadic_lat,
    h_tvv, h_2theta_xK, h_alpha_pos, h_nicola⟩

/-- Helper: summability of the dyadic geometric series `∑_{k ≥ 0} (2^{-d k})^α` for `d ≥ 1` and `α > 0`. -/
private lemma summable_dyadic_rpow (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ (-(d : ℝ) * (k : ℝ))) ^ α) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h_eq : (fun k : ℕ => ((2 : ℝ) ^ (-(d : ℝ) * (k : ℝ))) ^ α) =
      (fun k : ℕ => ((2 : ℝ) ^ (-(d : ℝ) * α)) ^ k) := by
    funext k
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [h_eq]
  apply summable_geometric_of_lt_one
  · exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)

/-- Section 8.2 unconditional dyadic summation core: exact reformulation of `dyadicScaleBound`
in both scale regimes (`r^d ≥ m` and `r^d < m`) and summability of both resulting dyadic
geometric series whenever `x > x_K(2/q)` and `2 θ x_K(2/q) > 1`. -/
theorem section8_dyadic_geometric_summation (n : ℕ) (hn : 2 ≤ n)
    (q x m : ℝ) (hq : criticalExp n < q) (hx : knappLineX n (2 / q) < x) (hm : 0 < m) :
    (∀ r : ℝ, 0 < r → m ≤ r ^ transverseDim n →
      dyadicScaleBound (transverseDim n) x (knappLineX n (2 / q)) (dyadicTheta q) m r =
        m ^ (2 * knappLineX n (2 / q)) *
          (m / r ^ transverseDim n) ^ (2 * (x - knappLineX n (2 / q)))) ∧
    (∀ r : ℝ, 0 < r → r ^ transverseDim n ≤ m →
      dyadicScaleBound (transverseDim n) x (knappLineX n (2 / q)) (dyadicTheta q) m r =
        m ^ (2 * knappLineX n (2 / q)) *
          (r ^ transverseDim n / m) ^ (2 * knappLineX n (2 / q) - 1 / dyadicTheta q)) ∧
    Summable (fun k : ℕ =>
      ((2 : ℝ) ^ (-(transverseDim n : ℝ) * (k : ℝ))) ^ (2 * (x - knappLineX n (2 / q)))) ∧
    Summable (fun k : ℕ =>
      ((2 : ℝ) ^ (-(transverseDim n : ℝ) * (k : ℝ))) ^
        (2 * knappLineX n (2 / q) - 1 / dyadicTheta q)) := by
  set d := transverseDim n
  set xK := knappLineX n (2 / q)
  set θ := dyadicTheta q
  have hd1 : 1 ≤ d := by
    change 1 ≤ n - 1
    omega
  have hq2 : (2 : ℝ) < q := lt_trans (criticalExp_gt_two n hn) hq
  have hθ1 : 1 < θ := dyadicTheta_gt_one q hq2
  have hθ0 : 0 < θ := by linarith
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
  have h_alg := section8_knapp_and_tvv_algebra n hn q hq
  have h_2θxK : 1 < 2 * θ * xK := h_alg.2.2.2.2.2.2.2.1
  have h_alpha1 : 0 < 2 * (x - xK) := by linarith
  have h_alpha2 : 0 < 2 * xK - 1 / θ := by
    have hdiv : 1 / θ < 2 * xK := by
      rw [div_lt_iff₀ hθ0]
      linarith
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr hmr
    have hrd_pos : 0 < r ^ d := pow_pos hr d
    unfold dyadicScaleBound
    rw [min_eq_left hmr]
    have h_m_prod : m * m ^ (2 * θ * x - 1) = m ^ (2 * θ * x) := by
      calc m * m ^ (2 * θ * x - 1)
          = m ^ (1 : ℝ) * m ^ (2 * θ * x - 1) := by rw [Real.rpow_one]
        _ = m ^ (1 + (2 * θ * x - 1)) := by rw [← Real.rpow_add hm]
        _ = m ^ (2 * θ * x) := by congr 1; ring
    rw [h_m_prod, ← Real.rpow_mul (le_of_lt hm)]
    have hexp1 : 2 * θ * x * (1 / θ) = 2 * x := by
      field_simp [hθ_ne]
    rw [hexp1]
    have h_rd_pow : r ^ (2 * (d : ℝ) * (xK - x)) = (r ^ d) ^ (2 * (xK - x)) := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul (le_of_lt hr)]
      congr 1
      ring
    rw [h_rd_pow, Real.div_rpow (le_of_lt hm) (le_of_lt hrd_pos)]
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hrd_pos)]
    have h_neg : -(2 * (x - xK)) = 2 * (xK - x) := by ring
    rw [h_neg, ← mul_assoc, ← Real.rpow_add hm]
    have h_mexp : 2 * xK + 2 * (x - xK) = 2 * x := by ring
    rw [h_mexp, mul_comm]
  · intro r hr hrm
    have hrd_pos : 0 < r ^ d := pow_pos hr d
    unfold dyadicScaleBound
    rw [min_eq_right hrm]
    rw [Real.mul_rpow (le_of_lt hm) (le_of_lt (Real.rpow_pos_of_pos hrd_pos _))]
    rw [← Real.rpow_mul (le_of_lt hrd_pos)]
    have h_rd_pow : r ^ (2 * (d : ℝ) * (xK - x)) = (r ^ d) ^ (2 * (xK - x)) := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul (le_of_lt hr)]
      congr 1
      ring
    rw [h_rd_pow]
    have h_lhs : (r ^ d) ^ (2 * (xK - x)) * (m ^ (1 / θ) * (r ^ d) ^ ((2 * θ * x - 1) * (1 / θ))) =
        m ^ (1 / θ) * (r ^ d) ^ (2 * xK - 1 / θ) := by
      rw [mul_left_comm, ← Real.rpow_add hrd_pos]
      congr 2
      field_simp [hθ_ne]
      ring
    rw [h_lhs, Real.div_rpow (le_of_lt hrd_pos) (le_of_lt hm)]
    symm
    calc m ^ (2 * xK) * ((r ^ d) ^ (2 * xK - 1 / θ) / m ^ (2 * xK - 1 / θ))
        = (m ^ (2 * xK) / m ^ (2 * xK - 1 / θ)) * (r ^ d) ^ (2 * xK - 1 / θ) := by ring
      _ = m ^ (2 * xK - (2 * xK - 1 / θ)) * (r ^ d) ^ (2 * xK - 1 / θ) := by
          rw [← Real.rpow_sub hm]
      _ = m ^ (1 / θ) * (r ^ d) ^ (2 * xK - 1 / θ) := by congr 2; ring
  · exact summable_dyadic_rpow d hd1 (2 * (x - xK)) h_alpha1
  · exact summable_dyadic_rpow d hd1 (2 * xK - 1 / θ) h_alpha2

/-- Equivalence splitting `ℤ` at threshold `k₀` into `{k₀ - j | j ∈ ℕ}` and `{k₀ + 1 + j | j ∈ ℕ}`. -/
private def intSplitEquiv (k₀ : ℤ) : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun j : ℕ => k₀ - (j : ℤ)) (fun j : ℕ => k₀ + 1 + (j : ℤ))
  invFun := fun k =>
    if k ≤ k₀ then Sum.inl (Int.toNat (k₀ - k)) else Sum.inr (Int.toNat (k - (k₀ + 1)))
  left_inv := by
    intro s
    cases s with
    | inl j =>
      have hle : k₀ - (j : ℤ) ≤ k₀ := by omega
      simp [hle]
    | inr j =>
      have hgt : ¬ k₀ + 1 + (j : ℤ) ≤ k₀ := by omega
      simp [hgt]
  right_inv := by
    intro k
    by_cases hle : k ≤ k₀
    · simp only [hle, ↓reduceIte, Sum.elim_inl]
      omega
    · simp only [hle, ↓reduceIte, Sum.elim_inr]
      omega

/-- Uniform-in-cap-mass dyadic `ℤ`-series bound: for every `m > 0`, summing `dyadicScaleBound`
over all dyadic scales `r = 2^{-k}` (`k : ℤ`) is summable and bounded by `C(n, q, x) * m^{2 x_K}`
with an explicit constant `C(n, q, x)` completely independent of the cap mass `m`. -/
theorem section8_dyadic_uniform_tsum_bound (n : ℕ) (hn : 2 ≤ n)
    (q x : ℝ) (hq : criticalExp n < q) (hx : knappLineX n (2 / q) < x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m : ℝ, 0 < m →
        Summable (fun k : ℤ =>
          dyadicScaleBound (transverseDim n) x (knappLineX n (2 / q))
            (dyadicTheta q) m ((2 : ℝ) ^ (-k))) ∧
        (∑' k : ℤ,
          dyadicScaleBound (transverseDim n) x (knappLineX n (2 / q))
            (dyadicTheta q) m ((2 : ℝ) ^ (-k))) ≤
          C * m ^ (2 * knappLineX n (2 / q)) := by
  set d := transverseDim n
  set xK := knappLineX n (2 / q)
  set θ := dyadicTheta q
  have hd1 : 1 ≤ d := by change 1 ≤ n - 1; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hq2 : (2 : ℝ) < q := lt_trans (criticalExp_gt_two n hn) hq
  have hθ1 : 1 < θ := dyadicTheta_gt_one q hq2
  have hθ0 : 0 < θ := by linarith
  have h_alg := section8_knapp_and_tvv_algebra n hn q hq
  have h_2θxK : 1 < 2 * θ * xK := h_alg.2.2.2.2.2.2.2.1
  let α₁ : ℝ := 2 * (x - xK)
  let α₂ : ℝ := 2 * xK - 1 / θ
  have hα₁ : 0 < α₁ := by dsimp only [α₁]; linarith
  have hα₂ : 0 < α₂ := by
    have hdiv : 1 / θ < 2 * xK := by rw [div_lt_iff₀ hθ0]; linarith
    dsimp only [α₂]; linarith
  let q₁ : ℝ := (2 : ℝ) ^ (-(d : ℝ) * α₁)
  let q₂ : ℝ := (2 : ℝ) ^ (-(d : ℝ) * α₂)
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr (mul_pos hd_pos hα₁) |> fun h => by simpa [neg_mul] using h)
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr (mul_pos hd_pos hα₂) |> fun h => by simpa [neg_mul] using h)
  have hsum₁ : Summable (fun j : ℕ => q₁ ^ j) :=
    summable_geometric_of_lt_one (le_of_lt hq₁_pos) hq₁_lt
  have hsum₂ : Summable (fun j : ℕ => q₂ ^ j) :=
    summable_geometric_of_lt_one (le_of_lt hq₂_pos) hq₂_lt
  refine ⟨(1 - q₁)⁻¹ + (1 - q₂)⁻¹, by
    have h1 : 0 < (1 - q₁)⁻¹ := inv_pos.2 (sub_pos.2 hq₁_lt)
    have h2 : 0 < (1 - q₂)⁻¹ := inv_pos.2 (sub_pos.2 hq₂_lt)
    linarith, ?_⟩
  intro m hm
  have h_dy := section8_dyadic_geometric_summation n hn q x m hq hx hm
  let k₀ : ℤ := Int.floor (-Real.log m / ((d : ℝ) * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdlog2 : 0 < (d : ℝ) * Real.log 2 := mul_pos hd_pos hlog2
  have hk₀_le : (k₀ : ℝ) ≤ -Real.log m / ((d : ℝ) * Real.log 2) := Int.floor_le _
  have hk₀_gt : -Real.log m / ((d : ℝ) * Real.log 2) < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hm_le_k₀ : m ≤ ((2 : ℝ) ^ (-k₀)) ^ d := by
    have h1 : (k₀ : ℝ) * ((d : ℝ) * Real.log 2) ≤ -Real.log m :=
      (le_div_iff₀ hdlog2).mp hk₀_le
    have h2 : Real.log m ≤ (-(k₀ : ℝ)) * (d : ℝ) * Real.log 2 := by linarith
    have h3 : Real.exp (Real.log m) ≤ Real.exp ((-(k₀ : ℝ)) * (d : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr h2
    rw [Real.exp_log hm] at h3
    have h4 : Real.exp ((-(k₀ : ℝ)) * (d : ℝ) * Real.log 2) = ((2 : ℝ) ^ (-k₀)) ^ d := by
      rw [← Real.rpow_intCast (2 : ℝ) (-k₀), ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    rwa [h4] at h3
  have hk₀1_lt_m : ((2 : ℝ) ^ (-(k₀ + 1))) ^ d ≤ m := by
    have h1 : -Real.log m < ((k₀ : ℝ) + 1) * ((d : ℝ) * Real.log 2) :=
      (div_lt_iff₀ hdlog2).mp hk₀_gt
    have h2 : (-((k₀ : ℝ) + 1)) * (d : ℝ) * Real.log 2 ≤ Real.log m := by linarith
    have h3 : Real.exp ((-((k₀ : ℝ) + 1)) * (d : ℝ) * Real.log 2) ≤ Real.exp (Real.log m) :=
      Real.exp_le_exp.mpr h2
    rw [Real.exp_log hm] at h3
    have h4 : Real.exp ((-((k₀ : ℝ) + 1)) * (d : ℝ) * Real.log 2) = ((2 : ℝ) ^ (-(k₀ + 1))) ^ d := by
      rw [← Real.rpow_intCast (2 : ℝ) (-(k₀ + 1)), ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    rwa [h4] at h3
  let f : ℤ → ℝ := fun k => dyadicScaleBound d x xK θ m ((2 : ℝ) ^ (-k))
  have hf_nonneg : ∀ k : ℤ, 0 ≤ f k := by
    intro k
    dsimp only [f, dyadicScaleBound]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
    have hmin_pos : 0 < min m (((2 : ℝ) ^ (-k)) ^ d) := lt_min hm (pow_pos h2pos d)
    exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos h2pos _))
      (le_of_lt (Real.rpow_pos_of_pos (mul_pos hm (Real.rpow_pos_of_pos hmin_pos _)) _))
  have h_upper : ∀ j : ℕ, f (k₀ - (j : ℤ)) ≤ m ^ (2 * xK) * q₁ ^ j := by
    intro j
    let r : ℝ := (2 : ℝ) ^ (-(k₀ - (j : ℤ)))
    have hr_pos : 0 < r := zpow_pos (by norm_num) _
    have hrd_eq : r ^ d = ((2 : ℝ) ^ (-k₀)) ^ d * ((2 : ℝ) ^ (j : ℕ)) ^ d := by
      dsimp only [r]
      have hneg : -(k₀ - (j : ℤ)) = -k₀ + (j : ℤ) := by ring
      rw [hneg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_pow]
    have hmr : m ≤ r ^ d := by
      rw [hrd_eq]
      have h2j : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ d := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have hbase_pos : (0 : ℝ) ≤ ((2 : ℝ) ^ (-k₀)) ^ d :=
        le_of_lt (pow_pos (zpow_pos (by norm_num) _) d)
      calc m ≤ ((2 : ℝ) ^ (-k₀)) ^ d := hm_le_k₀
        _ = ((2 : ℝ) ^ (-k₀)) ^ d * 1 := (mul_one _).symm
        _ ≤ ((2 : ℝ) ^ (-k₀)) ^ d * ((2 : ℝ) ^ j) ^ d := mul_le_mul_of_nonneg_left h2j hbase_pos
    have hform := h_dy.1 r hr_pos hmr
    change dyadicScaleBound d x xK θ m r ≤ m ^ (2 * xK) * q₁ ^ j
    rw [hform]
    have hratio : m / r ^ d ≤ (2 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) := by
      rw [hrd_eq]
      have h2j_pos : (0 : ℝ) < ((2 : ℝ) ^ j) ^ d := pow_pos (pow_pos (by norm_num) j) d
      have hbase_pos : (0 : ℝ) < ((2 : ℝ) ^ (-k₀)) ^ d :=
        pow_pos (zpow_pos (by norm_num) _) d
      have hle1 : m / (((2 : ℝ) ^ (-k₀)) ^ d * ((2 : ℝ) ^ j) ^ d) ≤ 1 / ((2 : ℝ) ^ j) ^ d := by
        rw [div_le_div_iff₀ (mul_pos hbase_pos h2j_pos) h2j_pos, one_mul]
        exact mul_le_mul_of_nonneg_right hm_le_k₀ (le_of_lt h2j_pos)
      have heq2 : 1 / ((2 : ℝ) ^ j) ^ d = (2 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast ((2 : ℝ) ^ j) d, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      exact le_trans hle1 (le_of_eq heq2)
    have hpow_le : (m / r ^ d) ^ α₁ ≤ q₁ ^ j := by
      have h1 := Real.rpow_le_rpow (div_nonneg (le_of_lt hm) (le_of_lt (pow_pos hr_pos d)))
        hratio (le_of_lt hα₁)
      have h2 : ((2 : ℝ) ^ (-(d : ℝ) * (j : ℝ))) ^ α₁ = q₁ ^ j := by
        dsimp only [q₁]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rwa [h2] at h1
    exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.rpow_pos_of_pos hm _))
  have h_lower : ∀ j : ℕ, f (k₀ + 1 + (j : ℤ)) ≤ m ^ (2 * xK) * q₂ ^ j := by
    intro j
    let r : ℝ := (2 : ℝ) ^ (-(k₀ + 1 + (j : ℤ)))
    have hr_pos : 0 < r := zpow_pos (by norm_num) _
    have hrd_eq : r ^ d = ((2 : ℝ) ^ (-(k₀ + 1))) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ d := by
      dsimp only [r]
      have hneg : -(k₀ + 1 + (j : ℤ)) = -(k₀ + 1) + -(j : ℤ) := by ring
      rw [hneg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
    have hrm : r ^ d ≤ m := by
      rw [hrd_eq]
      have h2j_le : ((2 : ℝ) ^ (-(j : ℤ))) ^ d ≤ 1 := by
        apply pow_le_one₀ (le_of_lt (zpow_pos (by norm_num) _))
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hbase_pos : (0 : ℝ) ≤ ((2 : ℝ) ^ (-(k₀ + 1))) ^ d :=
        le_of_lt (pow_pos (zpow_pos (by norm_num) _) d)
      calc ((2 : ℝ) ^ (-(k₀ + 1))) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ d
          ≤ ((2 : ℝ) ^ (-(k₀ + 1))) ^ d * 1 := mul_le_mul_of_nonneg_left h2j_le hbase_pos
        _ = ((2 : ℝ) ^ (-(k₀ + 1))) ^ d := mul_one _
        _ ≤ m := hk₀1_lt_m
    have hform := h_dy.2.1 r hr_pos hrm
    change dyadicScaleBound d x xK θ m r ≤ m ^ (2 * xK) * q₂ ^ j
    rw [hform]
    have hratio : r ^ d / m ≤ (2 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) := by
      rw [hrd_eq]
      have h2j_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ d :=
        le_of_lt (pow_pos (zpow_pos (by norm_num) _) d)
      have hle1 : ((2 : ℝ) ^ (-(k₀ + 1))) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ d / m ≤
          ((2 : ℝ) ^ (-(j : ℤ))) ^ d := by
        rw [div_le_iff₀ hm, mul_comm (((2 : ℝ) ^ (-(j : ℤ))) ^ d) m]
        exact mul_le_mul_of_nonneg_right hk₀1_lt_m h2j_nonneg
      have heq2 : ((2 : ℝ) ^ (-(j : ℤ))) ^ d = (2 : ℝ) ^ (-(d : ℝ) * (j : ℝ)) := by
        rw [← Real.rpow_intCast (2 : ℝ) (-(j : ℤ)), ← Real.rpow_natCast _ d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
      exact le_trans hle1 (le_of_eq heq2)
    have hpow_le : (r ^ d / m) ^ α₂ ≤ q₂ ^ j := by
      have h1 := Real.rpow_le_rpow (div_nonneg (le_of_lt (pow_pos hr_pos d)) (le_of_lt hm))
        hratio (le_of_lt hα₂)
      have h2 : ((2 : ℝ) ^ (-(d : ℝ) * (j : ℝ))) ^ α₂ = q₂ ^ j := by
        dsimp only [q₂]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rwa [h2] at h1
    exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.rpow_pos_of_pos hm _))
  have hsum_up : Summable (fun j : ℕ => f (k₀ - (j : ℤ))) :=
    Summable.of_nonneg_of_le (fun j => hf_nonneg _) h_upper (hsum₁.mul_left _)
  have hsum_lo : Summable (fun j : ℕ => f (k₀ + 1 + (j : ℤ))) :=
    Summable.of_nonneg_of_le (fun j => hf_nonneg _) h_lower (hsum₂.mul_left _)
  have hsum_sum : Summable (f ∘ intSplitEquiv k₀) :=
    Summable.sum (f ∘ intSplitEquiv k₀) hsum_up hsum_lo
  have hsum_int : Summable f := ((intSplitEquiv k₀).summable_iff).mp hsum_sum
  refine ⟨hsum_int, ?_⟩
  have htsum_eq : (∑' k : ℤ, f k) = (∑' j : ℕ, f (k₀ - (j : ℤ))) + (∑' j : ℕ, f (k₀ + 1 + (j : ℤ))) := by
    rw [← (intSplitEquiv k₀).tsum_eq f]
    exact Summable.tsum_sum hsum_up hsum_lo
  rw [htsum_eq]
  have hle_up : (∑' j : ℕ, f (k₀ - (j : ℤ))) ≤ m ^ (2 * xK) * (1 - q₁)⁻¹ := by
    calc (∑' j : ℕ, f (k₀ - (j : ℤ)))
        ≤ ∑' j : ℕ, m ^ (2 * xK) * q₁ ^ j :=
          hsum_up.tsum_le_tsum h_upper (hsum₁.mul_left _)
      _ = m ^ (2 * xK) * ∑' j : ℕ, q₁ ^ j := tsum_mul_left
      _ = m ^ (2 * xK) * (1 - q₁)⁻¹ := by
          rw [tsum_geometric_of_lt_one (le_of_lt hq₁_pos) hq₁_lt]
  have hle_lo : (∑' j : ℕ, f (k₀ + 1 + (j : ℤ))) ≤ m ^ (2 * xK) * (1 - q₂)⁻¹ := by
    calc (∑' j : ℕ, f (k₀ + 1 + (j : ℤ)))
        ≤ ∑' j : ℕ, m ^ (2 * xK) * q₂ ^ j :=
          hsum_lo.tsum_le_tsum h_lower (hsum₂.mul_left _)
      _ = m ^ (2 * xK) * ∑' j : ℕ, q₂ ^ j := tsum_mul_left
      _ = m ^ (2 * xK) * (1 - q₂)⁻¹ := by
          rw [tsum_geometric_of_lt_one (le_of_lt hq₂_pos) hq₂_lt]
  calc (∑' j : ℕ, f (k₀ - (j : ℤ))) + (∑' j : ℕ, f (k₀ + 1 + (j : ℤ)))
      ≤ m ^ (2 * xK) * (1 - q₁)⁻¹ + m ^ (2 * xK) * (1 - q₂)⁻¹ := add_le_add hle_up hle_lo
    _ = ((1 - q₁)⁻¹ + (1 - q₂)⁻¹) * m ^ (2 * xK) := by ring

/-- Monotonicity (antitonicity) of `lorentzInvExp` on `[1, ∞]`. -/
lemma lorentzInvExp_strictAnti_of_lt {u w : ENNReal} (hw : 1 ≤ w) (h : w < u) :
    lorentzInvExp u < lorentzInvExp w := by
  have hw_ne_top : w ≠ ⊤ := ne_top_of_lt h
  have hw_pos : 0 < w.toReal := by
    have h1 : (1 : ℝ) ≤ w.toReal := by
      have := ENNReal.toReal_mono hw_ne_top hw
      simpa using this
    linarith
  unfold lorentzInvExp
  simp only [hw_ne_top, ↓reduceIte]
  by_cases hu_top : u = ⊤
  · simp only [hu_top, ↓reduceIte]
    exact inv_pos.2 hw_pos
  · simp only [hu_top, ↓reduceIte]
    have hlt : w.toReal < u.toReal := ENNReal.toReal_strict_mono hu_top h
    exact (inv_lt_inv₀ (lt_trans hw_pos hlt) hw_pos).2 hlt

/-- Section 8.3 unconditional Lorentz index necessity core: over `[1, ∞]` (`ENNReal`), the
asymptotic Knapp-family bound `c₂ J^{1/w} ≤ M c₁ J^{1/u}` for all `J ≥ 1` forces `u ≤ w`. -/
theorem section8_lorentz_index_necessity_core
    (u w : ENNReal) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (M c₁ c₂ : ℝ) (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hJ : ∀ J : ℕ, 1 ≤ J →
      c₂ * (J : ℝ) ^ (lorentzInvExp w) ≤ M * c₁ * (J : ℝ) ^ (lorentzInvExp u)) :
    u ≤ w := by
  have _ := hu
  by_contra hnot
  have hlt : w < u := lt_of_not_ge hnot
  have hexp : lorentzInvExp u < lorentzInvExp w := lorentzInvExp_strictAnti_of_lt hw hlt
  set δ : ℝ := lorentzInvExp w - lorentzInvExp u
  have hδ : 0 < δ := by linarith
  set K : ℝ := M * c₁ / c₂ + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ M * c₁ / c₂ := div_nonneg (mul_nonneg hM (le_of_lt hc₁)) (le_of_lt hc₂)
    linarith
  obtain ⟨J, hJ_gt⟩ := exists_nat_gt (max 1 (K ^ (1 / δ)))
  have hJ1_r : (1 : ℝ) < (J : ℝ) := lt_of_le_of_lt (le_max_left _ _) hJ_gt
  have hJ1 : 1 ≤ J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    subst hJ0
    norm_num at hJ1_r
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith
  have hK_lt_J : K ^ (1 / δ) < (J : ℝ) := lt_of_le_of_lt (le_max_right _ _) hJ_gt
  have hK_lt_Jδ : K < (J : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hK_pos _)) hK_lt_J hδ
    rw [← Real.rpow_mul (le_of_lt hK_pos), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at hpow
    exact hpow
  have hbound := hJ J hJ1
  have hJu_pos : 0 < (J : ℝ) ^ (lorentzInvExp u) := Real.rpow_pos_of_pos hJ_pos _
  have hdiv : (J : ℝ) ^ δ ≤ M * c₁ / c₂ := by
    have hsplit : (J : ℝ) ^ (lorentzInvExp w) =
        (J : ℝ) ^ δ * (J : ℝ) ^ (lorentzInvExp u) := by
      rw [← Real.rpow_add hJ_pos]
      congr 1
      ring
    rw [hsplit] at hbound
    have h1 : c₂ * (J : ℝ) ^ δ ≤ M * c₁ := by
      nlinarith
    rwa [le_div_iff₀ hc₂, mul_comm]
  linarith

end ReverseSquareKnapp.Proofs
