-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # Two-sided geometric series over dyadic scales -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ENNReal NNReal

theorem summable_pow_natAbs {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable fun i : ℤ => ρ ^ i.natAbs := by
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · simpa using summable_geometric_of_lt_one h0 h1
  · simpa using summable_geometric_of_lt_one h0 h1

theorem dyadic_term_le {b α β γ T : ℝ} (hb : 1 < b) (hγ : 0 < γ) (hα : γ ≤ α) (hβ : γ ≤ β)
    {j : ℤ} (hj : b ^ j ≤ T) (hj' : T < b ^ (j + 1)) (k : ℕ) {y : ℝ}
    (h1 : y ≤ (T * b ^ (-(k : ℤ))) ^ (-α)) (h2 : y ≤ (T * b ^ (-(k : ℤ))) ^ β) :
    y ≤ b ^ β * (b ^ (-γ)) ^ (j - k).natAbs := by
  have hb0 : 0 < b := by linarith
  have hk : 0 < b ^ (-(k : ℤ)) := zpow_pos hb0 _
  have hlow : b ^ (((j - k : ℤ) : ℝ)) ≤ T * b ^ (-(k : ℤ)) := by
    rw [Real.rpow_intCast, sub_eq_add_neg, zpow_add₀ hb0.ne']
    gcongr
  have hupp : T * b ^ (-(k : ℤ)) ≤ b ^ (((j - k : ℤ) : ℝ) + 1) := by
    have : b ^ (((j - k : ℤ) : ℝ) + 1) = b ^ (j + 1) * b ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hb0.ne', ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    rw [this]
    gcongr
  have hbβ : 1 ≤ b ^ β := Real.one_le_rpow hb.le (hγ.le.trans hβ)
  have hpos : 0 < b ^ (((j - k : ℤ) : ℝ)) := Real.rpow_pos_of_pos hb0 _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have hcast : (((j - k).natAbs : ℕ) : ℝ) = |((j - k : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]
  set n : ℝ := ((j - k : ℤ) : ℝ) with hn
  rcases le_total 0 n with h | h
  · rw [abs_of_nonneg h]
    calc y ≤ (T * b ^ (-(k : ℤ))) ^ (-α) := h1
      _ ≤ (b ^ n) ^ (-α) := Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
      _ = b ^ (-α * n) := by rw [← Real.rpow_mul hb0.le]; ring_nf
      _ ≤ b ^ (-γ * n) := Real.rpow_le_rpow_of_exponent_le hb.le (by nlinarith)
      _ ≤ b ^ β * b ^ (-γ * n) := le_mul_of_one_le_left (Real.rpow_nonneg hb0.le _) hbβ
  · rw [abs_of_nonpos h]
    calc y ≤ (T * b ^ (-(k : ℤ))) ^ β := h2
      _ ≤ (b ^ (n + 1)) ^ β :=
        Real.rpow_le_rpow (hpos.le.trans hlow) hupp (hγ.le.trans hβ)
      _ = b ^ β * b ^ (β * n) := by
        rw [← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]; ring_nf
      _ ≤ b ^ β * b ^ (-γ * -n) := by
        have : β * n ≤ -γ * -n := by nlinarith
        gcongr
        exact hb.le

/-- A sequence bounded by both a decaying and a growing power of `T b^{-k}` has a sum bounded
independently of `T`. -/
theorem exists_dyadic_sum_le {b α β : ℝ} (hb : 1 < b) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (f : ℕ → ℝ), 0 < T →
      (∀ k : ℕ, f k ≤ (T * b ^ (-(k : ℤ))) ^ (-α)) →
      (∀ k : ℕ, f k ≤ (T * b ^ (-(k : ℤ))) ^ β) →
      ∑' k, ENNReal.ofReal (f k) ≤ C := by
  have hb0 : 0 < b := by linarith
  set γ := min α β
  have hγ : 0 < γ := lt_min hα hβ
  have hρ0 : 0 ≤ b ^ (-γ) := Real.rpow_nonneg hb0.le _
  have hρ1 : b ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have hsum : Summable fun i : ℤ => b ^ β * (b ^ (-γ)) ^ i.natAbs :=
    (summable_pow_natAbs hρ0 hρ1).mul_left _
  have hfin : ∑' i : ℤ, ENNReal.ofReal (b ^ β * (b ^ (-γ)) ^ i.natAbs) ≠ ⊤ :=
    hsum.tsum_ofReal_ne_top
  refine ⟨(∑' i : ℤ, ENNReal.ofReal (b ^ β * (b ^ (-γ)) ^ i.natAbs)).toNNReal, ?_⟩
  intro T f hT h1 h2
  rw [ENNReal.coe_toNNReal hfin]
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow hT hb
  calc ∑' k, ENNReal.ofReal (f k)
      ≤ ∑' k : ℕ, ENNReal.ofReal (b ^ β * (b ^ (-γ)) ^ (j - k).natAbs) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
          (dyadic_term_le hb hγ (min_le_left _ _) (min_le_right _ _) hj hj' k (h1 k) (h2 k))
    _ ≤ ∑' i : ℤ, ENNReal.ofReal (b ^ β * (b ^ (-γ)) ^ i.natAbs) := by
        refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => j - (k : ℤ)) ?_
          (fun i : ℤ => ENNReal.ofReal (b ^ β * (b ^ (-γ)) ^ i.natAbs))
        intro k l hkl
        have : j - (k : ℤ) = j - l := hkl
        omega

/-- The bound at one scale `r`, for a set of measure `m`, in the range `m ≤ r^d`. -/
theorem scale_bound_large {m R κ x s : ℝ} (hm : 0 < m) (hR : 0 < R) (hs : 0 < s)
    (hxs : 0 ≤ 2 * x * s - 1) :
    R ^ (2 * (κ - x)) * (m * min m R ^ (2 * x * s - 1)) ^ (1 / s) ≤
      m ^ (2 * κ) * (R / m) ^ (-(2 * (x - κ))) := by
  have h1 : (m * min m R ^ (2 * x * s - 1)) ^ (1 / s) ≤ m ^ (2 * x) := by
    calc (m * min m R ^ (2 * x * s - 1)) ^ (1 / s)
        ≤ (m * m ^ (2 * x * s - 1)) ^ (1 / s) := by
          have := lt_min hm hR
          gcongr
          exact min_le_left _ _
      _ = m ^ (2 * x) := by
          rw [← Real.rpow_one_add' hm.le (by linarith [hxs]), ← Real.rpow_mul hm.le]
          congr 1
          field_simp
          ring
  calc R ^ (2 * (κ - x)) * (m * min m R ^ (2 * x * s - 1)) ^ (1 / s)
      ≤ R ^ (2 * (κ - x)) * m ^ (2 * x) := by gcongr
    _ = m ^ (2 * κ) * (R / m) ^ (-(2 * (x - κ))) := by
        rw [Real.div_rpow hR.le hm.le, show -(2 * (x - κ)) = 2 * (κ - x) by ring,
          show 2 * x = 2 * κ - 2 * (κ - x) by ring, Real.rpow_sub hm]
        ring

/-- The bound at one scale `r`, for a set of measure `m`, in the range `r^d ≤ m`. -/
theorem scale_bound_small {m R κ x s : ℝ} (hm : 0 < m) (hR : 0 < R) (hs : 0 < s)
    (hxs : 0 ≤ 2 * x * s - 1) :
    R ^ (2 * (κ - x)) * (m * min m R ^ (2 * x * s - 1)) ^ (1 / s) ≤
      m ^ (2 * κ) * (R / m) ^ (2 * κ - 1 / s) := by
  have h1 : (m * min m R ^ (2 * x * s - 1)) ^ (1 / s) ≤ m ^ (1 / s) * R ^ (2 * x - 1 / s) := by
    calc (m * min m R ^ (2 * x * s - 1)) ^ (1 / s)
        ≤ (m * R ^ (2 * x * s - 1)) ^ (1 / s) := by
          have := lt_min hm hR
          gcongr
          exact min_le_right _ _
      _ = m ^ (1 / s) * R ^ (2 * x - 1 / s) := by
          rw [Real.mul_rpow hm.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
          congr 2
          field_simp
  calc R ^ (2 * (κ - x)) * (m * min m R ^ (2 * x * s - 1)) ^ (1 / s)
      ≤ R ^ (2 * (κ - x)) * (m ^ (1 / s) * R ^ (2 * x - 1 / s)) := by gcongr
    _ = m ^ (2 * κ) * (R / m) ^ (2 * κ - 1 / s) := by
        rw [Real.div_rpow hR.le hm.le, Real.rpow_sub hm (2 * κ) (1 / s),
          show 2 * κ - 1 / s = 2 * (κ - x) + (2 * x - 1 / s) by ring, Real.rpow_add hR]
        have := Real.rpow_pos_of_pos hm (2 * (κ - x) + (2 * x - 1 / s))
        have h3 : m ^ (2 * (κ - x) + (2 * x - 1 / s)) = m ^ (2 * κ) / m ^ (1 / s) := by
          rw [← Real.rpow_sub hm]; congr 1; ring
        have h4 := Real.rpow_pos_of_pos hm (1 / s)
        have h5 := Real.rpow_pos_of_pos hm (2 * κ)
        field_simp

/-- Summation over all dyadic scales `r = r₀ 2^{-k}`, uniformly in the measure `m`. -/
theorem exists_scale_sum_le {d : ℕ} (hd : 1 ≤ d) {r₀ κ x s : ℝ} (hr₀ : 0 < r₀) (hs : 0 < s)
    (hxs : 0 ≤ 2 * x * s - 1) (hκx : κ < x) (hκs : 1 / s < 2 * κ) :
    ∃ C : ℝ≥0, ∀ m : ℝ, 0 < m →
      ∑' k : ℕ, ENNReal.ofReal (((r₀ * (2 : ℝ)⁻¹ ^ k) ^ d) ^ (2 * (κ - x)) *
        (m * min m ((r₀ * (2 : ℝ)⁻¹ ^ k) ^ d) ^ (2 * x * s - 1)) ^ (1 / s)) ≤
          C * ENNReal.ofReal (m ^ (2 * κ)) := by
  obtain ⟨C, hC⟩ := exists_dyadic_sum_le (b := (2 : ℝ) ^ d) (α := 2 * (x - κ))
    (β := 2 * κ - 1 / s) (one_lt_pow₀ (by norm_num) (by omega)) (by linarith) (by linarith)
  refine ⟨C, fun m hm => ?_⟩
  have hmκ : 0 < m ^ (2 * κ) := Real.rpow_pos_of_pos hm _
  have hT : ∀ k : ℕ, (r₀ * (2 : ℝ)⁻¹ ^ k) ^ d / m = r₀ ^ d / m * ((2 : ℝ) ^ d) ^ (-(k : ℤ)) := by
    intro k
    rw [zpow_neg, zpow_natCast, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm d k]
    ring
  have hR : ∀ k : ℕ, 0 < (r₀ * (2 : ℝ)⁻¹ ^ k) ^ d := fun k => by positivity
  have key := hC (r₀ ^ d / m) (fun k => (m ^ (2 * κ))⁻¹ *
    (((r₀ * (2 : ℝ)⁻¹ ^ k) ^ d) ^ (2 * (κ - x)) *
        (m * min m ((r₀ * (2 : ℝ)⁻¹ ^ k) ^ d) ^ (2 * x * s - 1)) ^ (1 / s))) (by positivity)
    (fun k => by
      rw [← hT, inv_mul_le_iff₀ hmκ]
      exact scale_bound_large hm (hR k) hs hxs)
    (fun k => by
      rw [← hT, inv_mul_le_iff₀ hmκ]
      exact scale_bound_small hm (hR k) hs hxs)
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hmκ.le)] at key
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_inv_of_pos hmκ] at key
  rw [mul_comm (C : ℝ≥0∞)]
  have h0 : ENNReal.ofReal (m ^ (2 * κ)) ≠ 0 := by simpa using hmκ
  exact (ENNReal.inv_mul_le_iff h0 ENNReal.ofReal_ne_top).1 key

end ReverseSquareKnapp
