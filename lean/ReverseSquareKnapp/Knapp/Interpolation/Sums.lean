-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Sums with geometric weights, for real interpolation -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The geometric weight `2^{-ε |s|}`. -/
noncomputable def geomWeight (ε s : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(ε * |s|)))

lemma summable_geom_int {δ : ℝ} (hδ : 0 < δ) :
    Summable fun k : ℤ => (2 : ℝ) ^ (-(δ * |(k : ℝ)|)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-δ) := by positivity
  have hr1 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have key : ∀ n : ℕ, (2 : ℝ) ^ (-(δ * |(n : ℝ)|)) = ((2 : ℝ) ^ (-δ)) ^ n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1
    ring
  apply Summable.of_nat_of_neg
  · refine (summable_geometric_of_lt_one hr0 hr1).congr fun n => ?_
    rw [← key n]
    simp
  · refine (summable_geometric_of_lt_one hr0 hr1).congr fun n => ?_
    rw [← key n]
    simp

lemma tsum_geomWeight_int_lt_top {δ : ℝ} (hδ : 0 < δ) :
    ∑' k : ℤ, geomWeight δ k < ⊤ := by
  unfold geomWeight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geom_int hδ)]
  exact ENNReal.ofReal_lt_top

/-- Moving the argument by at most `r` changes the weight by at most the factor `2^{ε r}`. -/
lemma geomWeight_le_of_abs_sub_le {ε s t r : ℝ} (hε : 0 ≤ ε) (h : |t| ≤ |s| + r) :
    geomWeight ε s ≤ ENNReal.ofReal ((2 : ℝ) ^ (ε * r)) * geomWeight ε t := by
  unfold geomWeight
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith

lemma geomWeight_mul (ε β s : ℝ) : geomWeight ε (β * s) = geomWeight (ε * |β|) s := by
  unfold geomWeight
  rw [abs_mul, mul_assoc]

/-- The sums of the weight over an arithmetic progression are bounded uniformly in the shift. -/
lemma exists_tsum_geomWeight_le {ε β : ℝ} (hε : 0 < ε) (hβ : β ≠ 0) :
    ∃ W : ℝ≥0, ∀ s : ℝ, ∑' k : ℤ, geomWeight ε (k * β + s) ≤ W := by
  have hδ : 0 < ε * |β| := mul_pos hε (abs_pos.2 hβ)
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ (ε * |β| * 1)) * ∑' k : ℤ, geomWeight (ε * |β|) k < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geomWeight_int_lt_top hδ)
  refine ⟨(ENNReal.ofReal ((2 : ℝ) ^ (ε * |β| * 1)) * ∑' k : ℤ, geomWeight (ε * |β|) k).toNNReal,
    fun s => ?_⟩
  rw [ENNReal.coe_toNNReal hfin.ne]
  set n : ℤ := ⌊s / β⌋ with hn
  calc ∑' k : ℤ, geomWeight ε (k * β + s)
      ≤ ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (ε * |β| * 1)) *
          geomWeight (ε * |β|) ((k + n : ℤ) : ℝ) := by
        apply ENNReal.tsum_le_tsum
        intro k
        have h1 : (k : ℝ) * β + s = β * (k + s / β) := by field_simp
        rw [h1, geomWeight_mul]
        apply geomWeight_le_of_abs_sub_le hδ.le
        have h2 : |s / β - n| ≤ 1 := by
          rw [abs_le]
          constructor
          · linarith [Int.floor_le (s / β)]
          · linarith [Int.lt_floor_add_one (s / β)]
        have h3 : ((k + n : ℤ) : ℝ) = (k + s / β) - (s / β - n) := by push_cast; ring
        rw [h3]
        exact (abs_sub _ _).trans (by linarith)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (ε * |β| * 1)) * ∑' k : ℤ, geomWeight (ε * |β|) k := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.addRight n).tsum_eq (fun k : ℤ => geomWeight (ε * |β|) (k : ℝ))

/-- Jensen's inequality for a sum with weights of total mass at most `W`. -/
lemma tsum_mul_rpow_le {ι : Type*} {u : ℝ} (hu : 1 ≤ u) (w c : ι → ℝ≥0∞) {W : ℝ≥0∞}
    (hW : ∑' k, w k ≤ W) :
    (∑' k, w k * c k) ^ u ≤ W ^ (u - 1) * ∑' k, w k * c k ^ u := by
  have hu0 : 0 < u := by linarith
  have h1 : ∑' k, w k * c k ≤ W ^ (1 - u⁻¹) * (∑' k, w k * c k ^ u) ^ u⁻¹ := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (ENNReal.inner_le_weight_mul_Lp_of_nonneg s hu w c).trans ?_
    gcongr
    · exact sub_nonneg.2 (inv_le_one_of_one_le₀ hu)
    · exact (ENNReal.sum_le_tsum s).trans hW
    · exact ENNReal.sum_le_tsum s
  calc (∑' k, w k * c k) ^ u
      ≤ (W ^ (1 - u⁻¹) * (∑' k, w k * c k ^ u) ^ u⁻¹) ^ u := by gcongr
    _ = W ^ (u - 1) * ∑' k, w k * c k ^ u := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hu0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hu0.ne', ENNReal.rpow_one]
        congr 2
        field_simp

/-- Schur's test on `ℓ^u`. -/
lemma tsum_tsum_mul_rpow_le {ι κ : Type*} {u : ℝ} (hu : 1 ≤ u) (w : ι → κ → ℝ≥0∞) (c : κ → ℝ≥0∞)
    {W : ℝ≥0∞} (hrow : ∀ j, ∑' k, w j k ≤ W) (hcol : ∀ k, ∑' j, w j k ≤ W) :
    ∑' j, (∑' k, w j k * c k) ^ u ≤ W ^ u * ∑' k, c k ^ u := by
  calc ∑' j, (∑' k, w j k * c k) ^ u
      ≤ ∑' j, W ^ (u - 1) * ∑' k, w j k * c k ^ u :=
        ENNReal.tsum_le_tsum fun j => tsum_mul_rpow_le hu (w j) c (hrow j)
    _ = W ^ (u - 1) * ∑' k, (∑' j, w j k) * c k ^ u := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ W ^ (u - 1) * ∑' k, W * c k ^ u := by
        gcongr with k
        exact hcol k
    _ = W ^ u * ∑' k, c k ^ u := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one W]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
        congr 1
        ring

/-! ### The sequence norm -/

lemma le_seqNorm (c : ℤ → ℝ≥0∞) {u : ℝ≥0∞} (hu : 1 ≤ u) (k : ℤ) : c k ≤ seqNorm c u := by
  unfold seqNorm
  split_ifs with h
  · exact le_iSup c k
  · have hu0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) h
    calc c k = (c k ^ u.toReal) ^ (1 / u.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hu0.ne', ENNReal.rpow_one]
      _ ≤ _ := by
          gcongr
          exact ENNReal.le_tsum (f := fun k => c k ^ u.toReal) k

lemma seqNorm_const_mul (K : ℝ≥0∞) (c : ℤ → ℝ≥0∞) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    seqNorm (fun k => K * c k) u = K * seqNorm c u := by
  unfold seqNorm
  split_ifs with h
  · rw [ENNReal.mul_iSup]
  · have hu0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) h
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hu0.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hu0.ne', ENNReal.rpow_one]

lemma one_le_toReal {u : ℝ≥0∞} (hu : 1 ≤ u) (h : u ≠ ⊤) : 1 ≤ u.toReal := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono h hu

end ReverseSquareKnapp
