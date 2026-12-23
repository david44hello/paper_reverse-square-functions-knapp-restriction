-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation.Sums

/-! # Dyadic values of the distribution function and the Lorentz norm -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The number `2^x` in `[0, ∞]`. -/
noncomputable def twoPow (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ x)

lemma twoPow_mul (x y : ℝ) : twoPow x * twoPow y = twoPow (x + y) := by
  unfold twoPow
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]

lemma twoPow_rpow (x y : ℝ) : twoPow x ^ y = twoPow (x * y) := by
  unfold twoPow
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num)]

lemma twoPow_pos (x : ℝ) : 0 < twoPow x := by
  unfold twoPow
  rw [ENNReal.ofReal_pos]
  positivity

lemma twoPow_ne_top (x : ℝ) : twoPow x ≠ ⊤ := ENNReal.ofReal_ne_top

lemma twoPow_lt_twoPow {x y : ℝ} : twoPow x < twoPow y ↔ x < y := by
  unfold twoPow
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact Real.rpow_lt_rpow_left_iff one_lt_two

lemma twoPow_le_twoPow {x y : ℝ} : twoPow x ≤ twoPow y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, twoPow_lt_twoPow]

/-- The dyadic interval of a number is unique. -/
lemma dyadic_unique {m : ℝ≥0∞} {j k : ℤ} (hj : twoPow j < m) (hj' : m ≤ twoPow (j + 1))
    (hk : twoPow k < m) (hk' : m ≤ twoPow (k + 1)) : j = k := by
  have h1 : (j : ℝ) < k + 1 := twoPow_lt_twoPow.1 (hj.trans_le hk')
  have h2 : (k : ℝ) < j + 1 := twoPow_lt_twoPow.1 (hk.trans_le hj')
  have h3 : j < k + 1 := by exact_mod_cast h1
  have h4 : k < j + 1 := by exact_mod_cast h2
  omega

lemma dyadic_exists {m : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) :
    ∃ j : ℤ, twoPow j < m ∧ m ≤ twoPow (j + 1) := by
  obtain ⟨j, hj⟩ := exists_mem_Ioc_zpow (ENNReal.toReal_pos h0 ht) one_lt_two
  refine ⟨j, ?_, ?_⟩
  · unfold twoPow
    rw [Real.rpow_intCast, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht]
    exact hj.1
  · unfold twoPow
    have h1 : ((j : ℝ) + 1) = ((j + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_intCast, ENNReal.le_ofReal_iff_toReal_le ht (by positivity)]
    exact hj.2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The distribution function of `g`, at `t ∈ [0, ∞]`. -/
noncomputable def distrib (μ : Measure α) (g : α → ℂ) (t : ℝ≥0∞) : ℝ≥0∞ := μ {x | t < ‖g x‖ₑ}

lemma distrib_anti (g : α → ℂ) : Antitone (distrib μ g) := fun _ _ hst =>
  measure_mono fun _ hx => lt_of_le_of_lt hst hx

/-- The Lorentz function at the dyadic points. -/
noncomputable def dyadicLorentz (μ : Measure α) (g : α → ℂ) (a : ℝ) (j : ℤ) : ℝ≥0∞ :=
  twoPow j * distrib μ g (twoPow j) ^ (1 / a)

/-- The interval `(2^{j-1}, 2^j]`. -/
def dyadicIoc (j : ℤ) : Set ℝ := Ioc ((2 : ℝ) ^ ((j : ℝ) - 1)) ((2 : ℝ) ^ (j : ℝ))

lemma pairwise_disjoint_dyadicIoc : Pairwise (Function.onFun Disjoint dyadicIoc) := by
  have hmono : Monotone fun j : ℤ => (2 : ℝ) ^ (j : ℝ) := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hij)
  have h := hmono.pairwise_disjoint_on_Ioc_pred
  intro i j hij
  have h1 : ∀ i : ℤ, Ioc ((2 : ℝ) ^ ((Order.pred i : ℤ) : ℝ)) ((2 : ℝ) ^ (i : ℝ)) = dyadicIoc i := by
    intro i
    unfold dyadicIoc
    rw [Order.pred_eq_sub_one, Int.cast_sub, Int.cast_one]
  have h2 := h hij
  simp only [Function.onFun, h1] at h2
  exact h2

lemma volume_dyadicIoc (j : ℤ) : volume (dyadicIoc j) = twoPow (j - 1) := by
  unfold dyadicIoc twoPow
  rw [Real.volume_Ioc]
  congr 1
  have h1 : (2 : ℝ) ^ (j : ℝ) = 2 ^ ((j : ℝ) - 1) * 2 := by
    nth_rewrite 3 [← Real.rpow_one 2]
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h1]
  ring

/-- The Lorentz integrand on a dyadic interval. -/
lemma dyadicLorentz_rpow_le (g : α → ℂ) {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) (j : ℤ) :
    dyadicLorentz μ g a j ^ u ≤ twoPow (u + 1) * ∫⁻ t in dyadicIoc j,
      (ENNReal.ofReal t * distrib μ g (ENNReal.ofReal t) ^ (1 / a)) ^ u * ENNReal.ofReal t⁻¹ := by
  have h1 : (twoPow (j - 1) * distrib μ g (twoPow j) ^ (1 / a)) ^ u * twoPow (-j) * twoPow (j - 1)
      ≤ ∫⁻ t in dyadicIoc j,
      (ENNReal.ofReal t * distrib μ g (ENNReal.ofReal t) ^ (1 / a)) ^ u * ENNReal.ofReal t⁻¹ := by
    have h0 := setLIntegral_const (μ := volume) (dyadicIoc j)
      ((twoPow (j - 1) * distrib μ g (twoPow j) ^ (1 / a)) ^ u * twoPow (-j))
    rw [volume_dyadicIoc] at h0
    rw [← h0]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have h2 : twoPow (j - 1) ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht.1.le
    have h3 : ENNReal.ofReal t ≤ twoPow j := ENNReal.ofReal_le_ofReal ht.2
    have h4 : twoPow (-j) ≤ ENNReal.ofReal t⁻¹ := by
      unfold twoPow
      rw [Real.rpow_neg (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ ht0 ht.2)
    gcongr
    exact distrib_anti g h3
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  unfold dyadicLorentz
  rw [ENNReal.mul_rpow_of_nonneg _ _ hu, ENNReal.mul_rpow_of_nonneg _ _ hu, twoPow_rpow,
    twoPow_rpow]
  calc twoPow (j * u) * (distrib μ g (twoPow j) ^ (1 / a)) ^ u
      = twoPow (u + 1 + (((j : ℝ) - 1) * u + -j + (j - 1))) *
        (distrib μ g (twoPow j) ^ (1 / a)) ^ u := by
        congr 2
        ring
    _ = _ := by
        rw [← twoPow_mul (u + 1), ← twoPow_mul _ ((j : ℝ) - 1), ← twoPow_mul _ (-(j : ℝ))]
        generalize twoPow (u + 1) = x₁
        generalize twoPow (((j : ℝ) - 1) * u) = x₂
        generalize twoPow (-(j : ℝ)) = x₃
        generalize twoPow ((j : ℝ) - 1) = x₄
        ring

/-- The sum of the dyadic Lorentz values is at most a constant times the Lorentz integral. -/
lemma tsum_dyadicLorentz_le (g : α → ℂ) {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    ∑' j, dyadicLorentz μ g a j ^ u ≤ twoPow (u + 1) * ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal t * distrib μ g (ENNReal.ofReal t) ^ (1 / a)) ^ u * ENNReal.ofReal t⁻¹ := by
  refine (ENNReal.tsum_le_tsum fun j => dyadicLorentz_rpow_le g ha hu j).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (s := dyadicIoc) (fun j => measurableSet_Ioc)
    pairwise_disjoint_dyadicIoc]
  gcongr
  exact iUnion_subset fun j t ht => lt_trans (by positivity : (0 : ℝ) < 2 ^ ((j : ℝ) - 1)) ht.1

/-- The `ℓ^u` norm of the dyadic Lorentz values is at most a constant times the Lorentz norm. -/
lemma seqNorm_dyadicLorentz_le {a : ℝ} (ha : 0 < a) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    ∃ D : ℝ≥0, ∀ g : α → ℂ, seqNorm (dyadicLorentz μ g a) u ≤ D * eLorentzNorm g a u μ := by
  by_cases hut : u = ⊤
  · refine ⟨1, fun g => ?_⟩
    rw [seqNorm, ite_eq_left hut, eLorentzNorm, ite_eq_left hut, ENNReal.coe_one, one_mul]
    refine iSup_le fun j => ?_
    have h1 : ((twoPow j).toNNReal : ℝ≥0∞) = twoPow j := ENNReal.coe_toNNReal (twoPow_ne_top _)
    refine le_trans (le_of_eq ?_) (le_iSup _ (twoPow j).toNNReal)
    rw [h1]
    rfl
  have hu0 : 0 < u.toReal := lt_of_lt_of_le one_pos (one_le_toReal hu hut)
  have ha0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  have hfin : (twoPow (u.toReal + 1) * (ENNReal.ofReal a)⁻¹) ^ (1 / u.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (twoPow_ne_top _) (ENNReal.inv_ne_top.2 ha0))
  refine ⟨((twoPow (u.toReal + 1) * (ENNReal.ofReal a)⁻¹) ^ (1 / u.toReal)).toNNReal, fun g => ?_⟩
  rw [ENNReal.coe_toNNReal hfin, seqNorm, ite_eq_right hut, eLorentzNorm, ite_eq_right hut,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  gcongr
  refine (tsum_dyadicLorentz_le g ha hu0.le).trans (le_of_eq ?_)
  rw [mul_assoc, ← mul_assoc (ENNReal.ofReal a)⁻¹, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top,
    one_mul]
  rfl

end ReverseSquareKnapp
