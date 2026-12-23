-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart

/-! # The kernel `J_h`: elementary bounds -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

/-- The function `(1 + |x|²)^{-m}`. -/
noncomputable def japInv (m : ℕ) (x : Space n) : ℝ := ((1 + ‖x‖ ^ 2) ^ m)⁻¹

theorem japInv_pos (m : ℕ) (x : Space n) : 0 < japInv m x := by
  unfold japInv; positivity

theorem japInv_neg (m : ℕ) (x : Space n) : japInv m (-x) = japInv m x := by
  simp [japInv]

theorem contDiff_japInv (m : ℕ) : ContDiff ℝ ∞ (japInv (n := n) m) := by
  unfold japInv
  refine ContDiff.inv ?_ fun x => by positivity
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).pow m

theorem japInv_eq_rpow (m : ℕ) (x : Space n) : japInv m x = (1 + ‖x‖ ^ 2) ^ (-(m : ℝ)) := by
  rw [japInv, Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem integrable_japInv {m : ℕ} (hm : n < 2 * m) : Integrable (japInv (n := n) m) := by
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume) (r := 2 * m)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hm)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖ ^ 2) ^ (-(2 * (m : ℝ)) / 2) = _
  rw [japInv_eq_rpow, neg_div, mul_div_cancel_left₀ _ two_ne_zero]

theorem japInv_le_of_le {m : ℕ} {x y : Space n} {c : ℝ} (hc : 0 < c)
    (h : 1 + ‖x‖ ^ 2 ≤ c * (1 + ‖y‖ ^ 2)) : japInv m y ≤ c ^ m * japInv m x := by
  unfold japInv
  have hx : 0 < (1 + ‖x‖ ^ 2) ^ m := by positivity
  have hy : 0 < (1 + ‖y‖ ^ 2) ^ m := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ hy, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h m

theorem integral_japInv_pos : 0 < ∫ y : Space n, japInv (n + 2) y := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (japInv_pos _ x).le)
    (integrable_japInv (by omega))]
  have : Function.support (japInv (n := n) (n + 2)) = univ :=
    eq_univ_of_forall fun x => (japInv_pos _ x).ne'
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- The normalizing constant of `J_h`. -/
noncomputable def bumpConst (n : ℕ) : ℝ := (∫ y : Space n, japInv (n + 2) y)⁻¹

theorem bumpConst_pos (n : ℕ) : 0 < bumpConst n := inv_pos.2 integral_japInv_pos

theorem bump_eq_japInv (n : ℕ) (h : ℝ) (x : Space n) :
    bump n h x = bumpConst n * h⁻¹ ^ n * japInv (n + 2) (h⁻¹ • x) := by
  have h1 : ∀ y : Space n, (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)) = japInv (n + 2) y := fun y => by
    rw [japInv_eq_rpow]; push_cast; rfl
  simp only [bump, bumpConst, h1]

theorem bump_pos {h : ℝ} (hh : 0 < h) (x : Space n) : 0 < bump n h x := by
  rw [bump_eq_japInv]
  have := bumpConst_pos n
  have := japInv_pos (n + 2) (h⁻¹ • x)
  positivity

theorem contDiff_bump (n : ℕ) (h : ℝ) : ContDiff ℝ ∞ (bump n h) := by
  have : bump n h = fun x => bumpConst n * h⁻¹ ^ n * japInv (n + 2) (h⁻¹ • x) :=
    funext (bump_eq_japInv n h)
  rw [this]
  exact contDiff_const.mul ((contDiff_japInv _).comp (contDiff_const_smul _))

theorem integrable_bump {h : ℝ} (hh : 0 < h) : Integrable (bump n h) := by
  have : bump n h = fun x => bumpConst n * h⁻¹ ^ n * japInv (n + 2) (h⁻¹ • x) :=
    funext (bump_eq_japInv n h)
  rw [this]
  exact ((integrable_japInv (by omega)).comp_smul (inv_ne_zero hh.ne')).const_mul _

theorem integral_bump {h : ℝ} (hh : 0 < h) : ∫ x, bump n h x = 1 := by
  simp only [bump_eq_japInv]
  rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), bumpConst]
  have := (integral_japInv_pos (n := n)).ne'
  field_simp

theorem bump_neg (h : ℝ) (x : Space n) : bump n h (-x) = bump n h x := by
  rw [bump_eq_japInv, bump_eq_japInv, smul_neg, japInv_neg]

theorem bump_add_le {h : ℝ} (hh : 0 < h) (x : Space n) {y : Space n} (hy : ‖y‖ ≤ h) :
    bump n h (x + y) ≤ 3 ^ (n + 2) * bump n h x := by
  have h0 : ‖h⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hh, mul_one]
    exact hy
  have h1 : japInv (n + 2) (h⁻¹ • (x + y)) ≤ 3 ^ (n + 2) * japInv (n + 2) (h⁻¹ • x) := by
    refine japInv_le_of_le (by norm_num) ?_
    rw [smul_add]
    set u := h⁻¹ • x
    set v := h⁻¹ • y
    have h2 : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
      have := norm_sub_le (u + v) v
      rwa [add_sub_cancel_right] at this
    nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u + v), sq_nonneg (‖u + v‖ - ‖v‖)]
  rw [bump_eq_japInv, bump_eq_japInv]
  have := bumpConst_pos n
  calc _ ≤ bumpConst n * h⁻¹ ^ n * (3 ^ (n + 2) * japInv (n + 2) (h⁻¹ • x)) := by gcongr
    _ = _ := by ring

theorem japInv_mul_le (m : ℕ) (x y : Space n) :
    japInv m y * japInv m (x - y) ≤ 4 ^ m * japInv m x * (japInv m y + japInv m (x - y)) := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    have := norm_add_le y (x - y)
    rwa [add_sub_cancel] at this
  have py := japInv_pos m y
  have pz := japInv_pos m (x - y)
  have px := japInv_pos m x
  rcases le_total ‖y‖ ‖x - y‖ with h | h
  · have h2 : japInv m (x - y) ≤ 4 ^ m * japInv m x := japInv_le_of_le (by norm_num) (by
      nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)])
    calc _ ≤ japInv m y * (4 ^ m * japInv m x) := by gcongr
      _ = 4 ^ m * japInv m x * (japInv m y) := by ring
      _ ≤ _ := by gcongr; linarith
  · have h2 : japInv m y ≤ 4 ^ m * japInv m x := japInv_le_of_le (by norm_num) (by
      nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)])
    calc _ ≤ (4 ^ m * japInv m x) * japInv m (x - y) := by gcongr
      _ ≤ _ := by gcongr; linarith

theorem bump_mul_le {h : ℝ} (hh : 0 < h) (x y : Space n) :
    bump n h y * bump n h (x - y) ≤
      4 ^ (n + 2) * bump n h x * (bump n h y + bump n h (x - y)) := by
  have h1 := japInv_mul_le (n + 2) (h⁻¹ • x) (h⁻¹ • y)
  rw [← smul_sub] at h1
  simp only [bump_eq_japInv]
  have := bumpConst_pos n
  calc _ = (bumpConst n * h⁻¹ ^ n) ^ 2 *
        (japInv (n + 2) (h⁻¹ • y) * japInv (n + 2) (h⁻¹ • (x - y))) := by ring
    _ ≤ (bumpConst n * h⁻¹ ^ n) ^ 2 * (4 ^ (n + 2) * japInv (n + 2) (h⁻¹ • x) *
        (japInv (n + 2) (h⁻¹ • y) + japInv (n + 2) (h⁻¹ • (x - y)))) := by gcongr
    _ = _ := by ring

theorem integral_bump_mul_le {h : ℝ} (hh : 0 < h) (x : Space n) :
    ∫ y, bump n h y * bump n h (x - y) ≤ 2 * 4 ^ (n + 2) * bump n h x := by
  have i1 := integrable_bump (n := n) hh
  have i2 : Integrable fun y => bump n h (x - y) := i1.comp_sub_left x
  calc _ ≤ ∫ y, 4 ^ (n + 2) * bump n h x * (bump n h y + bump n h (x - y)) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun y => (mul_pos (bump_pos hh _) (bump_pos hh _)).le)
          ((i1.add i2).const_mul _) (Eventually.of_forall fun y => bump_mul_le hh x y)
    _ = _ := by
      rw [integral_const_mul, integral_add i1 i2,
        integral_sub_left_eq_self (fun y => bump n h y) volume x, integral_bump hh]
      ring

theorem bump_le_bump {h s : ℝ} (hh : 0 < h) (hs : h ≤ s) (x : Space n) :
    bump n h x ≤ (s / h) ^ n * bump n s x := by
  have hs0 : 0 < s := hh.trans_le hs
  have h1 : japInv (n + 2) (h⁻¹ • x) ≤ japInv (n + 2) (s⁻¹ • x) := by
    have := japInv_le_of_le (m := n + 2) (x := s⁻¹ • x) (y := h⁻¹ • x) one_pos (by
      rw [one_mul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      gcongr)
    simpa using this
  have := bumpConst_pos n
  rw [bump_eq_japInv, bump_eq_japInv]
  calc _ ≤ bumpConst n * h⁻¹ ^ n * japInv (n + 2) (s⁻¹ • x) := by gcongr
    _ = _ := by
      rw [div_pow, inv_pow, inv_pow]
      field_simp

theorem bump_lower {h R : ℝ} (hh : 0 < h) (hR : h ≤ R) {x : Space n} (hx : ‖x‖ ≤ R) :
    bumpConst n * (2 ^ (n + 2))⁻¹ * h ^ (n + 4) * R⁻¹ ^ (2 * n + 4) ≤ bump n h x := by
  have hR0 : 0 < R := hh.trans_le hR
  have h1 : 1 + ‖h⁻¹ • x‖ ^ 2 ≤ 2 * (R / h) ^ 2 := by
    have h2 : 1 ≤ R / h := (one_le_div hh).2 hR
    have h3 : ‖h⁻¹ • x‖ ≤ R / h := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      gcongr
    nlinarith [norm_nonneg (h⁻¹ • x)]
  have h4 : ((2 * (R / h) ^ 2) ^ (n + 2))⁻¹ ≤ japInv (n + 2) (h⁻¹ • x) := by
    unfold japInv
    gcongr
  have := bumpConst_pos n
  rw [bump_eq_japInv]
  calc _ = bumpConst n * h⁻¹ ^ n * ((2 * (R / h) ^ 2) ^ (n + 2))⁻¹ := by
        have e1 : 2 * n + 4 = 2 * (n + 2) := by ring
        rw [e1, mul_pow, ← pow_mul, div_pow, inv_pow, inv_pow]
        field_simp
        ring
    _ ≤ _ := by gcongr

/-! ### Derivatives -/

theorem hasFDerivAt_japInv (m : ℕ) (x : Space n) :
    HasFDerivAt (japInv m) ((-(2 * m) * japInv (m + 1) x) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : Space n => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hp : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t : ℝ => ((1 + t) ^ m)⁻¹)
      (-(m * (1 + ‖x‖ ^ 2) ^ (m - 1) * 1) / ((1 + ‖x‖ ^ 2) ^ m) ^ 2) (‖x‖ ^ 2) :=
    (((hasDerivAt_id' (‖x‖ ^ 2)).const_add 1).pow m).inv (pow_ne_zero _ hp)
  have h3 := h2.comp_hasFDerivAt x h1
  refine h3.congr_fderiv ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
  congr 1
  unfold japInv
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

theorem norm_fderiv_japInv_le (m : ℕ) (x : Space n) :
    ‖fderiv ℝ (japInv m) x‖ ≤ 2 * m * japInv m x := by
  rw [(hasFDerivAt_japInv m x).fderiv, norm_smul, innerSL_apply_norm, norm_mul, norm_neg,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (japInv_pos _ _).le, mul_assoc]
  gcongr
  unfold japInv
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  rw [pow_succ, mul_inv, mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rwa [inv_mul_le_iff₀ (by positivity), mul_one]

theorem fderiv_japInv_eq (m : ℕ) : fderiv ℝ (japInv (n := n) m) =
    fun x => (-(2 * m) * japInv (m + 1) x) • innerSL ℝ x :=
  funext fun x => (hasFDerivAt_japInv m x).fderiv

theorem norm_fderiv_fderiv_japInv_le (m : ℕ) (x : Space n) :
    ‖fderiv ℝ (fderiv ℝ (japInv m)) x‖ ≤ (2 * m + 4 * m * (m + 1)) * japInv m x := by
  have h1 : HasFDerivAt (fun y : Space n => -(2 * m) * japInv (m + 1) y)
      ((-(2 * m) : ℝ) • ((-(2 * (m + 1 : ℕ)) * japInv (m + 1 + 1) x) • innerSL ℝ x)) x :=
    (hasFDerivAt_japInv (m + 1) x).const_mul _
  have h2 : HasFDerivAt (fun y : Space n => innerSL ℝ y) (innerSL ℝ : Space n →L[ℝ] _) x :=
    (innerSL ℝ : Space n →L[ℝ] _).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Space n => (-(2 * m) * japInv (m + 1) y) • innerSL ℝ y) _ x :=
    h1.smul h2
  rw [fderiv_japInv_eq, h3.fderiv]
  have hs : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have e1 : japInv (m + 1) x ≤ japInv m x := by
    unfold japInv
    gcongr
    omega
  have e2 : japInv (m + 1 + 1) x * ‖x‖ * ‖x‖ ≤ japInv m x := by
    refine le_trans ?_ e1
    unfold japInv
    rw [pow_succ _ (m + 1), mul_inv, mul_assoc, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith
  have p1 := japInv_pos (m + 1) x
  have p2 := japInv_pos (m + 1 + 1) x
  refine le_trans (norm_add_le (E := Space n →L[ℝ] Space n →L[ℝ] ℝ) _ _) ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (japInv_pos m x).le) fun v => ?_
    change ‖(-(2 * (m : ℝ)) * japInv (m + 1) x) • innerSL ℝ v‖ ≤ _
    rw [norm_smul, innerSL_apply_norm, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg p1.le]
    gcongr
  · have n1 : ‖-(2 * (m : ℝ))‖ = 2 * m := by rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    have n2 : ‖-(2 * ((m + 1 : ℕ) : ℝ)) * japInv (m + 1 + 1) x‖ =
        2 * (m + 1 : ℕ) * japInv (m + 1 + 1) x := by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg p2.le]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, innerSL_apply_norm, n1, n2]
    push_cast
    calc _ = 4 * (m : ℝ) * (m + 1) * (japInv (m + 1 + 1) x * ‖x‖ * ‖x‖) := by ring
      _ ≤ _ := by gcongr

theorem norm_iteratedFDeriv_japInv_le (m : ℕ) {j : ℕ} (hj : j ≤ 2) (x : Space n) :
    ‖iteratedFDeriv ℝ j (japInv m) x‖ ≤ (1 + 2 * m + 4 * m * (m + 1)) * japInv m x := by
  have p := japInv_pos m x
  have q1 : 0 ≤ (m : ℝ) * japInv m x := by positivity
  have q2 : 0 ≤ (m : ℝ) * (m + 1) * japInv m x := by positivity
  interval_cases j
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg p.le]
    nlinarith
  · rw [norm_iteratedFDeriv_one]
    refine (norm_fderiv_japInv_le m x).trans ?_
    nlinarith
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    refine (norm_fderiv_fderiv_japInv_le m x).trans ?_
    nlinarith

theorem norm_iteratedFDeriv_bump_le {h : ℝ} (hh : 0 < h) {j : ℕ} (hj : j ≤ 2) (x : Space n) :
    ‖iteratedFDeriv ℝ j (bump n h) x‖ ≤
      (1 + 2 * (n + 2 : ℕ) + 4 * (n + 2 : ℕ) * ((n + 2 : ℕ) + 1)) * h⁻¹ ^ j * bump n h x := by
  have e : bump n h = (bumpConst n * h⁻¹ ^ n) • fun x => japInv (n + 2) (h⁻¹ • x) :=
    funext (bump_eq_japInv n h)
  have h1 : ContDiff ℝ j (japInv (n := n) (n + 2)) := (contDiff_japInv _).of_le (by
    exact_mod_cast le_top)
  have p := bumpConst_pos n
  conv_lhs => rw [e]
  have h2 : ContDiff ℝ j fun x : Space n => japInv (n + 2) (h⁻¹ • x) :=
    h1.comp (contDiff_const_smul h⁻¹)
  rw [iteratedFDeriv_const_smul_apply h2.contDiffAt, iteratedFDeriv_comp_const_smul _ h1,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    bump_eq_japInv]
  calc _ ≤ bumpConst n * h⁻¹ ^ n * (h⁻¹ ^ j *
        ((1 + 2 * (n + 2 : ℕ) + 4 * (n + 2 : ℕ) * ((n + 2 : ℕ) + 1)) *
          japInv (n + 2) (h⁻¹ • x))) := by
        gcongr
        exact norm_iteratedFDeriv_japInv_le (n + 2) hj _
    _ = _ := by ring

end ReverseSquareKnapp
