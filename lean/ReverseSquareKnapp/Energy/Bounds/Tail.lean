-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds.Small
public import ReverseSquareKnapp.Energy.Bounds.Hess

/-! # The size of the Gaussian weights -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace BoundsAux

section

variable {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}

lemma gaussWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (W : CSpace d) {ξ : Space (d + 1)}
    (hξ : 0 ≤ height ξ) : 0 ≤ gaussWeight f s W ξ :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg hξ hs) _) (Real.exp_pos _).le

lemma gaussWeight_le (hP : P.Valid) (hf : IsChart P f L) {s : ℝ} (hs : 0 < s) (W : CSpace d)
    {ξ : Space (d + 1)} (hξ : 0 < height ξ) (hv : ‖slope ξ‖ ≤ P.r₀) {r : ℝ} (hr : 0 ≤ r)
    (hrW : r ≤ ‖W - toC (gradient f (slope ξ))‖) :
    gaussWeight f s W ξ ≤ (height ξ / s) ^ ((d : ℝ) / 2) *
      Real.exp (-(height ξ * s / 2 * (invLow d P * r ^ 2))) := by
  have h1 : invLow d P * r ^ 2 ≤ invForm f (slope ξ) (W - toC (gradient f (slope ξ))) := by
    refine le_trans ?_ (le_invForm hP hf hv _)
    have := invLow_pos d hP
    gcongr
  rw [gaussWeight, neg_mul]
  gcongr

lemma gaussWeight_le_prefactor (hP : P.Valid) (hf : IsChart P f L) {s : ℝ} (hs : 0 < s)
    (W : CSpace d) {ξ : Space (d + 1)} (hξ : 0 < height ξ) (hv : ‖slope ξ‖ ≤ P.r₀) :
    gaussWeight f s W ξ ≤ (height ξ / s) ^ ((d : ℝ) / 2) := by
  have h := gaussWeight_le hP hf hs W hξ hv le_rfl (norm_nonneg _)
  simpa using h

end

lemma le_rpow_one_sub {h ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 ≤ ε) : h ≤ h ^ (1 - ε) := by
  conv_lhs => rw [← Real.rpow_one h]
  exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)

lemma prefactor_sq_le {h s κ κ₂ : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hs : h ≤ s)
    (h2 : h * κ ≤ κ₂) (h3 : κ₂ ≤ h⁻¹) : ((κ / s) ^ ((d : ℝ) / 2)) ^ 2 ≤ h⁻¹ ^ (3 * d) := by
  have hs0 : 0 < s := hh.trans_le hs
  have h4 : κ / s ≤ h⁻¹ ^ 3 := by
    have h5 : κ ≤ h⁻¹ * h⁻¹ := by
      rw [inv_mul_eq_div, le_div_iff₀ hh]
      linarith
    calc κ / s = κ * s⁻¹ := div_eq_mul_inv _ _
      _ ≤ h⁻¹ * h⁻¹ * h⁻¹ := by gcongr
      _ = h⁻¹ ^ 3 := by ring
  have h6 : ((κ / s) ^ ((d : ℝ) / 2)) ^ 2 = (κ / s) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hκ hs0).le, ← Real.rpow_natCast (κ / s) d]
    congr 1
    push_cast
    ring
  rw [h6, pow_mul]
  gcongr

lemma prefactor_le {h s κ κ₂ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hs : h ≤ s)
    (h2 : h * κ ≤ κ₂) (h3 : κ₂ ≤ h⁻¹) : (κ / s) ^ ((d : ℝ) / 2) ≤ h⁻¹ ^ (3 * d) := by
  have h4 := prefactor_sq_le (d := d) hh hκ hs h2 h3
  have h5 : 1 ≤ h⁻¹ ^ (3 * d) := one_le_pow₀ ((one_le_inv₀ hh).2 hh1)
  by_contra h6
  push Not at h6
  nlinarith

lemma toC_apply (u : Space d) (j : Fin d) : toC u j = (u j : ℂ) := rfl

lemma norm_le_of_re {y : CSpace d} {u : Space d} (h : ∀ j, (y j).re = u j) : ‖u‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [← h j]
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2

/-- Modes away from the center of the Gaussian, and all modes if `Im W` is large, are smaller than
every power of `h`. -/
theorem exists_gauss_tail_aux {P : Params} (hP : P.Valid) (N : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L →
      ∀ (h s : ℝ) (W : CSpace d) (v₀ : Space d) (ξ : Space (d + 1)), 0 < h → h < h₀ →
      h ^ (1 - P.ε) ≤ s → ‖v₀‖ ≤ P.r₀ / 2 →
      (∀ j, (W j).re = gradient f v₀ j) → P.κ₁ ≤ h * height ξ → h * height ξ ≤ P.κ₂ →
      ‖slope ξ‖ ≤ P.r₀ →
      (√(h / s) * Real.log h⁻¹ < ‖slope ξ - v₀‖ ∨
        ∃ j, √(h / s) * Real.log h⁻¹ < |(W j).im|) →
      gaussWeight f s W ξ ≤ h ^ N := by
  set c₁ : ℝ := min P.c₀ 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min hP.c₀_pos one_pos
  set a : ℝ := P.κ₁ / 2 * (invLow d P * c₁ ^ 2) with ha
  have ha0 : 0 < a := by
    have := invLow_pos d hP
    have := hP.κ₁_pos
    positivity
  obtain ⟨h₀, h1, h2, H⟩ := exists_threshold ((eventually_le_inv P.κ₂).and
    ((eventually_le_log_inv ((3 * d + N) / a)).and (eventually_le_log_inv 0)))
  refine ⟨h₀, h1, h2, fun f L hf h s W v₀ ξ hh hh₀ hs hv₀ hW hκ₁ hκ₂ hv htail => ?_⟩
  obtain ⟨e1, e2, e3⟩ := H h hh hh₀
  have hh1 : h ≤ 1 := (hh₀.trans h2).le
  have hhs : h ≤ s := (le_rpow_one_sub hh hh1 hP.ε_pos.le).trans hs
  have hs0 : 0 < s := hh.trans_le hhs
  have hκ : 0 < height ξ := (mul_pos_iff_of_pos_left hh).1 (hP.κ₁_pos.trans_le hκ₁)
  set R := Real.log h⁻¹ with hR
  have hr0 : 0 ≤ √(h / s) * R := mul_nonneg (Real.sqrt_nonneg _) e3
  have hrW : c₁ * (√(h / s) * R) ≤ ‖W - toC (gradient f (slope ξ))‖ := by
    rcases htail with h4 | ⟨j, h4⟩
    · have h5 : ‖gradient f v₀ - gradient f (slope ξ)‖ ≤ ‖W - toC (gradient f (slope ξ))‖ := by
        refine norm_le_of_re fun j => ?_
        simp [toC_apply, hW j]
      have h6 := le_norm_gradient_sub hf hv (hv₀.trans (by linarith [hP.r₀_pos]))
      rw [norm_sub_rev (gradient f (slope ξ))] at h6
      refine le_trans ?_ (h6.trans h5)
      exact mul_le_mul (min_le_left _ _) h4.le hr0 hP.c₀_pos.le
    · have h5 : |(W j).im| ≤ ‖W - toC (gradient f (slope ξ))‖ := by
        have h6 := PiLp.norm_apply_le (W - toC (gradient f (slope ξ))) j
        refine le_trans ?_ h6
        have h7 := Complex.abs_im_le_norm ((W - toC (gradient f (slope ξ))) j)
        simpa [toC_apply] using h7
      refine le_trans ?_ (h4.le.trans h5)
      exact mul_le_of_le_one_left hr0 (min_le_right _ _)
  refine (gaussWeight_le hP hf hs0 W hκ hv (mul_nonneg hc₁0.le hr0) hrW).trans ?_
  have h7 : a * R ^ 2 ≤ height ξ * s / 2 * (invLow d P * (c₁ * (√(h / s) * R)) ^ 2) := by
    have h8 : √(h / s) ^ 2 = h / s := Real.sq_sqrt (div_pos hh hs0).le
    have h9 : height ξ * s / 2 * (invLow d P * (c₁ * (√(h / s) * R)) ^ 2) =
        (h * height ξ) / 2 * (invLow d P * c₁ ^ 2) * R ^ 2 := by
      rw [mul_pow, mul_pow, h8]
      field_simp
    rw [h9, ha]
    have := invLow_pos d hP
    gcongr
  calc (height ξ / s) ^ ((d : ℝ) / 2) *
        Real.exp (-(height ξ * s / 2 * (invLow d P * (c₁ * (√(h / s) * R)) ^ 2)))
      ≤ h⁻¹ ^ (3 * d) * Real.exp (-(a * R ^ 2)) := by
        gcongr
        exact prefactor_le hh hh1 hκ hhs hκ₂ e1
    _ = Real.exp ((3 * d : ℕ) * R - a * R ^ 2) := by
        rw [inv_pow_eq_exp hh, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (-(N * R)) := by
        rw [Real.exp_le_exp]
        rw [div_le_iff₀ ha0] at e2
        push_cast
        nlinarith
    _ = h ^ N := (pow_eq_exp_neg_mul_log_inv hh N).symm

end BoundsAux

end ReverseSquareKnapp
