-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.Extension

/-! # Comparison of Lorentz indices -/

@[expose] public section

namespace ReverseSquareKnapp

/-- The reciprocal `1/u` for `u ∈ [1, ∞]`, with `1/∞ = 0`. -/
noncomputable def lorentzInvExp (u : ENNReal) : ℝ :=
  if u = ⊤ then 0 else (u.toReal)⁻¹

/-- The reciprocal is strictly decreasing on `[1, ∞]`. -/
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

/-- If `c₂ J^{1/w} ≤ M c₁ J^{1/u}` for all integers `J ≥ 1`, then `u ≤ w`. -/
theorem index_le_of_forall_rpow_le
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

end ReverseSquareKnapp
