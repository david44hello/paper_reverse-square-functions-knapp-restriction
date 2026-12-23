-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Current
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Energy.Bounds.Mass
public import ReverseSquareKnapp.Energy.Bounds.Flux

/-! # Polynomial bounds of the density, and the flux through the wall -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Setup

open CurrentAux BoundsAux

/-- Upper and lower polynomial bounds of the density. -/
theorem exists_density_bounds {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ x ∈ regionBody S.times S.wall,
        S.h ^ (51 * (d + 1)) ≤ S.density x ∧ S.density x ≤ S.h⁻¹ ^ (6 * (d + 1)) := by
  obtain ⟨C₁, h₁, hC₁, hh₁, H₁⟩ := exists_fiber_bounds hd hP
  obtain ⟨C₂, hC₂, H₂⟩ := exists_sum_sq_le (d := d) hP
  obtain ⟨C₃, hC₃, H₃⟩ := exists_avg_integral_le (d := d) hP hd
  obtain ⟨h₀, h0, h01, H⟩ := exists_threshold (((eventually_le_inv P.κ₂).and
    (eventually_le_inv (9 * C₁))).and (((eventually_le_inv (C₃ * C₂)).and
    (eventually_le_inv 2)).and ((eventually_lt_small hh₁).and
    (eventually_mul_rpow_le hP.ε_pos P.Cv hP.r₀_pos))))
  refine ⟨h₀, h0, h01, fun S hS x hx => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H S.h hS.h_pos hS.h_lt
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans h01
  have hS1 : S.Meets P 1 := Meets_mono hS hh1
  have hi1 : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  obtain ⟨b1, b2, b3, b4⟩ := body_facts hP hS hx
  obtain ⟨f1, f2, -⟩ := H₁ S (Meets_mono hS e5) x hx
  have hs0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 b4.1
  have hhs : S.h ≤ ‖tauOf x‖ := (le_rpow_one_sub hh hh1.le hP.ε_pos.le).trans b1.le
  have hK := hS.one_le_K
  constructor
  · have g1 : (S.h ^ (d + 1) : ℝ) ≤ mooreDet (d + 1) (fiberHess S.wall x) := by
      have g2 : 0 ≤ (C₁ * ‖tauOf x‖ ^ 2)⁻¹ := by positivity
      have g3 := mooreDet_mono (qPos_one_flux.smul g2) f1
      rw [mooreDet_smul_one] at g3
      refine le_trans (pow_le_pow_left₀ hh.le ?_ _) g3
      rw [le_inv_comm₀ hh (by positivity)]
      calc C₁ * ‖tauOf x‖ ^ 2 ≤ C₁ * 3 ^ 2 := by gcongr
        _ = 9 * C₁ := by ring
        _ ≤ S.h⁻¹ := e2
    calc S.h ^ (51 * (d + 1)) = 1 * (0 + S.h ^ (50 * (d + 1)) * S.h ^ (d + 1)) := by ring
      _ ≤ S.density x := by
          rw [density]
          have g4 := mul_nonneg (cut_nonneg S x) (avgDensity_nonneg S x)
          gcongr
  · have g1 : S.avgDensity x ≤ C₃ * (S.h⁻¹ ^ (3 * d) * (C₂ * S.h⁻¹ ^ (2 * (d + 1)))) := by
      refine H₃ S hS1 _ _ (fun q => Finset.sum_nonneg fun j _ => by positivity) fun q => ?_
      have g2 : √(S.h⁻¹ ^ (3 * d)) ^ 2 = S.h⁻¹ ^ (3 * d) := Real.sq_sqrt (by positivity)
      rw [← g2]
      refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le _ _) 2).trans (sum_sq_modeB_le hP hS b4 q (fun ξ hξ => ?_) (H₂ S hS1))
      have g3 := height_pos_of_meets hP hS hξ
      refine Real.le_sqrt_of_sq_le ?_
      refine (pow_le_pow_left₀ (gaussWeight_nonneg hs0.le _ g3.le) (gaussWeight_le_prefactor hP
        hS.chart hs0 _ g3 ((hS.slope_le ξ hξ).trans e6)) 2).trans ?_
      exact prefactor_sq_le hh g3 hhs (hS.height_mem ξ hξ).2 e1
    have g5 : S.cut x * S.avgDensity x ≤
        C₃ * (S.h⁻¹ ^ (3 * d) * (C₂ * S.h⁻¹ ^ (2 * (d + 1)))) := by
      refine le_trans ?_ g1
      exact mul_le_of_le_one_left (avgDensity_nonneg S x) (cut_le_one S x)
    have g6 : S.h ^ (50 * (d + 1)) ≤ S.h ^ (d + 1) :=
      pow_le_pow_of_le_one hh.le hh1.le (by omega)
    have g7 : 0 ≤ mooreDet (d + 1) (fiberHess S.wall x) :=
      (null_line hP hS b4).2.2.2.2.2.2.1.mooreDet_pos.le
    have g8 : S.h⁻¹ ^ (d + 1) * S.h ^ (d + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]
    have g9 : C₁ ≤ S.h⁻¹ := by linarith
    calc S.density x ≤ S.h⁻¹ ^ (d + 1) * (C₃ * (S.h⁻¹ ^ (3 * d) * (C₂ * S.h⁻¹ ^ (2 * (d + 1)))) +
          S.h ^ (d + 1) * (C₁ * S.h⁻¹ ^ (2 * (d + 1)))) := by
          rw [density]
          have g4 := mul_nonneg (cut_nonneg S x) (avgDensity_nonneg S x)
          refine mul_le_mul hS.K_le ?_ (by positivity) (by positivity)
          exact add_le_add g5 (mul_le_mul g6 f2 g7 (by positivity))
      _ = (C₃ * C₂) * S.h⁻¹ ^ (6 * d + 3) + (S.h⁻¹ ^ (d + 1) * S.h ^ (d + 1)) *
          (C₁ * S.h⁻¹ ^ (2 * d + 2)) := by ring
      _ ≤ S.h⁻¹ * S.h⁻¹ ^ (6 * d + 3) + 1 * (S.h⁻¹ * S.h⁻¹ ^ (2 * d + 2)) := by
          rw [g8]
          gcongr
      _ = S.h⁻¹ ^ (6 * d + 4) + S.h⁻¹ ^ (2 * d + 3) := by ring
      _ ≤ S.h⁻¹ ^ (6 * d + 4) + S.h⁻¹ ^ (6 * d + 4) := by
          have g10 := pow_le_pow_right₀ hi1 (show 2 * d + 3 ≤ 6 * d + 4 by omega)
          linarith
      _ = 2 * S.h⁻¹ ^ (6 * d + 4) := by ring
      _ ≤ S.h⁻¹ * S.h⁻¹ ^ (6 * d + 4) := by gcongr
      _ = S.h⁻¹ ^ (6 * d + 5) := by ring
      _ ≤ S.h⁻¹ ^ (6 * (d + 1)) := pow_le_pow_right₀ hi1 (by omega)

/-- The flux of the current through the wall is smaller than every power of `h`. -/
theorem exists_flux_bound {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) (N : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ x ∈ regionBody S.times S.wall, S.wall x = 0 →
        |qForm (S.current x) (gradQ S.wall x)| ≤ S.h ^ N := by
  obtain ⟨C₁, h₁, hC₁, hh₁, H₁⟩ := exists_fiber_bounds hd hP
  obtain ⟨C₂, hC₂, H₂⟩ := exists_sum_sq_le (d := d) hP
  obtain ⟨C₃, hC₃, H₃⟩ := exists_avg_integral_le (d := d) hP hd
  obtain ⟨h₂, hh₂, -, H₄⟩ := exists_wall_tail (d := d) hP (N + 3 * (d + 1) + 3)
  set D : ℝ := (d + 2) * liftBound P ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨h₀, h0, h01, H⟩ := exists_threshold ((eventually_le_inv (C₃ * D * C₂ * C₁)).and
    ((eventually_lt_small hh₁).and ((eventually_lt_small hh₂).and
    (eventually_mul_rpow_le hP.ε_pos P.Cv hP.r₀_pos))))
  refine ⟨h₀, h0, h01, fun S hS x hx hwall => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := H S.h hS.h_pos hS.h_lt
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans h01
  have hS1 : S.Meets P 1 := Meets_mono hS hh1
  have hi1 : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  obtain ⟨b1, b2, b3, b4⟩ := body_facts hP hS hx
  obtain ⟨-, -, -, f4, -⟩ := H₁ S (Meets_mono hS e2) x hx
  have hfin := finite_of_meets hd hP le_rfl hS1
  set G := gradQ S.wall x with hG
  have g1 : qForm (S.current x) G = S.K * (S.cut x * qForm (S.avgMat x) G) := by
    have g2 : qForm (mooreCof (hessQ S.wall x)) G = 0 := by
      rw [qForm, (null_line hP hS b4).2.2.2.2.2.2.2.1]
      simp
    rw [current, qForm_smul, qForm_add, qForm_smul, qForm_smul, g2, mul_zero, add_zero]
  have g3 : 0 ≤ qForm (S.avgMat x) G := (qPos_avgMat S x).2 G
  rw [g1, abs_of_nonneg (mul_nonneg (zero_le_one.trans hS.one_le_K)
    (mul_nonneg (cut_nonneg S x) g3))]
  by_cases hcut : S.cut x = 0
  · rw [hcut, zero_mul, mul_zero]
    positivity
  set m : ℝ := S.h ^ (N + 3 * (d + 1) + 3) with hm
  have g4 : qForm (S.avgMat x) G ≤ C₃ * (D * (m ^ 2 * (C₂ * S.h⁻¹ ^ (2 * (d + 1)))) *
      (C₁ * S.h⁻¹ ^ 2)) := by
    rw [qForm_avgMat]
    refine H₃ S hS1 _ _ (fun q => Finset.sum_nonneg fun j _ => (qPos_qOuter _).2 G) fun q => ?_
    have g5 : ∑ μ, ‖G μ‖ ^ 2 ≤ C₁ * S.h⁻¹ ^ 2 := by
      refine f4.trans ?_
      have g6 : S.b⁻¹ ≤ S.h⁻¹ :=
        inv_anti₀ hh (le_rpow_one_sub hh hh1.le (hS.ε_eq ▸ hP.ε_pos.le))
      have g7 : 0 ≤ S.b⁻¹ := (inv_pos.2 (b_pos_of_meets hS)).le
      gcongr
    have g8 := sum_sq_modeB_le hP hS b4 q (m := m)
      (fun ξ hξ => H₄ S (Meets_mono hS e3) x hx hwall hcut ξ hξ) (H₂ S hS1)
    calc ∑ j, qForm (waveMat S.f S.L S.Λ (twist q (S.c j)) x) G
        ≤ ∑ j, (D * (∑ ξ ∈ S.Λ, ‖modeB S.f (twist q (S.c j)) x ξ‖) ^ 2) * ∑ μ, ‖G μ‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => qForm_waveMat_le hP hS.chart (fun ξ hξ =>
            (hS.slope_le ξ hξ).trans e4) _ b4 G
      _ = D * (∑ j, (∑ ξ ∈ S.Λ, ‖modeB S.f (twist q (S.c j)) x ξ‖) ^ 2) * ∑ μ, ‖G μ‖ ^ 2 := by
          rw [Finset.mul_sum Finset.univ _ D, ← Finset.sum_mul]
      _ ≤ _ := by gcongr
  have g9 : S.h⁻¹ ^ (3 * (d + 1) + 2) * S.h ^ (3 * (d + 1) + 2) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]
  have g10 : m ≤ 1 := pow_le_one₀ hh.le hh1.le
  have g11 : S.h⁻¹ * S.h = 1 := inv_mul_cancel₀ hh.ne'
  calc S.K * (S.cut x * qForm (S.avgMat x) G)
      ≤ S.h⁻¹ ^ (d + 1) * (C₃ * (D * (m ^ 2 * (C₂ * S.h⁻¹ ^ (2 * (d + 1)))) *
          (C₁ * S.h⁻¹ ^ 2))) := by
        refine mul_le_mul hS.K_le ((mul_le_of_le_one_left g3 (cut_le_one S x)).trans g4)
          (mul_nonneg (cut_nonneg S x) g3) (by positivity)
    _ = (C₃ * D * C₂ * C₁) * S.h⁻¹ ^ (3 * (d + 1) + 2) * (m * m) := by ring
    _ ≤ S.h⁻¹ * S.h⁻¹ ^ (3 * (d + 1) + 2) * (m * 1) := by gcongr
    _ = (S.h⁻¹ * S.h) * (S.h⁻¹ ^ (3 * (d + 1) + 2) * S.h ^ (3 * (d + 1) + 2)) * S.h ^ N := by
        rw [hm]
        ring
    _ = S.h ^ N := by rw [g9, g11, one_mul, one_mul]

/-- Modes whose slope is far from `Re W` at the scale `(h/s)^{1/2} log(1/h)`, and all modes if `Im W` is
large at this scale, are smaller than every power of `h`. -/
theorem exists_gauss_tail {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) (N : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L →
      ∀ (h s : ℝ) (W : CSpace d) (v₀ : Space d) (ξ : Space (d + 1)), 0 < h → h < h₀ →
      h ^ (1 - P.ε) ≤ s → s ≤ 3 → ‖W‖ ≤ P.w₀ → ‖v₀‖ ≤ P.r₀ / 2 →
      (∀ j, (W j).re = gradient f v₀ j) → P.κ₁ ≤ h * height ξ → h * height ξ ≤ P.κ₂ →
      ‖slope ξ‖ ≤ P.r₀ →
      (√(h / s) * Real.log h⁻¹ < ‖slope ξ - v₀‖ ∨
        ∃ j, √(h / s) * Real.log h⁻¹ < |(W j).im|) →
      gaussWeight f s W ξ ≤ h ^ N := by
  obtain ⟨h₀, h1, h2, H⟩ := exists_gauss_tail_aux (d := d) hP N
  exact ⟨h₀, h1, h2, fun f L hf h s W v₀ ξ e1 e2 e3 _ _ e4 e5 e6 e7 e8 e9 =>
    H f L hf h s W v₀ ξ e1 e2 e3 e4 e5 e6 e7 e8 e9⟩

end Setup

end ReverseSquareKnapp
