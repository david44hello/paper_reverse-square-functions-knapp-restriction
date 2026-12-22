-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Initial.Density
public import ReverseSquareKnapp.Energy.Initial.Envelope
public import ReverseSquareKnapp.Energy.GaussKernel
public import ReverseSquareKnapp.Energy.Fiber
public import ReverseSquareKnapp.Energy.FiberAlgebra

/-! # The density of a setup is bounded by the envelope of the angular average -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {d : ℕ}

/-- The angular average of a setup at the time `T`. -/
noncomputable def setupAvg (S : Setup d) (T : ℝ) : Space (d + 1) → ℝ :=
  angAvg S.h S.ρ S.Λ fun j => phaseCoef S.f T (S.c j)

theorem norm_tauOf_joinSlot (z : Space 3) (Y : Slot (d + 1)) :
    ‖tauOf (joinSlot z Y)‖ = axisDist z := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rfl

theorem norm_slopeVar_le {S : Setup d} (h0 : 0 < S.w₀) {x : Slot (d + 2)} (hx : S.wall x ≤ 0) :
    ‖slopeVar x‖ ≤ S.w₀ := by
  have h1 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 ≤ 1 := by
    have h2 : S.wall x = ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖S.qVar x‖ ^ 2 - 1 := rfl
    nlinarith [sq_nonneg ‖S.qVar x‖]
  rw [div_le_one (by positivity)] at h1
  exact (sq_le_sq₀ (norm_nonneg _) h0.le).1 h1

theorem wall_ge {S : Setup d} (x : Slot (d + 2)) : -1 ≤ S.wall x := by
  have h2 : S.wall x = ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖S.qVar x‖ ^ 2 - 1 := rfl
  have h3 : 0 ≤ ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖S.qVar x‖]

/-- The density bound: with `σ = s / h`, the density is at most
`C K s^{-2d} σ^{6d+13}` times the envelope at the scale `D s`. -/
theorem exists_density_le (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ z ∈ S.times, ∀ Y : Slot (d + 1), S.wall (joinSlot z Y) ≤ 0 →
        S.density (joinSlot z Y) ≤ C * S.K * (axisDist z / S.h) ^ (6 * d + 13) *
          (axisDist z)⁻¹ ^ (2 * d) *
            envelope (D * axisDist z) (setupAvg S (z 0)) (posPart Y) := by
  obtain ⟨C₁, h₁, hC₁, hh₁, hh₁1, H₁⟩ := exists_gauss_forward hd hP
  obtain ⟨C₂, h₂, hC₂, hh₂, H₂⟩ := Setup.exists_fiber_bounds hd hP
  obtain ⟨C₃, hC₃, H₃⟩ := exists_bump_bounds (d + 1)
  obtain ⟨C₄, hC₄, H₄⟩ := exists_envelope (d + 1)
  refine ⟨C₁ * C₃ * D ^ (d + 1) + C₂ * 9 ^ d, min h₁ h₂, ?_, lt_min hh₁ hh₂,
    (min_le_left _ _).trans_lt hh₁1, fun S hS z hz Y hY => ?_⟩
  · have h1 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ C₁ * C₃ * D ^ (d + 1) := by positivity
    nlinarith
  have hh := hS.h_pos
  have hhlt : S.h < h₁ := hS.h_lt.trans_le (min_le_left _ _)
  have hh1 : S.h < 1 := hhlt.trans hh₁1
  have hS2 : S.Meets P h₂ := { hS with h_lt := hS.h_lt.trans_le (min_le_right _ _) }
  set s := axisDist z with hs
  have hbs : S.h ^ (1 - P.ε) ≤ s := by
    have := hz.1
    rw [Setup.b, hS.ε_eq] at this
    exact this.le
  have hs3 : s ≤ 3 := hz.2.le
  have hhs : S.h ≤ s := by
    refine le_trans ?_ hbs
    have h1 : 1 - P.ε ≤ 1 := by linarith [hP.ε_pos]
    calc S.h = S.h ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ S.h ^ (1 - P.ε) := Real.rpow_le_rpow_of_exponent_ge hh hh1.le h1
  have hs0 : 0 < s := hh.trans_le hhs
  set x := joinSlot z Y with hx
  have hxb : x ∈ regionBody S.times S.wall := by
    refine ⟨?_, hY⟩
    rw [hx, timePart_joinSlot]
    exact hz
  have htau : ‖tauOf x‖ = s := norm_tauOf_joinSlot z Y
  have hx00 : x (0, 0) = z 0 := rfl
  have hpx : posPart (fiberPart x) = posPart Y := by rw [hx, fiberPart_joinSlot]
  have hw₀ : 0 < S.w₀ := by rw [hS.w₀_eq]; exact hP.w₀_pos
  have hW : ‖slopeVar x‖ ≤ P.w₀ := by
    rw [← hS.w₀_eq]
    exact norm_slopeVar_le hw₀ hY
  have hfreq : ∀ ξ ∈ S.Λ, P.κ₁ ≤ S.h * height ξ ∧ S.h * height ξ ≤ P.κ₂ ∧
      ‖slope ξ‖ ≤ P.Cv * S.h ^ P.ε := fun ξ hξ =>
    ⟨(hS.height_mem ξ hξ).1, (hS.height_mem ξ hξ).2, hS.slope_le ξ hξ⟩
  have hρ : 0 < S.ρ := by rw [hS.ρ_eq]; exact hP.ρ_pos
  have hρ' : S.ρ < 1 / 4 := by rw [hS.ρ_eq]; exact hP.ρ_lt
  have := isFiniteMeasure_angular hd hρ hρ' hh hh1
  obtain ⟨hsm, hpos, hint, -, -, -, hconv, -⟩ := H₃ S.h hh
  set F := setupAvg S (z 0) with hF
  have hFm : Measurable F := measurable_angAvg S.Λ _
  have hF0 : ∀ X, 0 ≤ F X := angAvg_nonneg S.Λ _
  have hDs : 0 < D * s := by positivity
  have hsDs : s ≤ D * s := le_mul_of_one_le_left hs0.le hD
  obtain ⟨hE1, -, -, hEh, -⟩ := H₄ (D * s) _ F hDs hFm hF0 (angAvg_le S.Λ _)
  set E := envelope (D * s) F (posPart Y) with hE
  have hE1' : 1 ≤ E := hE1 _
  have hσ : 1 ≤ s / S.h := (one_le_div hh).2 hhs
  -- the averaged part
  have havg : S.avgDensity x ≤ C₁ * C₃ * D ^ (d + 1) * (s / S.h) ^ (6 * d + 13) *
      s⁻¹ ^ (2 * d) * E := by
    rw [avgDensity_eq, htau, hx00, hpx]
    have k1 := avg_le hd (Bq := C₁ * (S.h * s)⁻¹ ^ d * (s / S.h) ^ (4 * d + 12)) (C := C₃) hρ hρ' hh hh1
      (by positivity) (by positivity) hint hsm.continuous (fun x => (hpos x).le) hconv S.Λ
      (fun j => phaseCoef S.f (z 0) (S.c j)) (fun ξ => (gaussWeight S.f s (slopeVar x) ξ : ℂ))
      (fun a X => H₁ S.f S.L hS.chart S.h s (slopeVar x) S.Λ a X hh hhlt hbs hs3 hW hfreq) (posPart Y)
    refine k1.trans ?_
    have k2 := hEh S.h hh (hhs.trans hsDs) (posPart Y)
    calc C₁ * (S.h * s)⁻¹ ^ d * (s / S.h) ^ (4 * d + 12) * C₃ *
          ∫ y, bump (d + 1) S.h y * F (posPart Y - y)
        ≤ C₁ * (S.h * s)⁻¹ ^ d * (s / S.h) ^ (4 * d + 12) * C₃ * ((D * s / S.h) ^ (d + 1) * E) := by
          gcongr
      _ = _ := by
          have k3 : (S.h * s)⁻¹ ^ d = s⁻¹ ^ (2 * d) * (s / S.h) ^ d := by
            rw [pow_mul, ← mul_pow]
            congr 1
            field_simp
          rw [k3, mul_div_assoc, mul_pow D]
          ring
  have hcut0 : 0 ≤ S.cut x := Real.smoothTransition.nonneg _
  have hcut1 : S.cut x ≤ 1 := Real.smoothTransition.le_one _
  have hM : 0 ≤ C₁ * C₃ * D ^ (d + 1) * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E := by positivity
  have hpart1 : S.cut x * S.avgDensity x ≤
      C₁ * C₃ * D ^ (d + 1) * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E := by
    calc S.cut x * S.avgDensity x ≤ S.cut x *
          (C₁ * C₃ * D ^ (d + 1) * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E) :=
          mul_le_mul_of_nonneg_left havg hcut0
      _ ≤ _ := mul_le_of_le_one_left hM hcut1
  -- the regularizer
  have hpart2 : S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x) ≤
      C₂ * 9 ^ d * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E := by
    have k4 := (H₂ S hS2 x hxb).2.1
    calc S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x)
        ≤ S.h ^ (50 * (d + 1)) * (C₂ * S.h⁻¹ ^ (2 * (d + 1))) := by gcongr
      _ = C₂ * S.h ^ (48 * (d + 1)) := by
          have k5 : S.h ^ (50 * (d + 1)) = S.h ^ (48 * (d + 1)) * S.h ^ (2 * (d + 1)) := by
            rw [← pow_add]
            congr 1
            ring
          rw [k5, inv_pow]
          field_simp
      _ ≤ C₂ * (9 ^ d * 1 * s⁻¹ ^ (2 * d) * 1) := by
          gcongr
          have k6 : (1 : ℝ) ≤ 9 ^ d * 1 * s⁻¹ ^ (2 * d) * 1 := by
            rw [mul_one, mul_one, pow_mul, ← mul_pow]
            refine one_le_pow₀ ?_
            rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
            nlinarith
          exact (pow_le_one₀ hh.le hh1.le).trans k6
      _ ≤ C₂ * (9 ^ d * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E) := by
          have k7 : (1 : ℝ) ≤ (s / S.h) ^ (6 * d + 13) := one_le_pow₀ hσ
          gcongr
      _ = _ := by ring
  have hK : 0 ≤ S.K := zero_le_one.trans hS.one_le_K
  calc S.density x = S.K * (S.cut x * S.avgDensity x +
        S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x)) := rfl
    _ ≤ S.K * (C₁ * C₃ * D ^ (d + 1) * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E +
        C₂ * 9 ^ d * (s / S.h) ^ (6 * d + 13) * s⁻¹ ^ (2 * d) * E) := by gcongr
    _ = _ := by ring

end ReverseSquareKnapp.InitialStep
