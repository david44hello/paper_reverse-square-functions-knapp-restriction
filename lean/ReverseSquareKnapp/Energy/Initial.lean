-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Potential
public import ReverseSquareKnapp.Energy.AngularInput
public import ReverseSquareKnapp.Energy.GaussKernel
public import ReverseSquareKnapp.Energy.Initial.Depth
public import ReverseSquareKnapp.Energy.Initial.Input

/-! # The upper bound (7.2) of the energy near initial time -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Setup

/-- (7.2). The exponent `m` depends only on the dimension. -/
theorem exists_initial {d : ℕ} (hd : 1 ≤ d) : ∃ m : ℝ, 0 ≤ m ∧ ∀ {P : Params}, P.Valid →
    ∀ CR : ℝ, ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 = 1 → ∀ u, S.IsPotential P u →
      ∀ z : Space 3, S.b < axisDist z → ‖z‖ ≤ CR * S.b →
        S.energy u z ≤ C * S.b ^ 2 * S.K ^ 2 *
          S.h ^ (-(m * P.ε + 2 * ((d : ℝ) + 1) / d * P.ρ)) *
          ∫ X in torusCell S.O S.ℓ, (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d) := by
  have hm0 : (0 : ℝ) ≤ ((2 * (6 * d + 13) : ℕ) : ℝ) +
      (2 * d + 6 : ℝ) * (2 * (((d : ℝ) + 1) / d)) := by positivity
  refine ⟨_, hm0, fun {P} hP CR => ?_⟩
  obtain ⟨C₀, h₁, hC₀, hh₁, H₁⟩ := exists_fiber_bounds hd hP
  obtain ⟨C₄, hC₄, H₄⟩ := InitialStep.exists_envelope (d + 1)
  set D : ℝ := 216 * C₄ ^ 2 * ((d + 1 : ℕ) : ℝ) * C₀ with hD
  have hD1 : 1 ≤ D := by
    have k1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 d
    have k2 : 1 ≤ C₄ ^ 2 := one_le_pow₀ hC₄
    calc (1 : ℝ) ≤ 216 * 1 * 1 * 1 := by norm_num
      _ ≤ D := by rw [hD]; gcongr
  obtain ⟨C₂, h₂, hC₂, hh₂, hh₂1, H₂⟩ := InitialStep.exists_density_le hd hP hD1
  obtain ⟨Vv, h₃, -, hh₃, -, H₃⟩ := exists_solution hd hP
  obtain ⟨h₅, hh₅, -, H₅⟩ := exists_energy_depth hd hP
  obtain ⟨C₆, h₆, hC₆, hh₆, -, H₆⟩ := InitialStep.exists_envelope_integral hd hP CR
  set h₇ : ℝ := ((|CR| + 1) ^ 2)⁻¹ with hh₇
  have hh₇0 : 0 < h₇ := by positivity
  set N : ℕ := 2 * (6 * d + 13) with hN
  refine ⟨4 ^ (d + 1) * (2 * C₀) * C₂ ^ 2 * (|CR| + 1) ^ N * C₆,
    min h₁ (min h₂ (min h₃ (min h₅ (min h₆ h₇)))), by positivity, by positivity,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hh₂1, fun S hS hmass u hu z hbz hzR => ?_⟩
  have m1 := InitialStep.Meets.mono hS (min_le_left _ _)
  have m1' := InitialStep.Meets.mono hS (min_le_right _ _)
  have m2 := InitialStep.Meets.mono m1' (min_le_left _ _)
  have m2' := InitialStep.Meets.mono m1' (min_le_right _ _)
  have m3 := InitialStep.Meets.mono m2' (min_le_left _ _)
  have m3' := InitialStep.Meets.mono m2' (min_le_right _ _)
  have m5 := InitialStep.Meets.mono m3' (min_le_left _ _)
  have m5' := InitialStep.Meets.mono m3' (min_le_right _ _)
  have m6 := InitialStep.Meets.mono m5' (min_le_left _ _)
  have m7 := InitialStep.Meets.mono m5' (min_le_right _ _)
  have hh := hS.h_pos
  have hh1 : S.h < 1 := m2.h_lt.trans hh₂1
  have hb0 : 0 < S.b := by rw [b]; positivity
  have hbh : S.b = S.h ^ (-P.ε) * S.h := by
    rw [b, hS.ε_eq, ← Real.rpow_add_one hh.ne']
    congr 1
    ring
  have hhb : S.h ≤ S.b := by
    rw [hbh]
    exact le_mul_of_one_le_left hh.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le
      (by linarith [hP.ε_pos]))
  -- the point lies in the time domain
  set s := axisDist z with hs
  have hsz : s ≤ ‖z‖ := by
    rw [hs, axisDist, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0)]
  have hs0 : 0 < s := hb0.trans hbz
  have hCRb : CR * S.b ≤ |CR| * S.b := mul_le_mul_of_nonneg_right (le_abs_self CR) hb0.le
  have hsb : s ≤ (|CR| + 1) * S.b := by nlinarith
  have hbhalf : S.b ≤ √S.h := by
    rw [b, Real.sqrt_eq_rpow, hS.ε_eq]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith [hP.ε_lt])
  have hsqrt : (|CR| + 1) * √S.h ≤ 1 := by
    have k1 : √S.h ≤ (|CR| + 1)⁻¹ := by
      rw [Real.sqrt_le_left (by positivity), inv_pow]
      exact m7.h_lt.le
    calc (|CR| + 1) * √S.h ≤ (|CR| + 1) * (|CR| + 1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hz : z ∈ S.times := by
    refine ⟨hbz, ?_⟩
    calc s ≤ (|CR| + 1) * S.b := hsb
      _ ≤ (|CR| + 1) * √S.h := by gcongr
      _ < 3 := by linarith
  -- the envelope
  have hρ : 0 < S.ρ := by rw [hS.ρ_eq]; exact hP.ρ_pos
  have hρ' : S.ρ < 1 / 4 := by rw [hS.ρ_eq]; exact hP.ρ_lt
  have := InitialStep.isFiniteMeasure_angular hd hρ hρ' hh hh1
  have hℓ : 0 < S.ℓ := by rw [hS.ℓ_eq]; exact hP.ℓ_pos
  have hDs : 0 < D * s := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set F := InitialStep.setupAvg S (z 0) with hF
  obtain ⟨hE1, hEB, hEc, -, hEd⟩ := H₄ (D * s) _ F hDs (InitialStep.measurable_angAvg S.Λ _)
    (InitialStep.angAvg_nonneg S.Λ _) (InitialStep.angAvg_le S.Λ _)
  have hEp : LatticePeriodic S.O S.ℓ (InitialStep.envelope (D * s) F) :=
    InitialStep.envelope_periodic (InitialStep.angAvg_periodic S.Λ _ hℓ hS.lattice) _
  set E := InitialStep.envelope (D * s) F with hE
  obtain ⟨v0, v1, v2⟩ := hEd ((d : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
  have hE0 : ∀ X, 0 < E X := fun X => zero_lt_one.trans_le (hE1 X)
  set Q : ℝ := C₂ * S.K * (s / S.h) ^ (6 * d + 13) with hQ
  have hK := hS.one_le_K
  have hσ1 : 1 ≤ s / S.h := (one_le_div hh).2 (hhb.trans hbz.le)
  have hQ1 : 1 ≤ Q := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ Q := by
          rw [hQ]
          have := one_le_pow₀ (n := 6 * d + 13) hσ1
          gcongr
  have hdens : ∀ Y, S.wall (joinSlot z Y) ≤ 0 → S.density (joinSlot z Y) ≤
      Q * s⁻¹ ^ (2 * d) * E (posPart Y) := H₂ S m2 z hz
  have hpowd : ∀ X, (E X ^ ((d : ℝ)⁻¹)) ^ d = E X := fun X =>
    Real.rpow_inv_natCast_pow (hE0 X).le (by omega)
  obtain ⟨Dm, -, hreg, hw, -⟩ := H₃ S m3 u hu
  have hsmall : 216 * (C₄ / (D * s)) ^ 2 * ((d + 1 : ℕ) : ℝ) * (C₀ * s ^ 2) ≤ 1 := by
    have k1 : 216 * (C₄ / (D * s)) ^ 2 * ((d + 1 : ℕ) : ℝ) * (C₀ * s ^ 2) = D / D ^ 2 := by
      rw [show D / D ^ 2 = (216 * C₄ ^ 2 * ((d + 1 : ℕ) : ℝ) * C₀) / D ^ 2 by rw [← hD]]
      field_simp
    rw [k1, div_le_one (by positivity)]
    nlinarith
  have hbar := InitialStep.barrier_le hP hS hu hreg hw hC₀
    (fun x hx => ⟨(H₁ S m1 x hx).1, (H₁ S m1 x hx).2.2.1, by
      obtain ⟨v, a1, a2, -⟩ := (H₁ S m1 x hx).2.2.2.2
      exact ⟨v, a1, a2⟩⟩) hz hs0 v0 (fun X => Real.rpow_pos_of_pos (hE0 X) _)
    (fun X k => by simp only [hEp X k]) (by positivity) v1 v2 hsmall hQ1 hd
    (fun Y hY => by rw [hpowd]; exact hdens Y hY)
  have hdepth := InitialStep.depth_le hd hP hS hu hreg hz hs0 hEc hE1 hEB (zero_le_one.trans hC₀)
    (zero_le_one.trans hQ1) hdens hbar
  have hT : |z 0| ≤ CR * S.b := (PiLp.norm_apply_le z 0).trans hzR
  have hint := H₆ S m6 hmass (z 0) (D * s) hT hDs
  set I := ∫ X in torusCell S.O S.ℓ, (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun X => Real.rpow_nonneg (by positivity) _
  -- the powers of `h`
  have hσ : s / S.h ≤ (|CR| + 1) * S.h ^ (-P.ε) := by
    rw [div_le_iff₀ hh, mul_assoc, ← hbh]
    exact hsb
  have hQ2 : Q ^ 2 ≤ C₂ ^ 2 * S.K ^ 2 * ((|CR| + 1) ^ N * S.h ^ (-((N : ℝ) * P.ε))) := by
    have k1 : (S.h ^ (-P.ε)) ^ N = S.h ^ (-((N : ℝ) * P.ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
      congr 1
      ring
    rw [← k1]
    calc Q ^ 2 = C₂ ^ 2 * S.K ^ 2 * (s / S.h) ^ N := by
          rw [hQ, hN, mul_pow, mul_pow, ← pow_mul, mul_comm (6 * d + 13) 2]
      _ ≤ C₂ ^ 2 * S.K ^ 2 * ((|CR| + 1) * S.h ^ (-P.ε)) ^ N := by gcongr
      _ = _ := by rw [mul_pow (|CR| + 1)]
  set e₁ : ℝ := (2 * d + 6 : ℝ) * (2 * (((d : ℝ) + 1) / d)) * P.ε +
    2 * ((d : ℝ) + 1) / d * P.ρ with he₁
  have hexp : S.h ^ (-(((N : ℝ) + (2 * d + 6 : ℝ) * (2 * (((d : ℝ) + 1) / d))) * P.ε +
      2 * ((d : ℝ) + 1) / d * P.ρ)) = S.h ^ (-((N : ℝ) * P.ε)) * S.h ^ (-e₁) := by
    rw [← Real.rpow_add hh, he₁]
    congr 1
    ring
  rw [hexp]
  calc S.energy u z ≤ S.depth u z := (H₅ S m5 u hu z hz).1
    _ ≤ 4 ^ (d + 1) * (2 * C₀) * S.b ^ 2 * Q ^ 2 *
        ∫ X in torusCell S.O S.ℓ, E X ^ (((d : ℝ) + 1) / d) := hdepth
    _ ≤ 4 ^ (d + 1) * (2 * C₀) * S.b ^ 2 *
        (C₂ ^ 2 * S.K ^ 2 * ((|CR| + 1) ^ N * S.h ^ (-((N : ℝ) * P.ε)))) *
          (C₆ * S.h ^ (-e₁) * I) := by
        have k1 : 0 ≤ ∫ X in torusCell S.O S.ℓ, E X ^ (((d : ℝ) + 1) / d) :=
          integral_nonneg fun X => Real.rpow_nonneg (hE0 X).le _
        gcongr
    _ = _ := by ring

end Setup

end ReverseSquareKnapp
