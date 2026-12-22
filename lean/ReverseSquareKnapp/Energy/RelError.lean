-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds
public import ReverseSquareKnapp.Energy.RelError.Average

/-! # The relative error (5.2) -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace RelErrorAux

open CurrentAux BoundsAux

/-- The regularizer absorbs the negligible errors. -/
lemma absorb {n : ℕ} {h K cut avg reg θ X D : ℝ} (hh : 0 < h) (hD : 2 * D ≤ h⁻¹) (hK0 : 1 ≤ K)
    (hK : K ≤ h⁻¹ ^ n) (hc0 : 0 ≤ cut) (hc1 : cut ≤ 1) (hreg : 0 ≤ reg)
    (hθ : h ^ 3 ≤ θ) (hD0 : 0 ≤ D) (hdens : h ^ (51 * n) ≤ K * (cut * avg + reg))
    (hX : |X| ≤ 2 * (θ * avg + D * (h ^ (54 * n + 4) * h⁻¹ ^ (2 * n)))) :
    |K * (cut * X)| ≤ 3 * θ * (K * (cut * avg + reg)) := by
  have hθ0 : 0 ≤ θ := (pow_pos hh 3).le.trans hθ
  have hK00 : 0 ≤ K := zero_le_one.trans hK0
  have e0 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh.ne'
  have h1 : K * cut * (2 * (D * (h ^ (54 * n + 4) * h⁻¹ ^ (2 * n)))) ≤
      θ * (K * (cut * avg + reg)) := by
    calc K * cut * (2 * (D * (h ^ (54 * n + 4) * h⁻¹ ^ (2 * n))))
        ≤ h⁻¹ ^ n * 1 * (2 * (D * (h ^ (54 * n + 4) * h⁻¹ ^ (2 * n)))) := by gcongr
      _ = 2 * D * ((h⁻¹ * h) ^ (3 * n) * h * (h ^ 3 * h ^ (51 * n))) := by ring
      _ ≤ h⁻¹ * ((h⁻¹ * h) ^ (3 * n) * h * (h ^ 3 * h ^ (51 * n))) := by gcongr
      _ = (h⁻¹ * h) ^ (3 * n + 1) * (h ^ 3 * h ^ (51 * n)) := by ring
      _ = h ^ 3 * h ^ (51 * n) := by rw [e0, one_pow, one_mul]
      _ ≤ θ * (K * (cut * avg + reg)) := by gcongr
  rw [abs_mul, abs_mul, abs_of_nonneg hK00, abs_of_nonneg hc0]
  calc K * (cut * |X|)
      ≤ K * (cut * (2 * (θ * avg + D * (h ^ (54 * n + 4) * h⁻¹ ^ (2 * n))))) := by gcongr
    _ = 2 * θ * (K * (cut * avg)) + K * cut * (2 * (D * (h ^ (54 * n + 4) * h⁻¹ ^ (2 * n)))) := by
        ring
    _ ≤ 2 * θ * (K * (cut * avg + reg)) + θ * (K * (cut * avg + reg)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK00)
          (by positivity)) h1
        linarith
    _ = _ := by ring

lemma pow_three_le_factor {h s r : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hs0 : 0 < s) (hs : s ≤ 3)
    (h3 : 3 ≤ h⁻¹) (hr : r ≤ 1) :
    h ^ 3 ≤ s⁻¹ * h ^ r ∧ h ^ 3 ≤ s⁻¹ ^ 2 * h ^ r := by
  have h1 : h ≤ s⁻¹ := by
    rw [le_inv_comm₀ hh hs0]
    exact hs.trans h3
  have h2 : h ≤ h ^ r := by
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 hr
  have h4 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
  constructor
  · calc h ^ 3 ≤ h ^ 2 := h4
      _ = h * h := sq h
      _ ≤ _ := by gcongr
  · calc h ^ 3 = h ^ 2 * h := by ring
      _ ≤ _ := by gcongr

end RelErrorAux

namespace Setup

open CurrentAux BoundsAux RelErrorAux

/-- (5.2): for small `h`, the time components of the divergence of the current, multiplied by `|τ|`, and its
double divergence, multiplied by `|τ|²`, are small relative to its density. -/
theorem exists_relative_error {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ x ∈ regionBody S.times S.wall,
      (∀ β, |timeDiv S.current x β| ≤
        C * ‖tauOf x‖⁻¹ * S.h ^ (P.ε * P.ρ / 4) * S.density x) ∧
      |divDiv S.current x| ≤ C * ‖tauOf x‖⁻¹ ^ 2 * S.h ^ (P.ε * P.ρ / 4) * S.density x := by
  obtain ⟨C₂, hC₂, H₂⟩ := exists_sum_sq_le (d := d) hP
  obtain ⟨C₃, hC₃⟩ := exists_avgMeasure_le hd hP.ρ_pos hP.ρ_lt
  obtain ⟨h₁, hh₁, -, H₁⟩ := exists_density_bounds hd hP
  obtain ⟨h₂, hh₂, -, HA⟩ := exists_approx hd hP (54 * (d + 1) + 4)
  obtain ⟨h₀, h0, h01, H⟩ := exists_threshold (((eventually_lt_small hh₁).and
    (eventually_lt_small hh₂)).and (((eventually_le_inv 3).and
    (eventually_le_inv (2 * (C₃ * C₂)))).and (eventually_mul_rpow_le hP.ε_pos P.Cv hP.r₀_pos)))
  refine ⟨3, h₀, three_pos, h0, h01, fun S hS x hx => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := H S.h hS.h_pos hS.h_lt
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans h01
  have hS1 : S.Meets P 1 := Meets_mono hS hh1
  have hfin := finite_of_meets hd hP le_rfl hS1
  obtain ⟨b1, b2, b3, b4⟩ := body_facts hP hS hx
  have hs0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 b4.1
  obtain ⟨a1, a2, a3⟩ := HA S (Meets_mono hS e2) x hx
  have hdens := (H₁ S (Meets_mono hS e1) x hx).1
  have hmass := H₂ S hS1
  have hmeas : (avgMeasure d S.h S.ρ).real univ ≤ C₃ := by
    have h2 := (hC₃ S.h hh hh1).1
    rw [← hS.ρ_eq] at h2
    exact ENNReal.toReal_le_coe_of_le_coe h2
  have hΛ : ∀ ξ ∈ S.Λ, 0 < height ξ ∧ ‖slope ξ‖ ≤ P.r₀ := fun ξ hξ =>
    ⟨height_pos_of_meets hP hS hξ, (hS.slope_le ξ hξ).trans e5⟩
  obtain ⟨c1, c2⟩ := current_div hd hP h01.le hS b4
  have hreg : 0 ≤ S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x) :=
    mul_nonneg (pow_nonneg hh.le _) (null_line hP hS b4).2.2.2.2.2.2.1.mooreDet_pos.le
  have hr : P.ε * P.ρ / 4 ≤ 1 := by
    have := hP.ε_pos
    have := hP.ε_lt
    have := hP.ρ_pos
    have := hP.ρ_lt
    nlinarith
  obtain ⟨t1, t2⟩ := pow_three_le_factor hh hh1.le hs0 b2.le e3 hr
  have hD0 : 0 ≤ (C₃ : ℝ) * C₂ := mul_nonneg C₃.coe_nonneg hC₂.le
  have hdens' : S.h ^ (51 * (d + 1)) ≤ S.K * (S.cut x * S.avgDensity x +
      S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x)) := hdens
  have hbound : ∀ {K : Space (d + 1) → Space (d + 1) → ℝ} {θ : ℝ},
      Approx S x K θ (54 * (d + 1) + 4) →
      ∑ j, ∫ q, ‖pairSum S.Λ K (modeB S.f (twist q (S.c j)) x)‖ ∂(avgMeasure d S.h S.ρ) ≤
        θ * S.avgDensity x + C₃ * C₂ * (S.h ^ (54 * (d + 1) + 4) * S.h⁻¹ ^ (2 * (d + 1))) := by
    intro K θ hK
    refine (sum_integral_pairSum_le hP hS1 hK C₃.coe_nonneg hmass hmeas).trans (le_of_eq ?_)
    ring
  have hint : ∀ (K : Space (d + 1) → Space (d + 1) → ℝ) (j : Fin S.M),
      Integrable (fun q => ‖pairSum S.Λ K (modeB S.f (twist q (S.c j)) x)‖)
        (avgMeasure d S.h S.ρ) := by
    intro K j
    have hmode : ∀ q, modeB S.f (twist q (S.c j)) x = twist q (modeB S.f (S.c j) x) := fun q =>
      funext fun ξ => modeB_twist S.f q (S.c j) x ξ
    simp only [hmode]
    exact integrable_pairSum S.Λ K _ _
  constructor
  · intro β
    have hX : |∫ q, ∑ j, timeDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x β
        ∂(avgMeasure d S.h S.ρ)| ≤ 2 * (‖tauOf x‖⁻¹ * S.h ^ (P.ε * P.ρ / 4) * S.avgDensity x +
          C₃ * C₂ * (S.h ^ (54 * (d + 1) + 4) * S.h⁻¹ ^ (2 * (d + 1)))) := by
      have g1 : Integrable (fun q => ∑ j, (‖pairSum S.Λ
          (fun ξ ξ' => (pairSym S.f S.L ξ ξ' (slopeVar x)).re) (modeB S.f (twist q (S.c j)) x)‖ +
          ‖pairSum S.Λ (fun ξ ξ' => (pairSym S.f S.L ξ ξ' (slopeVar x)).im)
            (modeB S.f (twist q (S.c j)) x)‖)) (avgMeasure d S.h S.ρ) :=
        integrable_finsetSum _ fun j _ => (hint _ j).add (hint _ j)
      have g2 := norm_integral_le_of_norm_le (f := fun q => ∑ j,
        timeDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x β) g1 (Eventually.of_forall fun q => by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact abs_timeDiv_waveMat_le hP hS.chart hΛ _ b4 β)
      rw [Real.norm_eq_abs] at g2
      refine g2.trans ?_
      refine le_trans (le_of_eq ?_) ((add_le_add (hbound a1) (hbound a2)).trans_eq
        (two_mul _).symm)
      rw [← Finset.sum_add_distrib]
      refine (integral_finsetSum _ fun j _ => (hint _ j).add (hint _ j)).trans ?_
      exact Finset.sum_congr rfl fun j _ => integral_add (hint _ j) (hint _ j)
    have g3 := absorb hh e4 hS.one_le_K hS.K_le (cut_nonneg S x) (cut_le_one S x) hreg t1 hD0
      hdens' hX
    rw [c1 β]
    refine g3.trans (le_of_eq ?_)
    rw [density]
    ring
  · have hX : |∫ q, ∑ j, divDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x
        ∂(avgMeasure d S.h S.ρ)| ≤ 2 * (‖tauOf x‖⁻¹ ^ 2 * S.h ^ (P.ε * P.ρ / 4) *
          S.avgDensity x + C₃ * C₂ * (S.h ^ (54 * (d + 1) + 4) * S.h⁻¹ ^ (2 * (d + 1)))) := by
      have g1 : Integrable (fun q => ∑ j, ‖pairSum S.Λ
          (fun ξ ξ' => pairSymTwo S.f S.L ‖tauOf x‖ ξ ξ' (slopeVar x))
            (modeB S.f (twist q (S.c j)) x)‖) (avgMeasure d S.h S.ρ) :=
        integrable_finsetSum _ fun j _ => hint _ j
      have g2 := norm_integral_le_of_norm_le (f := fun q => ∑ j,
        divDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x) g1 (Eventually.of_forall fun q => by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact abs_divDiv_waveMat_le hP hS.chart hΛ _ b4)
      rw [Real.norm_eq_abs] at g2
      refine g2.trans ?_
      rw [integral_finsetSum _ fun j _ => hint _ j]
      refine (hbound a3).trans ?_
      have g4 : 0 ≤ ‖tauOf x‖⁻¹ ^ 2 * S.h ^ (P.ε * P.ρ / 4) * S.avgDensity x :=
        mul_nonneg (by positivity) (avgDensity_nonneg S x)
      have g5 : 0 ≤ C₃ * C₂ * (S.h ^ (54 * (d + 1) + 4) * S.h⁻¹ ^ (2 * (d + 1))) :=
        mul_nonneg hD0 (by positivity)
      linarith
    have g3 := absorb hh e4 hS.one_le_K hS.K_le (cut_nonneg S x) (cut_le_one S x) hreg t2 hD0
      hdens' hX
    rw [c2]
    refine g3.trans (le_of_eq ?_)
    rw [density]
    ring

end Setup

end ReverseSquareKnapp
