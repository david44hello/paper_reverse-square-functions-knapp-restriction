-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.SmoothEnergy
public import ReverseSquareKnapp.Energy.RelError

/-! # The weak drift inequality for the energy -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Setup

/-- The energy of a setup satisfies (4.1) with a drift of size `h^{ερ/4}`. -/
theorem exists_weakDrift {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u →
      WeakDrift S.b (C * S.h ^ (P.ε * P.ρ / 4)) (S.energy u) := by
  obtain ⟨C₀, hC₀, HB⟩ := exists_balance_constant
  obtain ⟨V, h₁, hV, hh₁, hh₁1, HV⟩ := exists_solution hd hP
  obtain ⟨Ce, h₂, hCe, hh₂, -, HE⟩ := exists_relative_error hd hP
  obtain ⟨h₃, hh₃, -, HF⟩ := exists_flux_bound hd hP (211 * (d + 1))
  obtain ⟨h₄, hh₄, -, HL⟩ := exists_energy_lower hd hP
  obtain ⟨h₅, hh₅, -, HS⟩ := exists_energy_smooth hd hP
  obtain ⟨h₆, hh₆, -, HX⟩ := exists_energy_depth hd hP
  refine ⟨18 * Ce + 9 * (C₀ * V), min (min h₁ (min h₂ h₃)) (min h₄ (min h₅ h₆)), by positivity,
    by positivity, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt hh₁1),
    fun S hS u hu => ?_⟩
  have hh0 := hS.h_pos
  have hlt := hS.h_lt
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2, l3⟩, l4, l5, l6⟩ := hlt
  have hS₁ : S.Meets P h₁ := { hS with h_lt := l1 }
  have hh1 : S.h < 1 := l1.trans hh₁1
  set δ : ℝ := S.h ^ (P.ε * P.ρ / 4) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hh0 _
  have hδh : S.h ≤ δ := by
    calc S.h = S.h ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ δ := Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le
          (by nlinarith [hP.ε_lt, hP.ρ_lt, hP.ε_pos, hP.ρ_pos])
  have hb0 : 0 < S.b := Real.rpow_pos_of_pos hh0 _
  obtain ⟨D, hDP, hreg, hw, hsol⟩ := HV S hS₁ u hu
  obtain ⟨hAs, -, hAp, -, hAx⟩ := current_basic hd hP hh₁1.le hS₁
  intro η hη hηc hη0 hηU
  have hbal := HB (A := S.current) (κ := S.h ^ (211 * (d + 1))) (by omega) hreg hV (by positivity)
    hw hsol (fun i j => (hAs i j).mono hDP) (fun x hx => (hAx x (hDP hx)).1)
    (fun x hx k => ⟨(hreg.periodic x hx k).1, (hAp x (hDP hx) k).2⟩)
    (fun x hx => (hAx x (hDP hx)).2.1) (fun x hx => (hAx x (hDP (hreg.subset hx))).2.2.1)
    (HF S { hS with h_lt := l3 }) (by positivity) η hη hηc hη0 hηU
  set F : Space 3 → ℝ := S.energy u with hF
  set w : Space 3 → ℝ := fun z => (axisDist z)⁻¹ * ‖fderiv ℝ η z‖ + (axisDist z)⁻¹ ^ 2 * η z with hw'
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    have h1 : 0 ≤ axisDist z := Real.sqrt_nonneg _
    have h2 := hη0 z
    positivity
  have hout : ∀ z ∉ tsupport η, η z = 0 ∧ fderiv ℝ η z = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hout' : ∀ z ∉ tsupport η, w z = 0 := fun z hz => by
    simp only [hw', (hout z hz).1, (hout z hz).2, norm_zero, mul_zero, add_zero]
  have hFlow : ∀ z ∈ S.times, S.h ^ (200 * (d + 1)) ≤ F z := HL S { hS with h_lt := l4 } u hu
  have hF0 : ∀ z ∈ S.times, 0 ≤ F z := fun z hz => (pow_nonneg hh0.le _).trans (hFlow z hz)
  have hFc : ContinuousOn F S.times := (HS S { hS with h_lt := l5 } u hu).continuousOn
  -- integrability of the right side
  have hcomp : IsCompact (tsupport η) := hηc
  have hFw : Integrable fun z => F z * w z := by
    have hsupp : Function.support (fun z => F z * w z) ⊆ tsupport η := by
      intro z hz
      by_contra hn
      exact hz (by simp only [hout' z hn, mul_zero])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    refine ContinuousOn.integrableOn_compact hcomp ?_
    have hs : ContinuousOn (fun z => (axisDist z)⁻¹) (tsupport η) := by
      refine ContinuousOn.inv₀ ?_ fun z hz => (hb0.trans (hηU hz).1).ne'
      unfold axisDist
      fun_prop
    have hD : Continuous fun z => ‖fderiv ℝ η z‖ := (hη.continuous_fderiv (by simp)).norm
    exact (hFc.mono hηU).mul ((hs.mul hD.continuousOn).add
      ((hs.pow 2).mul hη.continuous.continuousOn))
  have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
  -- the divergence terms
  have hfirst : (∫ z, ∫ Y in fiberSet S.O S.ℓ S.wall z, -u (joinSlot z Y) *
      (2 * ∑ β, |timeDiv S.current (joinSlot z Y) β| * ‖fderiv ℝ η z‖ +
        η z * |divDiv S.current (joinSlot z Y)|)) ≤ ∫ z, 18 * Ce * δ * (F z * w z) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hFw.const_mul _)
      (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ tsupport η
      · have hz' := hηU hz
        have hmeas : ∀ᵐ Y ∂(volume.restrict (fiberSet S.O S.ℓ S.wall z)),
            Y ∈ fiberSet S.O S.ℓ S.wall z := ae_restrict_mem (hreg.measurableSet_fiberSet hz')
        refine integral_nonneg_of_ae (hmeas.mono fun Y hY => ?_)
        have hx : joinSlot z Y ∈ regionBody S.times S.wall :=
          ⟨by rw [timePart_joinSlot]; exact hz', hY.2.le⟩
        have h1 := hu.nonpos _ hx
        have h2 := hη0 z
        have h3 : 0 ≤ -u (joinSlot z Y) := by linarith
        change 0 ≤ -u (joinSlot z Y) * _
        positivity
      · simp only [(hout z hz).1, (hout z hz).2, norm_zero, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero, integral_zero, Pi.zero_apply, le_refl]
    · by_cases hz : z ∈ tsupport η
      · have hz' : z ∈ S.times := hηU hz
        have hmeas : ∀ᵐ Y ∂(volume.restrict (fiberSet S.O S.ℓ S.wall z)),
            Y ∈ fiberSet S.O S.ℓ S.wall z := ae_restrict_mem (hreg.measurableSet_fiberSet hz')
        have hcont : ContinuousOn (fun x => -u x * S.density x) D :=
          hw.smooth.continuousOn.neg.mul hsol.smooth_density.continuousOn
        have hint := hreg.integrableOn_fiberSet hz' hcont
        have hs0 : 0 < axisDist z := hb0.trans hz'.1
        have h4 : (∫ Y in fiberSet S.O S.ℓ S.wall z, -u (joinSlot z Y) *
            (2 * ∑ β, |timeDiv S.current (joinSlot z Y) β| * ‖fderiv ℝ η z‖ +
              η z * |divDiv S.current (joinSlot z Y)|)) ≤
            ∫ Y in fiberSet S.O S.ℓ S.wall z,
              6 * Ce * δ * w z * (-u (joinSlot z Y) * S.density (joinSlot z Y)) := by
          refine integral_mono_of_nonneg (hmeas.mono fun Y hY => ?_) (hint.const_mul _)
            (hmeas.mono fun Y hY => ?_)
          · have hx : joinSlot z Y ∈ regionBody S.times S.wall :=
              ⟨by rw [timePart_joinSlot]; exact hz', hY.2.le⟩
            have h1 := hu.nonpos _ hx
            have h2 := hη0 z
            have h3 : 0 ≤ -u (joinSlot z Y) := by linarith
            change 0 ≤ -u (joinSlot z Y) * _
            positivity
          · have hx : joinSlot z Y ∈ regionBody S.times S.wall :=
              ⟨by rw [timePart_joinSlot]; exact hz', hY.2.le⟩
            obtain ⟨e1, e2⟩ := HE S { hS with h_lt := l2 } _ hx
            have hτ : ‖tauOf (joinSlot z Y)‖ = axisDist z := norm_mk_eq_axisDist z
            rw [hτ] at e1 e2
            have h1 := hu.nonpos _ hx
            have h2 := hη0 z
            have hμ := (hsol.density_pos _ hx).le
            set μ := S.density (joinSlot z Y) with hμdef
            have h3 : 2 * ∑ β, |timeDiv S.current (joinSlot z Y) β| * ‖fderiv ℝ η z‖ ≤
                6 * (Ce * (axisDist z)⁻¹ * δ * μ * ‖fderiv ℝ η z‖) := by
              have h5 : ∑ β, |timeDiv S.current (joinSlot z Y) β| * ‖fderiv ℝ η z‖ ≤
                  ∑ _β : Fin 3, Ce * (axisDist z)⁻¹ * δ * μ * ‖fderiv ℝ η z‖ :=
                Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_right (e1 β) (norm_nonneg _)
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
              push_cast at h5
              linarith
            have h6 : η z * |divDiv S.current (joinSlot z Y)| ≤
                6 * (η z * (Ce * (axisDist z)⁻¹ ^ 2 * δ * μ)) := by
              have h7 := mul_le_mul_of_nonneg_left e2 h2
              have h8 : 0 ≤ η z * (Ce * (axisDist z)⁻¹ ^ 2 * δ * μ) := by positivity
              linarith
            calc -u (joinSlot z Y) * (2 * ∑ β, |timeDiv S.current (joinSlot z Y) β| *
                    ‖fderiv ℝ η z‖ + η z * |divDiv S.current (joinSlot z Y)|)
                ≤ -u (joinSlot z Y) * (6 * (Ce * (axisDist z)⁻¹ * δ * μ * ‖fderiv ℝ η z‖) +
                    6 * (η z * (Ce * (axisDist z)⁻¹ ^ 2 * δ * μ))) :=
                  mul_le_mul_of_nonneg_left (add_le_add h3 h6) (by linarith)
              _ = 6 * Ce * δ * w z * (-u (joinSlot z Y) * μ) := by
                  simp only [hw']
                  ring
        refine h4.trans ?_
        rw [integral_const_mul]
        have h9 : (∫ Y in fiberSet S.O S.ℓ S.wall z, -u (joinSlot z Y) * S.density (joinSlot z Y)) ≤
            3 * F z := (HX S { hS with h_lt := l6 } u hu z hz').2
        have h10 := hw0 z
        calc 6 * Ce * δ * w z * _ ≤ 6 * Ce * δ * w z * (3 * F z) := by gcongr
          _ = 18 * Ce * δ * (F z * w z) := by ring
      · simp only [(hout z hz).1, (hout z hz).2, hout' z hz, norm_zero, mul_zero, zero_mul,
          add_zero, Finset.sum_const_zero, integral_zero, le_refl]
  -- the flux term
  have hsecond : C₀ * V * S.h⁻¹ ^ (10 * (d + 1)) * S.h ^ (211 * (d + 1)) * ∫ z, η z ≤
      ∫ z, 9 * (C₀ * V) * δ * (F z * w z) := by
    rw [← integral_const_mul]
    refine integral_mono (hηi.const_mul _) (hFw.const_mul _) fun z => ?_
    by_cases hz : z ∈ tsupport η
    · have hz' : z ∈ S.times := hηU hz
      have hs0 : 0 < axisDist z := hb0.trans hz'.1
      have h1 : S.h⁻¹ ^ (10 * (d + 1)) * S.h ^ (211 * (d + 1)) = S.h ^ (201 * (d + 1)) := by
        have h2 : S.h ^ (211 * (d + 1)) = S.h ^ (10 * (d + 1)) * S.h ^ (201 * (d + 1)) := by
          rw [← pow_add, show 211 * (d + 1) = 10 * (d + 1) + 201 * (d + 1) by ring]
        rw [h2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh0.ne', one_pow, one_mul]
      have h3 : S.h ^ (201 * (d + 1)) ≤ δ * F z := by
        calc S.h ^ (201 * (d + 1)) = S.h ^ (d + 1) * S.h ^ (200 * (d + 1)) := by
              rw [← pow_add, show 201 * (d + 1) = (d + 1) + 200 * (d + 1) by ring]
          _ ≤ δ * F z := mul_le_mul ((pow_le_of_le_one hh0.le hh1.le (by omega)).trans hδh)
              (hFlow z hz') (by positivity) hδ0.le
      have h4 : 1 ≤ 9 * (axisDist z)⁻¹ ^ 2 := by
        have h5 : (3 : ℝ)⁻¹ ≤ (axisDist z)⁻¹ := inv_anti₀ hs0 hz'.2.le
        have h6 := pow_le_pow_left₀ (by norm_num) h5 2
        norm_num at h6 ⊢
        linarith
      have h7 := hη0 z
      have h8 : η z ≤ 9 * w z := by
        have h9 : 0 ≤ (axisDist z)⁻¹ * ‖fderiv ℝ η z‖ := by positivity
        have h10 := mul_le_mul_of_nonneg_right h4 h7
        simp only [hw']
        linarith
      have h11 : 0 ≤ δ * F z := mul_nonneg hδ0.le (hF0 z hz')
      change C₀ * V * S.h⁻¹ ^ (10 * (d + 1)) * S.h ^ (211 * (d + 1)) * η z ≤ _
      calc C₀ * V * S.h⁻¹ ^ (10 * (d + 1)) * S.h ^ (211 * (d + 1)) * η z
          = C₀ * V * (S.h ^ (201 * (d + 1)) * η z) := by rw [← h1]; ring
        _ ≤ C₀ * V * (δ * F z * (9 * w z)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul h3 h8 h7 h11
        _ = 9 * (C₀ * V) * δ * (F z * w z) := by ring
    · simp only [(hout z hz).1, hout' z hz, mul_zero, le_refl]
  calc ∫ z, F z * laplacianThree η z
      ≤ (∫ z, 18 * Ce * δ * (F z * w z)) + ∫ z, 9 * (C₀ * V) * δ * (F z * w z) :=
        hbal.trans (add_le_add hfirst hsecond)
    _ = (18 * Ce + 9 * (C₀ * V)) * δ * ∫ z, F z * w z := by
        rw [integral_const_mul, integral_const_mul]
        ring

end Setup

end ReverseSquareKnapp
