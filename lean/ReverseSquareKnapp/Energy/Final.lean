-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Potential
public import ReverseSquareKnapp.Energy.GaussKernel
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Energy.Final.Split
public import ReverseSquareKnapp.Energy.Final.Depth

/-! # The lower bound (7.3) of the energy by the wave -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

theorem le_of_sq_le_sq₀_final {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

namespace Setup

theorem norm_auxPart_le_of_box {d : ℕ} {Y : Slot (d + 1)} {r : ℝ}
    (hY : ∀ i (β : Fin 2), |Y (i, β.succ)| ≤ r) (i : Fin (d + 1)) : ‖auxPart Y i‖ ≤ 2 * r := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := hY i 0
  have h2 := hY i 1
  change |Y (i, 1)| ≤ r at h1
  change |Y (i, 2)| ≤ r at h2
  change |Y (i, 1)| + |Y (i, 2)| ≤ 2 * r
  linarith

theorem norm_refW_le_of_box {d : ℕ} {Y : Slot (d + 1)} {r : ℝ} (hr : 0 ≤ r)
    (hY : ∀ i (β : Fin 2), |Y (i, β.succ)| ≤ r) : ‖refW Y‖ ≤ d * (2 * r) := by
  refine le_of_sq_le_sq₀_final ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j, ‖refW Y j‖ ^ 2 ≤ ∑ _j : Fin d, (2 * r) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_auxPart_le_of_box hY j.castSucc) 2
    _ = d * (2 * r) ^ 2 := by simp
    _ ≤ (d * (2 * r)) ^ 2 := by
        have h : (d : ℝ) ≤ d ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
        rw [mul_pow (d : ℝ)]
        exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The powers of `s` and `h` in (7.3). -/
theorem one_le_scale {d : ℕ} (hd : 1 ≤ d) {s h : ℝ} (hh : 0 < h) (hs : h ≤ s) :
    1 ≤ s ^ (2 * d) * h ^ 2 * (h * s)⁻¹ ^ (d + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hs0 : 0 < s := hh.trans_le hs
  have h1 : s ^ (2 * (k + 1)) * h ^ 2 * (h * s)⁻¹ ^ (k + 1 + 1) = (s / h) ^ k := by
    rw [inv_pow, div_pow]
    field_simp
    ring
  rw [h1]
  exact one_le_pow₀ ((one_le_div hh).2 hs)

/-- (7.3). The exponent `m` depends only on the dimension. -/
theorem exists_final {d : ℕ} (hd : 1 ≤ d) : ∃ m : ℝ, 0 ≤ m ∧ ∀ {P : Params}, P.Valid →
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ u, S.IsPotential P u → ∀ z : Space 3, 2 * S.b < axisDist z → axisDist z < 3 * S.b →
      ∀ j, S.b ^ 2 * S.h ^ (m * P.ε) *
          ∫ X in torusCell S.O S.ℓ, ‖periodicWave (chartPhase S.f) S.Λ (S.c j) (z 0) X‖ ^
            (2 * ((d : ℝ) + 1) / d) ≤ C * S.energy u z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨2 * (d + 1) + (8 * d + 24) * (((d : ℝ) + 1) / d), by positivity, fun {P} hP => ?_⟩
  obtain ⟨c₀, h₁, hc₀, h10, h11, H1⟩ := exists_integrand_ge hd hP
  obtain ⟨h₂, h20, h21, H2⟩ := exists_integrableOn_refSet hd hP
  obtain ⟨h₃, h30, h31, H3⟩ := exists_energy_depth hd hP
  set c₃ : ℝ := (800 * ((d : ℝ) + 1))⁻¹ with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  refine ⟨3 / (c₀ * (2 * c₃) ^ (2 * (d + 1))), min (min h₁ h₂) h₃, by positivity,
    lt_min (lt_min h10 h20) h30, (min_le_right _ _).trans_lt h31,
    fun S hS u hu z hz1 hz2 j => ?_⟩
  have hS1 := hS.mono_final ((min_le_left _ _).trans (min_le_left _ _))
  have hS2 := hS.mono_final ((min_le_left _ _).trans (min_le_right _ _))
  have hS3 := hS.mono_final (min_le_right _ _)
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS3.h_lt.trans h31
  have hb := hS.b_pos_final
  have hs : 0 < axisDist z := by linarith
  have hzb : S.b < axisDist z := by linarith
  have hε0 : 0 < S.h ^ P.ε := Real.rpow_pos_of_pos hh _
  have hε1 : S.h ^ P.ε ≤ 1 := Real.rpow_le_one hh.le hh1.le hP.ε_pos.le
  have hb1 : S.b ≤ 1 := by
    rw [b, hS.ε_eq]
    exact Real.rpow_le_one hh.le hh1.le (by linarith [hP.ε_lt])
  have hhb : S.h ≤ S.b := by
    have := hS.b_mul
    nlinarith
  have hz : z ∈ S.times := ⟨hzb, by linarith⟩
  have hℓ : 0 < S.ℓ := hS.ℓ_eq ▸ hP.ℓ_pos
  obtain ⟨-, hT1, -⟩ := torusCell_basic S.O hℓ
  obtain ⟨hint, hnn⟩ := H2 S hS2 u hu z hz
  set G : Slot (d + 1) → ℝ := fun Y => -u (joinSlot z Y) * S.density (joinSlot z Y) with hG
  set A : ℝ := (S.h * axisDist z)⁻¹ ^ d * S.h ^ ((8 * d + 24) * P.ε) with hA
  have hA0 : 0 < A := by
    have : 0 < S.h ^ ((8 * d + 24) * P.ε) := Real.rpow_pos_of_pos hh _
    positivity
  set w : Space (d + 1) → ℝ := fun X =>
    ‖periodicWave (chartPhase S.f) S.Λ (S.c j) (z 0) X‖ with hw
  set r : ℝ := c₃ * S.h ^ P.ε with hr
  have hr0 : 0 < r := by positivity
  have hr1 : (d : ℝ) * (2 * r) ≤ S.h ^ P.ε := by
    have : (d : ℝ) * (2 * c₃) ≤ 1 := by
      rw [hc₃, ← div_eq_mul_inv, ← mul_div_assoc, div_le_one (by positivity)]
      linarith
    calc (d : ℝ) * (2 * r) = (d : ℝ) * (2 * c₃) * S.h ^ P.ε := by rw [hr]; ring
      _ ≤ 1 * S.h ^ P.ε := mul_le_mul_of_nonneg_right this hε0.le
      _ = S.h ^ P.ε := one_mul _
  have hr2 : 2 * r ≤ 1 / 400 := by
    have : c₃ ≤ 1 / 800 := by
      rw [hc₃, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc 2 * r = 2 * c₃ * S.h ^ P.ε := by rw [hr]; ring
      _ ≤ 2 * c₃ * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
      _ ≤ 1 / 400 := by linarith
  set B : Set (Slot (d + 1)) :=
    {Y | posPart Y ∈ torusCell S.O S.ℓ ∧ ∀ i (β : Fin 2), |Y (i, β.succ)| ≤ r} with hB
  have hBm : MeasurableSet B := by
    have hB1 : B = posPart ⁻¹' torusCell S.O S.ℓ ∩
        ⋂ i, ⋂ β : Fin 2, {Y : Slot (d + 1) | |Y (i, β.succ)| ≤ r} := by
      ext Y
      simp [hB]
    rw [hB1]
    refine (continuous_posPart.measurable hT1).inter (IsClosed.measurableSet ?_)
    exact isClosed_iInter fun i => isClosed_iInter fun β =>
      isClosed_le (by fun_prop) continuous_const
  have hBg : ∀ Y ∈ B, Y ∈ S.refSet ∧
      c₀ * (S.h ^ 2 * (A * w (posPart Y) ^ 2) ^ (((d : ℝ) + 1) / d)) ≤ G (S.fiberMap z Y) := by
    intro Y hY
    have h1 := H1 S hS1 u hu z hzb hz2.le hz.2 (S.fiberMap z Y) j
      (by
        rw [slopeVar_fiberMap S hs.ne']
        exact (norm_refW_le_of_box hr0.le hY.2).trans hr1)
      (by
        rw [qVar_fiberMap S hb.ne' hs.ne']
        exact (norm_auxPart_le_of_box hY.2 _).trans hr2)
    refine ⟨⟨hY.1, ?_⟩, h1.2⟩
    rw [← wall_fiberMap S hb.ne' hs.ne']
    exact h1.1
  have h1 : (2 * r) ^ (2 * (d + 1)) * ∫ X in torusCell S.O S.ℓ,
      c₀ * (S.h ^ 2 * (A * w X ^ 2) ^ (((d : ℝ) + 1) / d)) ≤
        ∫ Y in S.refSet, G (S.fiberMap z Y) := by
    rw [← setIntegral_slot_box _ hr0.le
      (fun X => c₀ * (S.h ^ 2 * (A * w X ^ 2) ^ (((d : ℝ) + 1) / d)))]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun Y => ?_)
      (hint.mono_set fun Y hY => (hBg Y hY).1)
      ((ae_restrict_mem hBm).mono fun Y hY => (hBg Y hY).2)).trans
      (setIntegral_mono_set hint ((ae_restrict_mem (refSet_basic hP hS).1).mono hnn)
        (Eventually.of_forall fun Y hY => (hBg Y hY).1))
    simp only [Pi.zero_apply]
    positivity
  have hAp : A ^ (((d : ℝ) + 1) / d) = (S.h * axisDist z)⁻¹ ^ (d + 1) *
      S.h ^ ((8 * d + 24) * (((d : ℝ) + 1) / d) * P.ε) := by
    rw [hA, Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 2
    · push_cast
      field_simp
    · ring
  have h2 : ∀ X, c₀ * (S.h ^ 2 * (A * w X ^ 2) ^ (((d : ℝ) + 1) / d)) =
      c₀ * S.h ^ 2 * A ^ (((d : ℝ) + 1) / d) * w X ^ (2 * ((d : ℝ) + 1) / d) := fun X => by
    rw [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_natCast (w X) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    have h3 : ((2 : ℕ) : ℝ) * (((d : ℝ) + 1) / d) = 2 * ((d : ℝ) + 1) / d := by push_cast; ring
    rw [h3]
    ring
  simp only [h2] at h1
  rw [integral_const_mul, hAp] at h1
  have h4 : S.depth u z = axisDist z ^ (2 * d) * S.b ^ 2 * ∫ Y in S.refSet, G (S.fiberMap z Y) :=
    setIntegral_fiber hP hS hz G
  have h5 := (H3 S hS3 u hu z hz).2
  set I := ∫ X in torusCell S.O S.ℓ, w X ^ (2 * ((d : ℝ) + 1) / d) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun X => Real.rpow_nonneg (norm_nonneg _) _
  have h6 : S.h ^ ((2 * (d + 1) + (8 * d + 24) * (((d : ℝ) + 1) / d)) * P.ε) =
      (S.h ^ P.ε) ^ (2 * (d + 1)) * S.h ^ ((8 * d + 24) * (((d : ℝ) + 1) / d) * P.ε) := by
    rw [← Real.rpow_natCast (S.h ^ P.ε), ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    congr 1
    push_cast
    ring
  rw [h6]
  set q := S.h ^ ((8 * d + 24) * (((d : ℝ) + 1) / d) * P.ε) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hh _
  have h7 := one_le_scale hd hh (hhb.trans hzb.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc S.b ^ 2 * ((S.h ^ P.ε) ^ (2 * (d + 1)) * q) * I * (c₀ * (2 * c₃) ^ (2 * (d + 1)))
      = 1 * (S.b ^ 2 * ((2 * r) ^ (2 * (d + 1)) * (c₀ * q * I))) := by
        rw [hr, ← mul_assoc 2 c₃, mul_pow (2 * c₃)]
        ring
    _ ≤ axisDist z ^ (2 * d) * S.h ^ 2 * (S.h * axisDist z)⁻¹ ^ (d + 1) *
        (S.b ^ 2 * ((2 * r) ^ (2 * (d + 1)) * (c₀ * q * I))) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = axisDist z ^ (2 * d) * S.b ^ 2 * ((2 * r) ^ (2 * (d + 1)) *
        (c₀ * S.h ^ 2 * ((S.h * axisDist z)⁻¹ ^ (d + 1) * q) * I)) := by ring
    _ ≤ axisDist z ^ (2 * d) * S.b ^ 2 * ∫ Y in S.refSet, G (S.fiberMap z Y) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 3 * S.energy u z := h4 ▸ h5

end Setup

end ReverseSquareKnapp
