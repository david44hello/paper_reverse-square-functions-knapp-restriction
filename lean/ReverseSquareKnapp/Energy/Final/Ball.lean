-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Final.Coord
public import ReverseSquareKnapp.Energy.Final.Modes
public import ReverseSquareKnapp.Energy.GaussKernel
public import ReverseSquareKnapp.Energy.Comparison

/-! # The density on a ball of radius `c h` in a fiber, and the depth of the potential there -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Setup

variable {d : ℕ}

theorem Meets.b_pos_final {S : Setup d} {P : Params} {h₀ : ℝ} (hS : S.Meets P h₀) : 0 < S.b :=
  Real.rpow_pos_of_pos hS.h_pos _

theorem Meets.b_mul {S : Setup d} {P : Params} {h₀ : ℝ} (hS : S.Meets P h₀) :
    S.b * S.h ^ P.ε = S.h := by
  rw [b, hS.ε_eq, ← Real.rpow_add hS.h_pos, sub_add_cancel, Real.rpow_one]

theorem Meets.h_div_b {S : Setup d} {P : Params} {h₀ : ℝ} (hS : S.Meets P h₀) :
    S.h / S.b = S.h ^ P.ε := by
  rw [div_eq_iff hS.b_pos_final.ne', mul_comm, hS.b_mul]

/-- The value one of the cutoff. -/
theorem cut_eq_one {S : Setup d} {x : Slot (d + 2)} (hx : ‖S.qVar x‖ ≤ 1 / 100) : S.cut x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [norm_nonneg (S.qVar x)]

/-- Points near the center of a fiber. -/
structure IsCentral (S : Setup d) (P : Params) (x : Slot (d + 2)) : Prop where
  slope_le : ‖slopeVar x‖ ≤ 2 * S.h ^ P.ε
  passive_le : ‖S.qVar x‖ ≤ 1 / 100

theorem IsCentral.wall_neg {S : Setup d} {P : Params} {x : Slot (d + 2)} (hx : S.IsCentral P x)
    (hP : P.Valid) {h₀ : ℝ} (hS : S.Meets P h₀) (hh : S.h ^ P.ε ≤ P.w₀ / 4) : S.wall x < 0 := by
  have hw := hP.w₀_pos
  have h1 : ‖slopeVar x‖ ≤ P.w₀ / 2 := hx.slope_le.trans (by linarith)
  have h2 : ‖slopeVar x‖ ^ 2 / P.w₀ ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (slopeVar x)]
  have h3 : ‖S.qVar x‖ ^ 2 ≤ 1 / 10000 := by
    nlinarith [hx.passive_le, norm_nonneg (S.qVar x)]
  rw [wall, hS.w₀_eq]
  linarith

/-- The ball of radius `c h` about a center. -/
theorem isCentral_of_mem_ball {P : Params} (hP : P.Valid) {S : Setup d} {h₀ : ℝ}
    (hS : S.Meets P h₀) (hh : S.h ^ P.ε ≤ P.w₀ / 4) (hh1 : S.h ^ P.ε ≤ 1) {z : Space 3}
    (hz : S.b ≤ axisDist z) {Y Y' : Slot (d + 1)}
    (hW : ‖slopeVar (joinSlot z Y)‖ ≤ S.h ^ P.ε) (hQ : ‖S.qVar (joinSlot z Y)‖ ≤ 1 / 400)
    (hY : ‖Y' - Y‖ ≤ (400 * (1 + P.C 1))⁻¹ * S.h) : S.IsCentral P (joinSlot z Y') := by
  have hb := hS.b_pos_final
  have hs : 0 < axisDist z := hb.trans_le hz
  have hC : 0 ≤ P.C 1 := by
    refine (norm_nonneg _).trans (hS.chart.bound_L 1 0 ?_)
    rw [norm_zero]
    linarith [hP.w₀_pos, hP.w₀_ϱ]
  have hhε : 0 < S.h ^ P.ε := Real.rpow_pos_of_pos hS.h_pos _
  have hpos : (0 : ℝ) < 400 * (1 + P.C 1) := by positivity
  have h1 : ‖Y' - Y‖ / S.b ≤ (400 * (1 + P.C 1))⁻¹ * S.h ^ P.ε := by
    rw [← hS.h_div_b, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hY hb.le
  have h2 : (400 * (1 + P.C 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 : ‖slopeVar (joinSlot z Y')‖ ≤ 2 * S.h ^ P.ε := by
    have h4 := norm_slopeVar_sub_le hs Y Y'
    have h5 : ‖Y' - Y‖ / axisDist z ≤ ‖Y' - Y‖ / S.b :=
      div_le_div_of_nonneg_left (norm_nonneg _) hb hz
    have h6 := norm_le_norm_add_norm_sub' (slopeVar (joinSlot z Y')) (slopeVar (joinSlot z Y))
    nlinarith
  refine ⟨h3, ?_⟩
  have hϱ := hP.w₀_ϱ
  have hw := hP.w₀_pos
  have h4 := norm_qVar_sub_le hS.chart hb hs (Y := Y) (Y' := Y') (by linarith) (by linarith)
  have h5 := norm_le_norm_add_norm_sub' (S.qVar (joinSlot z Y')) (S.qVar (joinSlot z Y))
  have h6 : (1 + P.C 1) * ‖Y' - Y‖ / S.b ≤ 1 / 400 := by
    calc (1 + P.C 1) * ‖Y' - Y‖ / S.b = (1 + P.C 1) * (‖Y' - Y‖ / S.b) := by ring
      _ ≤ (1 + P.C 1) * ((400 * (1 + P.C 1))⁻¹ * S.h ^ P.ε) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 1 / 400 * S.h ^ P.ε := by field_simp
      _ ≤ 1 / 400 := by linarith
  linarith

/-- The average over translations of one coefficient function is at most the averaged density. -/
theorem atom_le_avgDensity (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {S : Setup d} {h₀ : ℝ}
    (hS : S.Meets P h₀) (hh : S.h < 1) (x : Slot (d + 2)) (j : Fin S.M) :
    ∫ y, bump (d + 1) S.h y * ‖trigSum S.Λ (fun ξ =>
        (gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ : ℂ) *
          (S.c j ξ * cexp (-(I * (x (0, 0) * chartPhase S.f ξ : ℝ)))))
        (posPart (fiberPart x) - y)‖ ^ 2 ≤ S.avgDensity x := by
  obtain ⟨Cb, -, hbump⟩ := exists_bump_bounds (d + 1)
  obtain ⟨hb1, hb2, -⟩ := hbump S.h hS.h_pos
  have hρ : 0 < S.ρ := hS.ρ_eq ▸ hP.ρ_pos
  have hρ' : S.ρ < 1 / 4 := hS.ρ_eq ▸ hP.ρ_lt
  have := isFiniteMeasure_avgMeasure hd hρ hρ' hS.h_pos hh
  have hi := integrable_modeSum hd hρ hρ' hS.h_pos hh S.f S.Λ (M := 1) (fun _ => S.c j) x
  have hc := continuous_modeSum S.f S.Λ (M := 1) (fun _ => S.c j) x
  simp only [Finset.univ_unique, Finset.sum_singleton] at hi hc
  have h1 := atom_le_integral hb1.continuous.measurable (fun y => (hb2 y).le) hi
    (fun q => by positivity) hc
  simp only [sum_modeB_translate] at h1
  refine h1.trans (integral_mono hi (integrable_modeSum hd hρ hρ' hS.h_pos hh S.f S.Λ S.c x)
    fun q => ?_)
  exact Finset.single_le_sum
    (f := fun j => ‖∑ ξ ∈ S.Λ, modeB S.f (twist q (S.c j)) x ξ‖ ^ 2)
    (fun i _ => by positivity) (Finset.mem_univ j)

theorem norm_trigSum_le {n : ℕ} (Λ : Finset (Space n)) (a : Space n → ℂ) (x : Space n) :
    ‖trigSum Λ a x‖ ≤ ∑ ξ ∈ Λ, ‖a ξ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_trigSum {n : ℕ} (Λ : Finset (Space n)) (a : Space n → ℂ) :
    Continuous (trigSum Λ a) := by
  unfold trigSum
  fun_prop

/-- Translations by at most `h` in the average with the kernel. -/
theorem exists_bump_translate (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : ℝ) (Λ : Finset (Space n))
    (a : Space n → ℂ) (X X' : Space n), 0 < h → ‖X' - X‖ ≤ h →
    ∫ y, bump n h y * ‖trigSum Λ a (X - y)‖ ^ 2 ≤
      C * ∫ y, bump n h y * ‖trigSum Λ a (X' - y)‖ ^ 2 := by
  obtain ⟨C, hC, hbump⟩ := exists_bump_bounds n
  refine ⟨C, hC, fun h Λ a X X' h0 hX => ?_⟩
  obtain ⟨-, hb0, hbi, -, -, hbt, -⟩ := hbump h h0
  have hi : Integrable fun y => bump n h y * ‖trigSum Λ a (X' - y)‖ ^ 2 := by
    refine hbi.mul_bdd (c := (∑ ξ ∈ Λ, ‖a ξ‖) ^ 2) ?_ (Eventually.of_forall fun y => ?_)
    · exact (((continuous_trigSum Λ a).comp (continuous_const.sub continuous_id)).norm.pow
        2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact norm_trigSum_le Λ a _
  rw [← integral_add_right_eq_self (fun y => bump n h y * ‖trigSum Λ a (X - y)‖ ^ 2) (X - X'),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (hi.const_mul C)
    (Eventually.of_forall fun y => ?_)
  · exact mul_nonneg (hb0 _).le (by positivity)
  · have h1 : X - (y + (X - X')) = X' - y := by abel
    simp only [h1]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hbt y (X - X') ?_) (by positivity)
    rwa [norm_sub_rev]

theorem avgDensity_le_density {P : Params} (hP : P.Valid) (hd : 1 ≤ d) {S : Setup d} {h₀ : ℝ}
    (hh₀ : h₀ ≤ 1) (hS : S.Meets P h₀) {x : Slot (d + 2)} (hx : x ∈ domain P)
    (hcut : S.cut x = 1) : S.avgDensity x ≤ S.density x := by
  have h1 := ((current_basic hd hP hh₀ hS).2.2.2.2 x hx).2.2.2
  have h2 := (null_line hP hS hx).2.2.2.2.2.2.1.mooreDet_pos
  have h3 : 0 ≤ S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x) :=
    mul_nonneg (pow_nonneg hS.h_pos.le _) h2.le
  rw [density, hcut, one_mul]
  nlinarith [hS.one_le_K]

/-- The lower bound of the density near the center `x₀` by the wave at `x₀`. -/
theorem exists_density_ge (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
    h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ (z : Space 3) (X : Space (d + 1)) (Y' : Slot (d + 1)),
      S.b ≤ axisDist z → axisDist z ≤ 3 * S.b → S.IsCentral P (joinSlot z Y') →
      ‖posPart Y' - X‖ ≤ S.h → ∀ j,
      c * ((S.h * axisDist z)⁻¹ ^ d * S.h ^ ((8 * d + 24) * P.ε) *
        ‖periodicWave (chartPhase S.f) S.Λ (S.c j) (z 0) X‖ ^ 2) ≤ S.density (joinSlot z Y') := by
  obtain ⟨Cg, hg, hCg, hg0, hg1, HG⟩ := exists_gauss_inverse hd hP
  obtain ⟨Cb, hCb, HB⟩ := exists_bump_translate (d + 1)
  obtain ⟨h₂, h20, h21, H2⟩ := exists_rpow_lt_final (e := P.ε) (t := P.w₀ / 4) hP.ε_pos
    (by linarith [hP.w₀_pos])
  refine ⟨(Cg * Cb)⁻¹, min hg h₂, by positivity, lt_min hg0 h20, (min_le_left _ _).trans_lt hg1,
    fun S hS z X Y' hz1 hz2 hY' hX j => ?_⟩
  have hh := hS.h_pos
  have hhε : 0 < S.h ^ P.ε := Real.rpow_pos_of_pos hh _
  have hb := hS.b_pos_final
  have hs : 0 < axisDist z := hb.trans_le hz1
  have hh1 : S.h < 1 := hS.h_lt.trans ((min_le_left _ _).trans_lt hg1)
  have hbe : S.b = S.h ^ (1 - P.ε) := by rw [b, hS.ε_eq]
  set x := joinSlot z Y' with hx
  have hxd : x ∈ domain P := by
    refine ⟨?_, ?_⟩
    · rw [← norm_ne_zero_iff, norm_tauOf_joinSlot]
      exact hs.ne'
    · have := hY'.slope_le
      have := H2 S.h hh (hS.h_lt.trans_le (min_le_right _ _))
      linarith [hP.w₀_ϱ, hP.w₀_pos]
  have h1 := avgDensity_le_density hP hd ((min_le_left _ _).trans hg1.le) hS hxd
    (cut_eq_one hY'.passive_le)
  have h2 := atom_le_avgDensity hd hP hS hh1 x j
  have h3 := HB S.h S.Λ (fun ξ => (gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ : ℂ) *
    (S.c j ξ * cexp (-(I * (x (0, 0) * chartPhase S.f ξ : ℝ))))) X (posPart Y') hh hX
  have h4 := HG S.f S.L hS.chart S.h (axisDist z) (slopeVar x) S.Λ
    (fun ξ => S.c j ξ * cexp (-(I * (x (0, 0) * chartPhase S.f ξ : ℝ)))) X hh
    (hS.h_lt.trans_le (min_le_left _ _)) (hbe ▸ hz1) (hbe ▸ hz2) hY'.slope_le
    (fun ξ hξ => ⟨(hS.height_mem ξ hξ).1, (hS.height_mem ξ hξ).2, hS.slope_le ξ hξ⟩)
  rw [trigSum_eq_periodicWave] at h4
  have hx0 : x (0, 0) = z 0 := rfl
  have hxτ : ‖tauOf x‖ = axisDist z := norm_tauOf_joinSlot z Y'
  have hxp : posPart (fiberPart x) = posPart Y' := by rw [hx, fiberPart_joinSlot]
  rw [hxp] at h2
  rw [hxτ] at h2 h3
  rw [hx0] at h2 h3 h4
  set G := ‖periodicWave (chartPhase S.f) S.Λ (S.c j) (z 0) X‖ ^ 2 with hG
  have h5 := (h3.trans (mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)))
  have hq : 0 < (S.h * axisDist z) ^ d := by positivity
  have hr : 0 < S.h ^ ((8 * d + 24) * P.ε) := Real.rpow_pos_of_pos hh _
  have h6 : G ≤ Cg * (S.h * axisDist z) ^ d * S.h ^ (-((8 * d + 24) * P.ε)) *
      (Cb * S.density x) := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  rw [Real.rpow_neg hh.le] at h6
  calc (Cg * Cb)⁻¹ * ((S.h * axisDist z)⁻¹ ^ d * S.h ^ ((8 * d + 24) * P.ε) * G)
      ≤ (Cg * Cb)⁻¹ * ((S.h * axisDist z)⁻¹ ^ d * S.h ^ ((8 * d + 24) * P.ε) *
        (Cg * (S.h * axisDist z) ^ d * (S.h ^ ((8 * d + 24) * P.ε))⁻¹ * (Cb * S.density x))) := by
        gcongr
    _ = S.density x := by
        rw [inv_pow]
        field_simp

end Setup

end ReverseSquareKnapp
