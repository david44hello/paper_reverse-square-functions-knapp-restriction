-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart

/-! # The Schur bound (3.7) for the angular measure -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

section Schur

variable {d : ℕ}

lemma angularDensity_nonneg (h ρ : ℝ) (a : Space d) : 0 ≤ angularDensity d h ρ a := by
  unfold angularDensity
  positivity

lemma measurable_angularDensity (h ρ : ℝ) : Measurable (angularDensity d h ρ) := by
  unfold angularDensity
  fun_prop

/-- The majorant `(1 + |a|²)^{-(d+1-ρ)/2}` of the density, integrable since `ρ < 1`. -/
lemma integrable_angular_majorant {ρ : ℝ} (hρ' : ρ < 1 / 4) :
    Integrable fun a : Space d => (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space d) (μ := volume)
    (r := (d : ℝ) + 1 - ρ) (by rw [finrank_euclideanSpace_fin]; linarith)
  refine h.congr (Eventually.of_forall fun a => ?_)
  change (1 + ‖a‖ ^ 2) ^ (-((d : ℝ) + 1 - ρ) / 2) = _
  rw [neg_div]

lemma angularDensity_le_majorant (h ρ : ℝ) (a : Space d) :
    angularDensity d h ρ a ≤ (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2)) := by
  unfold angularDensity
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖h ^ 2 • a‖]) (by norm_num)

lemma lintegral_angularDensity_le {ρ : ℝ} (hρ' : ρ < 1 / 4) (h : ℝ) :
    ∫⁻ a : Space d, ENNReal.ofReal (angularDensity d h ρ a) ≤
      ENNReal.ofReal (∫ a : Space d, (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2))) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_angular_majorant hρ')
    (Eventually.of_forall fun a => by positivity)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (angularDensity_le_majorant h ρ a)

/-- The angular measure is finite, uniformly in `h`. -/
theorem exists_angularMeasure_le {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    ∃ C : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → angularMeasure d h ρ univ ≤ C := by
  refine ⟨1 + Real.toNNReal (∫ a : Space d, (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2))),
    fun h _ _ => ?_⟩
  rw [angularMeasure, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.coe_add, ENNReal.coe_one]
  exact add_le_add le_rfl (lintegral_angularDensity_le hρ' h)

/-- The kernel of the shifts. -/
noncomputable def shiftKernel (d N : ℕ) (δ : ℝ) (y : Space d) : ℝ :=
  δ ^ d * ((1 + ‖δ • y‖) ^ N)⁻¹

lemma shiftKernel_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (y : Space d) : 0 ≤ shiftKernel d N δ y := by
  unfold shiftKernel
  positivity

lemma measurable_shiftKernel (N : ℕ) (δ : ℝ) : Measurable (shiftKernel d N δ) := by
  unfold shiftKernel
  fun_prop

lemma integrable_inv_pow_norm {N : ℕ} (hN : d + 6 ≤ N) :
    Integrable fun y : Space d => ((1 + ‖y‖) ^ N)⁻¹ := by
  have h := integrable_one_add_norm (E := Space d) (μ := volume) (r := (N : ℝ))
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : d < N))
  refine h.congr (Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖) ^ (-(N : ℝ)) = _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma lintegral_shiftKernel {N : ℕ} (hN : d + 6 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ y : Space d, ENNReal.ofReal (shiftKernel d N δ y) =
      ENNReal.ofReal (∫ y : Space d, ((1 + ‖y‖) ^ N)⁻¹) := by
  have h1 := integrable_inv_pow_norm hN
  have h2 : Integrable (shiftKernel d N δ) := (h1.comp_smul hδ.ne').const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    (Eventually.of_forall fun y => shiftKernel_nonneg hδ.le N y)]
  congr 1
  unfold shiftKernel
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y : Space d => ((1 + ‖y‖) ^ N)⁻¹) δ,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- The kernel itself is dominated by the density. -/
lemma shiftKernel_le {N : ℕ} (hN : d + 6 ≤ N) {ρ h δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (hh : 0 < h) (hhδ : h ^ 2 ≤ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (b : Space d) :
    shiftKernel d N δ b ≤ δ ^ (-(1 - ρ)) * angularDensity d h ρ b := by
  set B := ‖b‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg b
  set q : ℝ := (d : ℝ) + 1 - ρ with hq
  have hq0 : 0 < q := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hn1 : ‖δ • b‖ = δ * B := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
  have hn2 : ‖h ^ 2 • b‖ = h ^ 2 * B := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hδB : 0 ≤ δ * B := by positivity
  have h1 : δ ^ q * (1 + B ^ 2) ^ (q / 2) ≤ (1 + δ * B) ^ (d + 1) := by
    have e1 : δ ^ q = (δ ^ 2) ^ (q / 2) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
      congr 1
      push_cast
      ring
    rw [e1, ← Real.mul_rpow (by positivity) (by positivity)]
    calc (δ ^ 2 * (1 + B ^ 2)) ^ (q / 2) ≤ ((1 + δ * B) ^ 2) ^ (q / 2) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
          nlinarith
      _ = (1 + δ * B) ^ q := by
          rw [← Real.rpow_natCast (1 + δ * B) 2, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
      _ ≤ (1 + δ * B) ^ ((d + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ = (1 + δ * B) ^ (d + 1) := Real.rpow_natCast _ _
  have h2 : (1 + (h ^ 2 * B) ^ 2) ^ 2 ≤ (1 + δ * B) ^ 4 := by
    have e1 : 1 + (h ^ 2 * B) ^ 2 ≤ (1 + δ * B) ^ 2 := by
      have e2 : (h ^ 2 * B) ^ 2 ≤ (δ * B) ^ 2 := by gcongr
      nlinarith
    calc (1 + (h ^ 2 * B) ^ 2) ^ 2 ≤ ((1 + δ * B) ^ 2) ^ 2 := by gcongr
      _ = (1 + δ * B) ^ 4 := by ring
  have h3 : δ ^ q * (1 + B ^ 2) ^ (q / 2) * (1 + (h ^ 2 * B) ^ 2) ^ 2 ≤ (1 + δ * B) ^ N := by
    calc δ ^ q * (1 + B ^ 2) ^ (q / 2) * (1 + (h ^ 2 * B) ^ 2) ^ 2
        ≤ (1 + δ * B) ^ (d + 1) * (1 + δ * B) ^ 4 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + δ * B) ^ (d + 5) := by rw [← pow_add]
      _ ≤ (1 + δ * B) ^ N := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : δ ^ (-(1 - ρ)) * δ ^ q = δ ^ d := by
    rw [← Real.rpow_add hδ, ← Real.rpow_natCast]
    congr 1
    rw [hq]
    ring
  have h5 : (1 + (h ^ 2 * B) ^ 2) ^ (-2 : ℝ) = ((1 + (h ^ 2 * B) ^ 2) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_num
  have hp1 : 0 < (1 + B ^ 2) ^ (q / 2) := by positivity
  have hp2 : 0 < (1 + (h ^ 2 * B) ^ 2) ^ 2 := by positivity
  have hp3 : 0 < δ ^ (-(1 - ρ)) := Real.rpow_pos_of_pos hδ _
  have h7 : (1 + B ^ 2) ^ (-(q / 2)) = ((1 + B ^ 2) ^ (q / 2))⁻¹ := Real.rpow_neg (by positivity) _
  rw [shiftKernel, angularDensity, hn1, hn2, h5, ← hB, ← hq, h7, ← h4,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h6 : δ ^ (-(1 - ρ)) * (((1 + B ^ 2) ^ (q / 2))⁻¹ * ((1 + (h ^ 2 * B) ^ 2) ^ 2)⁻¹) *
      (1 + δ * B) ^ N = δ ^ (-(1 - ρ)) * ((1 + δ * B) ^ N /
        ((1 + B ^ 2) ^ (q / 2) * (1 + (h ^ 2 * B) ^ 2) ^ 2)) := by
    field_simp
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ hp3.le
  rw [le_div_iff₀ (by positivity), ← mul_assoc]
  exact h3

/-- Far points: the density at `a` is dominated by the density at `b` if `|b| ≤ 2 |a|`. -/
lemma angularDensity_le_of_norm_le {ρ h : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {a b : Space d}
    (hab : ‖b‖ ≤ 2 * ‖a‖) :
    angularDensity d h ρ a ≤ 4 ^ (d + 1) * 16 * angularDensity d h ρ b := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set s : ℝ := ((d : ℝ) + 1 - ρ) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have key : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → B ≤ 2 * A → ∀ {e : ℝ}, 0 ≤ e →
      (1 + A ^ 2) ^ (-e) ≤ 4 ^ e * (1 + B ^ 2) ^ (-e) := by
    intro A B hA hB hBA e he
    have h1 : 1 + B ^ 2 ≤ 4 * (1 + A ^ 2) := by nlinarith
    have h2 : (1 + B ^ 2) ^ e ≤ 4 ^ e * (1 + A ^ 2) ^ e := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h1 he
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have h1 := key (norm_nonneg a) (norm_nonneg b) hab hs0.le
  have h2 := key (norm_nonneg (h ^ 2 • a)) (norm_nonneg (h ^ 2 • b))
    (by rw [norm_smul, norm_smul]; nlinarith [norm_nonneg (h ^ 2)]) (e := 2) (by norm_num)
  have h3 : (4 : ℝ) ^ s ≤ 4 ^ (d + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h4 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
  rw [h4] at h2
  unfold angularDensity
  calc _ ≤ (4 ^ s * (1 + ‖b‖ ^ 2) ^ (-s)) * (16 * (1 + ‖h ^ 2 • b‖ ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (4 ^ (d + 1) * (1 + ‖b‖ ^ 2) ^ (-s)) * (16 * (1 + ‖h ^ 2 • b‖ ^ 2) ^ (-2 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- Near points: the kernel at `b - a` is dominated by the kernel at `b` if `2 |a| < |b|`. -/
lemma shiftKernel_sub_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) {a b : Space d} (hab : 2 * ‖a‖ ≤ ‖b‖) :
    shiftKernel d N δ (b - a) ≤ 2 ^ N * shiftKernel d N δ b := by
  have h1 : ‖b‖ ≤ 2 * ‖b - a‖ := by
    have := norm_sub_norm_le b a
    linarith
  have h2 : 1 + ‖δ • b‖ ≤ 2 * (1 + ‖δ • (b - a)‖) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith
  have h3 : (1 + ‖δ • b‖) ^ N ≤ 2 ^ N * (1 + ‖δ • (b - a)‖) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 N
  unfold shiftKernel
  have h4 : ((1 + ‖δ • (b - a)‖) ^ N)⁻¹ ≤ 2 ^ N * ((1 + ‖δ • b‖) ^ N)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  calc δ ^ d * ((1 + ‖δ • (b - a)‖) ^ N)⁻¹ ≤ δ ^ d * (2 ^ N * ((1 + ‖δ • b‖) ^ N)⁻¹) := by gcongr
    _ = _ := by ring

/-- (3.7) in integrated form: shifts of the modulation at the scale `δ⁻¹` cost `δ^{-(1-ρ)}`. -/
theorem exists_angular_schur {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (N : ℕ)
    (hN : d + 6 ≤ N) : ∃ C : ℝ, 0 < C ∧ ∀ (h δ : ℝ) (G : Space d → ℝ≥0∞), 0 < h → h < 1 →
      h ^ 2 ≤ δ → δ ≤ 1 → Measurable G →
      ∫⁻ a, (∫⁻ y, ENNReal.ofReal (δ ^ d * ((1 + ‖δ • y‖) ^ N)⁻¹) * G (a + y))
          ∂(angularMeasure d h ρ)
        ≤ ENNReal.ofReal (C * δ ^ (-(1 - ρ))) * ∫⁻ a, G a ∂(angularMeasure d h ρ) := by
  set I₀ : ℝ := ∫ y : Space d, ((1 + ‖y‖) ^ N)⁻¹ with hI₀
  set W₀ : ℝ := ∫ a : Space d, (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2)) with hW₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun y => by positivity
  have hW0 : 0 ≤ W₀ := integral_nonneg fun y => by positivity
  refine ⟨1 + (4 ^ (d + 1) * 16 * I₀ + 2 ^ N * W₀), by positivity, ?_⟩
  intro h δ G hh hh1 hhδ hδ1 hG
  have hδ : 0 < δ := (by positivity : 0 < h ^ 2).trans_le hhδ
  set w : Space d → ℝ := angularDensity d h ρ with hw
  set K : Space d → ℝ := shiftKernel d N δ with hK
  have hw0 : ∀ a, 0 ≤ w a := angularDensity_nonneg h ρ
  have hK0 : ∀ y, 0 ≤ K y := shiftKernel_nonneg hδ.le N
  have hwm : Measurable w := measurable_angularDensity h ρ
  have hKm : Measurable K := measurable_shiftKernel N δ
  set c : ℝ := δ ^ (-(1 - ρ)) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hKw : ∀ b, K b ≤ c * w b := shiftKernel_le hN hρ hρ' hh hhδ hδ hδ1
  -- the shifted kernel, averaged over the angular measure
  have hM : ∀ b, ∫⁻ a, ENNReal.ofReal (K (b - a)) ∂(angularMeasure d h ρ) ≤
      ENNReal.ofReal ((1 + (4 ^ (d + 1) * 16 * I₀ + 2 ^ N * W₀)) * c * w b) := by
    intro b
    have hm1 : Measurable fun a => ENNReal.ofReal (K (b - a)) :=
      ENNReal.measurable_ofReal.comp (hKm.comp (measurable_const.sub measurable_id))
    rw [angularMeasure, lintegral_add_measure, lintegral_dirac' _ hm1, sub_zero,
      lintegral_withDensity_eq_lintegral_mul _ hwm.ennreal_ofReal hm1]
    have hp : ∀ a, ENNReal.ofReal (w a) * ENNReal.ofReal (K (b - a)) ≤
        ENNReal.ofReal (4 ^ (d + 1) * 16 * w b) * ENNReal.ofReal (K (b - a)) +
          ENNReal.ofReal (2 ^ N * K b) * ENNReal.ofReal (w a) := by
      intro a
      rcases le_total (2 * ‖a‖) ‖b‖ with hab | hab
      · refine le_trans ?_ le_add_self
        rw [mul_comm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (shiftKernel_sub_le N hδ hab)) _
      · refine le_trans ?_ le_self_add
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (angularDensity_le_of_norm_le hρ hρ' hab)) _
    have h1 : ∫⁻ a, (((fun a => ENNReal.ofReal (w a)) * fun a => ENNReal.ofReal (K (b - a))) a) ≤
        ENNReal.ofReal (4 ^ (d + 1) * 16 * w b) * ENNReal.ofReal I₀ +
          ENNReal.ofReal (2 ^ N * K b) * ENNReal.ofReal W₀ := by
      refine (lintegral_mono hp).trans ?_
      rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
        lintegral_const_mul _ hwm.ennreal_ofReal,
        lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (K y)) b,
        lintegral_shiftKernel hN hδ]
      gcongr
      exact lintegral_angularDensity_le hρ' h
    refine (add_le_add le_rfl h1).trans ?_
    have hwb := hw0 b
    have hKb := hK0 b
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add hKb (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hKw b
    have h3 : w b ≤ c * w b := le_mul_of_one_le_left hwb hc1
    calc K b + (4 ^ (d + 1) * 16 * w b * I₀ + 2 ^ N * K b * W₀)
        ≤ c * w b + (4 ^ (d + 1) * 16 * (c * w b) * I₀ + 2 ^ N * (c * w b) * W₀) := by gcongr
      _ = _ := by ring
  -- shift, exchange the integrals
  have hsf : SFinite (angularMeasure d h ρ) := by
    unfold angularMeasure
    infer_instance
  have hshift : ∀ a, ∫⁻ y, ENNReal.ofReal (δ ^ d * ((1 + ‖δ • y‖) ^ N)⁻¹) * G (a + y) =
      ∫⁻ b, ENNReal.ofReal (K (b - a)) * G b := by
    intro a
    rw [← lintegral_sub_right_eq_self (fun y =>
      ENNReal.ofReal (δ ^ d * ((1 + ‖δ • y‖) ^ N)⁻¹) * G (a + y)) a]
    refine lintegral_congr fun b => ?_
    rw [add_sub_cancel]
    rfl
  rw [lintegral_congr hshift, lintegral_lintegral_swap]
  · calc ∫⁻ b, (∫⁻ a, ENNReal.ofReal (K (b - a)) * G b ∂(angularMeasure d h ρ))
        ≤ ∫⁻ b, ENNReal.ofReal ((1 + (4 ^ (d + 1) * 16 * I₀ + 2 ^ N * W₀)) * c) *
            (ENNReal.ofReal (w b) * G b) := by
          refine lintegral_mono fun b => ?_
          have hm1 : Measurable fun a => ENNReal.ofReal (K (b - a)) :=
            (hKm.comp (measurable_const.sub measurable_id)).ennreal_ofReal
          rw [lintegral_mul_const _ hm1, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_left (hM b) _
      _ = ENNReal.ofReal ((1 + (4 ^ (d + 1) * 16 * I₀ + 2 ^ N * W₀)) * c) *
            ∫⁻ b, ENNReal.ofReal (w b) * G b :=
          lintegral_const_mul _ (hwm.ennreal_ofReal.mul hG)
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          rw [angularMeasure, lintegral_add_measure,
            lintegral_withDensity_eq_lintegral_mul _ hwm.ennreal_ofReal hG]
          exact le_add_self
  · refine (Measurable.mul ?_ (hG.comp measurable_snd)).aemeasurable
    exact ENNReal.measurable_ofReal.comp (hKm.comp (measurable_snd.sub measurable_fst))

end Schur

end ReverseSquareKnapp
