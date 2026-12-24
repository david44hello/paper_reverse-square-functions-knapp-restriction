-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.SymbolFourier
public import ReverseSquareKnapp.Energy.Schur
public import ReverseSquareKnapp.Energy.Kernel

/-! # Proposition 4.2 (2): the averaged bound for double sums with a localized symbol -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-! ### The kernel in the space variables -/

theorem integrable_japanese_averaging (n : ℕ) :
    Integrable fun y : Space n => (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)) := by
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume)
    (r := 2 * ((n : ℝ) + 2)) (by
      rw [finrank_euclideanSpace_fin]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  refine h1.congr (Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖ ^ 2) ^ (-(2 * ((n : ℝ) + 2)) / 2) = _
  congr 1
  ring

theorem integral_japanese_pos_averaging (n : ℕ) :
    0 < ∫ y : Space n, (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)) := by
  rw [integral_pos_iff_support_of_nonneg (fun y => by positivity)
    (integrable_japanese_averaging n)]
  have h1 : Function.support (fun y : Space n => (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2))) = univ :=
    eq_univ_of_forall fun y => (by positivity : (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)) ≠ 0)
  rw [h1]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

theorem bump_nonneg_averaging (n : ℕ) {h : ℝ} (hh : 0 < h) (x : Space n) : 0 ≤ bump n h x := by
  have := integral_japanese_pos_averaging n
  unfold bump
  positivity

theorem measurable_bump_averaging (n : ℕ) (h : ℝ) : Measurable (bump n h) := by
  unfold bump
  fun_prop

theorem integrable_bump_averaging (n : ℕ) {h : ℝ} (hh : 0 < h) : Integrable (bump n h) :=
  ((integrable_japanese_averaging n).comp_smul (inv_ne_zero hh.ne')).const_mul _

theorem integral_bump_averaging (n : ℕ) {h : ℝ} (hh : 0 < h) : ∫ x, bump n h x = 1 := by
  have h0 := integral_japanese_pos_averaging n
  unfold bump
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun y : Space n => (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2))) h⁻¹, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- Translations of the kernel cost a power of the distance at the scale `h`. -/
theorem bump_add_le_averaging (n : ℕ) {h : ℝ} (hh : 0 < h) (x y : Space n) :
    bump n h (x + y) ≤ 2 ^ (n + 2) * (1 + ‖h⁻¹ • y‖) ^ (2 * n + 4) * bump n h x := by
  have h0 := integral_japanese_pos_averaging n
  set u := h⁻¹ • x with hu
  set v := h⁻¹ • y with hv
  have h1 : 1 + ‖u‖ ^ 2 ≤ 2 * (1 + ‖v‖) ^ 2 * (1 + ‖u + v‖ ^ 2) := by
    have h2 : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
      have := norm_sub_le (u + v) v
      rwa [add_sub_cancel_right] at this
    have h3 : ‖u‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg u, sq_nonneg (‖u + v‖ - ‖v‖)]
    nlinarith [norm_nonneg v, sq_nonneg ‖u + v‖, mul_nonneg (norm_nonneg v) (sq_nonneg ‖u + v‖),
      mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖u + v‖)]
  have h4 : (1 + ‖u + v‖ ^ 2) ^ (-((n : ℝ) + 2)) ≤
      2 ^ (n + 2) * (1 + ‖v‖) ^ (2 * n + 4) * (1 + ‖u‖ ^ 2) ^ (-((n : ℝ) + 2)) := by
    have e : ∀ {r : ℝ}, 0 < r → r ^ (-((n : ℝ) + 2)) = (r ^ (n + 2))⁻¹ := by
      intro r hr
      rw [Real.rpow_neg hr.le, ← Real.rpow_natCast]
      push_cast
      rfl
    rw [e (by positivity), e (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    calc (1 + ‖u‖ ^ 2) ^ (n + 2) ≤ (2 * (1 + ‖v‖) ^ 2 * (1 + ‖u + v‖ ^ 2)) ^ (n + 2) := by gcongr
      _ = _ := by
        rw [mul_pow, mul_pow, ← pow_mul, show 2 * (n + 2) = 2 * n + 4 by ring]
        ring
  unfold bump
  rw [smul_add, ← hu, ← hv]
  calc _ ≤ (∫ y : Space n, (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)))⁻¹ * h⁻¹ ^ n *
        (2 ^ (n + 2) * (1 + ‖v‖) ^ (2 * n + 4) * (1 + ‖u‖ ^ 2) ^ (-((n : ℝ) + 2))) := by gcongr
    _ = _ := by ring

/-- The averaging measure is finite, uniformly in `h`. -/
theorem exists_avgMeasure_le {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    ∃ C : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 →
      avgMeasure d h ρ univ ≤ C ∧ angularMeasure d h ρ univ ≤ C ∧
        ∫ x, bump (d + 1) h x = 1 := by
  obtain ⟨C, hC⟩ := exists_angularMeasure_le hd hρ hρ'
  refine ⟨C, fun h hh hh1 => ⟨?_, hC h hh hh1, integral_bump_averaging _ hh⟩⟩
  have hsf : SFinite (angularMeasure d h ρ) := by
    unfold angularMeasure
    infer_instance
  rw [avgMeasure, ← univ_prod_univ, Measure.prod_prod, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_bump_averaging _ hh)
      (Eventually.of_forall (bump_nonneg_averaging _ hh)), integral_bump_averaging _ hh,
    ENNReal.ofReal_one, one_mul]
  exact hC h hh hh1

/-! ### Shifts of the twisted sums -/

/-- The sum of the twisted modes. -/
noncomputable def twistSum {d : ℕ} (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ)
    (q : Space (d + 1) × Space d) : ℂ :=
  ∑ ξ ∈ Λ, twist q B ξ

/-- The shift of translation and modulation that belongs to the dual variables `(t, y)`. -/
noncomputable def avgShift {d : ℕ} (h δ : ℝ) (p : ℝ × Space d) : Space (d + 1) × Space d :=
  (-(h * p.1) • EuclideanSpace.single (Fin.last d) (1 : ℝ), δ⁻¹ • p.2)

theorem avgShift_neg {d : ℕ} (h δ : ℝ) (p : ℝ × Space d) : avgShift h δ (-p) = -avgShift h δ p := by
  unfold avgShift
  ext1 <;> simp

theorem continuous_avgShift {d : ℕ} (h δ : ℝ) : Continuous (avgShift (d := d) h δ) := by
  unfold avgShift
  fun_prop

theorem continuous_twistSum {d : ℕ} (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ) :
    Continuous (twistSum Λ B) := by
  unfold twistSum twist
  fun_prop

theorem norm_twistSum_le {d : ℕ} (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ)
    (q : Space (d + 1) × Space d) : ‖twistSum Λ B q‖ ≤ ∑ ξ ∈ Λ, ‖B ξ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [twist, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]

/-- The phase of one mode in the dual variables. -/
noncomputable def dualPhase {d : ℕ} (h δ : ℝ) (v₀ : Space d) (ξ : Space (d + 1))
    (p : ℝ × Space d) : ℝ :=
  h * height ξ * p.1 + ⟪δ⁻¹ • (slope ξ - v₀), p.2⟫

theorem dualPhase_neg {d : ℕ} (h δ : ℝ) (v₀ : Space d) (ξ : Space (d + 1)) (p : ℝ × Space d) :
    dualPhase h δ v₀ ξ (-p) = -dualPhase h δ v₀ ξ p := by
  unfold dualPhase
  rw [Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  ring

theorem pairDot_pairVar {d : ℕ} (h δ : ℝ) (v₀ : Space d) (ξ ξ' : Space (d + 1)) (z : PairVar d) :
    pairDot (pairVar h δ v₀ ξ ξ') z = dualPhase h δ v₀ ξ z.1 + dualPhase h δ v₀ ξ' z.2 := rfl

/-- The exponential of the symbol shifts the twist, up to a factor that does not depend on the
frequency. -/
theorem twist_add_avgShift {d : ℕ} (h δ : ℝ) (v₀ : Space d) (q : Space (d + 1) × Space d)
    (B : Space (d + 1) → ℂ) (ξ : Space (d + 1)) (p : ℝ × Space d) :
    twist (q + avgShift h δ p) B ξ = cexp (I * (δ⁻¹ * ⟪p.2, v₀⟫ : ℝ)) *
      (twist q B ξ * cexp (I * (dualPhase h δ v₀ ξ p : ℝ))) := by
  have key : ⟪(q + avgShift h δ p).2, slope ξ⟫ - ⟪(q + avgShift h δ p).1, ξ⟫ =
      δ⁻¹ * ⟪p.2, v₀⟫ + ((⟪q.2, slope ξ⟫ - ⟪q.1, ξ⟫) + dualPhase h δ v₀ ξ p) := by
    have h1 : ⟪EuclideanSpace.single (Fin.last d) (1 : ℝ), ξ⟫ = height ξ := by
      rw [EuclideanSpace.inner_single_left]
      simp [height]
    rw [avgShift, dualPhase, Prod.snd_add, Prod.fst_add, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, h1, real_inner_smul_left, inner_sub_left,
      real_inner_comm p.2 (slope ξ), real_inner_comm p.2 v₀]
    ring
  unfold twist
  rw [key, ofReal_add, ofReal_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  ring

theorem twistSum_add_avgShift {d : ℕ} (h δ : ℝ) (v₀ : Space d) (q : Space (d + 1) × Space d)
    (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ) (p : ℝ × Space d) :
    twistSum Λ B (q + avgShift h δ p) = cexp (I * (δ⁻¹ * ⟪p.2, v₀⟫ : ℝ)) *
      ∑ ξ ∈ Λ, twist q B ξ * cexp (I * (dualPhase h δ v₀ ξ p : ℝ)) := by
  rw [twistSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => twist_add_avgShift h δ v₀ q B ξ p

theorem star_cexp_I_mul_averaging (r : ℝ) :
    star (cexp (I * (r : ℝ))) = cexp (I * ((-r : ℝ) : ℂ)) := by
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj, map_mul, conj_I, conj_ofReal]
  push_cast
  ring_nf

/-- The double sum with a separated exponential is a product of two shifted sums. -/
theorem norm_double_sum_exp {d : ℕ} (h δ : ℝ) (v₀ : Space d) (q : Space (d + 1) × Space d)
    (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ) (z : PairVar d) :
    ‖∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, cexp (I * (pairDot (pairVar h δ v₀ ξ ξ') z : ℝ)) *
        (star (twist q B ξ) * twist q B ξ')‖ =
      ‖twistSum Λ B (q - avgShift h δ z.1)‖ * ‖twistSum Λ B (q + avgShift h δ z.2)‖ := by
  have h1 : ‖twistSum Λ B (q - avgShift h δ z.1)‖ =
      ‖∑ ξ ∈ Λ, star (twist q B ξ) * cexp (I * (dualPhase h δ v₀ ξ z.1 : ℝ))‖ := by
    rw [sub_eq_add_neg, ← avgShift_neg, twistSum_add_avgShift h δ v₀, norm_mul, mul_comm I,
      norm_exp_ofReal_mul_I, one_mul, ← norm_star, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [star_mul', star_cexp_I_mul_averaging, dualPhase_neg, neg_neg]
  have h2 : ‖twistSum Λ B (q + avgShift h δ z.2)‖ =
      ‖∑ ξ ∈ Λ, twist q B ξ * cexp (I * (dualPhase h δ v₀ ξ z.2 : ℝ))‖ := by
    rw [twistSum_add_avgShift h δ v₀, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
  rw [h1, h2, ← norm_mul, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
  rw [pairDot_pairVar, ofReal_add, mul_add, Complex.exp_add]
  ring

/-! ### The weight in the dual variables -/

/-- The weight `((1 + |t|)(1 + |y|))^{-N}`. -/
noncomputable def dualWeight {d : ℕ} (N : ℕ) (p : ℝ × Space d) : ℝ :=
  ((1 + |p.1|) ^ N)⁻¹ * ((1 + ‖p.2‖) ^ N)⁻¹

theorem dualWeight_nonneg {d : ℕ} (N : ℕ) (p : ℝ × Space d) : 0 ≤ dualWeight N p := by
  unfold dualWeight
  positivity

theorem dualWeight_neg {d : ℕ} (N : ℕ) (p : ℝ × Space d) : dualWeight N (-p) = dualWeight N p := by
  simp [dualWeight]

theorem measurable_dualWeight {d : ℕ} (N : ℕ) : Measurable (dualWeight (d := d) N) := by
  unfold dualWeight
  fun_prop

theorem integrable_inv_one_add_pow_averaging {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {N : ℕ} (hN : Module.finrank ℝ E < N) :
    Integrable (fun y : E => ((1 + ‖y‖) ^ N)⁻¹) μ := by
  refine (integrable_one_add_norm (E := E) (μ := μ) (r := (N : ℝ)) (by exact_mod_cast hN)).congr
    (Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖) ^ (-(N : ℝ)) = _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem integrable_dualWeight {d N : ℕ} (hN : d + 1 < N) :
    Integrable (dualWeight (d := d) N) := by
  have h1 : Integrable fun t : ℝ => ((1 + |t|) ^ N)⁻¹ :=
    integrable_inv_one_add_pow_averaging volume (by rw [Module.finrank_self]; omega)
  have h2 : Integrable fun y : Space d => ((1 + ‖y‖) ^ N)⁻¹ :=
    integrable_inv_one_add_pow_averaging volume (by rw [finrank_euclideanSpace_fin]; omega)
  exact h1.mul_prod h2

/-! ### The shifts in the average -/

/-- Dilation in an integral over `ℝᵈ`. -/
theorem lintegral_eq_mul_lintegral_smul_averaging {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y = ENNReal.ofReal (δ ^ d) * ∫⁻ y, f (δ • y) := by
  have h1 := lintegral_map (μ := (volume : Measure (Space d))) hf (measurable_const_smul δ)
  rw [Measure.map_addHaar_smul volume hδ.ne', lintegral_smul_measure, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity)] at h1
  rw [← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Shift in the space variable. -/
theorem lintegral_bump_shift_le {d : ℕ} {h : ℝ} (hh : 0 < h) (t : ℝ)
    {Φ : Space (d + 1) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ (x + (-(h * t)) • EuclideanSpace.single (Fin.last d) (1 : ℝ))
        ∂(volume.withDensity fun x => ENNReal.ofReal (bump (d + 1) h x)) ≤
      ENNReal.ofReal (2 ^ (d + 3) * (1 + |t|) ^ (2 * d + 6)) *
        ∫⁻ x, Φ x ∂(volume.withDensity fun x => ENNReal.ofReal (bump (d + 1) h x)) := by
  set e : Space (d + 1) := EuclideanSpace.single (Fin.last d) (1 : ℝ) with he
  have hbm := (measurable_bump_averaging (d + 1) h).ennreal_ofReal
  have hΦ' : Measurable fun x => Φ (x + (-(h * t)) • e) := hΦ.comp (measurable_id.add_const _)
  rw [lintegral_withDensity_eq_lintegral_mul _ hbm hΦ',
    lintegral_withDensity_eq_lintegral_mul _ hbm hΦ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right_eq_self _ ((h * t) • e)]
  refine lintegral_mono fun x => ?_
  simp only [Pi.mul_apply]
  rw [neg_smul, add_neg_cancel_right, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 := bump_add_le_averaging (d + 1) hh x ((h * t) • e)
  have h2 : ‖h⁻¹ • (h * t) • e‖ = |t| := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, norm_smul, he,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  rw [h2] at h1
  exact h1

/-- The averaged square of the shifted function, for the weight in the dual variables. -/
theorem exists_avg_shift {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h δ : ℝ) (F : Space (d + 1) × Space d → ℝ≥0∞), 0 < h → h < 1 →
      h ^ 2 ≤ δ → δ ≤ 1 → Measurable F →
      ∫⁻ q, (∫⁻ p, ENNReal.ofReal (dualWeight (2 * d + 8) p) * F (q + avgShift h δ p))
          ∂(avgMeasure d h ρ)
        ≤ ENNReal.ofReal (C * δ ^ (-(1 - ρ))) * ∫⁻ q, F q ∂(avgMeasure d h ρ) := by
  obtain ⟨C₁, hC₁, hS⟩ := exists_angular_schur hd hρ hρ' (2 * d + 8) (by omega)
  have hI : Integrable fun t : ℝ => ((1 + |t|) ^ 2)⁻¹ :=
    integrable_inv_one_add_pow_averaging volume (by rw [Module.finrank_self]; omega)
  set I₀ : ℝ := ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹ with hI₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun t => by positivity
  refine ⟨C₁ * (2 ^ (d + 3) * I₀) + 1, by positivity, fun h δ F hh hh1 hhδ hδ1 hF => ?_⟩
  have hδ : 0 < δ := (by positivity : 0 < h ^ 2).trans_le hhδ
  have hD : 0 ≤ δ ^ (-(1 - ρ)) := by positivity
  set e : Space (d + 1) := EuclideanSpace.single (Fin.last d) (1 : ℝ) with he
  set μ : Measure (Space (d + 1)) :=
    volume.withDensity fun x => ENNReal.ofReal (bump (d + 1) h x) with hμ
  set ν : Measure (Space d) := angularMeasure d h ρ with hν
  have hsf : SFinite ν := by
    rw [hν]
    unfold angularMeasure
    infer_instance
  have havg : avgMeasure d h ρ = μ.prod ν := rfl
  set α : ℝ → ℝ := fun t => ((1 + |t|) ^ (2 * d + 8))⁻¹ with hα
  set κ : Space d → ℝ := fun y => δ ^ d * ((1 + ‖δ • y‖) ^ (2 * d + 8))⁻¹ with hκ
  have hαm : Measurable α := by fun_prop
  have hκm : Measurable κ := by fun_prop
  have hα0 : ∀ t, 0 ≤ α t := fun t => by positivity
  -- the integral in `y`, dilated
  have h1 : ∀ q : Space (d + 1) × Space d,
      ∫⁻ p, ENNReal.ofReal (dualWeight (2 * d + 8) p) * F (q + avgShift h δ p) =
        ∫⁻ t, ENNReal.ofReal (α t) *
          ∫⁻ y, ENNReal.ofReal (κ y) * F (q.1 + (-(h * t)) • e, q.2 + y) := by
    intro q
    have hm : Measurable fun p : ℝ × Space d =>
        ENNReal.ofReal (dualWeight (2 * d + 8) p) * F (q + avgShift h δ p) :=
      (measurable_dualWeight _).ennreal_ofReal.mul
        (hF.comp ((continuous_avgShift h δ).measurable.const_add q))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun t => ?_
    have h2 := lintegral_eq_mul_lintegral_smul_averaging hδ
      (hm.comp (measurable_prodMk_left (x := t)))
    simp only [Function.comp_def] at h2
    rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have h2 : q + avgShift h δ (t, δ • y) = (q.1 + (-(h * t)) • e, q.2 + y) := by
      rw [avgShift, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      rfl
    rw [h2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (hα0 t)]
    congr 2
    simp only [dualWeight, hα, hκ]
    ring
  -- the integral over the average for fixed `t`
  have h3 : ∀ t : ℝ, ∫⁻ q, (∫⁻ y, ENNReal.ofReal (κ y) * F (q.1 + (-(h * t)) • e, q.2 + y))
        ∂(μ.prod ν) ≤
      ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ))) *
        (ENNReal.ofReal (2 ^ (d + 3) * (1 + |t|) ^ (2 * d + 6)) * ∫⁻ q, F q ∂(μ.prod ν)) := by
    intro t
    have hm : Measurable fun r : (Space (d + 1) × Space d) × Space d =>
        ENNReal.ofReal (κ r.2) * F (r.1.1 + (-(h * t)) • e, r.1.2 + r.2) := by
      refine (hκm.comp measurable_snd).ennreal_ofReal.mul (hF.comp ?_)
      fun_prop
    have hΦ : Measurable fun x => ∫⁻ a, F (x, a) ∂ν := hF.lintegral_prod_right'
    rw [lintegral_prod _ hm.lintegral_prod_right'.aemeasurable, lintegral_prod _ hF.aemeasurable]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ))) *
          ∫⁻ a, F (x + (-(h * t)) • e, a) ∂ν ∂μ := by
          refine lintegral_mono fun x => ?_
          exact hS h δ (fun a => F (x + (-(h * t)) • e, a)) hh hh1 hhδ hδ1
            (hF.comp measurable_prodMk_left)
      _ = ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ))) *
          ∫⁻ x, (fun x => ∫⁻ a, F (x, a) ∂ν) (x + (-(h * t)) • e) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          exact lintegral_bump_shift_le hh t hΦ
  have hjoint : Measurable fun r : (Space (d + 1) × Space d) × ℝ =>
      ENNReal.ofReal (α r.2) *
        ∫⁻ y, ENNReal.ofReal (κ y) * F (r.1.1 + (-(h * r.2)) • e, r.1.2 + y) := by
    refine (hαm.comp measurable_snd).ennreal_ofReal.mul ?_
    have hm : Measurable fun r : ((Space (d + 1) × Space d) × ℝ) × Space d =>
        ENNReal.ofReal (κ r.2) * F (r.1.1.1 + (-(h * r.1.2)) • e, r.1.1.2 + r.2) := by
      refine (hκm.comp measurable_snd).ennreal_ofReal.mul (hF.comp ?_)
      fun_prop
    exact hm.lintegral_prod_right'
  rw [havg, lintegral_congr h1, lintegral_lintegral_swap hjoint.aemeasurable]
  set L := ∫⁻ q, F q ∂(μ.prod ν) with hL
  have h4 : ∀ t : ℝ, ENNReal.ofReal (α t) * (ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ))) *
      (ENNReal.ofReal (2 ^ (d + 3) * (1 + |t|) ^ (2 * d + 6)) * L)) =
      ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ)) * 2 ^ (d + 3)) * L *
        ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹) := by
    intro t
    have h5 : α t * (C₁ * δ ^ (-(1 - ρ))) * (2 ^ (d + 3) * (1 + |t|) ^ (2 * d + 6)) =
        C₁ * δ ^ (-(1 - ρ)) * 2 ^ (d + 3) * ((1 + |t|) ^ 2)⁻¹ := by
      have h6 : α t * (1 + |t|) ^ (2 * d + 6) = ((1 + |t|) ^ 2)⁻¹ := by
        simp only [hα]
        rw [show 2 * d + 8 = (2 * d + 6) + 2 by ring, pow_add, mul_inv]
        field_simp
      rw [← h6]
      ring
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hα0 t),
      ← ENNReal.ofReal_mul (mul_nonneg (hα0 t) (by positivity)), h5,
      ENNReal.ofReal_mul (by positivity)]
    ring
  calc _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (α t) * (ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ))) *
        (ENNReal.ofReal (2 ^ (d + 3) * (1 + |t|) ^ (2 * d + 6)) * L)) := by
        refine lintegral_mono fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h3 t
    _ = ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ)) * 2 ^ (d + 3)) * L * ENNReal.ofReal I₀ := by
        rw [lintegral_congr h4, lintegral_const_mul _ (by fun_prop),
          ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun t => by positivity)]
    _ = ENNReal.ofReal (C₁ * δ ^ (-(1 - ρ)) * 2 ^ (d + 3) * I₀) * L := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ * δ ^ (-(1 - ρ)) * 2 ^ (d + 3))]
        ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc C₁ * δ ^ (-(1 - ρ)) * 2 ^ (d + 3) * I₀ =
              C₁ * (2 ^ (d + 3) * I₀) * δ ^ (-(1 - ρ)) := by ring
          _ ≤ (C₁ * (2 ^ (d + 3) * I₀) + 1) * δ ^ (-(1 - ρ)) := by
              gcongr
              linarith

/-! ### The double sum -/

/-- The double sum as an integral of products of shifted sums, in absolute value. -/
theorem enorm_double_sum_le {d N : ℕ} (hN : d + 1 < N) {h δ K : ℝ} (hK : 0 ≤ K) (v₀ : Space d)
    (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ) {T : PairVar d → ℝ} {g : PairVar d → ℂ}
    (hg : Continuous g) (hgK : ∀ z, ‖g z‖ ≤ K * (dualWeight N z.1 * dualWeight N z.2))
    (hT : ∀ q, (T q : ℂ) = ∫ z, g z * cexp (I * (pairDot q z : ℝ)))
    (q : Space (d + 1) × Space d) :
    ‖∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (T (pairVar h δ v₀ ξ ξ') : ℂ) *
        (star (twist q B ξ) * twist q B ξ')‖ₑ ≤
      ENNReal.ofReal (2 * K * ∫ p : ℝ × Space d, dualWeight N p) *
        ∫⁻ p, ENNReal.ofReal (dualWeight N p) * ‖twistSum Λ B (q + avgShift h δ p)‖ₑ ^ 2 := by
  have hW := integrable_dualWeight (d := d) hN
  have hWm := measurable_dualWeight (d := d) N
  have hW0 := dualWeight_nonneg (d := d) N
  have hgi : Integrable g :=
    ((hW.mul_prod hW).const_mul K).mono' hg.aestronglyMeasurable (Eventually.of_forall hgK)
  have hpd : ∀ r : PairVar d, Continuous fun z => cexp (I * (pairDot r z : ℝ)) := by
    intro r
    unfold pairDot
    fun_prop
  have hgi' : ∀ r : PairVar d, Integrable fun z => g z * cexp (I * (pairDot r z : ℝ)) := by
    intro r
    refine hgi.mono (hg.mul (hpd r)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
  have h1 : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (T (pairVar h δ v₀ ξ ξ') : ℂ) * (star (twist q B ξ) * twist q B ξ') =
      ∫ z, g z * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, cexp (I * (pairDot (pairVar h δ v₀ ξ ξ') z : ℝ)) *
        (star (twist q B ξ) * twist q B ξ') := by
    have h2 : ∀ z, g z * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, cexp (I * (pairDot (pairVar h δ v₀ ξ ξ') z : ℝ)) *
        (star (twist q B ξ) * twist q B ξ') =
        ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, g z * cexp (I * (pairDot (pairVar h δ v₀ ξ ξ') z : ℝ)) *
          (star (twist q B ξ) * twist q B ξ') := by
      intro z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ' _ => by ring
    simp_rw [h2]
    rw [integral_finsetSum _ fun ξ _ => integrable_finsetSum _ fun ξ' _ => (hgi' _).mul_const _]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [integral_finsetSum _ fun ξ' _ => (hgi' _).mul_const _]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [integral_mul_const, ← hT]
  set U := twistSum Λ B with hU
  have hUc : Continuous U := continuous_twistSum Λ B
  have hsc := continuous_avgShift (d := d) h δ
  have hm1 : Measurable fun p : ℝ × Space d => ‖U (q - avgShift h δ p)‖ₑ ^ 2 :=
    (hUc.comp (continuous_const.sub hsc)).measurable.enorm.pow_const 2
  have hm2 : Measurable fun p : ℝ × Space d => ‖U (q + avgShift h δ p)‖ₑ ^ 2 :=
    (hUc.comp (continuous_const.add hsc)).measurable.enorm.pow_const 2
  have hw := hWm.ennreal_ofReal
  set M : ℝ≥0∞ := ∫⁻ p : ℝ × Space d, ENNReal.ofReal (dualWeight N p) with hM
  have hM' : M = ENNReal.ofReal (∫ p : ℝ × Space d, dualWeight N p) :=
    (ofReal_integral_eq_lintegral_ofReal hW (Eventually.of_forall hW0)).symm
  set Q : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (dualWeight N p) * ‖U (q + avgShift h δ p)‖ₑ ^ 2 with hQ
  have hQ' : ∫⁻ p, ENNReal.ofReal (dualWeight N p) * ‖U (q - avgShift h δ p)‖ₑ ^ 2 = Q := by
    have hneg : (volume : Measure (ℝ × Space d)).IsNegInvariant :=
      ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure (Space d)))).map_eq⟩
    rw [hQ, ← lintegral_neg_eq_self]
    refine lintegral_congr fun p => ?_
    rw [dualWeight_neg, avgShift_neg, sub_neg_eq_add]
  have hab : ∀ a b : ℝ≥0∞, a * b ≤ a ^ 2 + b ^ 2 := by
    intro a b
    rcases le_total a b with hh | hh
    · calc a * b ≤ b * b := by gcongr
        _ = b ^ 2 := (sq b).symm
        _ ≤ _ := le_add_self
    · calc a * b ≤ a * a := by gcongr
        _ = a ^ 2 := (sq a).symm
        _ ≤ _ := le_self_add
  rw [h1]
  calc _ ≤ ∫⁻ z, ‖g z * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, cexp (I * (pairDot (pairVar h δ v₀ ξ ξ') z : ℝ)) *
        (star (twist q B ξ) * twist q B ξ')‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z : PairVar d, ENNReal.ofReal K *
        (ENNReal.ofReal (dualWeight N z.1) * ‖U (q - avgShift h δ z.1)‖ₑ ^ 2 *
            ENNReal.ofReal (dualWeight N z.2) +
          ENNReal.ofReal (dualWeight N z.1) *
            (ENNReal.ofReal (dualWeight N z.2) * ‖U (q + avgShift h δ z.2)‖ₑ ^ 2)) := by
        refine lintegral_mono fun z => ?_
        have h3 : ‖∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, cexp (I * (pairDot (pairVar h δ v₀ ξ ξ') z : ℝ)) *
            (star (twist q B ξ) * twist q B ξ')‖ₑ =
            ‖U (q - avgShift h δ z.1)‖ₑ * ‖U (q + avgShift h δ z.2)‖ₑ := by
          rw [← ofReal_norm, norm_double_sum_exp, ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm]
        have h4 : ‖g z‖ₑ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal (dualWeight N z.1) * ENNReal.ofReal (dualWeight N z.2)) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (hW0 _), ← ENNReal.ofReal_mul hK]
          exact ENNReal.ofReal_le_ofReal (hgK z)
        rw [enorm_mul, h3]
        refine (mul_le_mul' h4 (hab _ _)).trans (le_of_eq ?_)
        ring
    _ = ENNReal.ofReal K * (Q * M + M * Q) := by
        have hf1 : Measurable fun p : ℝ × Space d =>
            ENNReal.ofReal (dualWeight N p) * ‖U (q - avgShift h δ p)‖ₑ ^ 2 := hw.mul hm1
        have hf2 : Measurable fun p : ℝ × Space d =>
            ENNReal.ofReal (dualWeight N p) * ‖U (q + avgShift h δ p)‖ₑ ^ 2 := hw.mul hm2
        have e1 : ∫⁻ z : PairVar d, ENNReal.ofReal (dualWeight N z.1) *
            ‖U (q - avgShift h δ z.1)‖ₑ ^ 2 * ENNReal.ofReal (dualWeight N z.2) = Q * M := by
          rw [← hQ', hM, Measure.volume_eq_prod]
          exact lintegral_prod_mul hf1.aemeasurable hw.aemeasurable
        have e2 : ∫⁻ z : PairVar d, ENNReal.ofReal (dualWeight N z.1) *
            (ENNReal.ofReal (dualWeight N z.2) * ‖U (q + avgShift h δ z.2)‖ₑ ^ 2) = M * Q := by
          rw [hQ, hM, Measure.volume_eq_prod]
          exact lintegral_prod_mul hw.aemeasurable hf2.aemeasurable
        have hf3 : Measurable fun z : PairVar d => ENNReal.ofReal (dualWeight N z.1) *
            ‖U (q - avgShift h δ z.1)‖ₑ ^ 2 * ENNReal.ofReal (dualWeight N z.2) :=
          (hf1.comp measurable_fst).mul (hw.comp measurable_snd)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hf3, e1, e2]
    _ = _ := by
        have hI0 : 0 ≤ ∫ p : ℝ × Space d, dualWeight N p := integral_nonneg hW0
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ← hM',
          ENNReal.ofReal_ofNat]
        ring

/-- A double sum over frequencies whose coefficient is a symbol at the scale `δ` is bounded, after the
average over translations and modulations, by the averaged square of the sum of the modes, with the
factor `C A R^{2d} δ^{-(1-ρ)}`, for `h² ≤ δ ≤ 1`, `0 < ρ < 1/4` and frequencies with
`κ₁ ≤ h·height ≤ κ₂`. The coefficients `B` are arbitrary. -/
theorem exists_averaging {d : ℕ} (hd : 1 ≤ d) {κ₁ κ₂ ρ : ℝ} (hκ₁ : 0 < κ₁) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 4) : ∃ (C : ℝ) (J : ℕ), 0 < C ∧ ∀ (h δ R A : ℝ) (T : PairVar d → ℝ)
      (v₀ : Space d) (Λ : Finset (Space (d + 1))) (B : Space (d + 1) → ℂ), 0 < h → h < 1 →
      h ^ 2 ≤ δ → δ ≤ 1 → 1 ≤ R → 0 ≤ A → IsSymbol κ₁ κ₂ R A J T →
      (∀ ξ ∈ Λ, κ₁ ≤ h * height ξ ∧ h * height ξ ≤ κ₂) →
      ∫ q, ‖∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (T (pairVar h δ v₀ ξ ξ') : ℂ) *
          (star (twist q B ξ) * twist q B ξ')‖ ∂(avgMeasure d h ρ)
        ≤ C * A * R ^ (2 * d) * δ ^ (-(1 - ρ)) *
          ∫ q, ‖∑ ξ ∈ Λ, twist q B ξ‖ ^ 2 ∂(avgMeasure d h ρ) := by
  obtain ⟨C₁, J, hC₁, hF⟩ := exists_symbol_fourier d (2 * d + 8) (κ₂ := κ₂) hκ₁
  obtain ⟨C₂, hC₂, hS⟩ := exists_avg_shift hd hρ hρ'
  obtain ⟨C₃, hC₃⟩ := exists_avgMeasure_le hd hρ hρ'
  set W : ℝ := ∫ p : ℝ × Space d, dualWeight (2 * d + 8) p with hW
  have hW0 : 0 ≤ W := integral_nonneg (dualWeight_nonneg _)
  refine ⟨2 * C₁ * W * C₂ + 1, J, by positivity, ?_⟩
  intro h δ R A T v₀ Λ B hh hh1 hhδ hδ1 hR hA hT _
  obtain ⟨g, hg, hgK, hTg⟩ := hF R A T hR hA hT
  have hδ : 0 < δ := (by positivity : 0 < h ^ 2).trans_le hhδ
  have hD : 0 ≤ δ ^ (-(1 - ρ)) := by positivity
  set K : ℝ := C₁ * A * R ^ (2 * d) with hK
  have hK0 : 0 ≤ K := by positivity
  have hgK' : ∀ z, ‖g z‖ ≤ K * (dualWeight (2 * d + 8) z.1 * dualWeight (2 * d + 8) z.2) := by
    intro z
    refine (hgK z).trans (le_of_eq ?_)
    unfold dualWeight
    rw [inv_pow, mul_pow, mul_pow, mul_pow, mul_inv, mul_inv, mul_inv]
    ring
  have hfin : IsFiniteMeasure (avgMeasure d h ρ) :=
    ⟨(hC₃ h hh hh1).1.trans_lt ENNReal.coe_lt_top⟩
  set U := twistSum Λ B with hU
  have hUc : Continuous U := continuous_twistSum Λ B
  set S : Space (d + 1) × Space d → ℂ := fun q =>
    ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (T (pairVar h δ v₀ ξ ξ') : ℂ) * (star (twist q B ξ) * twist q B ξ') with hSd
  have hSc : Continuous S := by
    simp only [hSd]
    unfold twist
    fun_prop
  have hUm : Measurable fun q => ‖U q‖ₑ ^ 2 := hUc.measurable.enorm.pow_const 2
  set L : ℝ≥0∞ := ∫⁻ q, ‖U q‖ₑ ^ 2 ∂(avgMeasure d h ρ) with hL
  have hLtop : L ≠ ⊤ := by
    have h1 : L ≤ ∫⁻ _, ENNReal.ofReal ((∑ ξ ∈ Λ, ‖B ξ‖) ^ 2) ∂(avgMeasure d h ρ) := by
      refine lintegral_mono fun q => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have := norm_twistSum_le Λ B q
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hmain : ∫⁻ q, ‖S q‖ₑ ∂(avgMeasure d h ρ) ≤
      ENNReal.ofReal (2 * K * W * (C₂ * δ ^ (-(1 - ρ)))) * L := by
    calc _ ≤ ∫⁻ q, (ENNReal.ofReal (2 * K * W) *
          ∫⁻ p, ENNReal.ofReal (dualWeight (2 * d + 8) p) * ‖U (q + avgShift h δ p)‖ₑ ^ 2)
            ∂(avgMeasure d h ρ) :=
          lintegral_mono fun q =>
            enorm_double_sum_le (by omega) hK0 v₀ Λ B hg hgK' hTg q
      _ = ENNReal.ofReal (2 * K * W) * ∫⁻ q, (∫⁻ p, ENNReal.ofReal (dualWeight (2 * d + 8) p) *
            ‖U (q + avgShift h δ p)‖ₑ ^ 2) ∂(avgMeasure d h ρ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * K * W) * (ENNReal.ofReal (C₂ * δ ^ (-(1 - ρ))) * L) := by
          gcongr
          exact hS h δ (fun q => ‖U q‖ₑ ^ 2) hh hh1 hhδ hδ1 hUm
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hLr : ∫ q, ‖∑ ξ ∈ Λ, twist q B ξ‖ ^ 2 ∂(avgMeasure d h ρ) = L.toReal := by
    change ∫ q, ‖U q‖ ^ 2 ∂(avgMeasure d h ρ) = L.toReal
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun q => ‖U q‖ ^ 2)
      (Eventually.of_forall fun q => by positivity)
      (hUc.norm.pow 2).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun q => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hSr : ∫ q, ‖S q‖ ∂(avgMeasure d h ρ) = (∫⁻ q, ‖S q‖ₑ ∂(avgMeasure d h ρ)).toReal :=
    integral_norm_eq_lintegral_enorm hSc.aestronglyMeasurable
  rw [hLr]
  change ∫ q, ‖S q‖ ∂(avgMeasure d h ρ) ≤ _
  rw [hSr]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop) hmain).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have hX : 0 ≤ A * R ^ (2 * d) * δ ^ (-(1 - ρ)) := by positivity
  calc 2 * K * W * (C₂ * δ ^ (-(1 - ρ))) =
        2 * C₁ * W * C₂ * (A * R ^ (2 * d) * δ ^ (-(1 - ρ))) := by
        rw [hK]
        ring
    _ ≤ (2 * C₁ * W * C₂ + 1) * (A * R ^ (2 * d) * δ ^ (-(1 - ρ))) := by gcongr; linarith
    _ = _ := by ring

end ReverseSquareKnapp
