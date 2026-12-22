-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup
public import ReverseSquareKnapp.Energy.Kernel
public import ReverseSquareKnapp.Energy.Averaging
public import ReverseSquareKnapp.Energy.Torus

/-! # The angular average of the square function and the averaged density -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {d M : ℕ}

/-- The coefficients of the wave at the time `T`. -/
noncomputable def phaseCoef (f : Space d → ℝ) (T : ℝ) (c : Space (d + 1) → ℂ)
    (ξ : Space (d + 1)) : ℂ :=
  c ξ * cexp (-(I * (T * chartPhase f ξ : ℝ)))

theorem trigSum_phaseCoef (f : Space d → ℝ) (T : ℝ) (Λ : Finset (Space (d + 1)))
    (c : Space (d + 1) → ℂ) (X : Space (d + 1)) :
    trigSum Λ (phaseCoef f T c) X = periodicWave (chartPhase f) Λ c T X := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [phaseCoef, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The sum of the squares of the modulated polynomials. -/
noncomputable def modSq (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (a : Space d)
    (X : Space (d + 1)) : ℝ :=
  ∑ j, ‖trigSum Λ (twist (0, a) (c j)) X‖ ^ 2

/-- The angular average of the squares. -/
noncomputable def angAvg (h ρ : ℝ) (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ)
    (X : Space (d + 1)) : ℝ :=
  ∫ a, modSq Λ c a X ∂(angularMeasure d h ρ)

theorem norm_twist (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ) (ξ : Space (d + 1)) :
    ‖twist q a ξ‖ = ‖a ξ‖ := by
  rw [twist, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_trigSum_le (Λ : Finset (Space (d + 1))) (a : Space (d + 1) → ℂ) (X : Space (d + 1)) :
    ‖trigSum Λ a X‖ ≤ ∑ ξ ∈ Λ, ‖a ξ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_twist_mul (Λ : Finset (Space (d + 1))) (w a : Space (d + 1) → ℂ) :
    Continuous fun p : (Space (d + 1) × Space d) × Space (d + 1) =>
      trigSum Λ (fun ξ => w ξ * twist p.1 a ξ) p.2 := by
  unfold trigSum twist
  fun_prop

theorem continuous_trigSum (Λ : Finset (Space (d + 1))) (a : Space (d + 1) → ℂ) :
    Continuous (trigSum Λ a) := by
  unfold trigSum
  fun_prop

theorem continuous_modSq (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) :
    Continuous fun p : Space d × Space (d + 1) => modSq Λ c p.1 p.2 := by
  unfold modSq trigSum twist
  fun_prop

theorem modSq_nonneg (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (a : Space d)
    (X : Space (d + 1)) : 0 ≤ modSq Λ c a X := by
  unfold modSq
  positivity

theorem modSq_le (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (a : Space d)
    (X : Space (d + 1)) : modSq Λ c a X ≤ ∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2 := by
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_trigSum_le _ _ _).trans (Finset.sum_le_sum fun ξ _ => (norm_twist _ _ _).le)

theorem isFiniteMeasure_angular (hd : 1 ≤ d) {h ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hh : 0 < h)
    (hh1 : h < 1) : IsFiniteMeasure (angularMeasure d h ρ) := by
  obtain ⟨C, hC⟩ := exists_avgMeasure_le hd hρ hρ'
  exact ⟨((hC h hh hh1).2.1).trans_lt ENNReal.coe_lt_top⟩

section
variable {h ρ : ℝ} [IsFiniteMeasure (angularMeasure d h ρ)] (Λ : Finset (Space (d + 1)))
  (c : Fin M → Space (d + 1) → ℂ)

theorem integrable_modSq (X : Space (d + 1)) :
    Integrable (fun a => modSq Λ c a X) (angularMeasure d h ρ) := by
  refine Integrable.of_bound (C := ∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2) ?_ (Eventually.of_forall fun a => ?_)
  · exact ((continuous_modSq Λ c).comp (Continuous.prodMk_left X)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (modSq_nonneg _ _ _ _)]
    exact modSq_le _ _ _ _

theorem measurable_angAvg : Measurable (angAvg h ρ Λ c) := by
  have h1 : StronglyMeasurable fun p : Space (d + 1) × Space d => modSq Λ c p.2 p.1 :=
    ((continuous_modSq Λ c).comp continuous_swap).stronglyMeasurable
  exact (h1.integral_prod_right (ν := angularMeasure d h ρ)).measurable

omit [IsFiniteMeasure (angularMeasure d h ρ)] in
theorem angAvg_nonneg (X : Space (d + 1)) : 0 ≤ angAvg h ρ Λ c X :=
  integral_nonneg fun a => modSq_nonneg _ _ _ _

theorem angAvg_le (X : Space (d + 1)) : angAvg h ρ Λ c X ≤
    (∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2) * (angularMeasure d h ρ).real univ := by
  have h1 := integral_mono (integrable_modSq (h := h) (ρ := ρ) Λ c X) (integrable_const _)
    fun a => modSq_le Λ c a X
  rwa [integral_const, smul_eq_mul, mul_comm] at h1

omit [IsFiniteMeasure (angularMeasure d h ρ)] in
theorem angAvg_periodic {O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ) : LatticePeriodic O ℓ (angAvg h ρ Λ c) := by
  intro X k
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latticePeriodic_trigSum hℓ hΛ _ X k]

theorem ofReal_angAvg (X : Space (d + 1)) : ENNReal.ofReal (angAvg h ρ Λ c X) =
    ∫⁻ a, ENNReal.ofReal (modSq Λ c a X) ∂(angularMeasure d h ρ) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_modSq Λ c X)
    (Eventually.of_forall fun a => modSq_nonneg _ _ _ _)

end

/-! ### The kernel -/

theorem bump_le {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Space n) :
    bump n h x ≤ (∫ y : Space n, (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)))⁻¹ * h⁻¹ ^ n := by
  have h1 : (1 + ‖h⁻¹ • x‖ ^ 2) ^ (-((n : ℝ) + 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖h⁻¹ • x‖])
      (by have : (0 : ℝ) ≤ n := n.cast_nonneg
          linarith)
  have h2 : 0 ≤ ∫ y : Space n, (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)) :=
    integral_nonneg fun y => by positivity
  exact mul_le_of_le_one_right (by positivity) h1

/-- The product of the kernel with a bounded measurable function is integrable. -/
theorem integrable_mul_bounded {n : ℕ} {J F : Space n → ℝ} {B : ℝ} (hJ : Integrable J)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ B) (X : Space n) :
    Integrable fun y => J y * F (X - y) :=
  hJ.mul_bdd (hF.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hB (X - y))

theorem ofReal_conv {n : ℕ} {J F : Space n → ℝ} {B : ℝ} (hJ : Integrable J) (hJ0 : ∀ x, 0 ≤ J x)
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hB : ∀ x, F x ≤ B) (X : Space n) :
    ENNReal.ofReal (∫ y, J y * F (X - y)) =
      ∫⁻ y, ENNReal.ofReal (J y) * ENNReal.ofReal (F (X - y)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_mul_bounded hJ hF
    (fun x => by rw [abs_of_nonneg (hF0 x)]; exact hB x) X)
    (Eventually.of_forall fun y => mul_nonneg (hJ0 _) (hF0 _))]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (hJ0 _)

/-- Two averages against the kernel are at most a constant times one average. -/
theorem lconv_conv {n : ℕ} {J : Space n → ℝ} {C B : ℝ} (hJ : Integrable J) (hJc : Continuous J)
    (hJ0 : ∀ x, 0 ≤ J x) (hJB : ∀ x, J x ≤ B) (hC : 0 ≤ C)
    (hconv : ∀ x, ∫ y, J y * J (x - y) ≤ C * J x) {A : Space n → ℝ≥0∞} (hA : Measurable A)
    (X : Space n) :
    ∫⁻ y, ENNReal.ofReal (J y) * ∫⁻ y', ENNReal.ofReal (J y') * A (X - y - y') ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (J w) * A (X - w) := by
  have hm : Measurable fun x => ENNReal.ofReal (J x) := hJc.measurable.ennreal_ofReal
  have e1 : ∀ y, ∫⁻ y', ENNReal.ofReal (J y') * A (X - y - y') =
      ∫⁻ w, ENNReal.ofReal (J (w - y)) * A (X - w) := fun y => by
    rw [← lintegral_sub_right_eq_self (fun y' => ENNReal.ofReal (J y') * A (X - y - y')) y]
    refine lintegral_congr fun w => ?_
    congr 2
    abel
  have hm2 : Measurable fun p : Space n × Space n =>
      ENNReal.ofReal (J p.1) * (ENNReal.ofReal (J (p.2 - p.1)) * A (X - p.2)) := by
    refine (hm.comp measurable_fst).mul ((hm.comp (measurable_snd.sub measurable_fst)).mul ?_)
    exact hA.comp (measurable_const.sub measurable_snd)
  calc ∫⁻ y, ENNReal.ofReal (J y) * ∫⁻ y', ENNReal.ofReal (J y') * A (X - y - y')
      = ∫⁻ y, ∫⁻ w, ENNReal.ofReal (J y) * (ENNReal.ofReal (J (w - y)) * A (X - w)) := by
        refine lintegral_congr fun y => ?_
        rw [e1, lintegral_const_mul]
        exact (hm.comp (measurable_id.sub_const y)).mul (hA.comp (measurable_const.sub measurable_id))
    _ = ∫⁻ w, ∫⁻ y, ENNReal.ofReal (J y) * (ENNReal.ofReal (J (w - y)) * A (X - w)) :=
        lintegral_lintegral_swap hm2.aemeasurable
    _ ≤ ∫⁻ w, ENNReal.ofReal C * (ENNReal.ofReal (J w) * A (X - w)) := by
        refine lintegral_mono fun w => ?_
        have e2 : ∫⁻ y, ENNReal.ofReal (J y) * (ENNReal.ofReal (J (w - y)) * A (X - w)) =
            ENNReal.ofReal (∫ y, J y * J (w - y)) * A (X - w) := by
          rw [ofReal_conv hJ hJ0 hJc.measurable hJ0 hJB, ← lintegral_mul_const]
          · exact lintegral_congr fun y => (mul_assoc _ _ _).symm
          · exact hm.mul (hm.comp (measurable_const.sub measurable_id))
        rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul hC]
        gcongr
        exact hconv w
    _ = _ := lintegral_const_mul _ (hm.mul (hA.comp (measurable_const.sub measurable_id)))

theorem trigSum_twist (Λ : Finset (Space (d + 1))) (w c : Space (d + 1) → ℂ) (X y : Space (d + 1))
    (a : Space d) : trigSum Λ (fun ξ => w ξ * twist (y, a) c ξ) X =
      trigSum Λ (fun ξ => w ξ * twist (0, a) c ξ) (X - y) := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [twist, mul_assoc, ← Complex.exp_add]
  congr 3
  simp only [inner_sub_left, inner_zero_left]
  push_cast
  ring

theorem continuous_trigSum_sq (Λ : Finset (Space (d + 1))) (a : Space (d + 1) → ℂ) :
    Continuous fun X => ‖trigSum Λ a X‖ ^ 2 :=
  (continuous_trigSum Λ a).norm.pow 2

/-- The kernel bound for one weight, summed over a family. -/
theorem sum_weight_le {J : Space (d + 1) → ℝ} {Bq : ℝ} (hJi : Integrable J) (hJ0 : ∀ x, 0 ≤ J x)
    (hBq : 0 ≤ Bq) (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ)
    (w : Space (d + 1) → ℂ)
    (hw : ∀ (a : Space (d + 1) → ℂ) X, ‖trigSum Λ (fun ξ => w ξ * a ξ) X‖ ^ 2 ≤
      Bq * ∫ y, J y * ‖trigSum Λ a (X - y)‖ ^ 2) (a : Space d) (Z : Space (d + 1)) :
    ENNReal.ofReal (∑ j, ‖trigSum Λ (fun ξ => w ξ * twist (0, a) (c j) ξ) Z‖ ^ 2) ≤
      ENNReal.ofReal Bq *
        ∫⁻ y, ENNReal.ofReal (J y) * ENNReal.ofReal (modSq Λ c a (Z - y)) := by
  have hc : Measurable (modSq Λ c a) :=
    ((continuous_modSq Λ c).comp (Continuous.prodMk_right a)).measurable
  rw [← ofReal_conv hJi hJ0 hc (modSq_nonneg Λ c a) (modSq_le Λ c a), ← ENNReal.ofReal_mul hBq]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : ∫ y, J y * modSq Λ c a (Z - y) =
      ∑ j, ∫ y, J y * ‖trigSum Λ (twist (0, a) (c j)) (Z - y)‖ ^ 2 := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [modSq, Finset.mul_sum]
    · intro j _
      refine integrable_mul_bounded (B := (∑ ξ ∈ Λ, ‖twist (0, a) (c j) ξ‖) ^ 2)
        hJi (continuous_trigSum_sq Λ _).measurable (fun x => ?_) Z
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le _ _ _) 2
  rw [e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hw _ _

/-- The same bound after the angular average. -/
theorem lintegral_weight_le {h ρ : ℝ} [IsFiniteMeasure (angularMeasure d h ρ)]
    {J : Space (d + 1) → ℝ} {Bq : ℝ} (hJi : Integrable J) (hJm : Measurable J)
    (hJ0 : ∀ x, 0 ≤ J x) (hBq : 0 ≤ Bq) (Λ : Finset (Space (d + 1)))
    (c : Fin M → Space (d + 1) → ℂ) (w : Space (d + 1) → ℂ)
    (hw : ∀ (a : Space (d + 1) → ℂ) X, ‖trigSum Λ (fun ξ => w ξ * a ξ) X‖ ^ 2 ≤
      Bq * ∫ y, J y * ‖trigSum Λ a (X - y)‖ ^ 2) (Z : Space (d + 1)) :
    ∫⁻ a, ENNReal.ofReal (∑ j, ‖trigSum Λ (fun ξ => w ξ * twist (0, a) (c j) ξ) Z‖ ^ 2)
        ∂(angularMeasure d h ρ) ≤
      ENNReal.ofReal Bq *
        ∫⁻ y, ENNReal.ofReal (J y) * ENNReal.ofReal (angAvg h ρ Λ c (Z - y)) := by
  have hm : Measurable fun x => ENNReal.ofReal (J x) := hJm.ennreal_ofReal
  have hmm : Measurable fun p : Space d × Space (d + 1) =>
      ENNReal.ofReal (J p.2) * ENNReal.ofReal (modSq Λ c p.1 (Z - p.2)) := by
    have hq : Continuous fun p : Space d × Space (d + 1) => (p.1, Z - p.2) := by fun_prop
    have hc2 : Measurable fun p : Space d × Space (d + 1) => modSq Λ c p.1 (Z - p.2) :=
      ((continuous_modSq Λ c).comp hq).measurable
    exact (hm.comp measurable_snd).mul hc2.ennreal_ofReal
  have k1 : ∀ a, ENNReal.ofReal (∑ j, ‖trigSum Λ (fun ξ => w ξ * twist (0, a) (c j) ξ) Z‖ ^ 2) ≤
      ENNReal.ofReal Bq * ∫⁻ y, ENNReal.ofReal (J y) * ENNReal.ofReal (modSq Λ c a (Z - y)) :=
    fun a => sum_weight_le hJi hJ0 hBq Λ c w hw a Z
  have k2 : ∫⁻ a, (ENNReal.ofReal Bq *
      ∫⁻ y, ENNReal.ofReal (J y) * ENNReal.ofReal (modSq Λ c a (Z - y))) ∂(angularMeasure d h ρ) =
      ENNReal.ofReal Bq * ∫⁻ a, (∫⁻ y, ENNReal.ofReal (J y) *
        ENNReal.ofReal (modSq Λ c a (Z - y))) ∂(angularMeasure d h ρ) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have k3 : ∫⁻ a, (∫⁻ y, ENNReal.ofReal (J y) *
        ENNReal.ofReal (modSq Λ c a (Z - y))) ∂(angularMeasure d h ρ) =
      ∫⁻ y, ∫⁻ a, ENNReal.ofReal (J y) *
        ENNReal.ofReal (modSq Λ c a (Z - y)) ∂(angularMeasure d h ρ) :=
    lintegral_lintegral_swap hmm.aemeasurable
  have k4 : ∀ y, ∫⁻ a, ENNReal.ofReal (J y) *
        ENNReal.ofReal (modSq Λ c a (Z - y)) ∂(angularMeasure d h ρ) =
      ENNReal.ofReal (J y) * ENNReal.ofReal (angAvg h ρ Λ c (Z - y)) := fun y => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_angAvg]
  refine (lintegral_mono k1).trans ?_
  rw [k2, k3]
  simp only [k4, le_refl]

/-- The averaged square of polynomials with weighted coefficients, if the weight is given by a kernel
of size `√B J_h`. -/
theorem avg_le (hd : 1 ≤ d) {h ρ Bq C : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hh : 0 < h) (hh1 : h < 1)
    (hBq : 0 ≤ Bq) (hC : 0 ≤ C) (hJi : Integrable (bump (d + 1) h)) (hJc : Continuous (bump (d + 1) h))
    (hJ0 : ∀ x, 0 ≤ bump (d + 1) h x)
    (hconv : ∀ x, ∫ y, bump (d + 1) h y * bump (d + 1) h (x - y) ≤ C * bump (d + 1) h x)
    (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (w : Space (d + 1) → ℂ)
    (hw : ∀ (a : Space (d + 1) → ℂ) X, ‖trigSum Λ (fun ξ => w ξ * a ξ) X‖ ^ 2 ≤
      Bq * ∫ y, bump (d + 1) h y * ‖trigSum Λ a (X - y)‖ ^ 2) (X : Space (d + 1)) :
    ∫ q, ∑ j, ‖trigSum Λ (fun ξ => w ξ * twist q (c j) ξ) X‖ ^ 2 ∂(avgMeasure d h ρ) ≤
      Bq * C * ∫ y, bump (d + 1) h y * angAvg h ρ Λ c (X - y) := by
  have := isFiniteMeasure_angular hd hρ hρ' hh hh1
  have hm : Measurable fun x => ENNReal.ofReal (bump (d + 1) h x) := hJc.measurable.ennreal_ofReal
  have hAm := measurable_angAvg (h := h) (ρ := ρ) Λ c
  have hcont : Continuous fun q : Space (d + 1) × Space d =>
      ∑ j, ‖trigSum Λ (fun ξ => w ξ * twist q (c j) ξ) X‖ ^ 2 :=
    continuous_finsetSum _ fun j _ =>
      ((continuous_twist_mul Λ w (c j)).comp (Continuous.prodMk_left X)).norm.pow 2
  have hBC : 0 ≤ Bq * C := mul_nonneg hBq hC
  have e3 : ∫⁻ q, ENNReal.ofReal (∑ j, ‖trigSum Λ (fun ξ => w ξ * twist q (c j) ξ) X‖ ^ 2)
      ∂(avgMeasure d h ρ) ≤
        ENNReal.ofReal (Bq * C * ∫ y, bump (d + 1) h y * angAvg h ρ Λ c (X - y)) := by
    rw [avgMeasure, lintegral_prod _ hcont.measurable.ennreal_ofReal.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hm hcont.measurable.ennreal_ofReal.lintegral_prod_right']
    calc _ ≤ ∫⁻ y, ENNReal.ofReal Bq * (ENNReal.ofReal (bump (d + 1) h y) *
          ∫⁻ y', ENNReal.ofReal (bump (d + 1) h y') * ENNReal.ofReal (angAvg h ρ Λ c (X - y - y'))) := by
          refine lintegral_mono fun y => ?_
          rw [Pi.mul_apply, mul_left_comm]
          simp only [trigSum_twist Λ w _ X y]
          gcongr
          exact lintegral_weight_le hJi hJc.measurable hJ0 hBq Λ c w hw (X - y)
      _ = ENNReal.ofReal Bq * ∫⁻ y, ENNReal.ofReal (bump (d + 1) h y) *
          ∫⁻ y', ENNReal.ofReal (bump (d + 1) h y') * ENNReal.ofReal (angAvg h ρ Λ c (X - y - y')) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Bq * (ENNReal.ofReal C *
          ∫⁻ y, ENNReal.ofReal (bump (d + 1) h y) * ENNReal.ofReal (angAvg h ρ Λ c (X - y))) := by
          gcongr
          exact lconv_conv hJi hJc hJ0 (bump_le hh) hC hconv hAm.ennreal_ofReal X
      _ = _ := by
          rw [← ofReal_conv hJi hJ0 hAm (angAvg_nonneg Λ c) (angAvg_le Λ c), ← mul_assoc,
            ← ENNReal.ofReal_mul hBq, ← ENNReal.ofReal_mul hBC]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => by positivity)
    hcont.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal ?_ e3
  exact mul_nonneg hBC (integral_nonneg fun y => mul_nonneg (hJ0 _) (angAvg_nonneg Λ c _))

/-- The averaged density of a setup in terms of weighted polynomials. -/
theorem avgDensity_eq (S : Setup d) (x : Slot (d + 2)) :
    S.avgDensity x = ∫ q, ∑ j, ‖trigSum S.Λ (fun ξ => (gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ : ℂ) *
      twist q (phaseCoef S.f (x (0, 0)) (S.c j)) ξ) (posPart (fiberPart x))‖ ^ 2
        ∂(avgMeasure d S.h S.ρ) := by
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp only [modeB, twist, phaseCoef, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

end ReverseSquareKnapp.InitialStep
