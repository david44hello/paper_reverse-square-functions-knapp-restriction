-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-!
# The diagonal interpolation argument

A function is controlled at an intermediate exponent `r ∈ (a, b)` if, for each height `t`, it splits
into two parts which are controlled at the exponents `a` and `b` by the truncations of one fixed
function `S` at height `t`.
-/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

lemma lintegral_Ioo_rpow {e S : ℝ} (he : 0 < e) (hS : 0 ≤ S) :
    ∫⁻ t in Ioo 0 S, ENNReal.ofReal (t ^ (e - 1)) = ENNReal.ofReal (S ^ e / e) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (e - 1)) (Ioc 0 S) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := S)
      (by linarith : -1 < e - 1))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).1 this
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint,
    ← intervalIntegral.integral_of_le hS, integral_rpow (Or.inl (by linarith))]
  · congr 1
    rw [sub_add_cancel, Real.zero_rpow he.ne', sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

lemma lintegral_Ioi_rpow {e S : ℝ} (he : 0 < e) (hS : 0 < S) :
    ∫⁻ t in Ioi S, ENNReal.ofReal (t ^ (-e - 1)) = ENNReal.ofReal (S ^ (-e) / e) := by
  have hlt : -e - 1 < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hS),
    integral_Ioi_rpow_of_lt hlt hS]
  · congr 1
    rw [sub_add_cancel, neg_div_neg_eq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hS.trans ht).le _

/-- The part above the height. -/
lemma lintegral_above {a r S : ℝ} (har : a < r) (hS : 0 ≤ S) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t / 2) ^ (-a) * t ^ (r - 1)) *
        (if t < S then ENNReal.ofReal (S ^ a) else 0)
      ≤ ENNReal.ofReal (2 ^ a / (r - a)) * ENNReal.ofReal (S ^ r) := by
  have hra : 0 < r - a := sub_pos.2 har
  rcases hS.eq_or_lt with rfl | hS
  · refine le_of_eq_of_le ?_ zero_le
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [not_lt.2 (le_of_lt ht)]
  · calc _ = ∫⁻ t in Ioi (0 : ℝ), (Ioo 0 S).indicator
          (fun t => ENNReal.ofReal (2 ^ a * S ^ a) * ENNReal.ofReal (t ^ (r - a - 1))) t := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht : 0 < t := ht
          by_cases h : t < S
          · simp only [h, ite_true, indicator_of_mem (show t ∈ Ioo 0 S from ⟨ht, h⟩)]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show r - a - 1 = -a + (r - 1) by ring, Real.rpow_add ht]
            field_simp
          · simp [h]
      _ = ENNReal.ofReal (2 ^ a * S ^ a) * ENNReal.ofReal (S ^ (r - a) / (r - a)) := by
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.2 (show Ioo 0 S ⊆ Ioi 0 from fun t ht => ht.1),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_Ioo_rpow hra hS.le]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg _ ?_)
          rw [Real.rpow_sub hS]
          field_simp

/-- The part below the height. -/
lemma lintegral_below {b r S : ℝ} (hb : 0 < b) (hrb : r < b) (hS : 0 ≤ S) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t / 2) ^ (-b) * t ^ (r - 1)) *
        (if S ≤ 2 * t then ENNReal.ofReal (S ^ b) else 0)
      ≤ ENNReal.ofReal (2 ^ b * 2 ^ (b - r) / (b - r)) * ENNReal.ofReal (S ^ r) := by
  have hbr : 0 < b - r := sub_pos.2 hrb
  rcases hS.eq_or_lt with rfl | hS
  · refine le_of_eq_of_le ?_ zero_le
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [Real.zero_rpow hb.ne']
  · have hS2 : 0 < S / 2 := by positivity
    calc _ = ∫⁻ t in Ioi (0 : ℝ), (Ici (S / 2)).indicator
          (fun t => ENNReal.ofReal (2 ^ b * S ^ b) * ENNReal.ofReal (t ^ (-(b - r) - 1))) t := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht : 0 < t := ht
          by_cases h : S ≤ 2 * t
          · simp only [h, ite_true, indicator_of_mem (show t ∈ Ici (S / 2) by
              simp only [mem_Ici]; linarith)]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show -(b - r) - 1 = -b + (r - 1) by ring, Real.rpow_add ht]
            field_simp
          · have : t ∉ Ici (S / 2) := by simp only [mem_Ici]; linarith
            simp [h, this]
      _ = ENNReal.ofReal (2 ^ b * S ^ b) * ENNReal.ofReal ((S / 2) ^ (-(b - r)) / (b - r)) := by
          rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
            inter_eq_left.2 (show Ici (S / 2) ⊆ Ioi 0 from fun t ht => hS2.trans_le ht),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioi_ae_eq_Ici.symm,
            lintegral_Ioi_rpow hbr hS2]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg _ ?_)
          rw [Real.div_rpow hS.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            neg_sub, Real.rpow_sub hS]
          field_simp

lemma meas_lt_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ht : 0 < t) {F F₁ F₂ : X → ℂ} (hF : ∀ x, F x = F₁ x + F₂ x)
    (h₁ : AEStronglyMeasurable F₁ μ) (h₂ : AEStronglyMeasurable F₂ μ) :
    μ {x | t < ‖F x‖} ≤ ENNReal.ofReal ((t / 2) ^ (-a)) * ∫⁻ x, ‖F₁ x‖ₑ ^ a ∂μ +
      ENNReal.ofReal ((t / 2) ^ (-b)) * ∫⁻ x, ‖F₂ x‖ₑ ^ b ∂μ := by
  have key : ∀ {c : ℝ}, 0 < c → ∀ {G : X → ℂ}, AEStronglyMeasurable G μ →
      μ {x | t / 2 < ‖G x‖} ≤ ENNReal.ofReal ((t / 2) ^ (-c)) * ∫⁻ x, ‖G x‖ₑ ^ c ∂μ := by
    intro c hc G hG
    have hpos : 0 < (t / 2) ^ c := by positivity
    calc μ {x | t / 2 < ‖G x‖} ≤ μ {x | ENNReal.ofReal ((t / 2) ^ c) ≤ ‖G x‖ₑ ^ c} := by
          refine measure_mono fun x (hx : t / 2 < ‖G x‖) => ?_
          simp only [mem_ofPred_eq]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hc.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hx.le hc.le)
      _ ≤ (∫⁻ x, ‖G x‖ₑ ^ c ∂μ) / ENNReal.ofReal ((t / 2) ^ c) :=
          meas_ge_le_lintegral_div (hG.enorm.pow_const c) (by simpa using hpos)
            ENNReal.ofReal_ne_top
      _ = _ := by
          rw [ENNReal.div_eq_inv_mul, Real.rpow_neg (by positivity), ENNReal.ofReal_inv_of_pos hpos]
  refine (measure_mono (t := {x | t / 2 < ‖F₁ x‖} ∪ {x | t / 2 < ‖F₂ x‖}) fun x hx => ?_).trans
    ((measure_union_le _ _).trans (add_le_add (key ha h₁) (key hb h₂)))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hx
  have := norm_add_le (F₁ x) (F₂ x)
  rw [← hF x] at this
  linarith [hcon.1, hcon.2]

/-- The constant of the interpolation argument. -/
noncomputable def interpConst (a b r : ℝ) : ℝ :=
  r * (2 ^ a / (r - a) + 2 ^ b * 2 ^ (b - r) / (b - r))

theorem lintegral_rpow_le_of_truncation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {a b r : ℝ} (ha : 0 < a) (har : a < r)
    (hrb : r < b) {F : X → ℂ} (hF : AEStronglyMeasurable F μ) {S : Y → ℝ} (hS : Measurable S)
    (hS0 : ∀ y, 0 ≤ S y) {Ka Kb : ℝ≥0∞} (hKa : Ka ≠ ⊤) (hKb : Kb ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t → ∃ F₁ F₂ : X → ℂ, (∀ x, F x = F₁ x + F₂ x) ∧
      AEStronglyMeasurable F₁ μ ∧ AEStronglyMeasurable F₂ μ ∧
      ∫⁻ x, ‖F₁ x‖ₑ ^ a ∂μ ≤ Ka * ∫⁻ y, (if t < S y then ENNReal.ofReal (S y ^ a) else 0) ∂ν ∧
      ∫⁻ x, ‖F₂ x‖ₑ ^ b ∂μ ≤
        Kb * ∫⁻ y, (if S y ≤ 2 * t then ENNReal.ofReal (S y ^ b) else 0) ∂ν) :
    ∫⁻ x, ‖F x‖ₑ ^ r ∂μ ≤
      ENNReal.ofReal (interpConst a b r) * (Ka + Kb) * ∫⁻ y, ENNReal.ofReal (S y ^ r) ∂ν := by
  have hr : 0 < r := ha.trans har
  have hb : 0 < b := hr.trans hrb
  have hra : 0 < r - a := sub_pos.2 har
  have hbr : 0 < b - r := sub_pos.2 hrb
  have hmA : Measurable fun q : ℝ × Y =>
      ENNReal.ofReal ((q.1 / 2) ^ (-a) * q.1 ^ (r - 1)) *
        (if q.1 < S q.2 then ENNReal.ofReal (S q.2 ^ a) else 0) := by
    refine Measurable.mul (by fun_prop) (Measurable.ite ?_ (by fun_prop) measurable_const)
    exact measurableSet_lt measurable_fst (hS.comp measurable_snd)
  have hmB : Measurable fun q : ℝ × Y =>
      ENNReal.ofReal ((q.1 / 2) ^ (-b) * q.1 ^ (r - 1)) *
        (if S q.2 ≤ 2 * q.1 then ENNReal.ofReal (S q.2 ^ b) else 0) := by
    refine Measurable.mul (by fun_prop) (Measurable.ite ?_ (by fun_prop) measurable_const)
    exact measurableSet_le (hS.comp measurable_snd) (measurable_fst.const_mul 2)
  have hlevel : ∀ t ∈ Ioi (0 : ℝ), μ {x | t < ‖F x‖} * ENNReal.ofReal (t ^ (r - 1)) ≤
      Ka * (∫⁻ y, ENNReal.ofReal ((t / 2) ^ (-a) * t ^ (r - 1)) *
        (if t < S y then ENNReal.ofReal (S y ^ a) else 0) ∂ν) +
      Kb * (∫⁻ y, ENNReal.ofReal ((t / 2) ^ (-b) * t ^ (r - 1)) *
        (if S y ≤ 2 * t then ENNReal.ofReal (S y ^ b) else 0) ∂ν) := by
    intro t ht
    have ht : 0 < t := ht
    obtain ⟨F₁, F₂, hFF, h₁, h₂, hA, hB⟩ := h t ht
    refine (mul_le_mul_left (meas_lt_add_le ha hb ht hFF h₁ h₂) _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), add_mul]
    refine add_le_add ?_ ?_
    · calc _ ≤ ENNReal.ofReal ((t / 2) ^ (-a)) *
            (Ka * ∫⁻ y, (if t < S y then ENNReal.ofReal (S y ^ a) else 0) ∂ν) *
              ENNReal.ofReal (t ^ (r - 1)) := by gcongr
        _ = _ := by ring
    · calc _ ≤ ENNReal.ofReal ((t / 2) ^ (-b)) *
            (Kb * ∫⁻ y, (if S y ≤ 2 * t then ENNReal.ofReal (S y ^ b) else 0) ∂ν) *
              ENNReal.ofReal (t ^ (r - 1)) := by gcongr
        _ = _ := by ring
  have hA : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal ((t / 2) ^ (-a) * t ^ (r - 1)) *
        (if t < S y then ENNReal.ofReal (S y ^ a) else 0) ∂ν ≤
      ENNReal.ofReal (2 ^ a / (r - a)) * ∫⁻ y, ENNReal.ofReal (S y ^ r) ∂ν := by
    rw [lintegral_lintegral_swap hmA.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => lintegral_above har (hS0 y)
  have hB : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal ((t / 2) ^ (-b) * t ^ (r - 1)) *
        (if S y ≤ 2 * t then ENNReal.ofReal (S y ^ b) else 0) ∂ν ≤
      ENNReal.ofReal (2 ^ b * 2 ^ (b - r) / (b - r)) * ∫⁻ y, ENNReal.ofReal (S y ^ r) ∂ν := by
    rw [lintegral_lintegral_swap hmB.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => lintegral_below hb hrb (hS0 y)
  calc ∫⁻ x, ‖F x‖ₑ ^ r ∂μ = ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ r) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    _ = ENNReal.ofReal r *
          ∫⁻ t in Ioi 0, μ {x | t < ‖F x‖} * ENNReal.ofReal (t ^ (r - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun x => norm_nonneg _)
          hF.norm.aemeasurable hr
    _ ≤ ENNReal.ofReal r *
          (Ka * (ENNReal.ofReal (2 ^ a / (r - a)) * ∫⁻ y, ENNReal.ofReal (S y ^ r) ∂ν) +
          Kb * (ENNReal.ofReal (2 ^ b * 2 ^ (b - r) / (b - r)) *
            ∫⁻ y, ENNReal.ofReal (S y ^ r) ∂ν)) := by
        refine mul_le_mul_right ?_ _
        refine (setLIntegral_mono' measurableSet_Ioi hlevel).trans ?_
        rw [lintegral_add_left' ((hmA.lintegral_prod_right'.const_mul Ka).aemeasurable),
          lintegral_const_mul' _ _ hKa, lintegral_const_mul' _ _ hKb]
        exact add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)
    _ ≤ _ := by
        have e1 : (0 : ℝ) ≤ 2 ^ a / (r - a) := by positivity
        have e2 : (0 : ℝ) ≤ 2 ^ b * 2 ^ (b - r) / (b - r) := by positivity
        rw [interpConst, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_add e1 e2]
        set P := ENNReal.ofReal (2 ^ a / (r - a))
        set Q := ENNReal.ofReal (2 ^ b * 2 ^ (b - r) / (b - r))
        set I := ∫⁻ y, ENNReal.ofReal (S y ^ r) ∂ν
        have : Ka * (P * I) + Kb * (Q * I) ≤ (P + Q) * (Ka + Kb) * I := by
          calc Ka * (P * I) + Kb * (Q * I) = (P * Ka + Q * Kb) * I := by ring
            _ ≤ ((P + Q) * Ka + (P + Q) * Kb) * I := by
                gcongr <;> simp
            _ = _ := by ring
        calc _ ≤ ENNReal.ofReal r * ((P + Q) * (Ka + Kb) * I) := by gcongr
          _ = _ := by ring

end ReverseSquareKnapp.Intermediate
