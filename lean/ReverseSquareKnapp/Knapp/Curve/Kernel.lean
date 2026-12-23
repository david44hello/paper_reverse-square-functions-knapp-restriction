-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Integrals of a negative power of the distance over a set of given measure -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

theorem lintegral_Ioo_rpow_neg {b m : ℝ} (hb : b < 1) (hm : 0 < m) :
    ∫⁻ u in Ioo 0 m, ENNReal.ofReal u ^ (-b) = ENNReal.ofReal (m ^ (1 - b) / (1 - b)) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-b)) (Ioo 0 m) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m) (r := -b) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le] at this
    exact this
  calc ∫⁻ u in Ioo 0 m, ENNReal.ofReal u ^ (-b)
      = ∫⁻ u in Ioo 0 m, ENNReal.ofReal (u ^ (-b)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        exact ENNReal.ofReal_rpow_of_pos hu.1
    _ = ENNReal.ofReal (∫ u in Ioo 0 m, u ^ (-b)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact Real.rpow_nonneg hu.1.le _
    _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le,
          integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
        congr 1
        rw [show -b + 1 = 1 - b by ring, sub_zero]

theorem lintegral_Ioo_abs_rpow_neg_le {b m : ℝ} (hb : b < 1) (hm : 0 < m) :
    ∫⁻ u in Ioo (-m) m, ENNReal.ofReal |u| ^ (-b)
      ≤ 2 * ENNReal.ofReal (m ^ (1 - b) / (1 - b)) := by
  have hsub : Ioo (-m) m ⊆ Ioo (-m) 0 ∪ (Ioo 0 m ∪ {0}) := by
    intro u hu
    rcases lt_trichotomy u 0 with h | h | h
    · exact Or.inl ⟨hu.1, h⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨h, hu.2⟩)
  have hpos : ∫⁻ u in Ioo 0 m, ENNReal.ofReal |u| ^ (-b) =
      ENNReal.ofReal (m ^ (1 - b) / (1 - b)) := by
    rw [← lintegral_Ioo_rpow_neg hb hm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [abs_of_pos hu.1]
  have hneg : ∫⁻ u in Ioo (-m) 0, ENNReal.ofReal |u| ^ (-b) =
      ENNReal.ofReal (m ^ (1 - b) / (1 - b)) := by
    rw [← hpos]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u => ENNReal.ofReal |u| ^ (-b)) (Ioo 0 m)
    simpa using h
  calc _ ≤ ∫⁻ u in Ioo (-m) 0 ∪ (Ioo 0 m ∪ {0}), ENNReal.ofReal |u| ^ (-b) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ u in Ioo (-m) 0, ENNReal.ofReal |u| ^ (-b)) +
        ((∫⁻ u in Ioo 0 m, ENNReal.ofReal |u| ^ (-b)) + ∫⁻ u in {0}, ENNReal.ofReal |u| ^ (-b)) :=
        (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_union_le _ _ _)
    _ = _ := by
        rw [hpos, hneg, Measure.restrict_singleton]
        simp [two_mul]

/-- Among sets of given measure the kernel `|w - v|^{-b}` has integral `O(m^{1-b})`. -/
theorem setLIntegral_abs_sub_rpow_neg_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) {A : Set ℝ}
    (hA : MeasurableSet A) (hAf : volume A < ⊤) (v : ℝ) :
    ∫⁻ w in A, ENNReal.ofReal |w - v| ^ (-b)
      ≤ (2 * ENNReal.ofReal (1 / (1 - b)) + 1) * volume A ^ (1 - b) := by
  by_cases hA0 : volume A = 0
  · rw [setLIntegral_measure_zero _ _ hA0]; exact zero_le
  set m : ℝ := (volume A).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hA0 hAf.ne
  have hAm : volume A = ENNReal.ofReal m := (ENNReal.ofReal_toReal hAf.ne).symm
  have hpow : volume A ^ (1 - b) = ENNReal.ofReal (m ^ (1 - b)) := by
    rw [hAm, ENNReal.ofReal_rpow_of_pos hm0]
  have hnear : ∫⁻ w in Ioo (v - m) (v + m), ENNReal.ofReal |w - v| ^ (-b)
      ≤ 2 * ENNReal.ofReal (1 / (1 - b)) * volume A ^ (1 - b) := by
    have h := (measurePreserving_sub_right (volume : Measure ℝ) v).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight v).measurableEmbedding
      (fun u => ENNReal.ofReal |u| ^ (-b)) (Ioo (-m) m)
    have hpre : (fun w => w - v) ⁻¹' Ioo (-m) m = Ioo (v - m) (v + m) := by
      ext w; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    rw [hpre] at h
    rw [h]
    refine (lintegral_Ioo_abs_rpow_neg_le hb hm0).trans_eq ?_
    rw [hpow, mul_assoc, ← ENNReal.ofReal_mul (by rw [one_div]; exact inv_nonneg.2 (by linarith))]
    congr 2
    ring
  have hfar : ∫⁻ w in A \ Ioo (v - m) (v + m), ENNReal.ofReal |w - v| ^ (-b)
      ≤ volume A ^ (1 - b) := by
    calc _ ≤ ∫⁻ _ in A \ Ioo (v - m) (v + m), ENNReal.ofReal m ^ (-b) := by
          refine setLIntegral_mono' (hA.diff measurableSet_Ioo) fun w hw => ?_
          have hle : m ≤ |w - v| := by
            by_contra hlt
            rw [not_le, abs_lt] at hlt
            exact hw.2 ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hb0)
      _ ≤ ENNReal.ofReal m ^ (-b) * volume A := by
          rw [setLIntegral_const]
          gcongr
          exact sdiff_subset
      _ = _ := by
          rw [hAm, show 1 - b = -b + 1 by ring, ENNReal.rpow_add _ _ (by simpa using hm0)
            ENNReal.ofReal_ne_top, ENNReal.rpow_one]
  calc ∫⁻ w in A, ENNReal.ofReal |w - v| ^ (-b)
      ≤ ∫⁻ w in Ioo (v - m) (v + m) ∪ A \ Ioo (v - m) (v + m), ENNReal.ofReal |w - v| ^ (-b) :=
        lintegral_mono_set (by rw [union_sdiff_self]; exact subset_union_right)
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add hnear hfar

/-- The double integral of the kernel over `A × A`. -/
theorem lintegral_lintegral_abs_sub_rpow_neg_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) {A : Set ℝ}
    (hA : MeasurableSet A) (hAf : volume A < ⊤) :
    ∫⁻ p in A ×ˢ A, ENNReal.ofReal |p.2 - p.1| ^ (-b)
      ≤ (2 * ENNReal.ofReal (1 / (1 - b)) + 1) * volume A ^ (2 - b) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  calc _ ≤ ∫⁻ _ in A, (2 * ENNReal.ofReal (1 / (1 - b)) + 1) * volume A ^ (1 - b) :=
        lintegral_mono fun v => setLIntegral_abs_sub_rpow_neg_le hb0 hb hA hAf v
    _ = _ := by
        rw [setLIntegral_const, mul_assoc]
        congr 1
        rw [show 2 - b = (1 - b) + 1 by ring,
          ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

end ReverseSquareKnapp
