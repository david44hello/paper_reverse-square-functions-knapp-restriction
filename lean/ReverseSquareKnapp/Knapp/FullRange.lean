-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Assembly
public import ReverseSquareKnapp.Knapp.FullRange.Caps
public import ReverseSquareKnapp.Knapp.FullRange.Slices

/-! # The full range of the extension operator of an elliptic patch -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-! ### The conditions in real numbers -/

theorem cast_succ_sub_one (d : ℕ) : (((d + 1 : ℕ) : ℝ≥0∞) - 1) = ENNReal.ofReal d := by
  rw [ENNReal.ofReal_natCast]
  push_cast
  exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top

theorem one_sub_inv_eq_ofReal {a : ℝ≥0∞} (ha : 1 ≤ a) :
    1 - a⁻¹ = ENNReal.ofReal (1 - 1 / a.toReal) := by
  have h1 : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (one_pos.trans_le ha).ne'
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div, ← ENNReal.toReal_inv,
    ENNReal.ofReal_toReal h1]

theorem one_div_toReal_le_one {a : ℝ≥0∞} (ha : 1 ≤ a) : 1 / a.toReal ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | h
  · simp
  · have h1 : 1 ≤ a.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono h ha
    exact (div_le_one (by linarith)).2 h1

theorem isRestrictionPair_ofReal_iff {d : ℕ} (hd : 1 ≤ d) {a : ℝ≥0∞} (ha : 1 ≤ a) {q : ℝ}
    (hq : 0 < q) : IsRestrictionPair (d + 1) a (ENNReal.ofReal q) ↔
      2 * ((d : ℝ) + 1) / d < q ∧ ((d : ℝ) + 2) / q ≤ d * (1 - 1 / a.toReal) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have c0 : ((d + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have c1 : 2 * ((d + 1 : ℕ) : ℝ≥0∞) / (((d + 1 : ℕ) : ℝ≥0∞) - 1) =
      ENNReal.ofReal (2 * ((d : ℝ) + 1) / d) := by
    rw [cast_succ_sub_one, c0, ENNReal.ofReal_div_of_pos hdR, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have c2 : (((d + 1 : ℕ) : ℝ≥0∞) + 1) / (((d + 1 : ℕ) : ℝ≥0∞) - 1) =
      ENNReal.ofReal (((d : ℝ) + 2) / d) := by
    rw [cast_succ_sub_one, c0, ENNReal.ofReal_div_of_pos hdR, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    congr 2
    ring
  have h1 : IsRestrictionPair (d + 1) a (ENNReal.ofReal q) ↔
      2 * ((d + 1 : ℕ) : ℝ≥0∞) / (((d + 1 : ℕ) : ℝ≥0∞) - 1) < ENNReal.ofReal q ∧
      (((d + 1 : ℕ) : ℝ≥0∞) + 1) / (((d + 1 : ℕ) : ℝ≥0∞) - 1) * (1 - a⁻¹)⁻¹ ≤ ENNReal.ofReal q :=
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h1, c1, c2, ENNReal.ofReal_lt_ofReal_iff hq, one_sub_inv_eq_ofReal ha]
  refine and_congr_right fun _ => ?_
  set β : ℝ := 1 - 1 / a.toReal with hβ
  have hβ0 : 0 ≤ β := by linarith [one_div_toReal_le_one ha]
  rcases hβ0.eq_or_lt with h | h
  · rw [← h, ENNReal.ofReal_zero, ENNReal.inv_zero, mul_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    have h2 : 0 < ((d : ℝ) + 2) / q := by positivity
    constructor
    · intro h3
      exact absurd (top_le_iff.1 h3) ENNReal.ofReal_ne_top
    · intro h3
      linarith
  · rw [← ENNReal.ofReal_inv_of_pos h, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff hq.le, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity),
      div_le_iff₀ hq]
    constructor <;> intro h3 <;> linarith

/-! ### Boundedness in the whole range -/

theorem enorm_extension_le {n : ℕ} (S : Set (Space n)) (g : Space n → ℂ) (x : Space n) :
    ‖extension S g x‖ₑ ≤ ∫⁻ ξ, ‖g ξ‖ₑ ∂(areaMeasure S) := by
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ξ => ?_)
  rw [enorm_mul, ← ofReal_norm (cexp _), norm_character, ENNReal.ofReal_one, one_mul]

/-- The extension operator is bounded from `L^a` to `L^q` for every pair in the range. -/
theorem extension_bounded_of_pair {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {a q : ℝ≥0∞} (ha : 1 ≤ a)
    (h : IsRestrictionPair n a q) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g a (areaMeasure S) →
      eLpNorm (extension S g) q volume ≤ C * eLpNorm g a (areaMeasure S) := by
  have hfin : areaMeasure S univ < ⊤ := areaMeasure_lt_top (by omega) hS
  have hfm : IsFiniteMeasure (areaMeasure S) := ⟨hfin⟩
  -- it is enough to have the bound from a smaller exponent
  have red : ∀ b : ℝ≥0∞, b ≤ a → 0 ≤ 1 / b.toReal - 1 / a.toReal → ∀ C : ℝ≥0,
      (∀ g : Space n → ℂ, MemLp g b (areaMeasure S) →
        eLpNorm (extension S g) q volume ≤ C * eLpNorm g b (areaMeasure S)) →
      ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g a (areaMeasure S) →
        eLpNorm (extension S g) q volume ≤ C * eLpNorm g a (areaMeasure S) := by
    intro b hba he C hC
    have hm : areaMeasure S univ ^ (1 / b.toReal - 1 / a.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg he hfin.ne
    refine ⟨C * (areaMeasure S univ ^ (1 / b.toReal - 1 / a.toReal)).toNNReal, fun g hg => ?_⟩
    refine (hC g (hg.mono_exponent hba)).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hm, mul_assoc, mul_comm (areaMeasure S univ ^ _)]
    gcongr
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hba hg.aestronglyMeasurable
  have ha1 := one_div_toReal_le_one ha
  rcases eq_or_ne q ⊤ with rfl | hqt
  · refine red 1 ha (by simpa using ha1) 1 fun g hg => ?_
    rw [ENNReal.coe_one, one_mul, eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
      eLpNorm_exponent_top (aestronglyMeasurable_extension g)]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (enorm_extension_le S g))
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ q = ENNReal.ofReal r :=
      ⟨q.toReal, ENNReal.toReal_pos (pos_of_gt h.critical_lt).ne' hqt, (ENNReal.ofReal_toReal hqt).symm⟩
    obtain ⟨h1, h2⟩ := (isRestrictionPair_ofReal_iff hd ha hr0).1 h
    obtain ⟨b, hb⟩ := exists_isKnappPair (n := d + 1) (q := r) (by push_cast; simpa using h1)
    have hb1 : 1 < b := hb.one_lt hn
    have hline : 1 / b = 1 - ((d : ℝ) + 2) / r / d := by
      rw [hb.line]
      push_cast
      rw [div_div]
      congr 2 <;> ring
    have hle : 1 / a.toReal ≤ 1 / b := by
      have h3 : ((d : ℝ) + 2) / r / d ≤ 1 - 1 / a.toReal := by
        rw [div_le_iff₀ hdR]
        linarith
      linarith
    obtain ⟨C, hC⟩ := knapp_patch_strong hn hChen hTVV hS hb
    refine red (ENNReal.ofReal b) ?_ ?_ C hC
    · rcases eq_or_ne a ⊤ with rfl | hat
      · exact le_top
      · have h4 : 0 < a.toReal := ENNReal.toReal_pos (one_pos.trans_le ha).ne' hat
        rw [ENNReal.ofReal_le_iff_le_toReal hat]
        exact (one_div_le_one_div h4 (by linarith)).1 hle
    · rw [ENNReal.toReal_ofReal (by linarith)]
      linarith

/-! ### No other pair -/

/-- If the extension operator of a patch with nonempty relative interior is bounded from `L^a` to
`L^q` with `q < ∞`, then `q > 2n/(n-1)`. -/
theorem critical_lt_of_bound {d : ℕ} (hd : 1 ≤ d) {M S : Set (Space (d + 1))}
    (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S) {a : ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q)
    (C : ℝ≥0)
    (hbound : ∀ g : Space (d + 1) → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume ≤ C * eLpNorm g a (areaMeasure S)) :
    2 * ((d : ℝ) + 1) / d < q := by
  by_contra hcon
  rw [not_lt] at hcon
  have hq0 : 0 < q := by linarith
  set p : ℝ := 2 * ((d : ℝ) + 1) / d with hp
  obtain ⟨O, ξ₀, ψ, δ, η, hψ, hη, hηδ, hΓS⟩ := exists_chart_in_patch hS hint
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ₀ hψ.smooth hη hηδ
  obtain ⟨b, hbs, hb0, hb1, hbone, hbout, hbsupp⟩ :=
    exists_cap_bump (0 : Space d) (half_pos hη)
  set B : Set (Space d) := Metric.closedBall 0 (η / 2) with hB
  have hBη : B ⊆ Metric.closedBall 0 η := Metric.closedBall_subset_closedBall (by linarith)
  have hbsupp' : tsupport (fun v => (b v : ℂ)) ⊆ Metric.ball 0 η :=
    hbsupp.trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨g, hgm, hgB, hgE⟩ := exists_input_of_chart O ξ₀ hψ.smooth hη hηδ hΓS hbs.continuous
    hb0 hb1 hbout
  have hg1 : ∃ K : ℝ, ∀ ξ, ‖g ξ‖ ≤ K := ⟨1, fun ξ => (hgB ξ).trans
    (indicator_le_self' (fun _ _ => zero_le_one) _)⟩
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  -- the output has a finite norm and is bounded
  have hfin : eLpNorm (extension S g) (ENNReal.ofReal q) volume < ⊤ := by
    refine (hbound g hgm hg1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
    refine (eLpNorm_input_le (S := S) O ξ₀ hL hBη (measurableSet_graph_image O ξ₀
      (isCompact_closedBall _ _) (hψ.smooth.continuousOn.mono
        (hBη.trans (Metric.closedBall_subset_ball hηδ)))) hgm hgB a).trans_lt ?_
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hBt)
  have hsup : ∀ x, ‖extension S g x‖ₑ ≤ volume B := fun x => by
    rw [← ofReal_norm, hgE x, ofReal_norm]
    refine enorm_graphExtension_le_volume ψ _ Metric.isClosed_closedBall.measurableSet
      (fun v => ?_) _
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv, Complex.norm_real, Real.norm_of_nonneg (hb0 v)]
      exact hb1 v
    · rw [indicator_of_notMem hv, hbout v hv]
      simp
  -- so it lies in `L^p` as well
  have hlt : ∫⁻ x, ‖extension S g x‖ₑ ^ p < ⊤ := by
    have h1 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hfin
    rw [ENNReal.toReal_ofReal hq0.le] at h1
    calc ∫⁻ x, ‖extension S g x‖ₑ ^ p
        ≤ ∫⁻ x, volume B ^ (p - q) * ‖extension S g x‖ₑ ^ q := by
          refine lintegral_mono fun x => ?_
          have h2 : ‖extension S g x‖ₑ ^ p =
              ‖extension S g x‖ₑ ^ (p - q) * ‖extension S g x‖ₑ ^ q := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq0.le, sub_add_cancel]
          rw [h2]
          gcongr
          exact hsup x
      _ = volume B ^ (p - q) * ∫⁻ x, ‖extension S g x‖ₑ ^ q :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hBt)
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) hBt) h1
  -- but the phase integral does not
  obtain ⟨Ψ, hΨ, -, hE⟩ := exists_graphExtension_eq_phaseIntegral hψ hη hηδ hbsupp'
  have hbC : ContDiff ℝ ∞ fun v => (b v : ℂ) := Complex.ofRealCLM.contDiff.comp hbs
  have hbc : HasCompactSupport fun v => (b v : ℂ) := hasCompactSupport_of_tsupport_subset_ball hbsupp'
  have htop := lintegral_phaseIntegral_eq_top hd hΨ hbC hbc (v₀ := 0) (by
    rw [hbone 0 (Metric.mem_closedBall_self (by positivity))]
    simp)
  have hmeas : Measurable fun z : Space d × ℝ =>
      ‖phaseIntegral Ψ (fun v => (b v : ℂ)) z.1 z.2‖ₑ ^ p :=
    ((continuous_phaseIntegral hΨ.continuous hbC.continuous hbc).measurable.enorm).pow_const p
  rw [← (measurePreserving_frameCoord O).lintegral_comp hmeas] at htop
  refine hlt.ne (Eq.trans (lintegral_congr fun x => ?_) htop)
  rw [← ofReal_norm, hgE x, ofReal_norm, hE]

/-- If the patch has nonempty relative interior and the extension operator is bounded from `L^a` to
`L^q`, then the pair is in the range. -/
theorem pair_of_extension_bounded {n : ℕ} (hn : 2 ≤ n) {M S : Set (Space n)}
    (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S) {a q : ℝ≥0∞} (ha : 1 ≤ a)
    (hq : 1 ≤ q) (C : ℝ≥0)
    (hbound : ∀ g : Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLpNorm (extension S g) q volume ≤ C * eLpNorm g a (areaMeasure S)) :
    IsRestrictionPair n a q := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  rcases eq_or_ne q ⊤ with rfl | hqt
  · refine ⟨?_, le_top⟩
    rw [cast_succ_sub_one]
    exact ENNReal.div_lt_top (ENNReal.mul_ne_top (by simp) (by simp))
      (ENNReal.ofReal_pos.2 (by exact_mod_cast hd)).ne'
  · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ q = ENNReal.ofReal r := by
      refine ⟨q.toReal, ?_, (ENNReal.ofReal_toReal hqt).symm⟩
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hqt hq
    exact (isRestrictionPair_ofReal_iff hd ha (by linarith)).2
      ⟨critical_lt_of_bound hd hS hint hr C hbound, scaling_of_bound hS hint hr C hbound⟩

end ReverseSquareKnapp
