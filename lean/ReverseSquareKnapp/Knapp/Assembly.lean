-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Bilinear
public import ReverseSquareKnapp.Knapp.Whitney
public import ReverseSquareKnapp.Knapp.Curve
public import ReverseSquareKnapp.Knapp.Localize
public import ReverseSquareKnapp.Knapp.PatchUpper
public import ReverseSquareKnapp.Knapp.ConeUpper
public import ReverseSquareKnapp.Knapp.ConeLimit
public import ReverseSquareKnapp.Knapp.NecessaryCone

/-! # Theorem 8.1 from its parts -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The extension of a function bounded by the indicator of `A` is bounded by the volume of `A`. -/
theorem enorm_graphExtension_le_volume {d : ℕ} (ψ : Space d → ℝ) (D : Set (Space d)) {A : Set (Space d)}
    {g : Space d → ℂ} (hA : MeasurableSet A)
    (hg : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) (z : Space d × ℝ) :
    ‖graphExtension ψ D g z‖ₑ ≤ volume A := by
  unfold graphExtension
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ v in D, ‖cexp (I * (⟪z.1, v⟫ + z.2 * ψ v : ℝ)) * g v‖ₑ
      ≤ ∫⁻ v in D, A.indicator (fun _ => (1 : ℝ≥0∞)) v := by
        refine lintegral_mono fun v => ?_
        have h1 : ‖cexp (I * (⟪z.1, v⟫ + z.2 * ψ v : ℝ))‖ₑ = 1 := by
          rw [mul_comm, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I]; simp
        rw [enorm_mul, h1, one_mul, ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hg v)).trans ?_
        by_cases hv : v ∈ A <;> simp [hv]
    _ ≤ ∫⁻ v, A.indicator (fun _ => (1 : ℝ≥0∞)) v := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = volume A := by simp [lintegral_indicator hA]

/-- Interpolation with the trivial bound raises the output exponent along the scaling line. -/
theorem GraphRestrictedOn.mono_exponent {d : ℕ} {ψ : Space d → ℝ} {η q₀ a₀ q a : ℝ}
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q) (ha : 1 / a = 1 - (q₀ / q) * (1 - 1 / a₀)) (ha₀ : 0 < a₀)
    (h : GraphRestrictedOn ψ η q₀ a₀) : GraphRestrictedOn ψ η q a := by
  obtain ⟨C, hC⟩ := h
  have hq' : 0 < q := hq₀.trans_le hq
  refine ⟨C ^ (q₀ / q), fun A g hA hAη hg hgA => ?_⟩
  have hb := hC A g hA hAη hg hgA
  set F := graphExtension ψ (Metric.closedBall 0 η) g with hF
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono hAη).trans_lt measure_closedBall_lt_top).ne
  have hmeas : AEStronglyMeasurable F volume := by
    by_contra hcon
    rw [eLpNorm_of_not_aestronglyMeasurable hcon] at hb
    · have : (C : ℝ≥0∞) * volume A ^ (1 / a₀) < ⊤ :=
        ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hAfin)
      exact absurd hb (not_le.mpr this)
  have hsup : ∀ z, ‖F z‖ₑ ≤ volume A := enorm_graphExtension_le_volume ψ _ hA hgA
  have hq0E : ENNReal.ofReal q₀ ≠ 0 := by simpa using hq₀
  have hqE : ENNReal.ofReal q ≠ 0 := by simpa using hq'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0E ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hq₀.le] at hb
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hqE ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hq'.le]
  have key : ∫⁻ z, ‖F z‖ₑ ^ q ≤ volume A ^ (q - q₀) * ∫⁻ z, ‖F z‖ₑ ^ q₀ := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hAfin)]
    refine lintegral_mono fun z => ?_
    calc ‖F z‖ₑ ^ q = ‖F z‖ₑ ^ (q - q₀) * ‖F z‖ₑ ^ q₀ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq₀.le]; ring_nf
      _ ≤ _ := by gcongr; exact hsup z
  have hint : ∫⁻ z, ‖F z‖ₑ ^ q₀ ≤ ((C : ℝ≥0∞) * volume A ^ (1 / a₀)) ^ q₀ := by
    have := ENNReal.rpow_le_rpow hb hq₀.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq₀.ne', ENNReal.rpow_one] at this
  calc (∫⁻ z, ‖F z‖ₑ ^ q) ^ (1 / q)
      ≤ (volume A ^ (q - q₀) * ((C : ℝ≥0∞) * volume A ^ (1 / a₀)) ^ q₀) ^ (1 / q) := by
        gcongr; exact key.trans (by gcongr)
    _ = (C : ℝ≥0∞) ^ (q₀ / q) * volume A ^ (1 / a) := by
        have e1 : (0 : ℝ) ≤ q - q₀ := by linarith
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ← ENNReal.rpow_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_left_comm,
          ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        congr 2
        · ring
        · rw [ha]; field_simp; ring
    _ = ((C ^ (q₀ / q) : ℝ≥0) : ℝ≥0∞) * volume A ^ (1 / a) := by
        rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]

/-- The restricted bound on the whole scaling line for graphs of convex phases. -/
theorem graphRestricted_all {d : ℕ} (hd : 1 ≤ d) (hChen : 2 ≤ d → ChenOpenRange (d + 1))
    (hTVV : 2 ≤ d → TaoVargasVegaBilinear d) {q a : ℝ} (hqa : IsKnappPair (d + 1) q a) :
    GraphRestricted d q a := by
  obtain ⟨hq, ha⟩ := hqa
  push_cast at hq ha
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hq' : 2 * ((d : ℝ) + 1) / d < q := by simpa using hq
  have hq2 : 2 < q := lt_of_le_of_lt (by rw [le_div_iff₀ hdpos]; linarith) hq'
  have ha' : 1 / a = 1 - ((d : ℝ) + 2) / (d * q) := by
    rw [ha]; congr 2 <;> ring
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    refine graphRestricted_one ?_ ?_
    · norm_num at hq'; exact hq'
    · rw [ha']; norm_num
  · have h2R : (2 : ℝ) ≤ d := by exact_mod_cast h2
    have hpc4 : 2 * ((d : ℝ) + 1) / d < 4 := by rw [div_lt_iff₀ hdpos]; linarith
    -- the bound below exponent four
    have low : ∀ q₀ a₀ : ℝ, 2 * ((d : ℝ) + 1) / d < q₀ → q₀ < 4 →
        1 / a₀ = 1 - ((d : ℝ) + 2) / (d * q₀) → GraphRestrictedNormalized d q₀ a₀ := by
      intro q₀ a₀ hq₀ hq₀4 ha₀ ψ δ hψ hnorm
      obtain ⟨η, x, hη, hηδ, hx, hx1, hgain⟩ :=
        bilinearGain_of_inputs h2 (hChen h2) (hTVV h2) hq₀ hq₀4 hψ hnorm
      have hcont : ContinuousOn ψ (Metric.closedBall 0 η) :=
        hψ.smooth.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
      obtain ⟨η', h0, h1, h2⟩ :=
        graphRestrictedOn_of_bilinearGain hd hq₀ hq₀4 ha₀ hx hx1 hη hcont hgain
      exact ⟨η', h0, h1.trans hηδ, h2⟩
    have apos : ∀ q₀ a₀ : ℝ, 2 * ((d : ℝ) + 1) / d < q₀ →
        1 / a₀ = 1 - ((d : ℝ) + 2) / (d * q₀) → 0 < a₀ ∧ 1 ≤ a₀ := by
      intro q₀ a₀ hq₀ ha₀
      have h3 : 0 < q₀ := lt_trans (by positivity) hq₀
      have h4 : ((d : ℝ) + 2) / (d * q₀) < 1 := by
        rw [div_lt_one (by positivity)]
        have := (div_lt_iff₀ hdpos).mp hq₀
        nlinarith
      have h5 : 0 < ((d : ℝ) + 2) / (d * q₀) := by positivity
      have h6 : 0 < 1 / a₀ := by rw [ha₀]; linarith
      have h7 : 0 < a₀ := by simpa using h6
      refine ⟨h7, ?_⟩
      have h8 : 1 / a₀ ≤ 1 := by rw [ha₀]; linarith
      rwa [div_le_one h7] at h8
    rcases lt_or_ge q 4 with hq4 | hq4
    · exact graphRestricted_of_normalized (by linarith) (apos q a hq' ha').2
        (low q a hq' hq4 ha')
    · -- pass to an exponent below four and interpolate with the trivial bound
      obtain ⟨q₀, hq₀, hq₀4⟩ := exists_between hpc4
      have hq₀pos : 0 < q₀ := lt_trans (by positivity) hq₀
      obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, 1 / a₀ = 1 - ((d : ℝ) + 2) / (d * q₀) :=
        ⟨(1 - ((d : ℝ) + 2) / (d * q₀))⁻¹, by simp⟩
      refine graphRestricted_of_normalized (by linarith) (apos q a hq' ha').2 ?_
      intro ψ δ hψ hnorm
      obtain ⟨η, h0, h1, h2⟩ := low q₀ a₀ hq₀ hq₀4 ha₀ ψ δ hψ hnorm
      refine ⟨η, h0, h1, h2.mono_exponent hq₀pos (by linarith) ?_ (apos q₀ a₀ hq₀ ha₀).1⟩
      rw [ha', ha₀]
      have : q ≠ 0 := by linarith
      field_simp
      ring

/-- The restricted bound on the whole scaling line for compact elliptic patches. -/
theorem patchRestricted_all {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a) :
    PatchRestricted S q a := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hq := hqa.critical_lt
  have ha := hqa.line
  push_cast at hq ha
  have hq' : 2 * ((d : ℝ) + 1) / d < q := by simpa using hq
  have hq2 : 2 < q := lt_of_le_of_lt (by rw [le_div_iff₀ hdpos]; linarith) hq'
  have hle : 1 / a ≤ 1 ∧ 0 < 1 / a := by
    have h1 : ((d : ℝ) + 1 + 1) / ((d + 1 - 1) * q) = ((d : ℝ) + 2) / (d * q) := by
      congr 1 <;> ring
    rw [ha, h1]
    have h4 : ((d : ℝ) + 2) / (d * q) < 1 := by
      rw [div_lt_one (by positivity)]
      have := (div_lt_iff₀ hdpos).mp hq'
      nlinarith
    have h5 : 0 < ((d : ℝ) + 2) / (d * q) := by positivity
    constructor <;> linarith
  have hapos : 0 < a := by simpa using hle.2
  exact patchRestricted_of_graphRestricted hS (by linarith)
    ((div_le_one hapos).mp hle.1)
    (graphRestricted_all hd (fun h => hChen (by omega)) (fun h => hTVV (by omega)) hqa)

theorem knapp_patch_strong {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (areaMeasure S) :=
  patch_strong_of_restricted hn (areaMeasure_lt_top (by omega) hS)
    (fun _ _ h => patchRestricted_all hn hChen hTVV hS h) hqa

/-- In the plane the bound in the open range follows from the bound on the scaling line and the finite
length of the curve. No outside result is needed. -/
theorem chenOpenRange_two : ChenOpenRange 2 := by
  intro M S hS a b ha hb hab
  norm_num at hb hab
  have ha0 : 0 < a - 1 := by linarith
  have hb3 : 0 < b - 3 := by linarith
  have hline : 1 / (b / (b - 3)) = 1 - ((2 : ℕ) + 1 : ℝ) / (((2 : ℕ) - 1 : ℝ) * b) := by
    have hb0 : b ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  have hpair : IsKnappPair 2 b (b / (b - 3)) := ⟨by norm_num; linarith, hline⟩
  have hle : b / (b - 3) ≤ a := by
    rw [← mul_div_assoc, div_lt_iff₀ ha0] at hab
    rw [div_le_iff₀ hb3]
    nlinarith
  obtain ⟨C, hC⟩ := knapp_patch_strong le_rfl (fun h => absurd h (by norm_num))
    (fun h => absurd h (by norm_num)) hS hpair
  have hfin : areaMeasure S univ < ⊤ := areaMeasure_lt_top (by norm_num) hS
  have hfm : IsFiniteMeasure (areaMeasure S) := ⟨hfin⟩
  set p : ℝ≥0∞ := ENNReal.ofReal (b / (b - 3)) with hp
  have hpq : p ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal hle
  set e : ℝ := 1 / p.toReal - 1 / (ENNReal.ofReal a).toReal with he
  have he0 : 0 ≤ e := by
    rw [he, hp, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith), sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) hle
  have hm : areaMeasure S univ ^ e ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he0 hfin.ne
  refine ⟨C * (areaMeasure S univ ^ e).toNNReal, fun g hg => ?_⟩
  refine (hC g (hg.mono_exponent hpq)).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hm, mul_assoc, mul_comm (areaMeasure S univ ^ e)]
  gcongr
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hg.aestronglyMeasurable

theorem knapp_patch_lorentz {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a)
    {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, AEStronglyMeasurable g (areaMeasure S) →
      eLorentzNorm g a u (areaMeasure S) < ⊤ →
      Integrable g (areaMeasure S) ∧
        eLorentzNorm (extension S g) q w volume ≤ C * eLorentzNorm g a u (areaMeasure S) :=
  patch_lorentz_of_restricted hn (areaMeasure_lt_top (by omega) hS)
    (fun _ _ h => patchRestricted_all hn hChen hTVV hS h) hqa hu huw

theorem knapp_cone_strong {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ, MemLp g (ENNReal.ofReal a) (coneMeasure S) →
      ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLpNorm G (ENNReal.ofReal q) volume
          ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S) := by
  have hfin := areaMeasure_lt_top (by omega) hS
  obtain ⟨C, hC⟩ := cone_apriori_of_patch hn hfin hqa (knapp_patch_strong hn hChen hTVV hS hqa)
  exact ⟨C, fun g hg => cone_strong_of_apriori hn hfin hqa hC hg⟩

theorem knapp_cone_lorentz {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a)
    {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ, AEStronglyMeasurable g (coneMeasure S) →
      eLorentzNorm g a u (coneMeasure S) < ⊤ →
      ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLorentzNorm G q w volume ≤ C * eLorentzNorm g a u (coneMeasure S) :=
  cone_lorentz_of_strong hn (areaMeasure_lt_top (by omega) hS)
    (fun _ _ h => knapp_cone_strong hn hChen hTVV hS h) hqa hu huw

theorem knapp_patch_necessary {n : ℕ} (hn : 2 ≤ n)
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S)
    {q a : ℝ} (hqa : IsKnappPair n q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) (C : ℝ≥0)
    (hbound : ∀ g : Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLorentzNorm (extension S g) q w volume ≤ C * eLorentzNorm g a u (areaMeasure S)) :
    u ≤ w := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact patch_necessary (by omega) hS hint hqa hu hw C hbound

theorem knapp_cone_necessary {n : ℕ} (hn : 2 ≤ n)
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S)
    {q a : ℝ} (hqa : IsKnappPair n q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) (C : ℝ≥0)
    (hbound : ∀ g : ℝ × Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∀ y, g y ≠ 0 → 1 < y.1 ∧ y.1 < 2) →
      eLorentzNorm (coneExtension S g) q w volume ≤ C * eLorentzNorm g a u (coneMeasure S)) :
    u ≤ w := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact cone_necessary (by omega) hS hint hqa hu hw C hbound

end ReverseSquareKnapp
