-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.ConeLimit.Basic

/-! # Limits of radial truncations at a strong pair of exponents -/

@[expose] public section

namespace ReverseSquareKnapp.ConeLimit

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {n : ℕ} {S : Set (Space n)}

/-- A function in `L^p`, `p ≥ 1`, that vanishes off a shell is integrable. -/
theorem integrable_of_shell (hfin : areaMeasure S univ < ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℝ × Space n → ℂ} (hg : MemLp g p (coneMeasure S)) (R : ℕ) :
    Integrable ((coneShell R).indicator g) (coneMeasure S) := by
  have : IsFiniteMeasure ((coneMeasure S).restrict (coneShell R)) :=
    ⟨by simpa using measure_coneShell_lt_top hfin R⟩
  rw [integrable_indicator_iff (measurableSet_coneShell R)]
  exact (hg.restrict (coneShell R)).integrable hp

/-- The bound for bounded measurable data extends to `L^a` data on a shell. -/
theorem eLpNorm_coneExtension_shell_le (hfin : areaMeasure S univ < ⊤) {q a : ℝ} (ha : 1 ≤ a)
    {C : ℝ≥0}
    (h : ∀ g : ℝ × Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∃ R : ℕ, ∀ y, g y ≠ 0 → y ∈ coneShell R) →
      eLpNorm (coneExtension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S))
    {g : ℝ × Space n → ℂ} (hg : MemLp g (ENNReal.ofReal a) (coneMeasure S)) (R : ℕ) :
    eLpNorm (coneExtension S ((coneShell R).indicator g)) (ENNReal.ofReal q) volume
      ≤ C * eLpNorm ((coneShell R).indicator g) (ENNReal.ofReal a) (coneMeasure S) := by
  have ha' : 1 ≤ ENNReal.ofReal a := by simpa using ha
  set g' : ℝ × Space n → ℂ := hg.aestronglyMeasurable.mk g with hg'
  have hgm : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : g =ᵐ[coneMeasure S] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hae' : (coneShell R).indicator g =ᵐ[coneMeasure S] (coneShell R).indicator g' :=
    hae.mono fun y hy => by simp only [indicator, hy]
  rw [coneExtension_congr hae', eLpNorm_congr_ae hae']
  have hint := integrable_of_shell hfin ha' ((memLp_congr_ae hae).1 hg) R
  have hfm : Measurable ((coneShell R).indicator g') := hgm.indicator (measurableSet_coneShell R)
  set f : ℝ × Space n → ℂ := (coneShell R).indicator g' with hf
  have hE : ∀ m : ℕ, MeasurableSet {y | ‖f y‖ ≤ m} := fun m =>
    measurableSet_le hfm.norm measurable_const
  have hcut : ∀ m : ℕ, Measurable ({y | ‖f y‖ ≤ m}.indicator f) := fun m => hfm.indicator (hE m)
  have hle : ∀ (m : ℕ) y, ‖{y | ‖f y‖ ≤ m}.indicator f y‖ ≤ ‖f y‖ := fun m y =>
    norm_indicator_le_norm_self _ _
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun m : ℕ => coneExtension S ({y | ‖f y‖ ≤ m}.indicator f))
    (Eventually.of_forall fun m => ?_) (fun m => aestronglyMeasurable_coneExtension _)
    (aestronglyMeasurable_coneExtension _) (ae_of_all _ fun z => ?_)
  · refine (h _ (hcut m) ⟨m, fun y => ?_⟩ ⟨R, fun y hy => ?_⟩).trans ?_
    · by_cases hy : ‖f y‖ ≤ m
      · rwa [indicator_of_mem (by exact hy)]
      · rw [indicator_of_notMem (by exact hy), norm_zero]
        positivity
    · by_contra hyR
      apply hy
      have : f y = 0 := by rw [hf, indicator_of_notMem hyR]
      simp [indicator, this]
    · gcongr
      exact eLpNorm_mono_ae (hcut m).aestronglyMeasurable (ae_of_all _ (hle m))
  · refine tendsto_coneExtension hint (fun m => (hcut m).aestronglyMeasurable) hle
      (ae_of_all _ fun y => ?_) z
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge ‖f y‖
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have : ‖f y‖ ≤ m := hm₀.trans (by exact_mod_cast hm)
    rw [indicator_of_mem (by exact this)]

/-- The part of an `L^a` function off the shells tends to zero in norm. -/
theorem tendsto_eLpNorm_compl_shell {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {g : ℝ × Space n → ℂ} (hg : MemLp g p (coneMeasure S)) :
    Tendsto (fun R : ℕ => eLpNorm ((coneShell R)ᶜ.indicator g) p (coneMeasure S)) atTop (𝓝 0) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : ∀ R : ℕ, AEStronglyMeasurable ((coneShell R)ᶜ.indicator g) (coneMeasure S) := fun R =>
    hg.aestronglyMeasurable.indicator (measurableSet_coneShell R).compl
  have hfinite : ∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂(coneMeasure S) ≠ ⊤ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp' hg).ne
  have h0 : Tendsto (fun R : ℕ => ∫⁻ y, ‖(coneShell R)ᶜ.indicator g y‖ₑ ^ p.toReal ∂(coneMeasure S))
      atTop (𝓝 (∫⁻ _, 0 ∂(coneMeasure S))) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun y => ‖g y‖ₑ ^ p.toReal)
      (fun R => (hm R).enorm.pow_const _) (fun R => ae_of_all _ fun y => ?_) hfinite ?_
    · refine ENNReal.rpow_le_rpow ?_ hp0.le
      exact enorm_indicator_le_enorm_self _ _
    · filter_upwards [ae_fst_pos] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_coneShell hy] with R hR
      rw [indicator_of_notMem (by simpa using hR), enorm_zero, ENNReal.zero_rpow_of_pos hp0]
  rw [lintegral_zero] at h0
  have h1 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
  refine h1.congr fun R => ?_
  rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' (hm R)]

/-- Two truncations differ only off the smaller shell. -/
theorem norm_shell_sub_le (g : ℝ × Space n → ℂ) {N R R' : ℕ} (hR : N ≤ R) (hR' : N ≤ R')
    (y : ℝ × Space n) :
    ‖((coneShell R).indicator g - (coneShell R').indicator g) y‖
      ≤ ‖(coneShell N)ᶜ.indicator g y‖ := by
  by_cases hy : y ∈ coneShell N
  · have h1 : y ∈ coneShell R := coneShell_mono hR hy
    have h2 : y ∈ coneShell R' := coneShell_mono hR' hy
    simp [h1, h2]
  · rw [indicator_of_mem (by exact hy), Pi.sub_apply]
    by_cases h1 : y ∈ coneShell R <;> by_cases h2 : y ∈ coneShell R' <;> simp [h1, h2]

/-- The truncated extension integrals of an `L^a` function converge in `L^q`. -/
theorem exists_isConeExtension (hfin : areaMeasure S univ < ⊤) {q a : ℝ} (ha : 1 ≤ a)
    (hq : 1 ≤ q) {C : ℝ≥0}
    (h : ∀ g : ℝ × Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∃ R : ℕ, ∀ y, g y ≠ 0 → y ∈ coneShell R) →
      eLpNorm (coneExtension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S))
    {g : ℝ × Space n → ℂ} (hg : MemLp g (ENNReal.ofReal a) (coneMeasure S)) :
    ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
      eLpNorm G (ENNReal.ofReal q) volume ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S) := by
  have ha' : 1 ≤ ENNReal.ofReal a := by simpa using ha
  have hq' : 1 ≤ ENNReal.ofReal q := by simpa using hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq'⟩
  have hint : ∀ R : ℕ, Integrable ((coneShell R).indicator g) (coneMeasure S) :=
    integrable_of_shell hfin ha' hg
  have hbd : ∀ R : ℕ, eLpNorm (coneExtension S ((coneShell R).indicator g)) (ENNReal.ofReal q)
      volume ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S) := fun R => by
    refine (eLpNorm_coneExtension_shell_le hfin ha h hg R).trans ?_
    gcongr
    exact eLpNorm_mono_ae (hint R).aestronglyMeasurable
      (ae_of_all _ fun y => norm_indicator_le_norm_self _ _)
  have hmem : ∀ R : ℕ, MemLp (coneExtension S ((coneShell R).indicator g)) (ENNReal.ofReal q)
      volume := fun R => (hbd R).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)
  have hdiff : ∀ R R' N : ℕ, N ≤ R → N ≤ R' →
      eLpNorm (coneExtension S ((coneShell R).indicator g) -
        coneExtension S ((coneShell R').indicator g)) (ENNReal.ofReal q) volume ≤
      C * eLpNorm ((coneShell N)ᶜ.indicator g) (ENNReal.ofReal a) (coneMeasure S) := by
    intro R R' N hR hR'
    have hsub : MemLp ((coneShell R).indicator g - (coneShell R').indicator g)
        (ENNReal.ofReal a) (coneMeasure S) :=
      (hg.indicator (measurableSet_coneShell R).nullMeasurableSet).sub
        (hg.indicator (measurableSet_coneShell R').nullMeasurableSet)
    have hself : (coneShell (max R R')).indicator
        ((coneShell R).indicator g - (coneShell R').indicator g) =
        (coneShell R).indicator g - (coneShell R').indicator g := by
      refine indicator_eq_self.2 fun y hy => ?_
      by_contra hyM
      have h1 : y ∉ coneShell R := fun h' => hyM (coneShell_mono (le_max_left R R') h')
      have h2 : y ∉ coneShell R' := fun h' => hyM (coneShell_mono (le_max_right R R') h')
      exact hy (by simp [h1, h2])
    have h1 := eLpNorm_coneExtension_shell_le hfin ha h hsub (max R R')
    rw [hself, coneExtension_sub (hint R) (hint R')] at h1
    refine h1.trans ?_
    gcongr
    exact eLpNorm_mono_ae hsub.aestronglyMeasurable (ae_of_all _ (norm_shell_sub_le g hR hR'))
  have htail := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tendsto_eLpNorm_compl_shell
    (zero_lt_one.trans_le ha').ne' ENNReal.ofReal_ne_top hg) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at htail
  have hcauchy : CauchySeq fun R : ℕ => (hmem R).toLp _ :=
    EMetric.cauchySeq_iff_le_tendsto_0.2 ⟨_, fun R R' N hR hR' => by
      rw [Lp.edist_toLp_toLp]
      exact hdiff R R' N hR hR', htail⟩
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmeas : TendstoInMeasure volume
      (fun R : ℕ => coneExtension S ((coneShell R).indicator g)) atTop G :=
    (tendstoInMeasure_of_tendsto_Lp hG).congr_left fun R => (hmem R).coeFn_toLp
  refine ⟨G, ⟨fun R => ?_, Lp.aestronglyMeasurable G, hmeas⟩, ?_⟩
  · exact (integrable_indicator_iff (measurableSet_coneShell R)).1 (hint R)
  · exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbd) hmeas
      fun R => aestronglyMeasurable_coneExtension _

end ReverseSquareKnapp.ConeLimit
