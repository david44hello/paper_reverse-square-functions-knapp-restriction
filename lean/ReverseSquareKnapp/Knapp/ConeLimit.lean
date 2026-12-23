-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation
public import ReverseSquareKnapp.Knapp.LorentzBasic
public import ReverseSquareKnapp.Knapp.ConeLimit.Strong
public import ReverseSquareKnapp.Knapp.ConeLimit.Lorentz

/-! # The extension from the entire cone as a limit, with strong and Lorentz bounds -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The same bound for all of `L^a`, with the extension defined by radial truncation. -/
theorem cone_strong_of_apriori {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hfin : areaMeasure S univ < ⊤) {q a : ℝ} (hqa : IsKnappPair n q a) {C : ℝ≥0}
    (h : ∀ g : ℝ × Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∃ R : ℕ, ∀ y, g y ≠ 0 → y ∈ coneShell R) →
      eLpNorm (coneExtension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S))
    {g : ℝ × Space n → ℂ} (hg : MemLp g (ENNReal.ofReal a) (coneMeasure S)) :
    ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
      eLpNorm G (ENNReal.ofReal q) volume ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S) := by
  exact ConeLimit.exists_isConeExtension hfin (ConeLimit.one_lt_of_isKnappPair hn hqa).le
    (by linarith [ConeLimit.two_lt_of_isKnappPair hn hqa]) h hg

/-- Strong bounds along the scaling line give the Lorentz bounds `L^{a,u} → L^{q,w}`, `u ≤ w`. -/
theorem cone_lorentz_of_strong {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hfin : areaMeasure S univ < ⊤)
    (h : ∀ q a : ℝ, IsKnappPair n q a → ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ,
      MemLp g (ENNReal.ofReal a) (coneMeasure S) → ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLpNorm G (ENNReal.ofReal q) volume ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S))
    {q a : ℝ} (hqa : IsKnappPair n q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ, AEStronglyMeasurable g (coneMeasure S) →
      eLorentzNorm g a u (coneMeasure S) < ⊤ →
      ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLorentzNorm G q w volume ≤ C * eLorentzNorm g a u (coneMeasure S) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq2 := ConeLimit.two_lt_of_isKnappPair hn hqa
  have ha1 := ConeLimit.one_lt_of_isKnappPair hn hqa
  obtain ⟨q₀, hcq₀, h₀⟩ := exists_between hqa.critical_lt
  have hqa₀ := ConeLimit.isKnappPair_of_critical_lt hcq₀
  have hqa₁ := ConeLimit.isKnappPair_of_critical_lt (hqa.critical_lt.trans (lt_add_one q))
  set a₀ := (1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q₀))⁻¹
  set a₁ := (1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * (q + 1)))⁻¹
  have ha₀1 := ConeLimit.one_lt_of_isKnappPair hn hqa₀
  have ha₁1 := ConeLimit.one_lt_of_isKnappPair hn hqa₁
  have hq₀2 := ConeLimit.two_lt_of_isKnappPair hn hqa₀
  obtain ⟨C₀, hC₀⟩ := h q₀ a₀ hqa₀
  obtain ⟨C₁, hC₁⟩ := h (q + 1) a₁ hqa₁
  obtain ⟨C₂, hC₂⟩ := lorentz_of_restricted (μ := coneMeasure S)
    (ν := (volume : Measure (Space n × ℝ))) ha₀1.le ha1.le ha₁1.le (by linarith) h₀
    (lt_add_one q) (div_pos (by linarith) (by linarith) : 0 < ((n : ℝ) + 1) / ((n : ℝ) - 1)).ne'
    (ConeLimit.isKnappPair_line_sub hn hqa hqa₀) (ConeLimit.isKnappPair_line_sub hn hqa hqa₁)
    hu (max C₀ C₁)
  obtain ⟨C₃, hC₃⟩ := eLorentzNorm_mono_index (μ := (volume : Measure (Space n × ℝ)))
    (by linarith : 0 < q) hu huw
  refine ⟨C₃ * C₂, fun g hg hgfin => ?_⟩
  obtain ⟨hg₁, hg₀⟩ := memLp_split_of_eLorentzNorm hg ha₁1.le
    (ConeLimit.isKnappPair_anti hn hqa hqa₁ (lt_add_one q))
    (ConeLimit.isKnappPair_anti hn hqa₀ hqa h₀) hu hgfin
  obtain ⟨G₁, hG₁, -⟩ := hC₁ _ hg₁
  obtain ⟨G₀, hG₀, -⟩ := hC₀ _ hg₀
  have hsum : {x | 1 < ‖g x‖}.indicator g + {x | ‖g x‖ ≤ 1}.indicator g = g := by
    ext x
    rcases lt_or_ge 1 ‖g x‖ with hx | hx
    · simp [indicator, hx, not_le.2 hx]
    · simp [indicator, hx, not_lt.2 hx]
  have hG := ConeLimit.isConeExtension_add hG₁ hG₀
  rw [hsum] at hG
  refine ⟨G₁ + G₀, hG, (hC₃ _).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  refine eLorentzNorm_le_of_tendstoInMeasure
    (fun R => ConeLimit.aestronglyMeasurable_coneExtension _) hG.2.1 hG.2.2 (by linarith) hu
    fun R => ?_
  have hae : (coneShell R).indicator g =ᵐ[coneMeasure S] (coneShell R).indicator (hg.mk g) :=
    hg.ae_eq_mk.mono fun y hy => by simp only [indicator, hy]
  have hint : Integrable ((coneShell R).indicator (hg.mk g)) (coneMeasure S) :=
    ((integrable_indicator_iff (ConeLimit.measurableSet_coneShell R)).2 (hG.1 R)).congr hae
  have hle : eLorentzNorm ((coneShell R).indicator (hg.mk g)) a u (coneMeasure S) ≤
      eLorentzNorm g a u (coneMeasure S) := by
    refine eLorentzNorm_mono_ae ?_ (by linarith) u
    filter_upwards [hae] with y hy
    rw [← hy]
    exact enorm_indicator_le_enorm_self _ _
  rw [ConeLimit.coneExtension_congr hae]
  refine (hC₂ (coneExtension S) _
    (hg.stronglyMeasurable_mk.measurable.indicator (ConeLimit.measurableSet_coneShell R))
    (hle.trans_lt hgfin) ConeLimit.aestronglyMeasurable_coneExtension ?_ ?_).trans (by gcongr)
  · intro A H f hA hAfin hf hfle
    constructor
    · refine (ConeLimit.restricted_of_strong ha₀1.le hC₀ hA hAfin hf hfle).trans ?_
      gcongr
      exact le_max_left _ _
    · refine (ConeLimit.restricted_of_strong ha₁1.le hC₁ hA hAfin hf hfle).trans ?_
      gcongr
      exact le_max_right _ _
  · intro B hB hd hcov
    exact ae_of_all _ (ConeLimit.enorm_coneExtension_le_tsum hint hB hd hcov)

end ReverseSquareKnapp
