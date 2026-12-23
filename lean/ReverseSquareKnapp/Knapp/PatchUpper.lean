-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation
public import ReverseSquareKnapp.Knapp.LorentzBasic

/-! # From restricted to strong and Lorentz bounds on the patch -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-! ### Exponents on the scaling line -/

theorem two_lt_critical {n : ℕ} (hn : 2 ≤ n) : 2 < 2 * (n : ℝ) / ((n : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem line_ratio_bounds {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 2 * (n : ℝ) / ((n : ℝ) - 1) < q) :
    0 < ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) ∧
      ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) + 1 / q < 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq2 : 2 < q := (two_lt_critical hn).trans hq
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨by positivity, ?_⟩
  have h1 : ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) + 1 / q = 2 * (n : ℝ) / ((n : ℝ) - 1) / q := by
    field_simp
    ring
  rw [h1, div_lt_one hq0]
  exact hq

theorem IsKnappPair.two_lt {n : ℕ} (hn : 2 ≤ n) {q a : ℝ} (h : IsKnappPair n q a) : 2 < q :=
  (two_lt_critical hn).trans h.critical_lt

theorem IsKnappPair.one_lt {n : ℕ} (hn : 2 ≤ n) {q a : ℝ} (h : IsKnappPair n q a) : 1 < a := by
  obtain ⟨h0, h1⟩ := line_ratio_bounds hn h.critical_lt
  have hq : 0 < 1 / q := one_div_pos.2 (by linarith [h.two_lt hn])
  have hl := h.line
  have hapos : 0 < a := one_div_pos.1 (by linarith)
  exact (div_lt_one hapos).1 (by linarith)

theorem IsKnappPair.lt {n : ℕ} (hn : 2 ≤ n) {q a : ℝ} (h : IsKnappPair n q a) : a < q := by
  obtain ⟨-, h1⟩ := line_ratio_bounds hn h.critical_lt
  have hl := h.line
  exact (one_div_lt_one_div (by linarith [h.two_lt hn]) (by linarith [h.one_lt hn])).1 (by linarith)

theorem exists_isKnappPair {n : ℕ} {q : ℝ} (hq : 2 * (n : ℝ) / ((n : ℝ) - 1) < q) :
    ∃ a, IsKnappPair n q a :=
  ⟨(1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q))⁻¹, hq, by rw [one_div, inv_inv]⟩

theorem IsKnappPair.line_sub {n : ℕ} {q a q' a' : ℝ} (h : IsKnappPair n q a)
    (h' : IsKnappPair n q' a') :
    1 / a' - 1 / a = ((n : ℝ) + 1) / ((n : ℝ) - 1) * (1 / q - 1 / q') := by
  rw [h.line, h'.line, div_mul_eq_div_mul_one_div, div_mul_eq_div_mul_one_div]
  ring

/-! ### Elementary properties of the extension operator -/

section Extension

variable {n : ℕ} {S : Set (Space n)}

theorem norm_character (x ξ : Space n) : ‖cexp (I * (⟪x, ξ⟫ : ℝ))‖ = 1 := by
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I _

theorem continuous_character : Continuous fun z : Space n × Space n =>
    cexp (I * (⟪z.1, z.2⟫ : ℝ)) := by
  fun_prop

theorem integrable_character_mul_iff {g : Space n → ℂ} (x : Space n) {μ : Measure (Space n)} :
    Integrable (fun ξ => cexp (I * (⟪x, ξ⟫ : ℝ)) * g ξ) μ ↔ Integrable g μ := by
  have hc : ∀ y : Space n, Continuous fun ξ : Space n => cexp (I * (⟪y, ξ⟫ : ℝ)) := fun y =>
    continuous_character.comp (by fun_prop : Continuous fun ξ : Space n => (y, ξ))
  have key : ∀ (y : Space n) (f : Space n → ℂ), Integrable f μ →
      Integrable (fun ξ => cexp (I * (⟪y, ξ⟫ : ℝ)) * f ξ) μ := fun y f hf =>
    hf.bdd_mul (c := 1) (hc y).aestronglyMeasurable (ae_of_all _ fun ξ => (norm_character y ξ).le)
  refine ⟨fun h => ?_, key x g⟩
  refine (key (-x) _ h).congr (ae_of_all _ fun ξ => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add, inner_neg_left]
  simp

theorem extension_of_not_integrable {g : Space n → ℂ} (hg : ¬ Integrable g (areaMeasure S)) :
    extension S g = 0 := by
  funext x
  exact integral_undef fun h => hg ((integrable_character_mul_iff x).1 h)

theorem continuous_extension {g : Space n → ℂ} (hg : Integrable g (areaMeasure S)) :
    Continuous (extension S g) := by
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) (fun x => ?_) (fun x => ?_) hg.norm ?_
  · exact ((integrable_character_mul_iff x).2 hg).aestronglyMeasurable
  · exact ae_of_all _ fun ξ => by rw [norm_mul, norm_character, one_mul]
  · exact ae_of_all _ fun ξ => by fun_prop

theorem aestronglyMeasurable_extension (g : Space n → ℂ) :
    AEStronglyMeasurable (extension S g) volume := by
  by_cases hg : Integrable g (areaMeasure S)
  · exact (continuous_extension hg).aestronglyMeasurable
  · rw [extension_of_not_integrable hg]
    exact aestronglyMeasurable_zero

theorem extension_congr_ae {f g : Space n → ℂ} (h : f =ᵐ[areaMeasure S] g) :
    extension S f = extension S g := by
  funext x
  exact integral_congr_ae (h.mono fun ξ hξ => by simp only [hξ])

theorem extension_const_mul (c : ℂ) (g : Space n → ℂ) :
    extension S (fun ξ => c * g ξ) = c • extension S g := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, extension, extension, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ => by simp only; ring)

/-- Countable subadditivity of the extension operator over a disjoint partition. -/
theorem enorm_extension_le_tsum {g : Space n → ℂ} (hg : Integrable g (areaMeasure S))
    {B : ℤ → Set (Space n)} (hB : ∀ k, MeasurableSet (B k))
    (hd : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ᵐ ξ ∂(areaMeasure S), g ξ ≠ 0 → ξ ∈ ⋃ k, B k) (x : Space n) :
    ‖extension S g x‖ₑ ≤ ∑' k, ‖extension S ((B k).indicator g) x‖ₑ := by
  have hi := (integrable_character_mul_iff x).2 hg
  have h1 : extension S g x = ∫ ξ in ⋃ k, B k, cexp (I * (⟪x, ξ⟫ : ℝ)) * g ξ ∂(areaMeasure S) := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hcov] with ξ hξ hn
    have : g ξ = 0 := by
      by_contra h0
      exact hn (hξ h0)
    rw [this, mul_zero]
  have h2 : ∀ k, extension S ((B k).indicator g) x =
      ∫ ξ in B k, cexp (I * (⟪x, ξ⟫ : ℝ)) * g ξ ∂(areaMeasure S) := by
    intro k
    rw [← integral_indicator (hB k), extension]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases h : ξ ∈ B k <;> simp [h]
  rw [h1, integral_iUnion hB hd hi.integrableOn]
  simp only [h2]
  exact enorm_tsum_le_tsum_enorm

/-- The restricted bound for functions of height `H`. -/
theorem restricted_scaled {q a : ℝ} {C : ℝ≥0}
    (hC : ∀ (A : Set (Space n)) (g : Space n → ℂ), MeasurableSet A → Measurable g →
      (∀ ξ, ‖g ξ‖ ≤ A.indicator (fun _ => (1 : ℝ)) ξ) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume ≤ C * areaMeasure S A ^ (1 / a))
    {A : Set (Space n)} (hA : MeasurableSet A) (H : ℝ≥0) {f : Space n → ℂ} (hf : Measurable f)
    (hfA : ∀ ξ, ‖f ξ‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) ξ) :
    eLpNorm (extension S f) (ENNReal.ofReal q) volume ≤ C * H * areaMeasure S A ^ (1 / a) := by
  have hle : ∀ ξ, ‖f ξ‖ ≤ H * A.indicator (fun _ => (1 : ℝ)) ξ := by
    intro ξ
    have h := hfA ξ
    by_cases hξ : ξ ∈ A
    · rw [indicator_of_mem hξ] at h ⊢
      rw [mul_one]
      exact_mod_cast (enorm_le_coe.1 h)
    · rw [indicator_of_notMem hξ] at h ⊢
      simpa using h
  set f₁ : Space n → ℂ := fun ξ => ((H⁻¹ : ℝ≥0) : ℂ) * f ξ with hf₁
  have hf₁A : ∀ ξ, ‖f₁ ξ‖ ≤ A.indicator (fun _ => (1 : ℝ)) ξ := by
    intro ξ
    have hnn : (0 : ℝ) ≤ A.indicator (fun _ => (1 : ℝ)) ξ :=
      indicator_nonneg (fun _ _ => zero_le_one) ξ
    rcases eq_or_ne H 0 with h0 | h0
    · simpa [hf₁, h0] using hnn
    · have hpos : (0 : ℝ) < H := by exact_mod_cast pos_iff_ne_zero.2 h0
      have : ‖f₁ ξ‖ = (H : ℝ)⁻¹ * ‖f ξ‖ := by
        simp [hf₁]
      rw [this, inv_mul_le_iff₀ hpos]
      exact hle ξ
  have hff : f = fun ξ => (H : ℂ) * f₁ ξ := by
    funext ξ
    rcases eq_or_ne H 0 with h0 | h0
    · have := hle ξ
      rw [h0] at this
      have hz : f ξ = 0 := by simpa using this
      simp [h0, hz]
    · have : (H : ℂ) ≠ 0 := by exact_mod_cast h0
      simp only [hf₁]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have hb := hC A f₁ hA (by fun_prop) hf₁A
  have hH : ‖(H : ℂ)‖ₑ = H := by
    rw [← ofReal_norm]
    simp
  rw [hff, extension_const_mul, eLpNorm_const_smul, hH]
  calc (H : ℝ≥0∞) * eLpNorm (extension S f₁) (ENNReal.ofReal q) volume
      ≤ H * (C * areaMeasure S A ^ (1 / a)) := by gcongr
    _ = _ := by ring

end Extension

/-- A function in `L^{a,u}` with `a > 1` is integrable for a finite measure. -/
theorem integrable_of_eLorentzNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℂ} (hg : AEStronglyMeasurable g μ) {a : ℝ} (ha : 1 < a)
    {u : ℝ≥0∞} (hu : 1 ≤ u) (hfin : eLorentzNorm g a u μ < ⊤) : Integrable g μ := by
  obtain ⟨h1, h2⟩ := memLp_split_of_eLorentzNorm hg le_rfl ha (lt_add_one a) hu hfin
  have h1' : Integrable ({x | 1 < ‖g x‖}.indicator g) μ := by
    rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at h1
  have h2' : Integrable ({x | ‖g x‖ ≤ 1}.indicator g) μ :=
    h2.integrable (ENNReal.one_le_ofReal.2 (by linarith))
  refine (h1'.add h2').congr (ae_of_all _ fun x => ?_)
  by_cases h : 1 < ‖g x‖
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

/-- The Lorentz bound for measurable data, with equal second indices. -/
theorem patch_lorentz_measurable {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hfin : areaMeasure S univ < ⊤)
    (h : ∀ q a : ℝ, IsKnappPair n q a → PatchRestricted S q a) {q a : ℝ}
    (hqa : IsKnappPair n q a) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, Measurable g → eLorentzNorm g a u (areaMeasure S) < ⊤ →
      eLorentzNorm (extension S g) q u volume ≤ C * eLorentzNorm g a u (areaMeasure S) := by
  have : IsFiniteMeasure (areaMeasure S) := ⟨hfin⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q₀, hcq₀, hq₀⟩ := exists_between hqa.critical_lt
  obtain ⟨a₀, h₀⟩ := exists_isKnappPair hcq₀
  have hq₁ : q < q + 1 := lt_add_one q
  obtain ⟨a₁, h₁⟩ := exists_isKnappPair (hqa.critical_lt.trans hq₁)
  obtain ⟨C₀, hC₀⟩ := h q₀ a₀ h₀
  obtain ⟨C₁, hC₁⟩ := h (q + 1) a₁ h₁
  have hγ : ((n : ℝ) + 1) / ((n : ℝ) - 1) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  obtain ⟨C, hC⟩ := lorentz_of_restricted (μ := areaMeasure S) (ν := (volume : Measure (Space n)))
    (h₀.one_lt hn).le (hqa.one_lt hn).le (h₁.one_lt hn).le (by linarith [h₀.two_lt hn]) hq₀ hq₁ hγ
    (hqa.line_sub h₀) (hqa.line_sub h₁) hu (max C₀ C₁)
  refine ⟨C, fun g hg hgfin => hC (extension S) g hg hgfin aestronglyMeasurable_extension ?_ ?_⟩
  · intro A H f hA _ hf hfA
    refine ⟨(restricted_scaled hC₀ hA H hf hfA).trans ?_,
      (restricted_scaled hC₁ hA H hf hfA).trans ?_⟩
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  · intro B hB hd hcov
    exact ae_of_all _ fun y => enorm_extension_le_tsum
      (integrable_of_eLorentzNorm hg.aestronglyMeasurable (hqa.one_lt hn) hu hgfin) hB hd hcov y

theorem patch_lorentz_of_restricted {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hfin : areaMeasure S univ < ⊤)
    (h : ∀ q a : ℝ, IsKnappPair n q a → PatchRestricted S q a) {q a : ℝ}
    (hqa : IsKnappPair n q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, AEStronglyMeasurable g (areaMeasure S) →
      eLorentzNorm g a u (areaMeasure S) < ⊤ →
      Integrable g (areaMeasure S) ∧
        eLorentzNorm (extension S g) q w volume ≤ C * eLorentzNorm g a u (areaMeasure S) := by
  have : IsFiniteMeasure (areaMeasure S) := ⟨hfin⟩
  have ha : 1 < a := hqa.one_lt hn
  have hq : 2 < q := hqa.two_lt hn
  obtain ⟨C, hC⟩ := patch_lorentz_measurable hn hfin h hqa hu
  obtain ⟨C', hC'⟩ := eLorentzNorm_mono_index (μ := (volume : Measure (Space n)))
    (by linarith : 0 < q) hu huw
  refine ⟨C' * C, fun g hg hgfin => ⟨integrable_of_eLorentzNorm hg ha hu hgfin, ?_⟩⟩
  set g' : Space n → ℂ := hg.mk g with hg'
  have hle : eLorentzNorm g' a u (areaMeasure S) ≤ eLorentzNorm g a u (areaMeasure S) :=
    eLorentzNorm_mono_ae (hg.ae_eq_mk.mono fun ξ hξ => by rw [hξ]) (by linarith) u
  rw [extension_congr_ae hg.ae_eq_mk]
  calc eLorentzNorm (extension S g') q w volume
      ≤ C' * eLorentzNorm (extension S g') q u volume := hC' _
    _ ≤ C' * (C * eLorentzNorm g' a u (areaMeasure S)) := by
        gcongr
        exact hC g' hg.stronglyMeasurable_mk.measurable (hle.trans_lt hgfin)
    _ ≤ C' * (C * eLorentzNorm g a u (areaMeasure S)) := by gcongr
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

theorem patch_strong_of_restricted {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hfin : areaMeasure S univ < ⊤)
    (h : ∀ q a : ℝ, IsKnappPair n q a → PatchRestricted S q a) {q a : ℝ}
    (hqa : IsKnappPair n q a) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (areaMeasure S) := by
  have ha : 1 < a := hqa.one_lt hn
  have hq : 2 < q := hqa.two_lt hn
  obtain ⟨C, hC⟩ := patch_lorentz_of_restricted hn hfin h hqa (ENNReal.one_le_ofReal.2 ha.le)
    (ENNReal.ofReal_le_ofReal (hqa.lt hn).le)
  refine ⟨C, fun g hg => ?_⟩
  have hself := eLorentzNorm_self hg.aestronglyMeasurable ha.le
  have hb := (hC g hg.aestronglyMeasurable (hself ▸ hg.eLpNorm_lt_top)).2
  rwa [hself, eLorentzNorm_self (aestronglyMeasurable_extension g) (by linarith)] at hb

end ReverseSquareKnapp
