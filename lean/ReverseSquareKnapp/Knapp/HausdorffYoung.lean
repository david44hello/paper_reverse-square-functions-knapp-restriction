-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation
public import ReverseSquareKnapp.Knapp.LorentzBasic

/-! # The Hausdorff-Young inequality with a constant, for `2 < Q < ∞` -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory FourierTransform SchwartzMap

section Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem continuous_fourierIntegral_of_integrable {f : V → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem integral_schwartz_mul_fourier {f : V → ℂ} (hf : Integrable f) (φ : 𝓢(V, ℂ)) :
    ∫ x, φ x * 𝓕 f x = ∫ x, 𝓕 (φ : V → ℂ) x * f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure V))
    (ν := (volume : Measure V)) (L := innerₗ V) (f := f) (g := (φ : V → ℂ))
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf φ.integrable
  have h2 : (innerₗ V).flip = innerₗ V := by
    ext x y
    simp
  rw [h2] at h
  simp only [smul_eq_mul] at h
  calc ∫ x, φ x * 𝓕 f x = ∫ x, 𝓕 f x * φ x := by simp_rw [mul_comm]
    _ = ∫ x, f x * 𝓕 (φ : V → ℂ) x := h
    _ = _ := by simp_rw [mul_comm]

theorem fourier_ae_eq_fourier_toLp {f : V → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure V)) := by
  refine ae_eq_of_integral_contDiff_smul_eq
    (continuous_fourierIntegral_of_integrable hf).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) fun g hg hgc => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set φ : 𝓢(V, ℂ) := hg₁.toSchwartzMap hg₂ with hφ
  have hφg : ∀ x, φ x = (g x : ℂ) := fun x => by simp [hφ]
  have h1 := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq (hf2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h1
  calc ∫ x, g x • 𝓕 f x = ∫ x, φ x * 𝓕 f x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [hφg]
    _ = ∫ x, 𝓕 (φ : V → ℂ) x * f x := integral_schwartz_mul_fourier hf φ
    _ = ∫ x, (𝓕 φ) x * (hf2.toLp f) x := by
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
    _ = _ := h1
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [hφg]

theorem eLpNorm_fourier_two {f : V → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_congr_ae (fourier_ae_eq_fourier_toLp hf hf2), ← Lp.enorm_def,
    ← eLpNorm_congr_ae hf2.coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm,
    Lp.norm_fourier_eq]

/-- The Fourier integral with the phase `x·ξ`. -/
noncomputable def expFourier (f : V → ℂ) (x : V) : ℂ := ∫ ξ, cexp (I * (⟪x, ξ⟫ : ℝ)) * f ξ

theorem expFourier_eq (f : V → ℂ) (x : V) :
    expFourier f x = 𝓕 f ((-(2 * Real.pi)⁻¹) • x) := by
  rw [Real.fourier_eq', expFourier]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, inner_smul_right]
  congr 2
  rw [mul_comm I, real_inner_comm]
  congr 2
  field_simp

theorem continuous_expFourier {f : V → ℂ} (hf : Integrable f) : Continuous (expFourier f) := by
  have : expFourier f = fun x => 𝓕 f ((-(2 * Real.pi)⁻¹) • x) := funext (expFourier_eq f)
  rw [this]
  exact (continuous_fourierIntegral_of_integrable hf).comp (continuous_const_smul _)

theorem norm_cexp_I_mul_real (r : ℝ) : ‖cexp (I * (r : ℝ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem expFourier_of_not_integrable {f : V → ℂ} (hf : ¬ Integrable f) : expFourier f = 0 := by
  funext x
  refine integral_undef fun h => hf ?_
  have h2 : Integrable fun ξ => cexp (-(I * (⟪x, ξ⟫ : ℝ))) * (cexp (I * (⟪x, ξ⟫ : ℝ)) * f ξ) := by
    refine h.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => ?_)
    have := norm_cexp_I_mul_real (-⟪x, ξ⟫)
    simpa using this.le
  refine h2.congr (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem aestronglyMeasurable_expFourier (f : V → ℂ) :
    AEStronglyMeasurable (expFourier f) (volume : Measure V) := by
  by_cases hf : Integrable f
  · exact (continuous_expFourier hf).aestronglyMeasurable
  · rw [expFourier_of_not_integrable hf]; exact aestronglyMeasurable_zero

theorem enorm_expFourier_le (f : V → ℂ) (x : V) : ‖expFourier f x‖ₑ ≤ ∫⁻ ξ, ‖f ξ‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  refine lintegral_congr fun ξ => ?_
  rw [enorm_mul, ← ofReal_norm (cexp _), norm_cexp_I_mul_real]
  simp

variable (V) in
theorem exists_eLpNorm_expFourier_two : ∃ C : ℝ≥0, ∀ f : V → ℂ, Integrable f → MemLp f 2 →
    eLpNorm (expFourier f) 2 volume ≤ C * eLpNorm f 2 volume := by
  set r : ℝ := -(2 * Real.pi)⁻¹ with hr
  have hr0 : r ≠ 0 := by rw [hr]; exact neg_ne_zero.2 (inv_ne_zero (by positivity))
  refine ⟨(Real.toNNReal |(r ^ Module.finrank ℝ V)⁻¹|) ^ (1 / 2 : ℝ), fun f hf hf2 => ?_⟩
  have h1 : expFourier f = (𝓕 f) ∘ (fun x => r • x) := funext (expFourier_eq f)
  have hc := continuous_fourierIntegral_of_integrable hf
  rw [h1, ← eLpNorm_map_measure hc.aestronglyMeasurable (by fun_prop),
    Measure.map_addHaar_smul _ hr0,
    eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hc.aestronglyMeasurable,
    eLpNorm_fourier_two hf hf2, smul_eq_mul]
  apply le_of_eq
  congr 1
  rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  simp [ENNReal.ofReal]

/-- A bounded function in `L²` lies in `L^Q` for `Q > 2`. -/
theorem eLpNorm_le_of_bounded_of_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : AEStronglyMeasurable F μ) {M : ℝ≥0∞} (hM : ∀ x, ‖F x‖ₑ ≤ M) {Q : ℝ} (hQ : 2 < Q) :
    eLpNorm F (ENNReal.ofReal Q) μ ≤ M ^ (1 - 2 / Q) * eLpNorm F 2 μ ^ (2 / Q) := by
  have hQ0 : 0 < Q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hQ0) ENNReal.ofReal_ne_top hF,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF,
    ENNReal.toReal_ofReal hQ0.le, ← ENNReal.rpow_mul]
  have h2 : (1 / (2 : ℝ≥0∞).toReal * (2 / Q)) = 1 / Q := by
    rw [ENNReal.toReal_ofNat]; field_simp
  have h3 : (1 - 2 / Q) = (Q - 2) * (1 / Q) := by field_simp
  rw [h2, h3, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hb : ∀ x, ‖F x‖ₑ ^ Q ≤ M ^ (Q - 2) * ‖F x‖ₑ ^ (2 : ℝ≥0∞).toReal := fun x => by
    rw [ENNReal.toReal_ofNat]
    calc ‖F x‖ₑ ^ Q = ‖F x‖ₑ ^ ((Q - 2) + 2) := by ring_nf
      _ = ‖F x‖ₑ ^ (Q - 2) * ‖F x‖ₑ ^ (2 : ℝ) :=
          ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)
      _ ≤ _ := by gcongr; exact hM x
  refine (lintegral_mono hb).trans_eq ?_
  exact lintegral_const_mul'' _ (hF.enorm.pow_const _)

/-- `L¹ ∩ L² ⊆ L^a` for `1 ≤ a ≤ 2`. -/
theorem memLp_of_one_of_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (h1 : Integrable F μ) (h2 : MemLp F 2 μ) {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    MemLp F (ENNReal.ofReal a) μ := by
  have ha0 : 0 < a := by linarith
  have h2' : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) h2
    simpa using this
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using ha0)
    ENNReal.ofReal_ne_top h1.1, ENNReal.toReal_ofReal ha0.le]
  have hle : ∀ x, ‖F x‖ₑ ^ a ≤ ‖F x‖ₑ + ‖F x‖ₑ ^ (2 : ℝ) := fun x => by
    rcases le_total ‖F x‖ₑ 1 with h | h
    · refine le_add_right ?_
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge h ha1
    · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_le h ha2)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_add_left' h1.1.enorm]
  exact ENNReal.add_lt_top.2 ⟨h1.2, h2'⟩

section Restricted

variable {A : Set V} {H : ℝ≥0} {f : V → ℂ}

theorem lintegral_enorm_rpow_le_of_le_indicator (hA : MeasurableSet A)
    (hfH : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ≤ (H : ℝ≥0∞) ^ p * volume A := by
  calc ∫⁻ x, ‖f x‖ₑ ^ p ≤ ∫⁻ x, A.indicator (fun _ => (H : ℝ≥0∞) ^ p) x := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.rpow_le_rpow (hfH x) hp.le).trans_eq ?_
        by_cases hx : x ∈ A <;> simp [hx, hp]
    _ = _ := by rw [lintegral_indicator hA]; simp

theorem lintegral_enorm_le_of_le_indicator (hA : MeasurableSet A)
    (hfH : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) :
    ∫⁻ x, ‖f x‖ₑ ≤ (H : ℝ≥0∞) * volume A := by
  simpa using lintegral_enorm_rpow_le_of_le_indicator hA hfH one_pos

theorem eLpNorm_le_of_le_indicator (hA : MeasurableSet A) (hf : AEStronglyMeasurable f)
    (hfH : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ (H : ℝ≥0∞) * volume A ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  calc _ ≤ ((H : ℝ≥0∞) ^ p * volume A) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_enorm_rpow_le_of_le_indicator hA hfH hp) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem integrable_of_le_indicator (hA : MeasurableSet A) (hAf : volume A < ⊤)
    (hf : AEStronglyMeasurable f)
    (hfH : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) : Integrable f :=
  ⟨hf, (lintegral_enorm_le_of_le_indicator hA hfH).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hAf)⟩

variable (V) in
/-- The restricted Hausdorff-Young bound. -/
theorem exists_restricted_expFourier {Q : ℝ} (hQ : 2 < Q) :
    ∃ K : ℝ≥0, ∀ (A : Set V) (H : ℝ≥0) (f : V → ℂ), MeasurableSet A → volume A < ⊤ →
      Measurable f → (∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) →
      eLpNorm (expFourier f) (ENNReal.ofReal Q) volume ≤ K * H * volume A ^ (1 - 1 / Q) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_expFourier_two V
  have hQ0 : 0 < Q := by linarith
  have h2Q : 2 / Q < 1 := by rw [div_lt_one hQ0]; exact hQ
  refine ⟨C ^ (2 / Q), fun A H f hA hAf hf hfH => ?_⟩
  have hfa : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hint := integrable_of_le_indicator hA hAf hfa hfH
  have h2 : eLpNorm f 2 volume ≤ (H : ℝ≥0∞) * volume A ^ (1 / 2 : ℝ) := by
    have := eLpNorm_le_of_le_indicator hA hfa hfH (p := 2) (by norm_num)
    simpa using this
  have hf2 : MemLp f 2 volume := h2.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hAf.ne))
  have hsup : ∀ x, ‖expFourier f x‖ₑ ≤ (H : ℝ≥0∞) * volume A := fun x =>
    (enorm_expFourier_le f x).trans (lintegral_enorm_le_of_le_indicator hA hfH)
  refine (eLpNorm_le_of_bounded_of_two (aestronglyMeasurable_expFourier f) hsup hQ).trans ?_
  have h1 : (0 : ℝ) ≤ 1 - 2 / Q := by linarith
  have h2' : (0 : ℝ) ≤ 2 / Q := by positivity
  calc ((H : ℝ≥0∞) * volume A) ^ (1 - 2 / Q) * eLpNorm (expFourier f) 2 volume ^ (2 / Q)
      ≤ ((H : ℝ≥0∞) * volume A) ^ (1 - 2 / Q) *
          (C * ((H : ℝ≥0∞) * volume A ^ (1 / 2 : ℝ))) ^ (2 / Q) := by
        gcongr
        exact (hC f hint hf2).trans (by gcongr)
    _ = ((C : ℝ≥0∞) ^ (2 / Q)) * ((H : ℝ≥0∞) ^ (1 - 2 / Q) * (H : ℝ≥0∞) ^ (2 / Q)) *
          (volume A ^ (1 - 2 / Q) * volume A ^ (1 / 2 * (2 / Q))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1, ENNReal.mul_rpow_of_nonneg _ _ h2',
          ENNReal.mul_rpow_of_nonneg _ _ h2', ← ENNReal.rpow_mul]
        ring
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h1 h2',
          ← ENNReal.rpow_add_of_nonneg _ _ h1 (by positivity),
          ENNReal.coe_rpow_of_nonneg _ h2']
        congr 2
        · rw [show 1 - 2 / Q + 2 / Q = 1 by ring, ENNReal.rpow_one]
        · ring

end Restricted

/-- Countable subadditivity of the Fourier integral under a partition of the domain. -/
theorem enorm_expFourier_le_tsum {f : V → ℂ} (hf : Integrable f) {B : ℤ → Set V}
    (hB : ∀ k, MeasurableSet (B k)) (hd : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ᵐ x ∂(volume : Measure V), f x ≠ 0 → x ∈ ⋃ k, B k) (x : V) :
    ‖expFourier f x‖ₑ ≤ ∑' k, ‖expFourier ((B k).indicator f) x‖ₑ := by
  set h : V → ℂ := fun ξ => cexp (I * (⟪x, ξ⟫ : ℝ)) * f ξ with hh
  have hhi : Integrable h := by
    refine hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => (norm_cexp_I_mul_real _).le)
  have h1 : expFourier f x = ∫ ξ in ⋃ k, B k, h ξ := by
    rw [← integral_indicator (MeasurableSet.iUnion hB)]
    refine integral_congr_ae ?_
    filter_upwards [hcov] with ξ hξ
    by_cases hm : ξ ∈ ⋃ k, B k
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      have : f ξ = 0 := by by_contra h0; exact hm (hξ h0)
      simp [this]
  have h2 : ∀ k, expFourier ((B k).indicator f) x = ∫ ξ in B k, h ξ := fun k => by
    rw [← integral_indicator (hB k)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hm : ξ ∈ B k <;> simp [hm, hh]
  simp_rw [h1, h2]
  rw [integral_iUnion hB hd hhi.integrableOn]
  exact enorm_tsum_le_tsum_enorm

end Fourier

theorem hausdorff_young (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Q : ℝ} (hQ : 2 < Q) :
    ∃ C : ℝ≥0, ∀ f : V → ℂ, Integrable f → MemLp f 2 →
      eLpNorm (fun x : V => ∫ ξ, cexp (I * (⟪x, ξ⟫ : ℝ)) * f ξ) (ENNReal.ofReal Q) volume
        ≤ C * eLpNorm f (ENNReal.ofReal (Q / (Q - 1))) volume := by
  set Q₀ : ℝ := (Q + 2) / 2 with hQ₀
  set Q₁ : ℝ := Q + 1 with hQ₁
  set a : ℝ := Q / (Q - 1) with ha
  have hQ0 : 0 < Q := by linarith
  have h20 : 2 < Q₀ := by rw [hQ₀]; linarith
  have h0Q : Q₀ < Q := by rw [hQ₀]; linarith
  have hQ1 : Q < Q₁ := by rw [hQ₁]; linarith
  have h1a : ∀ q : ℝ, 2 < q → 1 ≤ q / (q - 1) := fun q hq => by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hinv : ∀ q : ℝ, 2 < q → 1 / (q / (q - 1)) = 1 - 1 / q := fun q hq => by
    have : q ≠ 0 := by linarith
    have : q - 1 ≠ 0 := by linarith
    field_simp
  have ha2 : a ≤ 2 := by rw [ha, div_le_iff₀ (by linarith)]; linarith
  have ha1 : 1 ≤ a := h1a Q hQ
  have haQ : a ≤ Q := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_restricted_expFourier V h20
  obtain ⟨K₁, hK₁⟩ := exists_restricted_expFourier V (h20.trans (h0Q.trans hQ1))
  obtain ⟨C, hC⟩ := lorentz_of_restricted (α := V) (β := V) (μ := volume) (ν := volume)
    (a₀ := Q₀ / (Q₀ - 1)) (a := a) (a₁ := Q₁ / (Q₁ - 1)) (q₀ := Q₀) (q := Q) (q₁ := Q₁) (γ := 1)
    (h1a _ h20) ha1 (h1a _ (by linarith)) (by linarith) h0Q hQ1 one_ne_zero
    (by rw [hinv _ h20, ha, hinv _ hQ]; ring) (by rw [hinv _ (by linarith), ha, hinv _ hQ]; ring)
    (u := ENNReal.ofReal a) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha1)
    (max K₀ K₁)
  obtain ⟨C', hC'⟩ := eLorentzNorm_mono_index (α := V) (μ := volume) hQ0
    (u := ENNReal.ofReal a) (w := ENNReal.ofReal Q)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha1)
    (ENNReal.ofReal_le_ofReal haQ)
  refine ⟨C' * C, fun f hf hf2 => ?_⟩
  -- pass to a measurable representative
  obtain ⟨g, hgm, hfg⟩ := hf.1
  have hTe : expFourier f = expFourier g := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hfg] with ξ hξ
    rw [hξ]
  have hg : Integrable g := hf.congr hfg
  have hg2 : MemLp g 2 := hf2.ae_eq hfg
  have hgam : MemLp g (ENNReal.ofReal a) := memLp_of_one_of_two hg hg2 ha1 ha2
  have hself : eLorentzNorm g a (ENNReal.ofReal a) volume = eLpNorm g (ENNReal.ofReal a) volume :=
    eLorentzNorm_self hgam.aestronglyMeasurable ha1
  have key := hC expFourier g hgm.measurable (by rw [hself]; exact hgam)
    aestronglyMeasurable_expFourier (fun A H h hA hAf hh hhH => ?_)
    (fun B hB hd hcov => Eventually.of_forall (enorm_expFourier_le_tsum hg hB hd hcov))
  · change eLpNorm (expFourier f) _ _ ≤ _
    rw [hTe, eLpNorm_congr_ae hfg, ← hself,
      ← eLorentzNorm_self (aestronglyMeasurable_expFourier g) (by linarith : 1 ≤ Q)]
    refine (hC' _).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
  · rw [hinv _ h20, hinv _ (by linarith)]
    constructor
    · refine (hK₀ A H h hA hAf hh hhH).trans ?_
      gcongr
      exact le_max_left _ _
    · refine (hK₁ A H h hA hAf hh hhH).trans ?_
      gcongr
      exact le_max_right _ _

end ReverseSquareKnapp
