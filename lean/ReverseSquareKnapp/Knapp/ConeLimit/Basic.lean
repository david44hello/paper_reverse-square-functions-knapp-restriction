-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # The extension integral of the cone: continuity, linearity, limits, and radial shells -/

@[expose] public section

namespace ReverseSquareKnapp.ConeLimit

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {n : ℕ} {S : Set (Space n)}

/-! ### The shells -/

theorem measurableSet_coneShell (R : ℕ) : MeasurableSet (coneShell R : Set (ℝ × Space n)) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)

theorem coneShell_mono : Monotone fun R : ℕ => (coneShell R : Set (ℝ × Space n)) := by
  intro R R' hR y hy
  have h : (R : ℝ) ≤ R' := by exact_mod_cast hR
  exact ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) (by linarith)) hy.1,
    lt_of_lt_of_le hy.2 (by linarith)⟩

theorem exists_mem_coneShell {y : ℝ × Space n} (hy : 0 < y.1) : ∃ R : ℕ, y ∈ coneShell R := by
  obtain ⟨R₁, h₁⟩ := exists_nat_gt y.1
  obtain ⟨R₂, h₂⟩ := exists_nat_gt y.1⁻¹
  have h₁' : (R₁ : ℝ) ≤ (max R₁ R₂ : ℕ) := by exact_mod_cast le_max_left _ _
  have h₂' : (R₂ : ℝ) ≤ (max R₁ R₂ : ℕ) := by exact_mod_cast le_max_right _ _
  exact ⟨max R₁ R₂, inv_lt_of_inv_lt₀ hy (by linarith), by linarith⟩

theorem eventually_mem_coneShell {y : ℝ × Space n} (hy : 0 < y.1) :
    ∀ᶠ R : ℕ in atTop, y ∈ coneShell R := by
  obtain ⟨R, hR⟩ := exists_mem_coneShell hy
  exact eventually_atTop.2 ⟨R, fun R' h => coneShell_mono h hR⟩

theorem ae_fst_pos : ∀ᵐ y ∂(coneMeasure S), 0 < y.1 := by
  have h : ∀ᵐ r ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun r => ENNReal.ofReal (r ^ (n - 2))), 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (self_mem_ae_restrict measurableSet_Ioi)
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem measure_coneShell_lt_top (hfin : areaMeasure S univ < ⊤) (R : ℕ) :
    coneMeasure S (coneShell R) < ⊤ := by
  have : IsFiniteMeasure (areaMeasure S) := ⟨hfin⟩
  have h : (coneShell R : Set (ℝ × Space n)) = Ioo (((R : ℝ) + 1)⁻¹) ((R : ℝ) + 1) ×ˢ univ := by
    ext y
    simp [coneShell]
  rw [h, coneMeasure, Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ hfin
  rw [withDensity_apply _ measurableSet_Ioo]
  have hb : ∀ r ∈ Ioo (((R : ℝ) + 1)⁻¹) ((R : ℝ) + 1),
      ENNReal.ofReal (r ^ (n - 2)) ≤ ENNReal.ofReal (((R : ℝ) + 1) ^ (n - 2)) := fun r hr => by
    have h0 : 0 < r := lt_trans (by positivity) hr.1
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0.le hr.2.le _)
  refine (setLIntegral_mono measurable_const hb).trans_lt ?_
  rw [setLIntegral_const]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact (Measure.restrict_apply_le _ _).trans_lt (by simp)

/-! ### The extension integral -/

/-- The kernel of the extension integral. -/
noncomputable def kernel (z : Space n × ℝ) (y : ℝ × Space n) : ℂ :=
  cexp (I * (y.1 * (⟪z.1, y.2⟫ + z.2) : ℝ))

theorem norm_kernel (z : Space n × ℝ) (y : ℝ × Space n) : ‖kernel z y‖ = 1 := by
  rw [kernel, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_kernel_right (z : Space n × ℝ) : Continuous (kernel z) := by
  unfold kernel
  fun_prop

theorem continuous_kernel_left (y : ℝ × Space n) :
    Continuous fun z : Space n × ℝ => kernel z y := by
  unfold kernel
  fun_prop

theorem coneExtension_eq (g : ℝ × Space n → ℂ) (z : Space n × ℝ) :
    coneExtension S g z = ∫ y, kernel z y * g y ∂(coneMeasure S) := rfl

theorem norm_kernel_mul (g : ℝ × Space n → ℂ) (z : Space n × ℝ) (y : ℝ × Space n) :
    ‖kernel z y * g y‖ = ‖g y‖ := by
  rw [norm_mul, norm_kernel, one_mul]

theorem integrable_kernel_mul {g : ℝ × Space n → ℂ} (hg : Integrable g (coneMeasure S))
    (z : Space n × ℝ) : Integrable (fun y => kernel z y * g y) (coneMeasure S) :=
  hg.bdd_mul (c := 1) (continuous_kernel_right z).aestronglyMeasurable
    (ae_of_all _ fun y => (norm_kernel z y).le)

theorem integrable_of_kernel_mul {g : ℝ × Space n → ℂ} {z : Space n × ℝ}
    (hg : Integrable (fun y => kernel z y * g y) (coneMeasure S)) :
    Integrable g (coneMeasure S) := by
  have h : g = fun y => (starRingEnd ℂ) (kernel z y) * (kernel z y * g y) := by
    ext y
    rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_kernel]
    simp
  rw [h]
  refine hg.bdd_mul (c := 1) ?_ (ae_of_all _ fun y => ?_)
  · exact (Complex.continuous_conj.comp (continuous_kernel_right z)).aestronglyMeasurable
  · rw [RCLike.norm_conj, norm_kernel]

theorem coneExtension_of_not_integrable {g : ℝ × Space n → ℂ}
    (hg : ¬ Integrable g (coneMeasure S)) : coneExtension S g = 0 := by
  ext z
  rw [coneExtension_eq]
  exact integral_undef fun h => hg (integrable_of_kernel_mul h)

theorem continuous_coneExtension {g : ℝ × Space n → ℂ} (hg : Integrable g (coneMeasure S)) :
    Continuous (coneExtension S g) := by
  have h : coneExtension S g = fun z => ∫ y, kernel z y * g y ∂(coneMeasure S) := rfl
  rw [h]
  refine continuous_of_dominated (bound := fun y => ‖g y‖)
    (fun z => (integrable_kernel_mul hg z).aestronglyMeasurable)
    (fun z => ae_of_all _ fun y => (norm_kernel_mul g z y).le) hg.norm (ae_of_all _ fun y => ?_)
  exact (continuous_kernel_left y).mul continuous_const

theorem aestronglyMeasurable_coneExtension (g : ℝ × Space n → ℂ) :
    AEStronglyMeasurable (coneExtension S g) volume := by
  by_cases hg : Integrable g (coneMeasure S)
  · exact (continuous_coneExtension hg).aestronglyMeasurable
  · rw [coneExtension_of_not_integrable hg]
    exact aestronglyMeasurable_zero

theorem coneExtension_congr {f g : ℝ × Space n → ℂ} (h : f =ᵐ[coneMeasure S] g) :
    coneExtension S f = coneExtension S g := by
  ext z
  rw [coneExtension_eq, coneExtension_eq]
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

theorem coneExtension_add {f g : ℝ × Space n → ℂ} (hf : Integrable f (coneMeasure S))
    (hg : Integrable g (coneMeasure S)) :
    coneExtension S (f + g) = coneExtension S f + coneExtension S g := by
  ext z
  rw [Pi.add_apply, coneExtension_eq, coneExtension_eq, coneExtension_eq,
    ← integral_add (integrable_kernel_mul hf z) (integrable_kernel_mul hg z)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.add_apply, mul_add])

theorem coneExtension_sub {f g : ℝ × Space n → ℂ} (hf : Integrable f (coneMeasure S))
    (hg : Integrable g (coneMeasure S)) :
    coneExtension S (f - g) = coneExtension S f - coneExtension S g := by
  ext z
  rw [Pi.sub_apply, coneExtension_eq, coneExtension_eq, coneExtension_eq,
    ← integral_sub (integrable_kernel_mul hf z) (integrable_kernel_mul hg z)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.sub_apply, mul_sub])

/-- Dominated convergence for the extension integral. -/
theorem tendsto_coneExtension {f : ℕ → ℝ × Space n → ℂ} {g : ℝ × Space n → ℂ}
    (hg : Integrable g (coneMeasure S)) (hf : ∀ k, AEStronglyMeasurable (f k) (coneMeasure S))
    (hle : ∀ k y, ‖f k y‖ ≤ ‖g y‖)
    (hlim : ∀ᵐ y ∂(coneMeasure S), Tendsto (fun k => f k y) atTop (𝓝 (g y))) (z : Space n × ℝ) :
    Tendsto (fun k => coneExtension S (f k) z) atTop (𝓝 (coneExtension S g z)) := by
  simp only [coneExtension_eq]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
    (fun k => (continuous_kernel_right z).aestronglyMeasurable.mul (hf k)) hg.norm
    (fun k => ae_of_all _ fun y => ?_) (hlim.mono fun y hy => hy.const_mul _)
  rw [norm_kernel_mul]
  exact hle k y

/-- For integrable data the truncated extension integrals converge everywhere. -/
theorem tendsto_coneExtension_shell {g : ℝ × Space n → ℂ}
    (hg : Integrable g (coneMeasure S)) (z : Space n × ℝ) :
    Tendsto (fun R : ℕ => coneExtension S ((coneShell R).indicator g) z) atTop
      (𝓝 (coneExtension S g z)) := by
  refine tendsto_coneExtension hg
    (fun R => hg.aestronglyMeasurable.indicator (measurableSet_coneShell R))
    (fun R y => norm_indicator_le_norm_self _ _) ?_ z
  filter_upwards [ae_fst_pos] with y hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_coneShell hy] with R hR
  rw [indicator_of_mem hR]

/-- For integrable data the extension defined by truncation is the extension integral. -/
theorem coneExtension_ae_eq {g : ℝ × Space n → ℂ} {G : Space n × ℝ → ℂ}
    (hG : IsConeExtension S g G) (hg : Integrable g (coneMeasure S)) :
    coneExtension S g =ᵐ[volume] G := by
  obtain ⟨ns, hns, hlim⟩ := hG.2.2.exists_seq_tendsto_ae
  filter_upwards [hlim] with z hz
  exact tendsto_nhds_unique ((tendsto_coneExtension_shell hg z).comp hns.tendsto_atTop) hz

/-- Countable subadditivity over a disjoint decomposition of integrable data. -/
theorem enorm_coneExtension_le_tsum {g : ℝ × Space n → ℂ} (hg : Integrable g (coneMeasure S))
    {B : ℤ → Set (ℝ × Space n)} (hB : ∀ k, MeasurableSet (B k))
    (hd : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ᵐ y ∂(coneMeasure S), g y ≠ 0 → y ∈ ⋃ k, B k) (z : Space n × ℝ) :
    ‖coneExtension S g z‖ₑ ≤ ∑' k, ‖coneExtension S ((B k).indicator g) z‖ₑ := by
  have hint := integrable_kernel_mul hg z
  have h1 : HasSum (fun k => ∫ y in B k, kernel z y * g y ∂(coneMeasure S))
      (∫ y in ⋃ k, B k, kernel z y * g y ∂(coneMeasure S)) :=
    hasSum_integral_iUnion hB hd hint.integrableOn
  have h2 : ∫ y in ⋃ k, B k, kernel z y * g y ∂(coneMeasure S) = coneExtension S g z := by
    rw [coneExtension_eq]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (hcov.mono fun y hy hyB => ?_)
    have : g y = 0 := by
      by_contra h
      exact hyB (hy h)
    rw [this, mul_zero]
  have h3 : ∀ k, ∫ y in B k, kernel z y * g y ∂(coneMeasure S) =
      coneExtension S ((B k).indicator g) z := fun k => by
    rw [coneExtension_eq, ← integral_indicator (hB k)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ B k <;> simp [hy]
  rw [h2] at h1
  simp only [h3] at h1
  rw [← h1.tsum_eq]
  exact enorm_tsum_le_tsum_enorm

end ReverseSquareKnapp.ConeLimit
