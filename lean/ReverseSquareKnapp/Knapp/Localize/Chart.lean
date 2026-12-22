-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Localize.Linear

/-! # Restricted bounds in one graph chart, and gluing over a compact patch -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-! ### The chart -/

section Chart

variable {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))

/-- The tangential coordinate of a point in the frame `O` at `ξ₀`. -/
noncomputable def graphParam (ξ : Space (d + 1)) : Space d := (WithLp.ofLp (O (ξ - ξ₀))).1

theorem graphParam_graphPoint (ψ : Space d → ℝ) (v : Space d) :
    graphParam O ξ₀ (graphPoint O ξ₀ ψ v) = v := by
  simp [graphParam, graphPoint]

theorem continuous_graphParam : Continuous (graphParam O ξ₀) := by
  unfold graphParam
  exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 (Space d) ℝ).comp
    (O.continuous.comp (continuous_id.sub continuous_const)))

theorem inner_graphPoint (ψ : Space d → ℝ) (x : Space (d + 1)) (v : Space d) :
    ⟪x, graphPoint O ξ₀ ψ v⟫ =
      ⟪x, ξ₀⟫ + (⟪(WithLp.ofLp (O x)).1, v⟫ + (WithLp.ofLp (O x)).2 * ψ v) := by
  have h : ⟪x, O.symm (WithLp.toLp 2 (v, ψ v))⟫ = ⟪O x, WithLp.toLp 2 (v, ψ v)⟫ := by
    rw [← O.inner_map_map, O.apply_symm_apply]
  rw [graphPoint, inner_add_right, h, WithLp.prod_inner_apply]
  simp [mul_comm]

theorem measurableEmbedding_graphPoint {ψ : Space d → ℝ} (hψ : Measurable ψ) :
    MeasurableEmbedding (graphPoint O ξ₀ ψ) := by
  refine Measurable.measurableEmbedding ?_ (Function.LeftInverse.injective
    (graphParam_graphPoint O ξ₀ ψ))
  unfold graphPoint
  exact measurable_const.add (O.symm.continuous.measurable.comp
    ((WithLp.prod_continuous_toLp 2 (Space d) ℝ).measurable.comp (measurable_id.prodMk hψ)))

theorem measurePreserving_frame :
    MeasurePreserving (fun x : Space (d + 1) => WithLp.ofLp (O x)) volume volume :=
  (WithLp.volume_preserving_ofLp (Space d) ℝ).comp O.measurePreserving

theorem eLpNorm_comp_frame (F : Space d × ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x : Space (d + 1) => F (WithLp.ofLp (O x))) p volume = eLpNorm F p volume := by
  have he : MeasurableEmbedding (fun x : Space (d + 1) => WithLp.ofLp (O x)) :=
    (MeasurableEquiv.toLp 2 (Space d × ℝ)).symm.measurableEmbedding.comp
      O.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have := he.eLpNorm_map_measure (g := F) (p := p) (μ := volume)
  rw [(measurePreserving_frame O).map_eq] at this
  exact this.symm

end Chart

/-! ### Densities -/

/-- A measure dominated by a multiple of a σ-finite measure has a bounded density. -/
theorem exists_bounded_density {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [SigmaFinite ν]
    [IsFiniteMeasure μ] {L : ℝ≥0} (h : μ ≤ (L : ℝ≥0∞) • ν) :
    ∃ ρ : α → ℝ≥0, Measurable ρ ∧ (∀ v, ρ v ≤ L) ∧ μ = ν.withDensity fun v => (ρ v : ℝ≥0∞) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h
  have hle : μ.rnDeriv ν ≤ᵐ[ν] fun _ => (L : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ => ?_
    refine (Measure.setLIntegral_rnDeriv_le s).trans ((h s).trans ?_)
    simp
  refine ⟨fun v => (min (μ.rnDeriv ν v) L).toNNReal,
    ((μ.measurable_rnDeriv ν).min measurable_const).ennreal_toNNReal, fun v => ?_, ?_⟩
  · exact ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)
  · nth_rw 1 [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae (hle.mono fun v hv => ?_)
    simp only
    rw [min_eq_left hv, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hv)]

/-! ### Extension operators with bounded data -/

theorem integrable_of_le_indicator_localize {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : Set α} {g : α → ℂ} (hg : Measurable g)
    (hgA : ∀ ξ, ‖g ξ‖ ≤ A.indicator (fun _ => (1 : ℝ)) ξ) : Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun ξ => (hgA ξ).trans (indicator_le_self' (fun _ _ => zero_le_one) ξ))

theorem norm_cexp_I_mul_ofReal (s : ℝ) : ‖cexp (I * (s : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem aestronglyMeasurable_wave_mul {n : ℕ} {μ : Measure (Space n)} {g : Space n → ℂ}
    (hg : AEStronglyMeasurable g μ) (x : Space n) :
    AEStronglyMeasurable (fun ξ => cexp (I * (⟪x, ξ⟫ : ℝ)) * g ξ) μ := by
  refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) hg
  fun_prop

theorem integrable_wave_mul {n : ℕ} {μ : Measure (Space n)} {g : Space n → ℂ}
    (hg : Integrable g μ) (x : Space n) :
    Integrable (fun ξ => cexp (I * (⟪x, ξ⟫ : ℝ)) * g ξ) μ := by
  refine hg.norm.mono' (aestronglyMeasurable_wave_mul hg.aestronglyMeasurable x)
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul]

theorem continuous_extension_localize {n : ℕ} {S : Set (Space n)} {g : Space n → ℂ}
    (hg : Integrable g (areaMeasure S)) : Continuous (extension S g) := by
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖)
    (fun x => aestronglyMeasurable_wave_mul hg.aestronglyMeasurable x)
    (fun x => ae_of_all _ fun ξ => ?_) hg.norm (ae_of_all _ fun ξ => by fun_prop)
  rw [norm_mul, norm_cexp_I_mul_ofReal, one_mul]

theorem extension_add {n : ℕ} {S : Set (Space n)} {g₁ g₂ : Space n → ℂ}
    (h₁ : Integrable g₁ (areaMeasure S)) (h₂ : Integrable g₂ (areaMeasure S)) :
    extension S (g₁ + g₂) = extension S g₁ + extension S g₂ := by
  funext x
  simp only [extension, Pi.add_apply, mul_add]
  exact integral_add (integrable_wave_mul h₁ x) (integrable_wave_mul h₂ x)

/-! ### The bound in one chart -/

/-- The restricted bound for data carried by the set `t`. -/
def RestrictedOn {n : ℕ} (S t : Set (Space n)) (q a : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (A : Set (Space n)) (g : Space n → ℂ), MeasurableSet A → A ⊆ t → Measurable g →
    (∀ ξ, ‖g ξ‖ ≤ A.indicator (fun _ => (1 : ℝ)) ξ) →
    eLpNorm (extension S g) (ENNReal.ofReal q) volume ≤ C * areaMeasure S A ^ (1 / a)

/-- The area measure in a chart is a bounded density times Lebesgue measure. -/
theorem exists_chart_density {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) {ψ' : Space d → ℝ} (hψ' : Measurable ψ') {η : ℝ} {L : ℝ≥0}
    (hL : ∀ A : Set (Space d), A ⊆ Metric.closedBall 0 η →
      μHE[d] (graphPoint O ξ₀ ψ' '' A) ≤ L * volume A) (S : Set (Space (d + 1))) :
    ∃ ρ : Space d → ℝ≥0, Measurable ρ ∧ (∀ v, ρ v ≤ L) ∧
      ∀ F : Space (d + 1) → ℂ, (∀ ξ, ξ ∉ graphPoint O ξ₀ ψ' '' Metric.closedBall 0 η → F ξ = 0) →
        ∫ ξ, F ξ ∂(areaMeasure S) = ∫ v, (ρ v : ℂ) * F (graphPoint O ξ₀ ψ' v) := by
  set G := graphPoint O ξ₀ ψ' with hG
  have hemb : MeasurableEmbedding G := measurableEmbedding_graphPoint O ξ₀ hψ'
  set K : Set (Space d) := Metric.closedBall 0 η with hK
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  set lam : Measure (Space d) := (Measure.comap G (areaMeasure S)).restrict K with hlam
  have hle : lam ≤ (L : ℝ≥0∞) • volume.restrict K := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [hlam, Measure.restrict_apply hE, hemb.comap_apply, Measure.smul_apply,
      Measure.restrict_apply hE, smul_eq_mul]
    exact (Measure.restrict_apply_le _ _).trans (hL _ inter_subset_right)
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have : IsFiniteMeasure ((L : ℝ≥0∞) • volume.restrict K) := by
    change IsFiniteMeasure (L • volume.restrict K)
    infer_instance
  have : IsFiniteMeasure lam := isFiniteMeasure_of_le _ hle
  have hle' : lam ≤ (L : ℝ≥0∞) • volume :=
    hle.trans (Measure.le_iff.mpr fun E _ => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_apply_le _ _) _)
  obtain ⟨ρ, hρm, hρL, hρ⟩ := exists_bounded_density hle'
  refine ⟨ρ, hρm, hρL, fun F hF => ?_⟩
  have h1 : ∫ ξ, F ξ ∂(areaMeasure S) = ∫ ξ in range G, F ξ ∂(areaMeasure S) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ =>
      hF ξ fun h => hξ (image_subset_range _ _ h)).symm
  have h2 : ∫ v, F (G v) ∂(Measure.comap G (areaMeasure S)) =
      ∫ v in K, F (G v) ∂(Measure.comap G (areaMeasure S)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hF _ fun h => by
      obtain ⟨w, hw, hwv⟩ := h
      exact hv (hemb.injective hwv ▸ hw)).symm
  rw [h1, ← hemb.map_comap, hemb.integral_map, h2, ← hlam, hρ,
    integral_withDensity_eq_integral_smul hρm]
  rfl

theorem restrictedOn_chart {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) {ψ : Space d → ℝ} {δ η q a : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) (hη : 0 < η) (hηδ : η < δ) (ha : 1 ≤ a)
    (h : GraphRestrictedOn ψ η q a) {S t : Set (Space (d + 1))}
    (hfin : IsFiniteMeasure (areaMeasure S)) (htS : t ⊆ S)
    (ht : t ⊆ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η) : RestrictedOn S t q a := by
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ₀ hψ hη hηδ
  obtain ⟨C, hC⟩ := h
  have ha' : 0 ≤ 1 / a := by positivity
  set K : Set (Space d) := Metric.closedBall 0 η with hK
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  classical
  set ψ' : Space d → ℝ := K.piecewise ψ 0 with hψ'
  have hψ'm : Measurable ψ' :=
    (hψ.continuousOn.mono (Metric.closedBall_subset_ball hηδ)).measurable_piecewise
      continuousOn_const hKm
  have hψ'K : ∀ v ∈ K, ψ' v = ψ v := fun v hv => piecewise_eq_of_mem _ _ _ hv
  have hG : ∀ v ∈ K, graphPoint O ξ₀ ψ' v = graphPoint O ξ₀ ψ v := fun v hv => by
    rw [graphPoint, graphPoint, hψ'K v hv]
  have himg : ∀ B ⊆ K, graphPoint O ξ₀ ψ' '' B = graphPoint O ξ₀ ψ '' B := fun B hB =>
    image_congr fun v hv => hG v (hB hv)
  obtain ⟨ρ, hρm, hρL, hρ⟩ := exists_chart_density O ξ₀ hψ'm (η := η) (L := L)
    (fun B hB => by rw [himg B hB]; exact (hL B hB).2) S
  refine ⟨(L + 1) * C, fun A g hAm hA hgm hg => ?_⟩
  set B : Set (Space d) := graphPoint O ξ₀ ψ' ⁻¹' A with hB
  have hemb := measurableEmbedding_graphPoint O ξ₀ hψ'm
  have hBm : MeasurableSet B := hemb.measurable hAm
  have hBK : B ⊆ K := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := ht (hA hv)
    have := congrArg (graphParam O ξ₀) hwv
    rw [graphParam_graphPoint, graphParam_graphPoint] at this
    exact this ▸ hw
  have hBA : graphPoint O ξ₀ ψ '' B = A := by
    rw [← himg B hBK]
    refine image_preimage_eq_of_subset fun ξ hξ => ?_
    obtain ⟨w, hw, hwv⟩ := ht (hA hξ)
    exact ⟨w, (hG w hw).trans hwv⟩
  have hvol : volume B ≤ areaMeasure S A := by
    refine (hL B hBK).1.trans ?_
    rw [hBA, areaMeasure, Measure.restrict_apply hAm, inter_eq_left.mpr (hA.trans htS)]
    exact le_rfl
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  set g₁ : Space d → ℂ := fun v => ((ρ v / ((L : ℝ) + 1) : ℝ) : ℂ) * g (graphPoint O ξ₀ ψ' v)
    with hg₁
  have hg₁m : Measurable g₁ :=
    (Complex.measurable_ofReal.comp (hρm.coe_nnreal_real.div_const _)).mul
      (hgm.comp hemb.measurable)
  have hg₁B : ∀ v, ‖g₁ v‖ ≤ B.indicator (fun _ => (1 : ℝ)) v := by
    intro v
    have h1 := hg (graphPoint O ξ₀ ψ' v)
    have h2 : ρ v / ((L : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hL1]
      have : (ρ v : ℝ) ≤ L := NNReal.coe_le_coe.mpr (hρL v)
      linarith
    have h3 : 0 ≤ ρ v / ((L : ℝ) + 1) := by positivity
    rw [hg₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1
  have hgoff : ∀ ξ, ξ ∉ A → g ξ = 0 := fun ξ hξ => by
    have := hg ξ
    rw [indicator_of_notMem hξ] at this
    exact norm_le_zero_iff.mp this
  have hext : ∀ x, extension S g x = cexp (I * (⟪x, ξ₀⟫ : ℝ)) *
      ((((L : ℝ) + 1 : ℝ) : ℂ) * graphExtension ψ K g₁ (WithLp.ofLp (O x))) := by
    intro x
    rw [extension, hρ _ fun ξ hξ => ?_, graphExtension_eq_integral ψ hBK hg₁B,
      ← integral_const_mul, ← integral_const_mul]
    · refine integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases hv : v ∈ B
      · simp only [hg₁]
        rw [inner_graphPoint, hψ'K v (hBK hv)]
        have hne : (((L : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL1.ne'
        rw [Complex.ofReal_add ⟪x, ξ₀⟫, mul_add I, Complex.exp_add, Complex.ofReal_div]
        field_simp
      · simp only [hg₁]
        rw [hgoff _ hv]
        simp
    · rw [hgoff ξ fun h => hξ ?_, mul_zero]
      rw [← hBA, ← himg B hBK] at h
      exact image_mono hBK h
  have hint : Integrable g (areaMeasure S) := integrable_of_le_indicator_localize hgm hg
  have hbd := hC B g₁ hBm hBK hg₁m hg₁B
  calc eLpNorm (extension S g) (ENNReal.ofReal q) volume
      ≤ eLpNorm ((((L : ℝ) + 1 : ℝ) : ℂ) • fun x : Space (d + 1) =>
          graphExtension ψ K g₁ (WithLp.ofLp (O x))) (ENNReal.ofReal q) volume := by
        refine eLpNorm_mono (continuous_extension_localize hint).aestronglyMeasurable fun x => ?_
        rw [hext, norm_mul, norm_cexp_I_mul_ofReal, one_mul, Pi.smul_apply, smul_eq_mul]
    _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (graphExtension ψ K g₁) (ENNReal.ofReal q) volume := by
        rw [eLpNorm_const_smul, eLpNorm_comp_frame]
        congr 1
        rw [enorm_eq_nnnorm]
        congr 1
        ext
        rw [coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hL1.le]
        simp
    _ ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) * (C * areaMeasure S A ^ (1 / a)) :=
        mul_le_mul_right (hbd.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hvol ha') _)) _
    _ = _ := by push_cast; ring

/-! ### Gluing -/

theorem norm_indicator_le {α : Type*} {A t : Set α} {g : α → ℂ}
    (hg : ∀ ξ, ‖g ξ‖ ≤ A.indicator (fun _ => (1 : ℝ)) ξ) (ξ : α) :
    ‖t.indicator g ξ‖ ≤ (A ∩ t).indicator (fun _ => (1 : ℝ)) ξ := by
  by_cases h : ξ ∈ t
  · rw [indicator_of_mem h]
    refine (hg ξ).trans (le_of_eq ?_)
    by_cases h' : ξ ∈ A
    · rw [indicator_of_mem h', indicator_of_mem (mem_inter h' h)]
    · rw [indicator_of_notMem h', indicator_of_notMem fun h'' => h' h''.1]
  · rw [indicator_of_notMem h, norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) ξ

theorem RestrictedOn.union {n : ℕ} {S s t : Set (Space n)} {q a : ℝ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hfin : IsFiniteMeasure (areaMeasure S)) (hs : MeasurableSet s)
    (h₁ : RestrictedOn S s q a) (h₂ : RestrictedOn S t q a) : RestrictedOn S (s ∪ t) q a := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  have ha' : 0 ≤ 1 / a := by positivity
  refine ⟨C₁ + C₂, fun A g hAm hA hgm hg => ?_⟩
  have hb₁ := hC₁ (A ∩ s) (s.indicator g) (hAm.inter hs) inter_subset_right
    (hgm.indicator hs) (norm_indicator_le hg)
  have hb₂ := hC₂ (A ∩ sᶜ) (sᶜ.indicator g) (hAm.inter hs.compl)
    (fun ξ hξ => (hA hξ.1).resolve_left hξ.2) (hgm.indicator hs.compl) (norm_indicator_le hg)
  have hsum : extension S g = extension S (s.indicator g) + extension S (sᶜ.indicator g) := by
    rw [← extension_add (integrable_of_le_indicator_localize (hgm.indicator hs) (norm_indicator_le hg))
      (integrable_of_le_indicator_localize (hgm.indicator hs.compl) (norm_indicator_le hg)),
      indicator_self_add_compl]
  rw [hsum, ENNReal.coe_add, add_mul]
  refine (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hq)).trans (add_le_add ?_ ?_)
  · exact hb₁.trans (mul_le_mul_right
      (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) ha') _)
  · exact hb₂.trans (mul_le_mul_right
      (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) ha') _)

theorem RestrictedOn.mono {n : ℕ} {S s t : Set (Space n)} {q a : ℝ} (hst : s ⊆ t)
    (h : RestrictedOn S t q a) : RestrictedOn S s q a := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun A g hAm hA => hC A g hAm (hA.trans hst)⟩

theorem restrictedOn_empty {n : ℕ} (S : Set (Space n)) (q a : ℝ) : RestrictedOn S ∅ q a := by
  refine ⟨0, fun A g _ hA _ hg => ?_⟩
  have hg0 : g = 0 := by
    funext ξ
    have := hg ξ
    rw [indicator_of_notMem fun h => hA h] at this
    exact norm_le_zero_iff.mp this
  have : extension S g = 0 := by
    funext x
    simp [extension, hg0]
  rw [this, eLpNorm_zero]
  exact zero_le

/-- Data off the patch do not matter. -/
theorem RestrictedOn.patchRestricted {n : ℕ} {S : Set (Space n)} {q a : ℝ} (hS : MeasurableSet S)
    (ha : 1 ≤ a) (h : RestrictedOn S S q a) : PatchRestricted S q a := by
  obtain ⟨C, hC⟩ := h
  have ha' : 0 ≤ 1 / a := by positivity
  refine ⟨C, fun A g hAm hgm hg => ?_⟩
  have h1 : extension S g = extension S (S.indicator g) := by
    funext x
    refine setIntegral_congr_fun hS fun ξ hξ => ?_
    simp only [indicator_of_mem hξ]
  rw [h1]
  exact (hC (A ∩ S) _ (hAm.inter hS) inter_subset_right (hgm.indicator hS)
    (norm_indicator_le hg)).trans (mul_le_mul_right
      (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) ha') _)

/-- Near each of its points a compact elliptic patch satisfies the restricted bound. -/
theorem exists_nhds_restrictedOn {d : ℕ} {M S : Set (Space (d + 1))} (hS : IsEllipticPatch M S)
    {q a : ℝ} (ha : 1 ≤ a) (h : GraphRestricted d q a) (hfin : IsFiniteMeasure (areaMeasure S))
    {ξ₀ : Space (d + 1)} (hξ₀ : ξ₀ ∈ S) :
    ∃ t ∈ 𝓝[S] ξ₀, MeasurableSet t ∧ RestrictedOn S t q a := by
  obtain ⟨O, ψ, δ, V, hψ, -, -, hVo, hξV, hMV⟩ :=
    exists_graph_chart (hS.subset hξ₀) (hS.definite ξ₀ hξ₀)
  obtain ⟨η, hη, hηδ, hgr⟩ := h ψ δ hψ
  have hUo : IsOpen (V ∩ graphParam O ξ₀ ⁻¹' Metric.ball 0 η) :=
    hVo.inter (Metric.isOpen_ball.preimage (continuous_graphParam O ξ₀))
  have hξU : ξ₀ ∈ V ∩ graphParam O ξ₀ ⁻¹' Metric.ball 0 η := by
    refine ⟨hξV, ?_⟩
    simpa [graphParam] using hη
  refine ⟨S ∩ (V ∩ graphParam O ξ₀ ⁻¹' Metric.ball 0 η),
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hξU)),
    hS.isCompact.measurableSet.inter hUo.measurableSet,
    restrictedOn_chart O ξ₀ hψ.smooth hη hηδ ha hgr hfin inter_subset_left ?_⟩
  rintro ξ ⟨hξS, hξV', hξη⟩
  obtain ⟨v, -, rfl⟩ : ξ ∈ graphPoint O ξ₀ ψ '' Metric.ball 0 δ :=
    hMV ▸ ⟨hS.subset hξS, hξV'⟩
  rw [mem_preimage, graphParam_graphPoint] at hξη
  exact ⟨v, Metric.ball_subset_closedBall hξη, rfl⟩

theorem patchRestricted_of_graphRestricted_aux {d : ℕ} {M S : Set (Space (d + 1))}
    (hS : IsEllipticPatch M S) {q a : ℝ} (hq : 1 ≤ q) (ha : 1 ≤ a) (h : GraphRestricted d q a) :
    PatchRestricted S q a := by
  have hfin : IsFiniteMeasure (areaMeasure S) := ⟨areaMeasure_lt_top (Nat.le_add_left 1 d) hS⟩
  obtain ⟨t, hSt, -, ht⟩ : ∃ t, S ⊆ t ∧ MeasurableSet t ∧ RestrictedOn S t q a := by
    refine hS.isCompact.induction_on
      (p := fun s => ∃ t, s ⊆ t ∧ MeasurableSet t ∧ RestrictedOn S t q a)
      ⟨∅, Subset.rfl, MeasurableSet.empty, restrictedOn_empty S q a⟩ ?_ ?_ ?_
    · rintro s s' hss ⟨t, h1, h2, h3⟩
      exact ⟨t, hss.trans h1, h2, h3⟩
    · rintro s s' ⟨t, h1, h2, h3⟩ ⟨t', h1', h2', h3'⟩
      exact ⟨t ∪ t', union_subset_union h1 h1', h2.union h2', h3.union hq ha hfin h2 h3'⟩
    · intro ξ hξ
      obtain ⟨t, h1, h2, h3⟩ := exists_nhds_restrictedOn hS ha h hfin hξ
      exact ⟨t, h1, t, Subset.rfl, h2, h3⟩
  exact (ht.mono hSt).patchRestricted hS.isCompact.measurableSet ha

end ReverseSquareKnapp
