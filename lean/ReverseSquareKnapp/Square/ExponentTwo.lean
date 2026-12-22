-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic
public import ReverseSquareKnapp.Knapp.BlockSum.Plancherel

/-! # The lossless estimates at exponent two -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-! ### Bounded overlap -/

/-- Points separated by `c ϱ` have a bounded number of members in any ball of radius `C₀ ϱ`. -/
theorem exists_card_near_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) (C₀ : ℝ) :
    ∃ N : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ∀ (m : ℕ) (θ : Fin m → E),
      (∀ i j, i ≠ j → c * ϱ ≤ ‖θ i - θ j‖) →
      ∀ x : E, Nat.card {j | ‖x - θ j‖ ≤ C₀ * ϱ} ≤ N := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨t, -, htf, ht⟩ :=
    (isCompact_closedBall (0 : E) C₀).finite_cover_balls (e := c / 2) (by positivity)
  refine ⟨Nat.card t, fun ϱ hϱ m θ hθ x => ?_⟩
  have : Finite t := htf
  have hmem : ∀ j : {j | ‖x - θ j‖ ≤ C₀ * ϱ}, ∃ y : t, ‖ϱ⁻¹ • (x - θ j) - y‖ < c / 2 := by
    rintro ⟨j, hj⟩
    have h1 : ϱ⁻¹ • (x - θ j) ∈ Metric.closedBall (0 : E) C₀ := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hϱ.le,
        inv_mul_le_iff₀ hϱ, mul_comm]
      exact hj
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht h1)
    exact ⟨⟨y, hy⟩, by simpa [dist_eq_norm] using hxy⟩
  choose F hF using hmem
  refine Nat.card_le_card_of_injective F fun i j hij => ?_
  by_contra hne
  have hne' : (i : Fin m) ≠ j := fun h => hne (Subtype.ext h)
  have h1 := hF i
  have h2 := hF j
  rw [hij] at h1
  have h3 : ‖ϱ⁻¹ • (θ i - θ j)‖ < c := by
    have : ϱ⁻¹ • (θ i - θ j)
        = (ϱ⁻¹ • (x - θ j) - (F j : E)) - (ϱ⁻¹ • (x - θ i) - (F j : E)) := by
      simp only [smul_sub]
      abel
    rw [this]
    linarith [norm_sub_le (ϱ⁻¹ • (x - θ j) - (F j : E)) (ϱ⁻¹ • (x - θ i) - (F j : E))]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hϱ.le, inv_mul_lt_iff₀ hϱ] at h3
  exact absurd (hθ i j hne') (not_le.2 (h3.trans_eq (mul_comm _ _)))

/-! ### Square integrals -/

theorem eLpNorm_two_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {u : α → F} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem eLpNorm_two_le_of_lintegral_le {α β F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure α} {ν : Measure β}
    {u : α → F} {v : β → G} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v ν)
    (N : ℕ) (h : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ ≤ N * ∫⁻ y, ‖v y‖ₑ ^ 2 ∂ν) :
    eLpNorm u 2 μ ≤ (NNReal.sqrt N : ℝ≥0) * eLpNorm v 2 ν := by
  rw [← eLpNorm_two_sq hu, ← eLpNorm_two_sq hv] at h
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  simpa using h

theorem enorm_squareFunction_sq {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) :
    ‖squareFunction f x‖ₑ ^ 2 = ∑ j, ‖f j x‖ₑ ^ 2 := by
  have h0 : 0 ≤ ∑ j, ‖f j x‖ ^ 2 := by positivity
  rw [squareFunction, Real.enorm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0,
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  simp [ENNReal.ofReal_pow, ofReal_norm]

section Schwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_squareFunction {m : ℕ} (f : Fin m → 𝓢(E, ℂ)) :
    Continuous (squareFunction fun j => ⇑(f j)) := by
  unfold squareFunction
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ => ((f j).continuous.norm.pow 2))

theorem lintegral_enorm_sq_schwartz (f : 𝓢(E, ℂ)) :
    ∫⁻ x, ‖𝓕 (f : E → ℂ) x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have key : ∀ g : 𝓢(E, ℂ), ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
    intro g
    have hg : Integrable fun x => ‖g x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1 (g.memLp 2)
    rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun x => by positivity)]
    simp [ENNReal.ofReal_pow, ofReal_norm]
  rw [← SchwartzMap.fourier_coe, key, key, SchwartzMap.integral_norm_sq_fourier]

theorem lintegral_squareFunction_sq {m : ℕ} (f : Fin m → 𝓢(E, ℂ)) :
    ∫⁻ x, ‖squareFunction (fun j => ⇑(f j)) x‖ₑ ^ 2
      = ∑ j, ∫⁻ ζ, ‖𝓕 (f j : E → ℂ) ζ‖ₑ ^ 2 := by
  simp_rw [enorm_squareFunction_sq, lintegral_enorm_sq_schwartz]
  rw [lintegral_finsetSum _ fun j _ => ((f j).continuous.measurable.enorm.pow_const 2)]

theorem fourier_schwartz_sum {m : ℕ} (f : Fin m → 𝓢(E, ℂ)) (ζ : E) :
    𝓕 (⇑(∑ j, f j)) ζ = ∑ j, 𝓕 (f j : E → ℂ) ζ := by
  simp_rw [← SchwartzMap.fourier_coe]
  rw [FourierTransform.fourier_sum, _root_.sum_apply]

/-- Almost orthogonality: Schwartz functions whose Fourier transforms overlap at most `N` times. -/
theorem eLpNorm_sum_schwartz_le {m : ℕ} (f : Fin m → 𝓢(E, ℂ)) (N : ℕ)
    (hN : ∀ ζ, Nat.card {j | 𝓕 (f j : E → ℂ) ζ ≠ 0} ≤ N) :
    eLpNorm (fun x => ∑ j, f j x) 2 volume
      ≤ (NNReal.sqrt N : ℝ≥0) * eLpNorm (squareFunction fun j => ⇑(f j)) 2 volume := by
  have hS : (fun x => ∑ j, f j x) = ⇑(∑ j, f j) := by
    ext x
    rw [_root_.sum_apply]
  have hm : ∀ j, Measurable fun ζ => ‖𝓕 (f j : E → ℂ) ζ‖ₑ ^ 2 := by
    intro j
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 (f j)).continuous.measurable.enorm.pow_const 2
  rw [hS]
  refine eLpNorm_two_le_of_lintegral_le (∑ j, f j).continuous.aestronglyMeasurable
    (continuous_squareFunction f).aestronglyMeasurable N ?_
  rw [← lintegral_enorm_sq_schwartz, lintegral_squareFunction_sq,
    ← lintegral_finsetSum _ fun j _ => hm j,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm j)]
  refine lintegral_mono fun ζ => ?_
  rw [fourier_schwartz_sum]
  exact enorm_sum_sq_le _ N (hN ζ)

end Schwartz

/-! ### Overlap of the Fourier supports -/

theorem two_pi_inv_smul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (ζ : V) :
    (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) = ζ :=
  inv_smul_smul₀ (by positivity) ζ

/-- If Fourier supports are contained in sets `P j`, all points `ξ` of `P j` satisfying
`‖u ξ - θ j‖ ≤ C₀ ϱ`, then the transforms overlap boundedly. -/
theorem card_fourier_ne_zero_le {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V]
    {m : ℕ} {θ : Fin m → V} {R : ℝ} {N : ℕ}
    (hN : ∀ x : V, Nat.card {j | ‖x - θ j‖ ≤ R} ≤ N) (u : E → V) {P : Fin m → Set E}
    (hP : ∀ j, ∀ ξ ∈ P j, ‖u ξ - θ j‖ ≤ R) {f : Fin m → E → ℂ}
    (hf : ∀ j, FourierSupportedIn (f j) (P j)) (ζ : E) :
    Nat.card {j | 𝓕 (f j) ζ ≠ 0} ≤ N := by
  refine (Nat.card_mono (Set.toFinite _) fun j hj => ?_).trans (hN (u ((2 * Real.pi) • ζ)))
  refine hP j _ (hf j _ ?_)
  rwa [two_pi_inv_smul_smul]

/-! ### Free waves -/

theorem mem_cone_of_mem_spatialCap {n : ℕ} {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {h c₁ C₁ ϱ : ℝ} (hc₁ : 0 < c₁)
    {θ ξ : Space n} (hξ : ξ ∈ spatialCap K h c₁ C₁ ϱ θ) : ξ ∈ Ω := by
  obtain ⟨h1, -, h3, -⟩ := hξ
  have hpos : 0 < ‖ξ‖ := by
    rcases (norm_nonneg ξ).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h1
      exact absurd h1 (not_le.2 hc₁)
    · exact h0
  have := hφ.cone ‖ξ‖ hpos _ (hK.subset h3)
  rwa [smul_inv_smul₀ hpos.ne'] at this

theorem measurable_indicator_phase {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) : Measurable (Ω.indicator φ) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hφ.smooth.continuousOn.measurable_piecewise continuousOn_const hφ.isOpen.measurableSet

/-- The multiplier integrand of the free wave, with a measurable phase. -/
noncomputable def waveDensity {n : ℕ} (ψ : Space n → ℝ) (t : ℝ) (F : Space n → ℂ) (ζ : Space n) :
    ℂ :=
  cexp (-(I * (t * ψ ((2 * Real.pi) • ζ) : ℝ))) * F ζ

theorem norm_waveDensity {n : ℕ} (ψ : Space n → ℝ) (t : ℝ) (F : Space n → ℂ) (ζ : Space n) :
    ‖waveDensity ψ t F ζ‖ = ‖F ζ‖ := by
  rw [waveDensity, norm_mul, ← mul_neg, ← ofReal_neg, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

theorem measurable_waveDensity {n : ℕ} {ψ : Space n → ℝ} (hψ : Measurable ψ) (t : ℝ)
    {F : Space n → ℂ} (hF : Measurable F) : Measurable (waveDensity ψ t F) := by
  unfold waveDensity
  fun_prop

theorem integrable_waveDensity {n : ℕ} {ψ : Space n → ℝ} (hψ : Measurable ψ) (t : ℝ)
    (f : 𝓢(Space n, ℂ)) : Integrable (waveDensity ψ t f) :=
  f.integrable.mono (measurable_waveDensity hψ t f.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun ζ => (norm_waveDensity ψ t f ζ).le)

theorem memLp_waveDensity {n : ℕ} {ψ : Space n → ℝ} (hψ : Measurable ψ) (t : ℝ)
    (f : 𝓢(Space n, ℂ)) : MemLp (waveDensity ψ t f) 2 :=
  (f.memLp 2).mono (measurable_waveDensity hψ t f.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun ζ => (norm_waveDensity ψ t f ζ).le)

theorem freeWave_eq_waveDensity {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    {f : 𝓢(Space n, ℂ)} (hf : FourierSupportedIn f Ω) (t : ℝ) (x : Space n) :
    freeWave φ t f x = 𝓕⁻ (waveDensity (Ω.indicator φ) t (𝓕 f : 𝓢(Space n, ℂ))) x := by
  unfold freeWave
  refine congrArg (fun F : Space n → ℂ => 𝓕⁻ F x) (funext fun ζ => ?_)
  rw [waveDensity, SchwartzMap.fourier_coe]
  by_cases h0 : 𝓕 (f : Space n → ℂ) ζ = 0
  · simp [h0]
  · have : (2 * Real.pi) • ζ ∈ Ω := hf _ (by rwa [two_pi_inv_smul_smul])
    rw [indicator_of_mem this]

theorem continuous_wave {n : ℕ} {ψ : Space n → ℝ} (hψ : Measurable ψ) (f : 𝓢(Space n, ℂ)) :
    Continuous fun z : Space n × ℝ => 𝓕⁻ (waveDensity ψ z.2 f) z.1 := by
  simp_rw [Real.fourierInv_eq]
  refine continuous_of_dominated (bound := fun ζ => ‖f ζ‖) (fun z => ?_) (fun z => ?_)
    f.integrable.norm ?_
  · have h1 : Continuous fun ζ : Space n => Real.fourierChar ⟪ζ, z.1⟫ := by fun_prop
    exact h1.aestronglyMeasurable.smul
      (measurable_waveDensity hψ z.2 f.continuous.measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun ζ => by
      rw [Circle.norm_smul, norm_waveDensity]
  · refine Eventually.of_forall fun ζ => ?_
    unfold waveDensity
    fun_prop

theorem fourierInv_sum_waveDensity {n m : ℕ} {ψ : Space n → ℝ} (hψ : Measurable ψ) (t : ℝ)
    (f : Fin m → 𝓢(Space n, ℂ)) (x : Space n) :
    ∑ j, 𝓕⁻ (waveDensity ψ t (f j)) x = 𝓕 (fun ζ => ∑ j, waveDensity ψ t (f j) ζ) (-x) := by
  simp_rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Finset.smul_sum]
  rw [integral_finsetSum]
  intro j _
  exact (Real.fourierIntegral_convergent_iff (-x)).2 (integrable_waveDensity hψ t (f j))

/-- The spatial `L²` bound of a sum of waves at a fixed time. -/
theorem lintegral_sum_wave_le {n m : ℕ} {ψ : Space n → ℝ} (hψ : Measurable ψ) (t : ℝ)
    (f : Fin m → 𝓢(Space n, ℂ)) (N : ℕ) (hN : ∀ ζ, Nat.card {j | f j ζ ≠ 0} ≤ N) :
    ∫⁻ x, ‖∑ j, 𝓕⁻ (waveDensity ψ t (f j)) x‖ₑ ^ 2 ≤ N * ∑ j, ∫⁻ ζ, ‖f j ζ‖ₑ ^ 2 := by
  have hm : ∀ j, Measurable fun ζ => ‖f j ζ‖ₑ ^ 2 := fun j =>
    (f j).continuous.measurable.enorm.pow_const 2
  simp_rw [fourierInv_sum_waveDensity hψ]
  rw [(Measure.measurePreserving_neg (volume : Measure (Space n))).lintegral_comp_emb
      (MeasurableEquiv.neg _).measurableEmbedding
      fun x => ‖𝓕 (fun ζ => ∑ j, waveDensity ψ t (f j) ζ) x‖ₑ ^ 2,
    lintegral_enorm_sq_fourier_eq (integrable_finsetSum _ fun j _ => integrable_waveDensity hψ t _)
      (memLp_finsetSum _ fun j _ => memLp_waveDensity hψ t _),
    ← lintegral_finsetSum _ fun j _ => hm j,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm j)]
  refine lintegral_mono fun ζ => ?_
  have h1 : ∀ j, ‖waveDensity ψ t (f j) ζ‖ₑ = ‖f j ζ‖ₑ := fun j => by
    rw [← ofReal_norm, norm_waveDensity, ofReal_norm]
  refine (enorm_sum_sq_le _ N ?_).trans_eq (by simp_rw [h1])
  refine (Nat.card_mono (Set.toFinite _) fun j hj => ?_).trans (hN ζ)
  exact right_ne_zero_of_mul hj

theorem freeEstimate_two {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) : FreeEstimate φ K 2 0 := by
  intro c c₁ C₁ C₀ hc hc₁
  obtain ⟨N, hN⟩ := exists_card_near_le (E := Space n) hc C₀
  refine ⟨NNReal.sqrt ((2 * N : ℕ) : ℝ≥0), fun h h0 _ m θ f hθ hf => ?_⟩
  have hov : ∀ ζ, Nat.card {j | 𝓕 (f j : Space n → ℂ) ζ ≠ 0} ≤ N :=
    card_fourier_ne_zero_le (hN (√h) (Real.sqrt_pos.2 h0) m θ hθ.separated)
      (fun ξ => ‖ξ‖⁻¹ • ξ) (fun j ξ hξ => hξ.2.2.2) hf
  have hψ := measurable_indicator_phase hφ
  have hfree : ∀ j t x, freeWave φ t (f j) x
      = 𝓕⁻ (waveDensity (Ω.indicator φ) t (𝓕 (f j) : 𝓢(Space n, ℂ))) x := fun j t x =>
    freeWave_eq_waveDensity
      (fun ξ hξ => mem_cone_of_mem_spatialCap hφ hK hc₁ (hf j ξ hξ)) t x
  have hcont : Continuous fun z : Space n × ℝ =>
      ∑ j, 𝓕⁻ (waveDensity (Ω.indicator φ) z.2 (𝓕 (f j) : 𝓢(Space n, ℂ))) z.1 :=
    continuous_finsetSum _ fun j _ => continuous_wave hψ (𝓕 (f j))
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat, hfree]
  refine eLpNorm_two_le_of_lintegral_le hcont.aestronglyMeasurable
    (continuous_squareFunction f).aestronglyMeasurable (2 * N) ?_
  rw [lintegral_prod_symm _ (hcont.measurable.enorm.pow_const 2).aemeasurable,
    lintegral_squareFunction_sq]
  calc ∫⁻ t in Icc (-1 : ℝ) 1, ∫⁻ x,
        ‖∑ j, 𝓕⁻ (waveDensity (Ω.indicator φ) t (𝓕 (f j) : 𝓢(Space n, ℂ))) x‖ₑ ^ 2
      ≤ ∫⁻ _ in Icc (-1 : ℝ) 1, N * ∑ j, ∫⁻ ζ, ‖𝓕 (f j : Space n → ℂ) ζ‖ₑ ^ 2 := by
        refine lintegral_mono fun t => ?_
        simpa only [SchwartzMap.fourier_coe] using
          lintegral_sum_wave_le hψ t (fun j => 𝓕 (f j)) N
            (by simpa only [SchwartzMap.fourier_coe] using hov)
    _ = (2 * N : ℕ) * ∑ j, ∫⁻ ζ, ‖𝓕 (f j : Space n → ℂ) ζ‖ₑ ^ 2 := by
        rw [setLIntegral_const, Real.volume_Icc]
        norm_num
        ring

theorem sectorEstimate_two {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) : SectorEstimate φ K 2 0 := by
  intro c c₁ C₁ C₀ hc _
  obtain ⟨N, hN⟩ := exists_card_near_le (E := Space n) hc C₀
  refine ⟨NNReal.sqrt N, fun h h0 _ m θ g hθ hg => ?_⟩
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat]
  exact eLpNorm_sum_schwartz_le g N <|
    card_fourier_ne_zero_le (hN (√h) (Real.sqrt_pos.2 h0) m θ hθ.separated)
      (fun ξ => ‖ξ.fst‖⁻¹ • ξ.fst) (fun j ξ hξ => hξ.1.2.2.2) hg

theorem surfaceEstimate_two {n : ℕ} (hn : 2 ≤ n) {M S : Set (Space n)}
    (hS : IsEllipticPatch M S) : SurfaceEstimate M S 2 0 := by
  intro c C₀ hc
  obtain ⟨N, hN⟩ := exists_card_near_le (E := Space n) hc C₀
  refine ⟨NNReal.sqrt N, fun h h0 _ m θ ν f hθ _ hf => ?_⟩
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat]
  exact eLpNorm_sum_schwartz_le f N <|
    card_fourier_ne_zero_le (hN (√h) (Real.sqrt_pos.2 h0) m θ hθ.separated)
      id (fun j ξ hξ => hξ.1) hf

end ReverseSquareKnapp
