-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Weight

/-! # Periodization and Poisson summation for band-limited functions -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology Complex FourierTransform UnitAddTorus
open scoped ENNReal NNReal RealInnerProductSpace

variable {n : ℕ}

/-! ### Unfolding over the unit cube -/

/-- The half-open unit cube used for the torus. -/
def ucube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)}

theorem measurableSet_ucube : MeasurableSet (ucube n) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

/-- The integer point as a real vector. -/
def ivec (k : Fin n → ℤ) : Fin n → ℝ := fun i => k i

theorem iUnion_ucube : ⋃ k : Fin n → ℤ, (fun x => x - ivec k) ⁻¹' ucube n = univ := by
  rw [eq_univ_iff_forall]
  intro x
  refine mem_iUnion.2 ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
  have h2 := Int.le_ceil (x i)
  have h3 := Int.ceil_lt_add_one (x i)
  simp only [ivec, Pi.sub_apply, Pi.zero_apply, mem_Ioc, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

theorem disjoint_ucube : Pairwise (Function.onFun Disjoint
    fun k : Fin n → ℤ => (fun x => x - ivec k) ⁻¹' ucube n) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hx hy => hkl ?_
  ext i
  have h2 := hx i
  have h3 := hy i
  simp only [ivec, Pi.sub_apply, Pi.zero_apply, mem_Ioc] at h2 h3
  have h4 : ((k i : ℝ) - l i) < 1 := by linarith
  have h5 : ((l i : ℝ) - k i) < 1 := by linarith
  have h8 : k i - l i < 1 := by exact_mod_cast h4
  have h9 : l i - k i < 1 := by exact_mod_cast h5
  omega

theorem measurableSet_shift (k : Fin n → ℤ) :
    MeasurableSet ((fun x => x - ivec k) ⁻¹' ucube n) :=
  (measurable_id.sub_const _) measurableSet_ucube

theorem tsum_lintegral_ucube (F : (Fin n → ℝ) → ℝ≥0∞) :
    ∑' k : Fin n → ℤ, ∫⁻ x in ucube n, F (x + ivec k) = ∫⁻ x, F x := by
  have h1 : ∀ k : Fin n → ℤ, ∫⁻ x in ucube n, F (x + ivec k) =
      ∫⁻ x in (fun x => x - ivec k) ⁻¹' ucube n, F x := by
    intro k
    rw [← (measurePreserving_add_right (volume : Measure (Fin n → ℝ))
      (ivec k)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F, ← preimage_comp]
    congr 2
    ext x
    simp
  simp_rw [h1]
  rw [← lintegral_iUnion measurableSet_shift disjoint_ucube, iUnion_ucube, Measure.restrict_univ]

theorem tsum_integral_ucube {F : (Fin n → ℝ) → ℂ} (hF : Integrable F) :
    ∑' k : Fin n → ℤ, ∫ x in ucube n, F (x + ivec k) = ∫ x, F x := by
  have h1 : ∀ k : Fin n → ℤ, ∫ x in ucube n, F (x + ivec k) =
      ∫ x in (fun x => x - ivec k) ⁻¹' ucube n, F x := by
    intro k
    rw [← (measurePreserving_add_right (volume : Measure (Fin n → ℝ))
      (ivec k)).setIntegral_preimage_emb (measurableEmbedding_addRight _) F, ← preimage_comp]
    congr 2
    ext x
    simp
  simp_rw [h1]
  rw [← integral_iUnion measurableSet_shift disjoint_ucube hF.integrableOn, iUnion_ucube,
    Measure.restrict_univ]

theorem integral_ucube_tsum {F : (Fin n → ℝ) → ℂ} (hF : Integrable F) :
    ∫ x in ucube n, ∑' k : Fin n → ℤ, F (x + ivec k) = ∫ x, F x := by
  rw [← tsum_integral_ucube hF, integral_tsum]
  · intro k
    exact ((hF.comp_add_right (ivec k)).aestronglyMeasurable).restrict
  · rw [tsum_lintegral_ucube fun x => ‖F x‖ₑ]
    exact hF.hasFiniteIntegral.ne

/-! ### The periodization -/

theorem summable_wtr {L : ℝ} (hL : 0 < L) (x : Space n) :
    Summable fun k : Fin n → ℤ => wtr (x + lat L k) := by
  obtain ⟨C, hC⟩ := exists_tsum_wt_le (n := n) hL
  have h1 := ENNReal.summable_toReal ((hC x).trans_lt ENNReal.coe_lt_top).ne
  simpa only [wt, ENNReal.toReal_ofReal (wtr_pos _).le] using h1

/-- The periodization of `G` over the lattice `L ℤⁿ`. -/
noncomputable def per (L : ℝ) (G : Space n → ℂ) (y : Space n) : ℂ :=
  ∑' k : Fin n → ℤ, G (y + lat L k)

theorem summable_per {L : ℝ} (hL : 0 < L) {G : Space n → ℂ} {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C * wtr x) (y : Space n) :
    Summable fun k : Fin n → ℤ => G (y + lat L k) :=
  Summable.of_norm_bounded ((summable_wtr hL y).mul_left C) fun _ => hC _

theorem continuous_per {L : ℝ} (hL : 0 < L) {G : Space n → ℂ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C * wtr x) : Continuous (per L G) := by
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h1 (wtr_pos 0)
  rw [continuous_iff_continuousAt]
  intro y
  set r := ‖y‖ + 1 with hr
  have h1 : ContinuousOn (per L G) (Metric.ball 0 r) := by
    refine continuousOn_tsum (u := fun k : Fin n → ℤ => C * ((1 + r) ^ (n + 1) * wtr (lat L k)))
      (fun k => (hG.comp (by fun_prop)).continuousOn) ?_ fun k x hx => ?_
    · have h2 := summable_wtr hL (0 : Space n)
      simp only [zero_add] at h2
      exact (h2.mul_left _).mul_left _
    · refine (hC _).trans ?_
      have h3 := wtr_le_mul (x + lat L k) (-x)
      rw [norm_neg, add_neg_cancel_comm] at h3
      have h4 : ‖x‖ ≤ r := by
        have : ‖x‖ < r := by simpa using hx
        exact this.le
      have h5 := (wtr_pos (lat L k)).le
      gcongr
      refine h3.trans ?_
      gcongr
  exact h1.continuousAt (Metric.isOpen_ball.mem_nhds (by simp [hr]))

theorem per_add_lat (L : ℝ) (G : Space n → ℂ) (y : Space n) (l : Fin n → ℤ) :
    per L G (y + lat L l) = per L G y := by
  unfold per
  rw [← (Equiv.addLeft l).tsum_eq fun k => G (y + lat L k)]
  refine tsum_congr fun k => ?_
  congr 1
  ext i
  simp
  ring

/-! ### Fourier coefficients -/

/-- The frequency `2πk/L`. -/
noncomputable def freq (L : ℝ) (k : Fin n → ℤ) : Space n :=
  WithLp.toLp 2 fun i => 2 * Real.pi * k i / L

theorem mem_torusFrequencies_refl {L : ℝ} {ξ : Space n} :
    ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L ↔
      ξ ∈ range (freq (n := n) L) := by
  simp only [torusFrequencies, mem_ofPred_eq, mem_range, LinearIsometryEquiv.coe_refl, id, freq]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

theorem freq_injective {L : ℝ} (hL : 0 < L) : Function.Injective (freq (n := n) L) := by
  intro k l hkl
  ext i
  have h1 : freq L k i = freq L l i := by rw [hkl]
  simp only [freq] at h1
  have hpi := Real.pi_pos.ne'
  have hL' := hL.ne'
  field_simp at h1
  exact_mod_cast h1

theorem finite_freq_le {L : ℝ} (hL : 0 < L) (R : ℝ) :
    {ξ : Space n | ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L ∧
      ‖ξ‖ ≤ R}.Finite := by
  set M : ℤ := ⌈R * L⌉ with hM
  refine ((finite_Icc (fun _ : Fin n => -M) fun _ => M).image (freq L)).subset ?_
  rintro ξ ⟨hξ, hR⟩
  obtain ⟨k, rfl⟩ := mem_torusFrequencies_refl.1 hξ
  refine ⟨k, ?_, rfl⟩
  have h1 : ∀ i, |k i| ≤ M := by
    intro i
    have h2 := (PiLp.norm_apply_le (freq L k) i).trans hR
    rw [Real.norm_eq_abs] at h2
    have h3 : |freq L k i| = 2 * Real.pi * |(k i : ℝ)| / L := by
      simp only [freq]
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [h3, div_le_iff₀ hL] at h2
    have hpi := Real.pi_gt_three
    have h4 : |(k i : ℝ)| ≤ R * L := by nlinarith [abs_nonneg (k i : ℝ)]
    have h5 : ((|k i| : ℤ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      exact h4.trans (Int.le_ceil _)
    exact_mod_cast h5
  exact ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩

/-- The projection to the torus. -/
def proj (s : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => (s i : UnitAddCircle)

theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj (n := n)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem mFourier_proj (k : Fin n → ℤ) (s : Fin n → ℝ) :
    mFourier k (proj s) = cexp (2 * Real.pi * I * ((∑ i, k i * s i : ℝ) : ℂ)) := by
  simp only [mFourier, proj, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mFourier_proj_add (k l : Fin n → ℤ) (s : Fin n → ℝ) :
    mFourier k (proj (s + ivec l)) = mFourier k (proj s) := by
  congr 1
  ext i
  simp [proj, ivec]

/-- The scaling map from the parameter cube to space. -/
noncomputable def scal (L : ℝ) (s : Fin n → ℝ) : Space n := WithLp.toLp 2 fun i => L * s i

theorem scal_add_ivec (L : ℝ) (s : Fin n → ℝ) (k : Fin n → ℤ) :
    scal L (s + ivec k) = scal L s + lat L k := by
  ext i
  simp [scal, ivec, mul_add]

theorem continuous_scal (L : ℝ) : Continuous (scal (n := n) L) := by
  unfold scal
  fun_prop

theorem exists_torus_lift {p : (Fin n → ℝ) → ℂ} (hp : Continuous p)
    (hper : ∀ s k, p (s + ivec k) = p s) :
    ∃ f : C(UnitAddTorus (Fin n), ℂ), ∀ s, f (proj s) = p s := by
  have hq := isOpenQuotientMap_proj (n := n)
  have h1 : ∀ s, p (Function.surjInv hq.surjective (proj s)) = p s := by
    intro s
    set u := Function.surjInv hq.surjective (proj s) with hu
    have h2 : proj u = proj s := Function.surjInv_eq hq.surjective (proj s)
    have h3 : ∀ i, ∃ k : ℤ, u i = s i + k := by
      intro i
      have h4 : ((u i : ℝ) : UnitAddCircle) = (s i : UnitAddCircle) := congrFun h2 i
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h4
      obtain ⟨k, hk⟩ := h4
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using h3
    have h5 : u = s + ivec k := funext hk
    rw [h5, hper]
  refine ⟨⟨fun z => p (Function.surjInv hq.surjective z), ?_⟩, h1⟩
  rw [← hq.continuous_comp_iff]
  exact hp.congr fun s => (h1 s).symm

theorem character_eq {L : ℝ} (hL : 0 < L) (k : Fin n → ℤ) (u : Space n) :
    mFourier (-k) (proj u.ofLp) =
      (Real.fourierChar (-⟪L • u, (2 * Real.pi)⁻¹ • freq L k⟫) : ℂ) := by
  rw [mFourier_proj, Real.fourierChar_apply]
  congr 1
  have h1 : ⟪L • u, (2 * Real.pi)⁻¹ • freq L k⟫ = ∑ i, (k i : ℝ) * u i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, freq, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have := Real.pi_pos.ne'
    have := hL.ne'
    field_simp
  rw [h1]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

theorem mFourierCoeff_lift {L : ℝ} (hL : 0 < L) {G : Space n → ℂ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C * wtr x) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : ∀ s, f (proj s) = per L G (scal L s)) (k : Fin n → ℤ) :
    mFourierCoeff f k = ((L ^ n)⁻¹ : ℝ) • 𝓕 G ((2 * Real.pi)⁻¹ • freq L k) := by
  have hGi : Integrable G := (integrable_wtr.const_mul C).mono' hG.aestronglyMeasurable
    (Eventually.of_forall hC)
  set H : Space n → ℂ := fun u => mFourier (-k) (proj u.ofLp) * G (L • u) with hH
  have hHc : Continuous H := by
    have h1 : Continuous (proj (n := n)) := isOpenQuotientMap_proj.continuous
    have h2 : Continuous fun u : Space n => proj u.ofLp := h1.comp (by fun_prop)
    exact ((mFourier (-k)).continuous.comp h2).mul (hG.comp (by fun_prop))
  have hHn : ∀ u, ‖H u‖ = ‖G (L • u)‖ := by
    intro u
    simp only [hH]
    rw [norm_mul, character_eq hL, Circle.norm_coe, one_mul]
  have hHi : Integrable H := (hGi.comp_smul hL.ne').mono hHc.aestronglyMeasurable
    (Eventually.of_forall fun u => (hHn u).le)
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hme : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → Space n) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
  set F : (Fin n → ℝ) → ℂ := fun s => H (WithLp.toLp 2 s) with hF
  have hFi : Integrable F := (hmp.integrable_comp_emb hme).2 hHi
  have h1 : mFourierCoeff f k = ∫ x in ucube n, ∑' l : Fin n → ℤ, F (x + ivec l) := by
    rw [mFourierCoeff_eq_integral f k 0]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change mFourier (-k) (proj s) • f (proj s) = _
    rw [hf, per, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [hF, hH]
    rw [mFourier_proj_add, ← scal_add_ivec]
    rfl
  rw [h1, integral_ucube_tsum hFi, hF, hmp.integral_comp hme H]
  have h2 := Measure.integral_comp_smul (volume : Measure (Space n))
    (fun v => Real.fourierChar (-⟪v, (2 * Real.pi)⁻¹ • freq L k⟫) • G v) L
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h2
  rw [Real.fourier_eq, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hH]
  rw [character_eq hL, Circle.smul_def, smul_eq_mul]

/-- Poisson summation for a decaying function whose transform is nonzero only at finitely many
points of the dual lattice. -/
theorem per_eq_sum {L : ℝ} (hL : 0 < L) {G : Space n → ℂ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ x, ‖G x‖ ≤ C * wtr x) (Λ : Finset (Space n))
    (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L)
    (hΛ' : ∀ ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L,
      𝓕 G ((2 * Real.pi)⁻¹ • ξ) ≠ 0 → ξ ∈ Λ) (y : Space n) :
    per L G y = ∑ ξ ∈ Λ, (((L ^ n)⁻¹ : ℝ) • 𝓕 G ((2 * Real.pi)⁻¹ • ξ)) *
      cexp (I * (⟪y, ξ⟫ : ℝ)) := by
  classical
  obtain ⟨f, hf⟩ := exists_torus_lift ((continuous_per hL hG hC).comp (continuous_scal L))
    fun s k => by simp only [Function.comp_apply]; rw [scal_add_ivec, per_add_lat]
  have hcoef := mFourierCoeff_lift hL hG hC (f := f) hf
  have hinj : Set.InjOn (freq (n := n) L) (freq L ⁻¹' (Λ : Set (Space n))) :=
    (freq_injective hL).injOn
  have hzero : ∀ k ∉ Λ.preimage (freq L) hinj, mFourierCoeff f k = 0 := by
    intro k hk
    rw [hcoef k]
    by_contra h
    refine hk (Finset.mem_preimage.2 (hΛ' _ (mem_torusFrequencies_refl.2 ⟨k, rfl⟩) fun h0 => h ?_))
    rw [h0, smul_zero]
  have hsum := hasSum_mFourier_series_apply_of_summable (f := f)
    (summable_of_ne_finset_zero hzero) (proj fun i => L⁻¹ * y i)
  have h1 : scal L (fun i => L⁻¹ * y i) = y := by
    ext i
    simp [scal, hL.ne']
  rw [hf, Function.comp_apply, h1] at hsum
  have h2 := hsum.unique (hasSum_sum_of_ne_finset_zero (s := Λ.preimage (freq L) hinj)
    fun k hk => by rw [hzero k hk, zero_smul])
  rw [h2, ← Finset.sum_preimage (freq L) Λ hinj (fun ξ => (((L ^ n)⁻¹ : ℝ) •
    𝓕 G ((2 * Real.pi)⁻¹ • ξ)) * cexp (I * (⟪y, ξ⟫ : ℝ)))
    fun ξ hξ hξ' => absurd (mem_torusFrequencies_refl.1 (hΛ ξ hξ)) hξ']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoef, smul_eq_mul, mFourier_proj]
  congr 2
  have h3 : ⟪y, freq L k⟫ = 2 * Real.pi * ∑ i, (k i : ℝ) * (L⁻¹ * y i) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [freq, RCLike.inner_apply, conj_trivial]
    ring
  rw [h3]
  push_cast
  ring

end ReverseSquareKnapp.FreePer
