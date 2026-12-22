-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Drift.Calculus

/-! # The weak drift inequality for positive parts of smooth functions

The weak inequality is given for smooth test functions. `weakDrift_test` applies it to `φ(g)`, where
`φ` is a smooth convex function that vanishes up to `ε` and has slope one from `2ε` on. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

theorem contDiff_two_le : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The slope of the smooth approximation of the positive part. -/
noncomputable def softSlope (ε x : ℝ) : ℝ := Real.smoothTransition ((x - ε) / ε)

/-- A smooth convex approximation of the positive part, equal to zero up to `ε`. -/
noncomputable def softPos (ε x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, softSlope ε y

theorem softSlope_contDiff (ε : ℝ) : ContDiff ℝ ∞ (softSlope ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

theorem softSlope_monotone {ε : ℝ} (hε : 0 < ε) : Monotone (softSlope ε) := fun _ _ h =>
  Real.smoothTransition.monotone (by gcongr)

theorem softSlope_nonneg (ε x : ℝ) : 0 ≤ softSlope ε x := Real.smoothTransition.nonneg _

theorem softSlope_le_one (ε x : ℝ) : softSlope ε x ≤ 1 := Real.smoothTransition.le_one _

theorem softSlope_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ ε) : softSlope ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem softSlope_eq_one {ε x : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ x) : softSlope ε x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))

theorem softPos_hasDerivAt (ε x : ℝ) : HasDerivAt (softPos ε) (softSlope ε x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((softSlope_contDiff ε).continuous.intervalIntegrable _ _)
    ((softSlope_contDiff ε).continuous.stronglyMeasurableAtFilter _ _)
    (softSlope_contDiff ε).continuous.continuousAt

theorem softPos_contDiff (ε : ℝ) : ContDiff ℝ ∞ (softPos ε) := by
  have h : deriv (softPos ε) = softSlope ε := funext fun x => (softPos_hasDerivAt ε x).deriv
  rw [contDiff_infty_iff_deriv, h]
  exact ⟨fun x => (softPos_hasDerivAt ε x).differentiableAt, softSlope_contDiff ε⟩

theorem softPos_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ ε) : softPos ε x = 0 := by
  unfold softPos
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro y hy
  refine softSlope_eq_zero hε ?_
  rcases (mem_uIcc.1 hy) with h | h <;> linarith [h.1, h.2]

theorem softPos_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ softPos ε x := by
  rcases le_total x ε with h | h
  · rw [softPos_eq_zero hε h]
  · exact intervalIntegral.integral_nonneg (by linarith) fun y _ => softSlope_nonneg ε y

theorem softPos_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : softPos ε x ≤ softSlope ε x * x := by
  rcases le_total x ε with h | h
  · rw [softPos_eq_zero hε h, softSlope_eq_zero hε h, zero_mul]
  · have hx : 0 ≤ x := by linarith
    have h1 : softPos ε x ≤ ∫ _ in (0 : ℝ)..x, softSlope ε x :=
      intervalIntegral.integral_mono_on hx
        ((softSlope_contDiff ε).continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun y hy => softSlope_monotone hε hy.2
    simpa [mul_comm] using h1

/-- The test function `φ(g)` on the open set `O`, zero elsewhere. -/
noncomputable def softTest (O : Set (Space 3)) (g : Space 3 → ℝ) (ε : ℝ) (z : Space 3) : ℝ :=
  O.indicator (fun x => softPos ε (g x)) z

section Test

variable {O : Set (Space 3)} {g : Space 3 → ℝ} {ε : ℝ}

theorem softTest_nonneg (hε : 0 < ε) (z : Space 3) : 0 ≤ softTest O g ε z :=
  indicator_nonneg (fun _ _ => softPos_nonneg hε _) z

theorem softTest_eventuallyEq_zero (hε : 0 < ε) (hK : IsCompact {z | z ∈ O ∧ ε ≤ g z})
    {z : Space 3} (hz : z ∉ {z | z ∈ O ∧ ε ≤ g z}) : softTest O g ε =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with x hx
  by_cases hxO : x ∈ O
  · rw [softTest, indicator_of_mem hxO]
    exact softPos_eq_zero hε (le_of_not_ge fun h => hx ⟨hxO, h⟩)
  · rw [softTest, indicator_of_notMem hxO]

theorem softTest_tsupport (hε : 0 < ε) (hK : IsCompact {z | z ∈ O ∧ ε ≤ g z}) :
    tsupport (softTest O g ε) ⊆ {z | z ∈ O ∧ ε ≤ g z} := by
  refine closure_minimal (fun z hz => ?_) hK.isClosed
  by_contra h
  exact hz (softTest_eventuallyEq_zero hε hK h).self_of_nhds

theorem softTest_eventuallyEq (hO : IsOpen O) {z : Space 3} (hz : z ∈ O) :
    softTest O g ε =ᶠ[𝓝 z] fun x => softPos ε (g x) := by
  filter_upwards [hO.mem_nhds hz] with x hx
  rw [softTest, indicator_of_mem hx]

theorem softTest_contDiff (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (hε : 0 < ε)
    (hK : IsCompact {z | z ∈ O ∧ ε ≤ g z}) : ContDiff ℝ ∞ (softTest O g ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ O
  · exact ((softPos_contDiff ε).contDiffAt.comp z (hg.contDiffAt (hO.mem_nhds hz))
      ).congr_of_eventuallyEq (softTest_eventuallyEq hO hz)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (softTest_eventuallyEq_zero hε hK fun h => hz h.1)

theorem softTest_hasGradLap (hO : IsOpen O) {z G : Space 3} {L : ℝ} (hz : z ∈ O)
    (h : HasGradLap g z G L) :
    HasGradLap (softTest O g ε) z (softSlope ε (g z) • G)
      (softSlope ε (g z) * L + deriv (softSlope ε) (g z) * ‖G‖ ^ 2) :=
  (h.comp ((softPos_contDiff ε).contDiffAt.of_le contDiff_two_le)
    (Eventually.of_forall (softPos_hasDerivAt ε))
    (((softSlope_contDiff ε).differentiable (by simp)) _).hasDerivAt).congr
      (softTest_eventuallyEq hO hz)

theorem softTest_hasGradLap_zero (hε : 0 < ε) (hK : IsCompact {z | z ∈ O ∧ ε ≤ g z})
    {z : Space 3} (hz : z ∉ {z | z ∈ O ∧ ε ≤ g z}) : HasGradLap (softTest O g ε) z 0 0 :=
  (HasGradLap.const 0 z).congr (softTest_eventuallyEq_zero hε hK hz)

end Test

theorem HasGradLap.norm_fderiv {f : Space 3 → ℝ} {z G : Space 3} {L : ℝ}
    (h : HasGradLap f z G L) : ‖fderiv ℝ f z‖ = ‖G‖ := by
  rw [h.fderiv_eq, innerSL_apply_norm]

/-- Pointwise lower bound for the test function `φ(g)` at a point where `g ≥ ε`. -/
theorem softTest_pointwise {O : Set (Space 3)} {g : Space 3 → ℝ} {ε s ζ q : ℝ} (hε : 0 < ε)
    (hO : IsOpen O) {z G : Space 3} {L : ℝ} (hz : z ∈ O) (h : HasGradLap g z G L)
    (hζ : 0 ≤ ζ) (hq : q ≤ L - ζ * (s⁻¹ * ‖G‖ + s⁻¹ ^ 2 * g z)) :
    softSlope ε (g z) * q ≤
      ∑ i, iteratedFDeriv ℝ 2 (softTest O g ε) z
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
        ζ * (s⁻¹ * ‖fderiv ℝ (softTest O g ε) z‖ + s⁻¹ ^ 2 * softTest O g ε z) := by
  have h1 := softTest_hasGradLap (ε := ε) hO hz h
  rw [h1.laplacian_eq, h1.norm_fderiv, softTest, indicator_of_mem hz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (softSlope_nonneg _ _)]
  have h2 : 0 ≤ deriv (softSlope ε) (g z) := (softSlope_monotone hε).deriv_nonneg
  have h3 := softPos_le hε (g z)
  have h4 := mul_le_mul_of_nonneg_left hq (softSlope_nonneg ε (g z))
  have h5 : ζ * (s⁻¹ ^ 2 * softPos ε (g z)) ≤ ζ * (s⁻¹ ^ 2 * (softSlope ε (g z) * g z)) := by
    gcongr
  have h6 : 0 ≤ deriv (softSlope ε) (g z) * ‖G‖ ^ 2 := by positivity
  linarith

theorem integrable_mul_of_tsupport {F k : Space 3 → ℝ} {K V : Set (Space 3)} (hK : IsCompact K)
    (hKV : K ⊆ V) (hF : ContinuousOn F V) (hk : ContinuousOn k V) (hk0 : ∀ z ∉ K, k z = 0) :
    Integrable fun z => F z * k z := by
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1
    (((hF.mono hKV).mul (hk.mono hKV)).integrableOn_compact hK)
  by_contra h
  exact hz (by simp [hk0 z h])

/-- **Test of the weak inequality with a positive part.** Let `g` be smooth on the open part `O` of
the region, with compact superlevel sets. If on `{g > 0}` the density of the weak inequality for `g`
is at least `c₁ 1_{S₁} - c₂ 1_{S₂}`, and `g` is bounded below on `S₁` by a positive constant, then
`c₁ ∫_{S₁} F ≤ c₂ ∫_{S₂} F`. -/
theorem weakDrift_test {b ζ : ℝ} {F : Space 3 → ℝ} (hb : 0 < b) (hζ : 0 ≤ ζ)
    (hF : ContDiffOn ℝ ∞ F {z | b < √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) < 3})
    (hF0 : ∀ z : Space 3, b < √(z 1 ^ 2 + z 2 ^ 2) → √(z 1 ^ 2 + z 2 ^ 2) < 3 → 0 ≤ F z)
    (hW : ∀ η : Space 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∀ z, 0 ≤ η z) →
      tsupport η ⊆ {z | b < √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) < 3} →
      ∫ z, F z * (∑ i, iteratedFDeriv ℝ 2 η z
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1])
        ≤ ζ * ∫ z, F z * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖fderiv ℝ η z‖ +
          (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * η z))
    {O : Set (Space 3)} (hO : IsOpen O)
    (hOV : O ⊆ {z | b < √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) < 3})
    {g : Space 3 → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (hK : ∀ ε : ℝ, 0 < ε → IsCompact {z | z ∈ O ∧ ε ≤ g z})
    {S₁ S₂ K₂ : Set (Space 3)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hS₂K : S₂ ⊆ K₂) (hK₂ : IsCompact K₂)
    (hK₂V : K₂ ⊆ {z | b < √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) < 3})
    {δ c₁ c₂ : ℝ} (hδ : 0 < δ) (hS₁O : ∀ z ∈ S₁, z ∈ O ∧ δ ≤ g z) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hQ : ∀ z ∈ O, 0 < g z → ∃ G L, HasGradLap g z G L ∧
      S₁.indicator (fun _ => c₁) z - S₂.indicator (fun _ => c₂) z ≤
        L - ζ * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖G‖ + (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * g z)) :
    c₁ * ∫ z in S₁, F z ≤ c₂ * ∫ z in S₂, F z := by
  set V : Set (Space 3) := {z | b < √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) < 3} with hV
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  set K : Set (Space 3) := {z | z ∈ O ∧ ε ≤ g z} with hKdef
  have hKc : IsCompact K := hK ε hε
  have hKV : K ⊆ V := fun z hz => hOV hz.1
  set η := softTest O g ε with hη
  have hηs : ContDiff ℝ ∞ η := softTest_contDiff hO hg hε hKc
  have hηt : tsupport η ⊆ K := softTest_tsupport hε hKc
  have hFc : ContinuousOn F V := hF.continuousOn
  have hsc : ContinuousOn (fun z : Space 3 => (√(z 1 ^ 2 + z 2 ^ 2))⁻¹) V := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_
    exact (hb.trans hz.1).ne'
  have hzero : ∀ z ∉ K, HasGradLap η z 0 0 := fun z hz => softTest_hasGradLap_zero hε hKc hz
  have hLc : Continuous fun z => ∑ i, iteratedFDeriv ℝ 2 η z
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    simp only [iteratedFDeriv_two_pair]
    have h1 : Continuous (fderiv ℝ (fderiv ℝ η)) :=
      ((hηs.of_le contDiff_two_le).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    fun_prop
  have hDc : Continuous (fderiv ℝ η) := hηs.continuous_fderiv (by simp)
  have i1 : Integrable fun z => F z * ∑ i, iteratedFDeriv ℝ 2 η z
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] :=
    integrable_mul_of_tsupport hKc hKV hFc hLc.continuousOn fun z hz => (hzero z hz).laplacian_eq
  have i2 : Integrable fun z => F z * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖fderiv ℝ η z‖ +
      (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * η z) := by
    refine integrable_mul_of_tsupport hKc hKV hFc
      ((hsc.mul hDc.norm.continuousOn).add ((hsc.pow 2).mul hηs.continuous.continuousOn))
      fun z hz => ?_
    rw [(hzero z hz).norm_fderiv, image_eq_zero_of_notMem_tsupport fun h => hz (hηt h)]
    simp
  have hS₁K : S₁ ⊆ K := fun z hz => ⟨(hS₁O z hz).1, by linarith [(hS₁O z hz).2]⟩
  have j1 : IntegrableOn F S₁ := ((hFc.mono hKV).integrableOn_compact hKc).mono_set hS₁K
  have j2 : IntegrableOn F S₂ := ((hFc.mono hK₂V).integrableOn_compact hK₂).mono_set hS₂K
  have hmain : ∀ z, c₁ * S₁.indicator F z - c₂ * S₂.indicator F z ≤
      F z * (∑ i, iteratedFDeriv ℝ 2 η z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) -
      ζ * (F z * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖fderiv ℝ η z‖ +
        (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * η z)) := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨G, L, hGL, hq⟩ := hQ z hz.1 (hε.trans_le hz.2)
      have h1 := softTest_pointwise (ε := ε) hε hO hz.1 hGL hζ hq
      have hFz : 0 ≤ F z := hF0 z (hKV hz).1 (hKV hz).2
      have h2 : S₁.indicator (fun _ => c₁) z - S₂.indicator (fun _ => c₂) z ≤
          softSlope ε (g z) *
            (S₁.indicator (fun _ => c₁) z - S₂.indicator (fun _ => c₂) z) := by
        by_cases hz1 : z ∈ S₁
        · rw [softSlope_eq_one hε (by linarith [(hS₁O z hz1).2]), one_mul]
        · rw [indicator_of_notMem hz1]
          have h3 : 0 ≤ S₂.indicator (fun _ => c₂) z := indicator_nonneg (fun _ _ => hc₂) z
          nlinarith [softSlope_le_one ε (g z)]
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hFz
      have h4 : F z * (S₁.indicator (fun _ => c₁) z - S₂.indicator (fun _ => c₂) z) =
          c₁ * S₁.indicator F z - c₂ * S₂.indicator F z := by
        by_cases hz1 : z ∈ S₁ <;> by_cases hz2 : z ∈ S₂ <;> simp [hz1, hz2] <;> ring
      rw [← h4]
      refine h3.trans (le_of_eq ?_)
      ring
    · rw [(hzero z hz).laplacian_eq, (hzero z hz).norm_fderiv,
        image_eq_zero_of_notMem_tsupport fun h => hz (hηt h),
        indicator_of_notMem fun h => hz (hS₁K h)]
      have h3 : 0 ≤ S₂.indicator F z :=
        indicator_nonneg (fun x hx => hF0 x (hK₂V (hS₂K hx)).1 (hK₂V (hS₂K hx)).2) z
      have := mul_nonneg hc₂ h3
      simpa using this
  have hle := integral_mono (((j1.integrable_indicator hS₁).const_mul c₁).sub
    ((j2.integrable_indicator hS₂).const_mul c₂)) (i1.sub (i2.const_mul ζ)) hmain
  have hw := hW η hηs (hKc.of_isClosed_subset (isClosed_tsupport η) hηt)
    (softTest_nonneg hε) (hηt.trans hKV)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub ((j1.integrable_indicator hS₁).const_mul c₁)
    ((j2.integrable_indicator hS₂).const_mul c₂), integral_sub i1 (i2.const_mul ζ),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator hS₁,
    integral_indicator hS₂] at hle
  linarith

end ReverseSquareKnapp
