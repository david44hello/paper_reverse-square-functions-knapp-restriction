-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Decay
public import ReverseSquareKnapp.Knapp.Necessary.Bumps
public import ReverseSquareKnapp.Knapp.Necessary.Transfer

/-! # Coordinates, boxes and lower bounds for caps of the cone -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-! ### Coordinates in space-time -/

/-- The coordinates `(O x, t + x·ξ₀)` of a space-time point `(x, t)`. -/
noncomputable def coneCoord (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) (z : Space (d + 1) × ℝ) : (Space d × ℝ) × ℝ :=
  (frameCoord O z.1, z.2 + ⟪z.1, ξ₀⟫)

theorem measurePreserving_coneCoord (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) : MeasurePreserving (coneCoord O ξ₀) volume volume := by
  have hm : Measurable (Function.uncurry fun (x : Space (d + 1)) (t : ℝ) => t + ⟪x, ξ₀⟫) := by
    unfold Function.uncurry
    fun_prop
  exact (measurePreserving_frameCoord O).skew_product hm
    (ae_of_all _ fun x => (measurePreserving_add_right volume (⟪x, ξ₀⟫ : ℝ)).map_eq)

/-! ### A radial bump -/

/-- A smooth bump supported in `(1, 2)`. -/
theorem exists_radial_bump : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, 0 ≤ χ s) ∧ (∀ s, χ s ≤ 1) ∧
    tsupport (fun s => (χ s : ℂ)) ⊆ Ioo 1 2 ∧ (∀ s, s ∉ Ioo (1 : ℝ) 2 → χ s = 0) ∧
      0 < ∫ s, χ s := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hs : tsupport f ⊆ Ioo 1 2 := by
    rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    refine Icc_subset_Ioo ?_ ?_
    · change (1 : ℝ) < 3 / 2 - 1 / 4
      norm_num
    · change (3 / 2 : ℝ) + 1 / 4 < 2
      norm_num
  refine ⟨f, f.contDiff, fun s => f.nonneg, fun s => f.le_one, ?_,
    fun s hs' => image_eq_zero_of_notMem_tsupport fun h => hs' (hs h), f.integral_pos⟩
  refine Subset.trans (closure_mono fun s hs' => ?_) hs
  simpa using hs'

/-! ### The box dual to a cap of the cone -/

/-- The points at which the phase of the cone over a cap of radius `r`, centered at the point with
parameter `p` and height `m`, is small. -/
def coneBox (G p : Space d) (m c r : ℝ) : Set ((Space d × ℝ) × ℝ) :=
  {z | z.1 ∈ knappBox G c r ∧ |z.2 + (⟪z.1.1, p⟫ + z.1.2 * m)| ≤ 1 / 4}

theorem isClosed_coneBox (G p : Space d) (m c r : ℝ) : IsClosed (coneBox G p m c r) := by
  have h1 : IsClosed {z : (Space d × ℝ) × ℝ | z.1 ∈ knappBox G c r} :=
    (isClosed_knappBox G c r).preimage continuous_fst
  have h2 : IsClosed {z : (Space d × ℝ) × ℝ | |z.2 + (⟪z.1.1, p⟫ + z.1.2 * m)| ≤ 1 / 4} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

theorem isBounded_coneBox (G p : Space d) (m c r : ℝ) :
    Bornology.IsBounded (coneBox G p m c r) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_knappBox G c r)
  refine isBounded_iff_forall_norm_le.2 ⟨max R (1 / 4 + (R * ‖p‖ + R * |m|)), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hz
  have h3 := hR _ h1
  have h4 : ‖z.1.1‖ ≤ R := (norm_fst_le _).trans h3
  have h5 : |z.1.2| ≤ R := (norm_snd_le z.1).trans h3
  have h6 : |⟪z.1.1, p⟫ + z.1.2 * m| ≤ R * ‖p‖ + R * |m| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_)
    · gcongr
    · rw [abs_mul]
      gcongr
  rw [Prod.norm_def]
  refine max_le_max h3 ?_
  have h7 := abs_sub (z.2 + (⟪z.1.1, p⟫ + z.1.2 * m)) (⟪z.1.1, p⟫ + z.1.2 * m)
  rw [add_sub_cancel_right] at h7
  rw [Real.norm_eq_abs]
  linarith

theorem volume_coneBox (G p : Space d) (m : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    volume (coneBox G p m c r) = ENNReal.ofReal
      (c ^ (d + 1) * volume.real (Metric.ball (0 : Space d) 1) * r ^ (-((d : ℝ) + 2))) := by
  have hsec : ∀ y : Space d × ℝ, volume (Prod.mk y ⁻¹' coneBox G p m c r) =
      (knappBox G c r).indicator (fun _ => ENNReal.ofReal (1 / 2)) y := by
    intro y
    by_cases hy : y ∈ knappBox G c r
    · have h1 : Prod.mk y ⁻¹' coneBox G p m c r =
          Metric.closedBall (-(⟪y.1, p⟫ + y.2 * m)) (1 / 4) := by
        ext s
        rw [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add]
        exact and_iff_right hy
      rw [h1, indicator_of_mem hy, Real.volume_closedBall]
      norm_num
    · have h1 : Prod.mk y ⁻¹' coneBox G p m c r = ∅ := by
        ext s
        simp [coneBox, hy]
      rw [h1, indicator_of_notMem hy, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply (isClosed_coneBox G p m c r).measurableSet]
  simp_rw [hsec]
  rw [lintegral_indicator_const (isClosed_knappBox G c r).measurableSet, volume_knappBox G hc hr,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-! ### Lower bounds -/

/-- The real part of the integral of a cap bump against a phase that is at most one on the cap. -/
theorem le_re_integral_bump {D : Set (Space d)} (hD : IsCompact D) {φ : Space d → ℝ}
    (hφ : ContinuousOn φ D) {p : Space d} {r : ℝ} (hsub : Metric.closedBall p r ⊆ D)
    (hr : 0 < r) {b : Space d → ℝ} (hb : Continuous b) (hb0 : ∀ v, 0 ≤ b v)
    (hb1 : ∀ v ∈ Metric.closedBall p (r / 2), b v = 1)
    (hbs : ∀ v, v ∉ Metric.closedBall p r → b v = 0)
    (hosc : ∀ v ∈ Metric.closedBall p r, |φ v| ≤ 1) :
    volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d ≤
      (∫ v in D, cexp (I * (φ v : ℝ)) * (b v : ℂ)).re := by
  have hhalf : Metric.closedBall p (r / 2) ⊆ D :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsub
  have hcont : ContinuousOn (fun v => cexp (I * (φ v : ℝ)) * (b v : ℂ)) D := by fun_prop
  have hint : IntegrableOn (fun v => cexp (I * (φ v : ℝ)) * (b v : ℂ)) D :=
    hcont.integrableOn_compact hD
  have hpt : ∀ v, (cexp (I * (φ v : ℝ)) * (b v : ℂ)).re = Real.cos (φ v) * b v := fun v => by
    rw [re_mul_ofReal, mul_comm I, exp_ofReal_mul_I_re]
  have hre : (∫ v in D, cexp (I * (φ v : ℝ)) * (b v : ℂ)).re =
      ∫ v in D, Real.cos (φ v) * b v := by
    rw [← integral_congr_ae (ae_of_all _ hpt)]
    exact (integral_re hint).symm
  have hint' : IntegrableOn (fun v => Real.cos (φ v) * b v) D :=
    (Integrable.re hint).congr (ae_of_all _ fun v => hpt v)
  have hcos : ∀ v ∈ Metric.closedBall p r, 1 / 2 ≤ Real.cos (φ v) := fun v hv => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := φ v)
    have h2 := (sq_le_one_iff_abs_le_one _).2 (hosc v hv)
    linarith
  rw [hre]
  calc volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d
      = ∫ v in D, (Metric.closedBall p (r / 2)).indicator (fun _ => (1 / 2 : ℝ)) v := by
        rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet,
          inter_eq_right.2 hhalf, setIntegral_const,
          Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
          smul_eq_mul, div_pow, pow_succ]
        field_simp
    _ ≤ _ := by
        refine integral_mono ?_ hint' fun v => ?_
        · exact IntegrableOn.indicator (integrableOn_const hD.measure_lt_top.ne)
            Metric.isClosed_closedBall.measurableSet
        · by_cases hv : v ∈ Metric.closedBall p (r / 2)
          · have hv' := Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r) hv
            simp only [indicator_of_mem hv, hb1 v hv, mul_one]
            exact hcos v hv'
          · simp only [indicator_of_notMem hv]
            by_cases hv' : v ∈ Metric.closedBall p r
            · exact mul_nonneg (by linarith [hcos v hv']) (hb0 v)
            · simp [hbs v hv']

/-- The radial integral of the extension of a density on the graph: the extension from the cone in
the coordinates of the chart. -/
noncomputable def coneGraph (ψ : Space d → ℝ) (D : Set (Space d)) (χ : ℝ → ℝ) (b : Space d → ℝ)
    (z : (Space d × ℝ) × ℝ) : ℂ :=
  ∫ s : ℝ, cexp (I * (s * z.2 : ℝ)) * (χ s : ℂ) *
    graphExtension ψ D (fun v => (b v : ℂ)) (s • z.1)

/-- The extension at `s • y`, modulated in the radial variable, as one oscillatory integral. -/
theorem exp_mul_graphExtension (ψ : Space d → ℝ) (D : Set (Space d)) (b : Space d → ℝ) (s : ℝ)
    (z : (Space d × ℝ) × ℝ) :
    cexp (I * (s * z.2 : ℝ)) * graphExtension ψ D (fun v => (b v : ℂ)) (s • z.1) =
      ∫ v in D, cexp (I * (s * (z.2 + (⟪z.1.1, v⟫ + z.1.2 * ψ v)) : ℝ)) * (b v : ℂ) := by
  rw [graphExtension, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The integrand of `coneGraph` is integrable. -/
theorem integrable_coneGraph {ψ : Space d → ℝ} {δ η : ℝ} (hψ : IsConvexPhase ψ δ) (hη : 0 < η)
    (hηδ : η < δ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχs : tsupport (fun s => (χ s : ℂ)) ⊆ Ioo 1 2) {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbs : tsupport (fun v => (b v : ℂ)) ⊆ Metric.ball 0 η) (z : (Space d × ℝ) × ℝ) :
    Integrable fun s : ℝ => cexp (I * (s * z.2 : ℝ)) * (χ s : ℂ) *
      graphExtension ψ (Metric.closedBall 0 η) (fun v => (b v : ℂ)) (s • z.1) := by
  have hχc : HasCompactSupport fun s => (χ s : ℂ) :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχs.trans Ioo_subset_Icc_self)
  have hG : Continuous (graphExtension ψ (Metric.closedBall 0 η) (fun v => (b v : ℂ))) :=
    continuous_graphExtension hψ hη hηδ (Complex.ofRealCLM.contDiff.comp hb) hbs
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hχc.mul_left.mul_right

/-- The extension of the cone over a cap bump is large on the box of the cap. -/
theorem exists_coneBox_lower_bound {ψ : Space d → ℝ} {δ η : ℝ} (hψ : IsConvexPhase ψ δ)
    (hη : 0 < η) (hηδ : η < δ) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s)
    (hχs : tsupport (fun s => (χ s : ℂ)) ⊆ Ioo 1 2) (hχz : ∀ s, s ∉ Ioo (1 : ℝ) 2 → χ s = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : Space d) (r : ℝ) (b : Space d → ℝ), 0 < r →
      Metric.closedBall p r ⊆ Metric.closedBall 0 η → ContDiff ℝ ∞ b →
      tsupport (fun v => (b v : ℂ)) ⊆ Metric.ball 0 η → (∀ v, 0 ≤ b v) →
      (∀ v ∈ Metric.closedBall p (r / 2), b v = 1) → (∀ v, v ∉ Metric.closedBall p r → b v = 0) →
      ∀ z ∈ coneBox (gradient ψ p) p (ψ p) c r,
        volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d * ∫ s, χ s ≤
          ‖coneGraph ψ (Metric.closedBall 0 η) χ b z‖ := by
  obtain ⟨K, hK, hT⟩ := exists_taylor_bound hψ.smooth hηδ
  refine ⟨(4 * (1 + K))⁻¹, by positivity, fun p r b hr hsub hb hbt hb0 hb1 hbs z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hz
  have hψc : ContinuousOn ψ (Metric.closedBall 0 η) :=
    hψ.smooth.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  have hint := integrable_coneGraph hψ hη hηδ hχ hχs hb hbt z
  set V : ℝ := volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d with hV
  -- the phase is small on the cap
  have hosc : ∀ s ∈ Ioo (1 : ℝ) 2, ∀ v ∈ Metric.closedBall p r,
      |s * (z.2 + (⟪z.1.1, v⟫ + z.1.2 * ψ v))| ≤ 1 := fun s hs v hv => by
    have h1 := abs_phase_sub_le hK (by positivity) hr
      (hT p (hsub (Metric.mem_closedBall_self hr.le)) v (hsub hv)) hv hz1
    have h2 : (4 * (1 + K))⁻¹ * (1 + K) = 1 / 4 := by
      field_simp
    rw [h2] at h1
    have h3 := abs_add_le (z.2 + (⟪z.1.1, p⟫ + z.1.2 * ψ p))
      ((⟪z.1.1, v⟫ + z.1.2 * ψ v) - (⟪z.1.1, p⟫ + z.1.2 * ψ p))
    rw [show z.2 + (⟪z.1.1, p⟫ + z.1.2 * ψ p) +
      ((⟪z.1.1, v⟫ + z.1.2 * ψ v) - (⟪z.1.1, p⟫ + z.1.2 * ψ p)) =
        z.2 + (⟪z.1.1, v⟫ + z.1.2 * ψ v) by ring] at h3
    rw [abs_mul, abs_of_pos (by linarith [hs.1])]
    have h4 : |z.2 + (⟪z.1.1, v⟫ + z.1.2 * ψ v)| ≤ 1 / 2 := by linarith
    nlinarith [hs.2, hs.1, abs_nonneg (z.2 + (⟪z.1.1, v⟫ + z.1.2 * ψ v))]
  -- a lower bound for the real part of the radial integrand
  have hpt : ∀ s, V * χ s ≤ (cexp (I * (s * z.2 : ℝ)) * (χ s : ℂ) *
      graphExtension ψ (Metric.closedBall 0 η) (fun v => (b v : ℂ)) (s • z.1)).re := fun s => by
    by_cases hs : s ∈ Ioo (1 : ℝ) 2
    · rw [mul_right_comm (cexp _), exp_mul_graphExtension, re_mul_ofReal]
      refine mul_le_mul_of_nonneg_right ?_ (hχ0 s)
      exact le_re_integral_bump (isCompact_closedBall _ _)
        (φ := fun v => s * (z.2 + (⟪z.1.1, v⟫ + z.1.2 * ψ v))) (by fun_prop) hsub hr hb.continuous
        hb0 hb1 hbs (hosc s hs)
    · simp [hχz s hs]
  have hχi : Integrable χ := by
    have hχc : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
        fun s hs => ?_
      by_contra h
      exact hs (hχz s fun h' => h (Ioo_subset_Icc_self h'))
    exact hχ.integrable_of_hasCompactSupport hχc
  refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
  rw [coneGraph, ← integral_const_mul]
  refine (integral_mono (hχi.const_mul V) hint.re hpt).trans (le_of_eq ?_)
  exact integral_re hint

end ReverseSquareKnapp
