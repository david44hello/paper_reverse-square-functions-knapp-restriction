-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Necessary
public import ReverseSquareKnapp.Knapp.ConeUpper.Radial
public import ReverseSquareKnapp.Knapp.NecessaryCone.Boxes

/-! # Modulated sums of caps on the cone -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

section ConeCapSum

variable {d J : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))
  (ψ : Space d → ℝ)

/-- A sum of densities `h j * b j` in chart coordinates at the radius `s`, the `j`-th one modulated
so that its extension from the cone is translated by `τ j`. -/
noncomputable def coneCapSum (τ : Fin J → (Space d × ℝ) × ℝ) (h : Fin J → ℝ)
    (b : Fin J → Space d → ℝ) (s : ℝ) (v : Space d) : ℂ :=
  ∑ j, cexp (-(I * (s * ((τ j).2 + (⟪(τ j).1.1, v⟫ + (τ j).1.2 * ψ v)) : ℝ))) *
    ((h j : ℂ) * (b j v : ℂ))

theorem norm_coneCapSum_le (τ : Fin J → (Space d × ℝ) × ℝ) {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    {b : Fin J → Space d → ℝ} (hb0 : ∀ j v, 0 ≤ b j v) (hb1 : ∀ j v, b j v ≤ 1) (s : ℝ)
    (v : Space d) : ‖coneCapSum ψ τ h b s v‖ ≤ ∑ j, h j := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_modulated _ _ _ (hh j) (hb0 j v)]
  exact mul_le_of_le_one_right (hh j) (hb1 j v)

theorem norm_coneCapSum_le_of_mem (τ : Fin J → (Space d × ℝ) × ℝ) {h : Fin J → ℝ}
    (hh : ∀ j, 0 ≤ h j) {b : Fin J → Space d → ℝ} (hb0 : ∀ j v, 0 ≤ b j v)
    (hb1 : ∀ j v, b j v ≤ 1) {j : Fin J} (s : ℝ) {v : Space d} (hv : ∀ i, i ≠ j → b i v = 0) :
    ‖coneCapSum ψ τ h b s v‖ ≤ h j := by
  rw [coneCapSum, Finset.sum_eq_single j (fun i _ hij => by simp [hv i hij]) (by simp),
    norm_modulated _ _ _ (hh j) (hb0 j v)]
  exact mul_le_of_le_one_right (hh j) (hb1 j v)

theorem coneCapSum_eq_zero (τ : Fin J → (Space d × ℝ) × ℝ) (h : Fin J → ℝ)
    {b : Fin J → Space d → ℝ} (s : ℝ) {v : Space d} (hv : ∀ i, b i v = 0) :
    coneCapSum ψ τ h b s v = 0 := by
  simp [coneCapSum, hv]

variable {ψ}

theorem continuousOn_coneCapSum {D : Set (Space d)} (hψ : ContinuousOn ψ D)
    (τ : Fin J → (Space d × ℝ) × ℝ) (h : Fin J → ℝ) {b : Fin J → Space d → ℝ}
    (hb : ∀ j, Continuous (b j)) :
    ContinuousOn (fun y : ℝ × Space d => coneCapSum ψ τ h b y.1 y.2) (univ ×ˢ D) := by
  have hψ' : ContinuousOn (fun y : ℝ × Space d => ψ y.2) (univ ×ˢ D) :=
    hψ.comp continuousOn_snd fun y hy => hy.2
  unfold coneCapSum
  refine continuousOn_finsetSum _ fun j _ => ?_
  have := hb j
  fun_prop

/-- The data on the cone: the modulated sum of caps, times a radial bump, in chart coordinates. -/
noncomputable def coneData (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))
    (ψ : Space d → ℝ) (η : ℝ) (k : Space d → ℝ) (χ : ℝ → ℝ) (τ : Fin J → (Space d × ℝ) × ℝ)
    (h : Fin J → ℝ) (b : Fin J → Space d → ℝ) (y : ℝ × Space (d + 1)) : ℂ :=
  (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator (fun ξ =>
    ((χ y.1 * (y.1 ^ (d + 1 - 2))⁻¹ : ℝ) : ℂ) * coneCapSum ψ τ h b y.1 (chartProj O ξ₀ ξ) *
      (k (chartProj O ξ₀ ξ) : ℂ)) y.2

/-- A jointly continuous function in chart coordinates is measurable on the cone. -/
theorem measurable_indicator_chart {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    {G : ℝ × Space d → ℂ} (hG : ContinuousOn G (univ ×ˢ Metric.closedBall 0 η)) :
    Measurable (((univ : Set ℝ) ×ˢ (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η)).indicator
      fun y => G (y.1, chartProj O ξ₀ y.2)) := by
  classical
  have hm : MeasurableSet (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η) :=
    measurableSet_graph_image O ξ₀ (isCompact_closedBall 0 η) hψ
  have hP : Continuous fun y : ℝ × Space (d + 1) => (y.1, chartProj O ξ₀ y.2) :=
    continuous_fst.prodMk ((continuous_chartProj O ξ₀).comp continuous_snd)
  have hmaps : MapsTo (fun y : ℝ × Space (d + 1) => (y.1, chartProj O ξ₀ y.2))
      (univ ×ˢ (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η))
      (univ ×ˢ Metric.closedBall 0 η) := by
    rintro y ⟨-, v, hv, hvy⟩
    refine ⟨mem_univ _, ?_⟩
    change chartProj O ξ₀ y.2 ∈ _
    rwa [← hvy, chartProj_graphPoint]
  have h1 := hG.comp hP.continuousOn hmaps
  rw [← piecewise_eq_indicator]
  exact h1.measurable_piecewise continuousOn_const (MeasurableSet.univ.prod hm)

theorem measurable_radial_factor {χ : ℝ → ℝ} (hχ : Continuous χ) (m : ℕ) :
    Measurable fun s : ℝ => ((χ s * (s ^ m)⁻¹ : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (hχ.measurable.mul (measurable_id.pow_const m).inv)

theorem coneData_eq (η : ℝ) (k : Space d → ℝ) (χ : ℝ → ℝ) (τ : Fin J → (Space d × ℝ) × ℝ)
    (h : Fin J → ℝ) (b : Fin J → Space d → ℝ) (y : ℝ × Space (d + 1)) :
    coneData O ξ₀ ψ η k χ τ h b y = ((χ y.1 * (y.1 ^ (d + 1 - 2))⁻¹ : ℝ) : ℂ) *
      ((univ : Set ℝ) ×ˢ (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η)).indicator
        (fun y => coneCapSum ψ τ h b y.1 (chartProj O ξ₀ y.2)) y *
          (k (chartProj O ξ₀ y.2) : ℂ) := by
  by_cases hξ : y.2 ∈ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η
  · have hξ' : y ∈ (univ : Set ℝ) ×ˢ (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η) :=
      ⟨mem_univ _, hξ⟩
    rw [indicator_of_mem hξ', coneData, indicator_of_mem hξ]
  · have hξ' : y ∉ (univ : Set ℝ) ×ˢ (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η) :=
      fun h => hξ h.2
    rw [indicator_of_notMem hξ', coneData, indicator_of_notMem hξ, mul_zero, zero_mul]

theorem measurable_coneData {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    {k : Space d → ℝ} (hk : Measurable k) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (τ : Fin J → (Space d × ℝ) × ℝ) (h : Fin J → ℝ) {b : Fin J → Space d → ℝ}
    (hb : ∀ j, Continuous (b j)) : Measurable (coneData O ξ₀ ψ η k χ τ h b) := by
  have h2 := measurable_indicator_chart O ξ₀ hψ (continuousOn_coneCapSum hψ τ h hb)
  have h3 : Measurable fun y : ℝ × Space (d + 1) => (k (chartProj O ξ₀ y.2) : ℂ) :=
    Complex.measurable_ofReal.comp
      (hk.comp ((continuous_chartProj O ξ₀).measurable.comp measurable_snd))
  have h4 : Measurable fun y : ℝ × Space (d + 1) => ((χ y.1 * (y.1 ^ (d + 1 - 2))⁻¹ : ℝ) : ℂ) :=
    (measurable_radial_factor hχ _).comp measurable_fst
  rw [funext (coneData_eq O ξ₀ (ψ := ψ) η k χ τ h b)]
  exact (h4.mul h2).mul h3

/-- The radial factor of the data is at most one. -/
theorem abs_radial_factor_le {χ : ℝ → ℝ} (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, χ s ≤ 1)
    (hχz : ∀ s, s ∉ Ioo (1 : ℝ) 2 → χ s = 0) (m : ℕ) (s : ℝ) :
    ‖((χ s * (s ^ m)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  by_cases hs : s ∈ Ioo (1 : ℝ) 2
  · have h1 : 1 ≤ s ^ m := one_le_pow₀ hs.1.le
    have h2 : 0 ≤ (s ^ m)⁻¹ := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (hχ0 s) h2)]
    exact (mul_le_of_le_one_left h2 (hχ1 s)).trans (inv_le_one_of_one_le₀ h1)
  · simp [hχz s hs]

theorem norm_coneData_le {η : ℝ} {k : Space d → ℝ} (hk0 : ∀ v, 0 ≤ k v) (hk1 : ∀ v, k v ≤ 1)
    {χ : ℝ → ℝ} (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, χ s ≤ 1)
    (hχz : ∀ s, s ∉ Ioo (1 : ℝ) 2 → χ s = 0) (τ : Fin J → (Space d × ℝ) × ℝ) (h : Fin J → ℝ)
    (b : Fin J → Space d → ℝ) (y : ℝ × Space (d + 1)) :
    ‖coneData O ξ₀ ψ η k χ τ h b y‖ ≤ ‖coneCapSum ψ τ h b y.1 (chartProj O ξ₀ y.2)‖ := by
  refine (norm_indicator_le_norm_self _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real (k _), Real.norm_of_nonneg (hk0 _)]
  have h1 := abs_radial_factor_le hχ0 hχ1 hχz (d + 1 - 2) y.1
  refine (mul_le_of_le_one_right (by positivity) (hk1 _)).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem fst_mem_of_coneData_ne_zero {η : ℝ} {k : Space d → ℝ} {χ : ℝ → ℝ}
    (hχz : ∀ s, s ∉ Ioo (1 : ℝ) 2 → χ s = 0) {τ : Fin J → (Space d × ℝ) × ℝ} {h : Fin J → ℝ}
    {b : Fin J → Space d → ℝ} {y : ℝ × Space (d + 1)}
    (hy : coneData O ξ₀ ψ η k χ τ h b y ≠ 0) : y.1 ∈ Ioo (1 : ℝ) 2 := by
  by_contra hs
  refine hy ?_
  simp [coneData, hχz _ hs]

theorem snd_mem_of_coneData_ne_zero {η : ℝ} {k : Space d → ℝ} {χ : ℝ → ℝ}
    {τ : Fin J → (Space d × ℝ) × ℝ} {h : Fin J → ℝ} {b : Fin J → Space d → ℝ}
    {y : ℝ × Space (d + 1)} (hy : coneData O ξ₀ ψ η k χ τ h b y ≠ 0) :
    y.2 ∈ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η := by
  by_contra hs
  exact hy (indicator_of_notMem hs _)

/-- The extension from the patch at a fixed radius. -/
theorem integral_coneCapSum {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    (τ : Fin J → (Space d × ℝ) × ℝ) (h : Fin J → ℝ) {b : Fin J → Space d → ℝ}
    (hb : ∀ j, Continuous (b j)) (s : ℝ) (x : Space (d + 1)) (t : ℝ) :
    cexp (I * (s * t : ℝ)) * ∫ v in Metric.closedBall 0 η,
        cexp (I * (⟪s • x, graphPoint O ξ₀ ψ v⟫ : ℝ)) * coneCapSum ψ τ h b s v =
      ∑ j, (h j : ℂ) * (cexp (I * (s * (coneCoord O ξ₀ (x, t) - τ j).2 : ℝ)) *
        graphExtension ψ (Metric.closedBall 0 η) (fun v => (b j v : ℂ))
          (s • (coneCoord O ξ₀ (x, t) - τ j).1)) := by
  have hΓ := continuousOn_graphPoint O ξ₀ hψ
  simp_rw [coneCapSum, Finset.mul_sum]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [exp_mul_graphExtension, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have h1 := inner_frame_graphPoint O ξ₀ ψ x v
    simp only
    rw [real_inner_smul_left, h1]
    simp only [coneCoord, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
    have e : ∀ A B C z w : ℂ, cexp A * (cexp B * (cexp C * (z * w))) =
        z * (cexp (A + B + C) * w) := fun A B C z w => by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [e]
    congr 3
    push_cast
    ring
  · intro j _
    have := hb j
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)

/-- The extension of the data from the cone is a sum of translated outputs. -/
theorem coneExtension_coneData {S : Set (Space (d + 1))} [IsFiniteMeasure (areaMeasure S)]
    {δ η : ℝ} (hψ : IsConvexPhase ψ δ) (hη : 0 < η) (hηδ : η < δ)
    (hS : graphPoint O ξ₀ ψ '' Metric.closedBall 0 η ⊆ S)
    {k : Space d → ℝ} (hkm : Measurable k) (hk0 : ∀ v, 0 ≤ k v) (hk1 : ∀ v, k v ≤ 1)
    (hk : ∀ F : Space d → ℂ, ContinuousOn F (Metric.closedBall 0 η) →
        ∫ ξ in graphPoint O ξ₀ ψ '' Metric.closedBall 0 η,
            F (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ) ∂μHE[d] =
          ∫ v in Metric.closedBall 0 η, F v)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, χ s ≤ 1)
    (hχs : tsupport (fun s => (χ s : ℂ)) ⊆ Ioo 1 2) (hχz : ∀ s, s ∉ Ioo (1 : ℝ) 2 → χ s = 0)
    (τ : Fin J → (Space d × ℝ) × ℝ) {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    {b : Fin J → Space d → ℝ} (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hb0 : ∀ j v, 0 ≤ b j v)
    (hb1 : ∀ j v, b j v ≤ 1)
    (hbs : ∀ j, tsupport (fun v => (b j v : ℂ)) ⊆ Metric.ball 0 η) (z : Space (d + 1) × ℝ) :
    coneExtension S (coneData O ξ₀ ψ η k χ τ h b) z =
      ∑ j, (h j : ℂ) * coneGraph ψ (Metric.closedBall 0 η) χ (b j) (coneCoord O ξ₀ z - τ j) := by
  obtain ⟨x, t⟩ := z
  have hψD : ContinuousOn ψ (Metric.closedBall 0 η) :=
    hψ.smooth.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  have hbc : ∀ j, Continuous (b j) := fun j => (hb j).continuous
  have hR : ∀ y, coneData O ξ₀ ψ η k χ τ h b y ≠ 0 →
      y ∈ (coneShell 1 : Set (ℝ × Space (d + 1))) := fun y hy => by
    have h1 := fst_mem_of_coneData_ne_zero O ξ₀ hχz hy
    refine ⟨?_, ?_⟩
    · push_cast
      linarith [h1.1]
    · push_cast
      linarith [h1.2]
  rw [coneExtension_eq_integral (measurable_coneData O ξ₀ hψD hkm hχ τ h hbc)
    (fun y => (norm_coneData_le O ξ₀ hk0 hk1 hχ0 hχ1 hχz τ h b y).trans
      (norm_coneCapSum_le ψ τ hh hb0 hb1 _ _)) hR]
  -- the integrand at a fixed radius
  have hpt : ∀ s ∈ Ioi (0 : ℝ), cexp (I * (⟪t, s⟫ : ℝ)) *
      radialPart S (coneData O ξ₀ ψ η k χ τ h b) s x =
      ∑ j, (h j : ℂ) * (cexp (I * (s * (coneCoord O ξ₀ (x, t) - τ j).2 : ℝ)) * (χ s : ℂ) *
        graphExtension ψ (Metric.closedBall 0 η) (fun v => (b j v : ℂ))
          (s • (coneCoord O ξ₀ (x, t) - τ j).1)) := fun s hs => by
    have hs0 : (0 : ℝ) < s := hs
    have hc : ContinuousOn (coneCapSum ψ τ h b s) (Metric.closedBall 0 η) :=
      (continuousOn_coneCapSum hψD τ h hbc).comp
        (f := fun v => (s, v)) (by fun_prop) fun v hv => ⟨mem_univ _, hv⟩
    have h1 := extension_chart O ξ₀ hψD hS hk
      (G := fun v => ((χ s * (s ^ (d + 1 - 2))⁻¹ : ℝ) : ℂ) * coneCapSum ψ τ h b s v)
      (continuousOn_const.mul hc) (s • x)
    have h2 : radialPart S (coneData O ξ₀ ψ η k χ τ h b) s x = (χ s : ℂ) *
        ∫ v in Metric.closedBall 0 η, cexp (I * (⟪s • x, graphPoint O ξ₀ ψ v⟫ : ℝ)) *
          coneCapSum ψ τ h b s v := by
      rw [radialPart]
      refine (congrArg _ h1).trans ?_
      simp_rw [mul_left_comm (cexp _)]
      rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      have : s ^ (d + 1 - 2) ≠ 0 := by positivity
      field_simp
    have h3 : (⟪t, s⟫ : ℝ) = s * t := by simp
    rw [h2, h3, mul_left_comm, integral_coneCapSum O ξ₀ hψD τ h hbc s x t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hint : ∀ j, Integrable fun s : ℝ => (h j : ℂ) *
      (cexp (I * (s * (coneCoord O ξ₀ (x, t) - τ j).2 : ℝ)) * (χ s : ℂ) *
        graphExtension ψ (Metric.closedBall 0 η) (fun v => (b j v : ℂ))
          (s • (coneCoord O ξ₀ (x, t) - τ j).1)) := fun j =>
    (integrable_coneGraph hψ hη hηδ hχ hχs (hb j) (hbs j) _).const_mul _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_finsetSum _ fun j _ => hint j]
  · simp_rw [integral_const_mul]
    rfl
  · intro s hs
    have h1 : χ s = 0 := hχz s fun h => hs (lt_trans one_pos h.1)
    simp [h1]

end ConeCapSum

end ReverseSquareKnapp
