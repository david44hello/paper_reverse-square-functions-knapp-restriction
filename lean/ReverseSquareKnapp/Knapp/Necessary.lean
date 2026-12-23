-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Charts
public import ReverseSquareKnapp.Knapp.LorentzBasic
public import ReverseSquareKnapp.Knapp.Decay
public import ReverseSquareKnapp.Knapp.Necessary.Bumps
public import ReverseSquareKnapp.Knapp.Necessary.Transfer

/-! # Necessity of `u ≤ w` -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-! ### A chart inside the patch, and the exponents -/

/-- A patch with relative interior contains the graph of a convex phase over a closed ball. -/
theorem exists_chart_in_patch {d : ℕ} {M S : Set (Space (d + 1))} (hS : IsEllipticPatch M S)
    (hint : HasRelativeInterior M S) :
    ∃ (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1)) (ψ : Space d → ℝ)
      (δ η : ℝ), IsConvexPhase ψ δ ∧ 0 < η ∧ η < δ ∧
        graphPoint O ξ₀ ψ '' Metric.closedBall 0 η ⊆ S := by
  obtain ⟨ξ₀, hξ₀, hnhds⟩ := hint
  obtain ⟨O, ψ, δ, V, hψ, hψ0, -, -, -, hV⟩ :=
    exists_graph_chart (hS.subset hξ₀) (hS.definite ξ₀ hξ₀)
  obtain ⟨U, hUo, hUξ, hUS⟩ := mem_nhdsWithin.1 hnhds
  have h0 : (0 : Space d) ∈ Metric.ball (0 : Space d) δ := Metric.mem_ball_self hψ.pos
  have hcont : ContinuousAt (graphPoint O ξ₀ ψ) 0 :=
    (continuousOn_graphPoint O ξ₀ hψ.smooth.continuousOn).continuousAt
      (Metric.isOpen_ball.mem_nhds h0)
  have hΓ0 : graphPoint O ξ₀ ψ 0 = ξ₀ := by
    have : (WithLp.toLp 2 ((0 : Space d), (0 : ℝ)) : WithLp 2 (Space d × ℝ)) = 0 := rfl
    rw [graphPoint, hψ0, this, map_zero, add_zero]
  have hpre : graphPoint O ξ₀ ψ ⁻¹' U ∈ 𝓝 (0 : Space d) :=
    hcont (by rw [hΓ0]; exact hUo.mem_nhds hUξ)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hpre
  have hmin : 0 < min ρ δ := lt_min hρ hψ.pos
  refine ⟨O, ξ₀, ψ, δ, min ρ δ / 2, hψ, by positivity, ?_, ?_⟩
  · linarith [min_le_right ρ δ]
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    refine hUS ⟨hρU ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      linarith [min_le_left ρ δ]
    · have hmem : graphPoint O ξ₀ ψ v ∈ graphPoint O ξ₀ ψ '' Metric.ball 0 δ :=
        mem_image_of_mem _ (by rw [mem_ball_zero_iff]; linarith [min_le_right ρ δ])
      rw [← hV] at hmem
      exact hmem.1

theorem knapp_exponents {d : ℕ} (hd : 1 ≤ d) {q a : ℝ} (hqa : IsKnappPair (d + 1) q a) :
    1 ≤ q ∧ 1 ≤ a ∧ 0 < (d : ℝ) / a ∧ 0 < ((d : ℝ) + 2) / q ∧
      -((d : ℝ) / a) + d = ((d : ℝ) + 2) / q := by
  obtain ⟨hq, ha⟩ := hqa
  push_cast at hq ha
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hq' : 2 * ((d : ℝ) + 1) / d < q := by simpa using hq
  have hq2 : 2 < q := lt_of_le_of_lt (by rw [le_div_iff₀ hdpos]; linarith) hq'
  have ha' : 1 / a = 1 - ((d : ℝ) + 2) / (d * q) := by
    rw [ha]; congr 2 <;> ring
  rw [div_lt_iff₀ hdpos] at hq'
  have hq0 : 0 < q := by linarith
  have h1 : ((d : ℝ) + 2) / (d * q) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h2 : 0 < ((d : ℝ) + 2) / (d * q) := by positivity
  have h3 : 0 < 1 / a := by rw [ha']; linarith
  have ha0 : 0 < a := one_div_pos.1 h3
  refine ⟨by linarith, ?_, by positivity, by positivity, ?_⟩
  · have h4 : 1 / a ≤ 1 := by rw [ha']; linarith
    rwa [div_le_one ha0] at h4
  · have h5 : (d : ℝ) / a = d * (1 / a) := by ring
    rw [h5, ha']
    field_simp
    ring

/-! ### Modulated sums of caps -/

section CapSum

variable {d J : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))
  (ψ : Space d → ℝ)

/-- A sum of densities `h j * b j` in chart coordinates, the `j`-th one modulated so that its
extension is translated by `τ j`. -/
noncomputable def capSum (τ : Fin J → Space d × ℝ) (h : Fin J → ℝ) (b : Fin J → Space d → ℝ)
    (v : Space d) : ℂ :=
  ∑ j, cexp (-(I * (⟪frameVec O (τ j), graphPoint O ξ₀ ψ v⟫ : ℝ))) * ((h j : ℂ) * (b j v : ℂ))

variable {ψ}

theorem continuousOn_capSum {D : Set (Space d)} (hψ : ContinuousOn ψ D) (τ : Fin J → Space d × ℝ)
    (h : Fin J → ℝ) {b : Fin J → Space d → ℝ} (hb : ∀ j, Continuous (b j)) :
    ContinuousOn (capSum O ξ₀ ψ τ h b) D := by
  have hΓ := continuousOn_graphPoint O ξ₀ hψ
  unfold capSum
  refine continuousOn_finsetSum _ fun j _ => ?_
  have := hb j
  fun_prop

theorem norm_modulated (s h b : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    ‖cexp (-(I * (s : ℂ))) * ((h : ℂ) * (b : ℂ))‖ = h * b := by
  rw [norm_mul, show -(I * (s : ℂ)) = ((-s : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul, ← ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hh hb)]

variable (ψ)

theorem norm_capSum_le (τ : Fin J → Space d × ℝ) {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    {b : Fin J → Space d → ℝ} (hb0 : ∀ j v, 0 ≤ b j v) (hb1 : ∀ j v, b j v ≤ 1) (v : Space d) :
    ‖capSum O ξ₀ ψ τ h b v‖ ≤ ∑ j, h j := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_modulated _ _ _ (hh j) (hb0 j v)]
  exact mul_le_of_le_one_right (hh j) (hb1 j v)

theorem norm_capSum_le_of_mem (τ : Fin J → Space d × ℝ) {h : Fin J → ℝ} (hh : ∀ j, 0 ≤ h j)
    {b : Fin J → Space d → ℝ} (hb0 : ∀ j v, 0 ≤ b j v) (hb1 : ∀ j v, b j v ≤ 1) {j : Fin J}
    {v : Space d} (hv : ∀ i, i ≠ j → b i v = 0) :
    ‖capSum O ξ₀ ψ τ h b v‖ ≤ h j := by
  rw [capSum, Finset.sum_eq_single j (fun i _ hij => by simp [hv i hij]) (by simp),
    norm_modulated _ _ _ (hh j) (hb0 j v)]
  exact mul_le_of_le_one_right (hh j) (hb1 j v)

theorem capSum_eq_zero (τ : Fin J → Space d × ℝ) (h : Fin J → ℝ)
    {b : Fin J → Space d → ℝ} {v : Space d} (hv : ∀ i, b i v = 0) :
    capSum O ξ₀ ψ τ h b v = 0 := by
  simp [capSum, hv]

variable {ψ}

/-- The extension of a modulated sum of caps is a sum of translated extensions from the graph. -/
theorem integral_capSum {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    (τ : Fin J → Space d × ℝ) (h : Fin J → ℝ) {b : Fin J → Space d → ℝ}
    (hb : ∀ j, Continuous (b j)) (x : Space (d + 1)) :
    ∫ v in Metric.closedBall 0 η, cexp (I * (⟪x, graphPoint O ξ₀ ψ v⟫ : ℝ)) *
        capSum O ξ₀ ψ τ h b v =
      ∑ j, cexp (I * (⟪x - frameVec O (τ j), ξ₀⟫ : ℝ)) * ((h j : ℂ) *
        graphExtension ψ (Metric.closedBall 0 η) (fun v => (b j v : ℂ))
          (frameCoord O x - τ j)) := by
  have hΓ := continuousOn_graphPoint O ξ₀ hψ
  simp_rw [capSum, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [graphExtension, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have e : ⟪x, graphPoint O ξ₀ ψ v⟫ = ⟪frameVec O (τ j), graphPoint O ξ₀ ψ v⟫ +
        ⟪x - frameVec O (τ j), ξ₀⟫ + (⟪(frameCoord O x - τ j).1, v⟫ +
          (frameCoord O x - τ j).2 * ψ v) := by
      have h1 := inner_frame_graphPoint O ξ₀ ψ (x - frameVec O (τ j)) v
      rw [frameCoord_sub, frameCoord_frameVec, inner_sub_left] at h1
      linarith
    simp only
    rw [e, ← mul_assoc, ← Complex.exp_add]
    have e2 : cexp (I * ((⟪x - frameVec O (τ j), ξ₀⟫ : ℝ) : ℂ)) * ((h j : ℂ) *
        (cexp (I * ((⟪(frameCoord O x - τ j).1, v⟫ + (frameCoord O x - τ j).2 * ψ v : ℝ) : ℂ)) *
          (b j v : ℂ))) = cexp (I * ((⟪x - frameVec O (τ j), ξ₀⟫ : ℝ) : ℂ) +
        I * ((⟪(frameCoord O x - τ j).1, v⟫ + (frameCoord O x - τ j).2 * ψ v : ℝ) : ℂ)) *
          ((h j : ℂ) * (b j v : ℂ)) := by
      rw [Complex.exp_add]; ring
    rw [e2]
    congr 2
    push_cast
    ring
  · intro j _
    have := hb j
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)

/-- On a translated box the `j`-th output dominates if the others are small there. -/
theorem le_norm_integral_capSum {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    (τ : Fin J → Space d × ℝ) (h : Fin J → ℝ) {b : Fin J → Space d → ℝ}
    (hb : ∀ j, Continuous (b j)) (x : Space (d + 1)) (j : Fin J) {ε N : ℝ}
    (hN : N ≤ ‖(h j : ℂ) * graphExtension ψ (Metric.closedBall 0 η) (fun v => (b j v : ℂ))
      (frameCoord O x - τ j)‖)
    (hε : ∑ i ∈ Finset.univ.erase j, ‖(h i : ℂ) * graphExtension ψ (Metric.closedBall 0 η)
      (fun v => (b i v : ℂ)) (frameCoord O x - τ i)‖ ≤ ε) :
    N - ε ≤ ‖∫ v in Metric.closedBall 0 η, cexp (I * (⟪x, graphPoint O ξ₀ ψ v⟫ : ℝ)) *
        capSum O ξ₀ ψ τ h b v‖ := by
  rw [integral_capSum O ξ₀ hψ τ h hb x, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hexp : ∀ (s : ℝ) (z : ℂ), ‖cexp (I * (s : ℂ)) * z‖ = ‖z‖ := fun s z => by
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
  refine le_trans ?_ (norm_sub_le_norm_add _ _)
  rw [hexp]
  refine sub_le_sub hN ((norm_sum_le _ _).trans ?_)
  simp_rw [hexp]
  exact hε

end CapSum

/-! ### Measurability and small conversions -/

theorem measurable_chart_fun {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) {ψ : Space d → ℝ} {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    {G : Space d → ℂ} (hG : ContinuousOn G (Metric.closedBall 0 η)) {k : Space d → ℝ}
    (hk : Measurable k) :
    Measurable ((graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
      fun ξ => G (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ)) := by
  classical
  have hm := measurableSet_graph_image O ξ₀ (isCompact_closedBall 0 η) hψ
  have hmaps : MapsTo (chartProj O ξ₀) (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η)
      (Metric.closedBall 0 η) := by
    rintro _ ⟨v, hv, rfl⟩
    rwa [chartProj_graphPoint]
  have h1 : ContinuousOn (fun ξ => G (chartProj O ξ₀ ξ))
      (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η) :=
    hG.comp (continuous_chartProj O ξ₀).continuousOn hmaps
  have h2 : Measurable ((graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
      fun ξ => G (chartProj O ξ₀ ξ)) := by
    rw [← piecewise_eq_indicator]
    exact h1.measurable_piecewise continuousOn_const hm
  have h3 : Measurable fun ξ => (k (chartProj O ξ₀ ξ) : ℂ) :=
    Complex.measurable_ofReal.comp (hk.comp (continuous_chartProj O ξ₀).measurable)
  have e : ((graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
      fun ξ => G (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ)) =
      fun ξ => (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
        (fun ξ => G (chartProj O ξ₀ ξ)) ξ * (k (chartProj O ξ₀ ξ) : ℂ) := by
    ext ξ
    by_cases h : ξ ∈ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, zero_mul]
  rw [e]
  exact h2.mul h3

theorem two_mul_toNNReal_le {x y : ℝ} (hx : 0 ≤ x) (h : 2 * x ≤ y) :
    2 * x.toNNReal ≤ y.toNNReal := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ hx, Real.coe_toNNReal _ (by linarith)]
  exact h

/-- Height to the power `a` times area of a cap is bounded. -/
theorem cap_mass_le {d : ℕ} {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) (L : ℝ≥0) (p : Space d) :
    ((r ^ (-((d : ℝ) / a))).toNNReal : ℝ≥0∞) ^ a * (L * volume (Metric.closedBall p r)) =
      L * volume (Metric.ball (0 : Space d) 1) := by
  have ha0 : 0 < a := by linarith
  have h1 : ((r ^ (-((d : ℝ) / a))).toNNReal : ℝ≥0∞) ^ a = ENNReal.ofReal ((r ^ d)⁻¹) := by
    change ENNReal.ofReal _ ^ a = _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha0.le, ← Real.rpow_mul hr.le,
      show -((d : ℝ) / a) * a = -(d : ℝ) by field_simp, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [h1, Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin,
    mul_left_comm (L : ℝ≥0∞), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- Height to the power `q` times volume of a box does not depend on the radius. -/
theorem box_mass_eq {d : ℕ} {q r c₂ A : ℝ} (hq : 1 ≤ q) (hr : 0 < r) (hc₂ : 0 < c₂) (hA : 0 < A) :
    ((c₂ * r ^ (((d : ℝ) + 2) / q)).toNNReal : ℝ≥0∞) ^ q *
        ENNReal.ofReal (A * r ^ (-((d : ℝ) + 2))) = ((c₂ ^ q * A).toNNReal : ℝ≥0∞) := by
  have hq0 : 0 < q := by linarith
  change ENNReal.ofReal _ ^ q * _ = ENNReal.ofReal _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hc₂.le (by positivity), ← Real.rpow_mul hr.le, div_mul_cancel₀ _ hq0.ne',
    Real.rpow_neg hr.le]
  congr 1
  have : 0 < r ^ ((d : ℝ) + 2) := by positivity
  field_simp

/-! ### The family of examples -/

theorem patch_necessary {d : ℕ} (hd : 1 ≤ d) {M S : Set (Space (d + 1))}
    (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S) {q a : ℝ}
    (hqa : IsKnappPair (d + 1) q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) (C : ℝ≥0)
    (hbound : ∀ g : Space (d + 1) → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLorentzNorm (extension S g) q w volume ≤ C * eLorentzNorm g a u (areaMeasure S)) :
    u ≤ w := by
  obtain ⟨O, ξ₀, ψ, δ, η, hψ, hη, hηδ, hΓS⟩ := exists_chart_in_patch hS hint
  obtain ⟨hq1, ha1, hα, hβ, hαβ⟩ := knapp_exponents hd hqa
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ₀ hψ.smooth hη hηδ
  obtain ⟨k, hkm, hk0, hk1, hk⟩ := exists_area_weight O ξ₀ hψ.smooth hη hηδ
  obtain ⟨c, hc, hlow⟩ := exists_box_lower_bound hψ.smooth hηδ
  obtain ⟨p, r, hr, hpr, hdisj, hgα, hgβ⟩ := exists_caps hd hη hα hβ
  choose b hbs hb0 hb1 hbone hbout hbsupp using fun j => exists_cap_bump (p j) (hr j)
  have hψD : ContinuousOn ψ (Metric.closedBall 0 η) :=
    hψ.smooth.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  have hprc : ∀ j, Metric.closedBall (p j) (r j) ⊆ Metric.closedBall 0 η := fun j =>
    (hpr j).trans Metric.ball_subset_closedBall
  set vd : ℝ := volume.real (Metric.ball (0 : Space d) 1) with hvd
  have hvd0 : 0 < vd := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  set c₂ : ℝ := vd / 2 ^ (d + 1) / 2 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set A : ℝ := 2 * c ^ (d + 1) * vd with hA
  have hA0 : 0 < A := by positivity
  have hKt : (L : ℝ≥0∞) * volume (Metric.ball (0 : Space d) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
  obtain ⟨C₁, hC₁⟩ := eLorentzNorm_levels_le (μ := areaMeasure S) ha1 hu
    ((L : ℝ≥0∞) * volume (Metric.ball (0 : Space d) 1)).toNNReal
  obtain ⟨c₁, hc₁, hlower⟩ := le_eLorentzNorm_levels (μ := (volume : Measure (Space (d + 1))))
    hq1 hw (κ := (c₂ ^ q * A).toNNReal) (Real.toNNReal_pos.2 (by positivity))
  refine index_le_of_growth hu hw hc₁ (C * C₁) fun J hJ => ?_
  -- the outputs, and the translations that separate them
  set h : Fin J → ℝ := fun j => r j ^ (-((d : ℝ) / a)) with hh
  have hh0 : ∀ j, 0 ≤ h j := fun j => Real.rpow_nonneg (hr j).le _
  set F : Fin J → Space d × ℝ → ℂ := fun j y => (h j : ℂ) *
    graphExtension ψ (Metric.closedBall 0 η) (fun v => (b j v : ℂ)) y with hF
  have hF0 : ∀ j, Tendsto (F j) (cocompact (Space d × ℝ)) (𝓝 0) := fun j => by
    have h1 := graphExtension_tendsto_zero hd hψ hη hηδ (b := fun v => (b j v : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hbs j)) ((hbsupp j).trans (hpr j))
    simpa using h1.const_mul (h j : ℂ)
  have hne : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j : Fin J => c₂ * r j ^ (((d : ℝ) + 2) / q)
  obtain ⟨τ, hτ⟩ := exists_separating_translations F hF0
    (fun j => knappBox (gradient ψ (p j)) c (r j)) (fun j => isBounded_knappBox _ _ _)
    (c₂ * r j₀ ^ (((d : ℝ) + 2) / q)) (mul_pos hc₂0 (Real.rpow_pos_of_pos (hr _) _))
  -- the input
  set G : Space d → ℂ := capSum O ξ₀ ψ τ h fun j : Fin J => b j with hG
  have hGc : ContinuousOn G (Metric.closedBall 0 η) :=
    continuousOn_capSum O ξ₀ hψD τ h fun j => (hbs j).continuous
  set g : Space (d + 1) → ℂ := (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
    fun ξ => G (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ) with hg
  have hgm : Measurable g := measurable_chart_fun O ξ₀ hψD hGc hkm
  have hgle : ∀ ξ, ‖g ξ‖ ≤ ‖G (chartProj O ξ₀ ξ)‖ := fun ξ => by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hk1 _)
  have hgB : ∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B := ⟨∑ j, h j, fun ξ =>
    (hgle ξ).trans (norm_capSum_le O ξ₀ ψ τ hh0 (fun j => hb0 j) (fun j => hb1 j) _)⟩
  have hdisj' : ∀ i j : ℕ, i ≠ j →
      Disjoint (Metric.closedBall (p i) (r i)) (Metric.closedBall (p j) (r j)) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hdisj i j h1
    · exact (hdisj j i h1).symm
  -- its Lorentz norm
  have hup : eLorentzNorm g a u (areaMeasure S) ≤
      C₁ * (J : ℝ≥0∞) ^ (if u = ⊤ then 0 else 1 / u.toReal) := by
    refine hC₁ J hJ (fun j => graphPoint O ξ₀ ψ '' Metric.closedBall (p j) (r j))
      (fun j => (h j).toNNReal) g (fun j => ?_) (fun i j hij => ?_) (fun j ξ hξ => ?_)
      (fun ξ hξ => ?_) (fun j => ?_) (fun i j hij => ?_)
    · exact measurableSet_graph_image O ξ₀ (isCompact_closedBall _ _) (hψD.mono (hprc j))
    · exact (disjoint_image_iff (graphPoint_injective O ξ₀ ψ)).2
        (hdisj' i j fun h1 => hij (Fin.ext h1))
    · obtain ⟨v, hv, rfl⟩ := hξ
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hgle _).trans ?_)
      rw [chartProj_graphPoint]
      refine norm_capSum_le_of_mem O ξ₀ ψ τ hh0 (fun j => hb0 j) (fun j => hb1 j) fun i hij => ?_
      exact hbout i v fun h1 =>
        Set.disjoint_left.1 (hdisj' i j fun h2 => hij (Fin.ext h2)) h1 hv
    · by_cases h1 : ξ ∈ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η
      · obtain ⟨v, hv, rfl⟩ := h1
        rw [← norm_le_zero_iff]
        refine (hgle _).trans (le_of_eq ?_)
        rw [chartProj_graphPoint, norm_eq_zero]
        refine capSum_eq_zero O ξ₀ ψ τ h fun i => hbout i v fun h2 => hξ ?_
        exact mem_iUnion.2 ⟨i, v, h2, rfl⟩
      · exact indicator_of_notMem h1 _
    · rw [ENNReal.coe_toNNReal hKt, ← cap_mass_le ha1 (hr j) L (p j)]
      gcongr
      exact (Measure.restrict_apply_le _ _).trans (hL _ (hprc j)).2
    · exact two_mul_toNNReal_le (hh0 i) (hgα i j hij)
  -- the Lorentz norm of the output
  have hdown : c₁ * (J : ℝ≥0∞) ^ (if w = ⊤ then 0 else 1 / w.toReal) ≤
      eLorentzNorm (extension S g) q w volume := by
    refine hlower J hJ
      (fun j => frameCoord O ⁻¹' ((fun y => y + -τ j.rev) ⁻¹'
        knappBox (gradient ψ (p j.rev)) c (r j.rev)))
      (fun j => (c₂ * r j.rev ^ (((d : ℝ) + 2) / q)).toNNReal) (extension S g)
      (fun j => Real.toNNReal_pos.2 (mul_pos hc₂0 (Real.rpow_pos_of_pos (hr _) _)))
      (fun j x hx => ?_) (fun j => ?_) (fun i j hij => ?_)
    · generalize j.rev = j at hx ⊢
      rw [mem_preimage, mem_preimage, ← sub_eq_add_neg] at hx
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hg, extension_chart O ξ₀ hψD hΓS hk hGc x]
      refine le_trans ?_ (le_norm_integral_capSum O ξ₀ hψD τ h (fun j => (hbs j).continuous) x j
        (N := 2 * (c₂ * r j ^ (((d : ℝ) + 2) / q)))
        (ε := c₂ * r j₀ ^ (((d : ℝ) + 2) / q)) ?_ ?_)
      · linarith [hj₀ j]
      · have h1 := hlow (p j) (r j) (b j) (hr j) (hprc j) (hbs j).continuous (hb0 j) (hbone j)
          (hbout j) _ hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh0 j)]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (hh0 j))
        rw [← hαβ, Real.rpow_add (hr j), Real.rpow_natCast, hc₂]
        ring
      · have h1 := hτ j _ hx
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
        rw [sub_add_cancel]
    · have hbm : MeasurableSet (knappBox (gradient ψ (p j.rev)) c (r j.rev)) :=
        (isClosed_knappBox _ _ _).measurableSet
      have hinv : (volume : Measure (Space d × ℝ)).IsAddRightInvariant := by
        rw [Measure.volume_eq_prod]
        infer_instance
      rw [(measurePreserving_frameCoord O).measure_preimage
          (hbm.preimage (measurable_add_const _)).nullMeasurableSet,
        measure_preimage_add_right, volume_knappBox _ hc (hr _), box_mass_eq hq1 (hr _) hc₂0 hA0]
    · refine two_mul_toNNReal_le (mul_nonneg hc₂0.le (Real.rpow_nonneg (hr _).le _)) ?_
      have h1 := hgβ j.rev i.rev (Fin.lt_def.1 (Fin.rev_lt_rev.2 hij))
      nlinarith
  refine hdown.trans ((hbound g hgm hgB).trans ?_)
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr

end ReverseSquareKnapp
