-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.SurfaceFromSector.Phase

/-!
# Caps of the hypersurface lie in sectors of the cone
-/

@[expose] public section

namespace ReverseSquareKnapp.SurfaceSection

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {n : ℕ}

/-- The derivative at `θ` of a function vanishing on `M` near `θ` is a multiple of the normal. -/
theorem fderiv_eq_inner_normal {M : Set (Space n)} {θ μ : Space n} (hθ : θ ∈ M)
    (hμ : IsUnitNormal M θ μ) {F : Space n → ℝ} {F' : Space n →L[ℝ] ℝ}
    (hF : HasStrictFDerivAt F F' θ) (h0 : ∀ᶠ x in 𝓝 θ, x ∈ M → F x = 0) (v : Space n) :
    F' v = ⟪v, μ⟫ * F' μ := by
  obtain ⟨hμ1, U, ρ, hU, hker⟩ := hμ
  have hρ0 : ρ θ = 0 := (hU.zeroSet.subset ⟨hθ, hU.mem⟩).2
  have hρ : HasStrictFDerivAt ρ (fderiv ℝ ρ θ) θ :=
    (hU.smooth.contDiffAt (hU.isOpen.mem_nhds hU.mem)).hasStrictFDerivAt (by simp)
  have hFθ : F θ = 0 := h0.self_of_nhds hθ
  have hz : ∀ᶠ x in 𝓝[{x | ρ x = ρ θ}] θ, F x = F θ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h0,
      mem_nhdsWithin_of_mem_nhds (hU.isOpen.mem_nhds hU.mem)] with x h1 h2 h3
    rw [hFθ]
    exact h2 (hU.zeroSet.symm.subset ⟨h3, h1.trans hρ0⟩).1
  have hext : IsLocalExtrOn F {x | ρ x = ρ θ} θ := Or.inl (hz.mono fun x hx => hx.ge)
  obtain ⟨a, b, hab, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hρ hF
  have hsum' : ∀ v, a * fderiv ℝ ρ θ v + b * F' v = 0 := fun v => by
    simpa using congrArg (fun T : Space n →L[ℝ] ℝ => T v) hsum
  obtain ⟨w₀, hw₀⟩ : ∃ w, fderiv ℝ ρ θ w ≠ 0 := by
    by_contra! hcon
    exact hU.fderiv_ne_zero (ContinuousLinearMap.ext hcon)
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a = 0 := by
      have := hsum' w₀
      rw [zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hw₀
    exact hab (by rw [ha]; rfl)
  have key : ∀ v, ⟪v, μ⟫ * fderiv ℝ ρ θ w₀ = fderiv ℝ ρ θ v * ⟪w₀, μ⟫ := by
    intro v
    have h1 := hker (fderiv ℝ ρ θ w₀ • v - fderiv ℝ ρ θ v • w₀) (by
      simp only [map_sub, map_smul, smul_eq_mul]; ring)
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h1
    linarith
  have hμμ : ⟪μ, μ⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hμ1, one_pow]
  have hρv : fderiv ℝ ρ θ v = ⟪v, μ⟫ * fderiv ℝ ρ θ μ := by
    have h1 := key v
    have h2 := key μ
    rw [hμμ, one_mul] at h2
    have h3 : fderiv ℝ ρ θ v * fderiv ℝ ρ θ w₀ = ⟪v, μ⟫ * fderiv ℝ ρ θ μ * fderiv ℝ ρ θ w₀ := by
      calc _ = fderiv ℝ ρ θ v * ⟪w₀, μ⟫ * fderiv ℝ ρ θ μ := by rw [h2]; ring
        _ = _ := by rw [← h1]; ring
    exact mul_right_cancel₀ hw₀ h3
  have h1 := hsum' v
  have h2 := hsum' μ
  rw [hρv] at h1
  have h3 : b * F' v = b * (⟪v, μ⟫ * F' μ) := by linear_combination h1 - ⟪v, μ⟫ * h2
  exact mul_left_cancel₀ hb h3

/-- A function vanishing on `M` is small on caps of `M`. -/
theorem exists_cap_bound {M : Set (Space n)} {ω₀ : Space n} {F : Space n → ℝ}
    (hF : ContDiffAt ℝ 2 F ω₀) (h0 : ∀ᶠ x in 𝓝 ω₀, x ∈ M → F x = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ θ ∈ M, ‖θ - ω₀‖ < δ → ∀ μ, IsUnitNormal M θ μ →
      ∀ x, ‖x - ω₀‖ < δ → |F x| ≤ C * (|⟪x - θ, μ⟫| + ‖x - θ‖ ^ 2) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) ω₀ := hF.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  set B : ℝ := ‖fderiv ℝ F ω₀‖ + 1
  have hB : ∀ᶠ y in 𝓝 ω₀, ‖fderiv ℝ F y‖ < B :=
    h1.continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hF.eventually (by simp)).and (hB.and (h0.and ht)))
  refine ⟨δ, K + B, hδ, by positivity, fun θ hθ hθδ μ hμ x hx => ?_⟩
  have hθb : θ ∈ Metric.ball ω₀ δ := by rwa [Metric.mem_ball, dist_eq_norm]
  have hxb : x ∈ Metric.ball ω₀ δ := by rwa [Metric.mem_ball, dist_eq_norm]
  have hvan : ∀ᶠ y in 𝓝 θ, y ∈ M → F y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hθb] with y hy using (hball y hy).2.2.1
  have hFθ : F θ = 0 := (hball θ hθb).2.2.1 hθ
  have hs : HasStrictFDerivAt F (fderiv ℝ F θ) θ :=
    (hball θ hθb).1.hasStrictFDerivAt (by simp)
  have hn := fderiv_eq_inner_normal hθ hμ hs hvan (x - θ)
  have hconv : Convex ℝ (Metric.ball ω₀ δ ∩ Metric.closedBall θ ‖x - θ‖) :=
    (convex_ball _ _).inter (convex_closedBall _ _)
  have ht := hconv.norm_image_sub_le_of_norm_fderiv_le' (f := F) (φ := fderiv ℝ F θ)
    (C := K * ‖x - θ‖) (x := θ) (y := x)
    (fun y hy => (hball y hy.1).1.differentiableAt (by simp)) (fun y hy => by
      refine (hK.norm_sub_le (hball y hy.1).2.2.2 (hball θ hθb).2.2.2).trans ?_
      gcongr
      simpa [dist_eq_norm] using hy.2)
    ⟨hθb, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hxb, by simp [dist_eq_norm]⟩
  rw [hFθ, sub_zero, hn, Real.norm_eq_abs] at ht
  have hμn : |fderiv ℝ F θ μ| ≤ B := by
    have := (fderiv ℝ F θ).le_opNorm μ
    rw [hμ.1, mul_one, Real.norm_eq_abs] at this
    exact this.trans (hball θ hθb).2.1.le
  have hB0 : 0 ≤ B := by positivity
  have hK0 : (0 : ℝ) ≤ K := K.2
  have h2 : |⟪x - θ, μ⟫ * fderiv ℝ F θ μ| ≤ B * |⟪x - θ, μ⟫| := by
    rw [abs_mul, mul_comm]; gcongr
  have h3 : |F x| ≤ |F x - ⟪x - θ, μ⟫ * fderiv ℝ F θ μ| + |⟪x - θ, μ⟫ * fderiv ℝ F θ μ| := by
    simpa using abs_add_le (F x - ⟪x - θ, μ⟫ * fderiv ℝ F θ μ) (⟪x - θ, μ⟫ * fderiv ℝ F θ μ)
  have h4 := abs_nonneg ⟪x - θ, μ⟫
  have h5 := sq_nonneg ‖x - θ‖
  nlinarith [mul_nonneg hK0 h4, mul_nonneg hB0 h5]

/-! ### Directions -/

theorem norm_direction_sub_le {a b : Space n} (hb : 1 ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ := by
  have hb0 : 0 < ‖b‖ := by linarith
  have e : ‖b‖ • (‖a‖⁻¹ • a - ‖b‖⁻¹ • b) = (‖b‖ - ‖a‖) • (‖a‖⁻¹ • a) + (a - b) := by
    rw [smul_sub, smul_smul ‖b‖ ‖b‖⁻¹, mul_inv_cancel₀ hb0.ne', one_smul, sub_smul]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [smul_smul ‖a‖ ‖a‖⁻¹, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]; abel
  have h1 : ‖‖a‖⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  have h2 : ‖‖b‖ • (‖a‖⁻¹ • a - ‖b‖⁻¹ • b)‖ ≤ 2 * ‖a - b‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
    nlinarith [mul_le_mul h3 h1 (norm_nonneg _) (norm_nonneg _)]
  rw [norm_smul, norm_norm] at h2
  nlinarith [norm_nonneg (‖a‖⁻¹ • a - ‖b‖⁻¹ • b)]

theorem norm_sub_le_direction {ν a b : Space n} (hν : ‖ν‖ = 1) (ha : ⟪a, ν⟫ = 1) (hb : ⟪b, ν⟫ = 1) :
    ‖a - b‖ ≤ ‖a‖ * (1 + ‖b‖) * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (by rintro rfl; simp at ha)
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (by rintro rfl; simp at hb)
  set D := ‖a‖⁻¹ • a - ‖b‖⁻¹ • b with hD
  have h1 : |‖a‖⁻¹ - ‖b‖⁻¹| ≤ ‖D‖ := by
    have h2 : ⟪D, ν⟫ = ‖a‖⁻¹ - ‖b‖⁻¹ := by
      rw [hD, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ha, hb, mul_one, mul_one]
    rw [← h2]
    simpa [hν] using abs_real_inner_le_norm D ν
  have e : a - b = ‖a‖ • D - (‖a‖ * (‖a‖⁻¹ - ‖b‖⁻¹)) • b := by
    rw [hD, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul, mul_sub,
      mul_inv_cancel₀ ha0.ne', sub_smul, one_smul]
    abel
  calc ‖a - b‖ ≤ ‖‖a‖ • D‖ + ‖(‖a‖ * (‖a‖⁻¹ - ‖b‖⁻¹)) • b‖ := by
        rw [e]; exact norm_sub_le _ _
    _ = ‖a‖ * ‖D‖ + ‖a‖ * |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ := by
        rw [norm_smul, norm_smul, norm_mul, norm_norm, Real.norm_eq_abs]
    _ ≤ ‖a‖ * ‖D‖ + ‖a‖ * ‖D‖ * ‖b‖ := by gcongr
    _ = _ := by ring

/-! ### The local chart -/

/-- The point of the cone over `x` at height `s`, projected along `ν`. -/
noncomputable def conePoint (ν x : Space n) (s : ℝ) : Space n := x - ⟪x, ν⟫ • ν + s • ν

theorem inner_conePoint {ν : Space n} (hν : ‖ν‖ = 1) (x : Space n) (s : ℝ) :
    ⟪conePoint ν x s, ν⟫ = s := by
  rw [conePoint, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hν]
  ring

theorem abs_le_norm_conePoint {ν : Space n} (hν : ‖ν‖ = 1) (x : Space n) (s : ℝ) :
    |s| ≤ ‖conePoint ν x s‖ := by
  have := abs_real_inner_le_norm (conePoint ν x s) ν
  rwa [inner_conePoint hν, hν, mul_one] at this

theorem norm_conePoint_sub_le {ν : Space n} (hν : ‖ν‖ = 1) (x y : Space n) (s t : ℝ) :
    ‖conePoint ν x s - conePoint ν y t‖ ≤ 2 * ‖x - y‖ + |s - t| := by
  have e : conePoint ν x s - conePoint ν y t = (x - y) - ⟪x - y, ν⟫ • ν + (s - t) • ν := by
    rw [conePoint, conePoint, inner_sub_left, sub_smul, sub_smul]; abel
  have h1 : ‖⟪x - y, ν⟫ • ν‖ ≤ ‖x - y‖ := by
    rw [norm_smul, hν, mul_one]
    simpa [hν] using abs_real_inner_le_norm (x - y) ν
  have h2 : ‖(s - t) • ν‖ = |s - t| := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
  rw [e]
  have h3 := norm_add_le ((x - y) - ⟪x - y, ν⟫ • ν) ((s - t) • ν)
  have h4 := norm_sub_le (x - y) (⟪x - y, ν⟫ • ν)
  linarith

theorem slope_conePoint_one {ν : Space n} (hν : ‖ν‖ = 1) (x : Space n) :
    slope ν (conePoint ν x 1) = x - ⟪x, ν⟫ • ν := by
  rw [slope, inner_conePoint hν, conePoint]; simp

theorem conePhase_conePoint_one {ν : Space n} (hν : ‖ν‖ = 1) (g : Space n → ℝ) (x : Space n) :
    conePhase ν g (conePoint ν x 1) = g (x - ⟪x, ν⟫ • ν) := by
  rw [conePhase, slope_conePoint_one hν, inner_conePoint hν, one_mul]

/-- The unit vector in the direction of `x`. -/
noncomputable def direction (x : Space n) : Space n := ‖x‖⁻¹ • x

theorem norm_direction {x : Space n} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- Near a point with definite second fundamental form, the caps of the hypersurface, thickened in
the extra variable, lie in sectors of the cone `λ = - φ(ξ)` after the exchange isometry. -/
theorem exists_local_chart {M : Set (Space n)} {ω₀ : Space n} (hω₀ : ω₀ ∈ M)
    (h : HasDefiniteSecondForm M ω₀) :
    ∃ (ν : Space n) (φ : Space n → ℝ) (Ω K V : Set (Space n)) (L C₁ : ℝ), ‖ν‖ = 1 ∧
      IsHomogeneousPhase φ Ω ∧ IsAngularPatch K Ω ∧ IsOpen V ∧ ω₀ ∈ V ∧ 0 < L ∧
      (∀ θ ∈ M ∩ V, direction (conePoint ν θ 1) ∈ K) ∧
      (∀ θ ∈ M ∩ V, ∀ θ' ∈ M ∩ V, ‖θ - θ'‖ ≤
        L * ‖direction (conePoint ν θ 1) - direction (conePoint ν θ' 1)‖) ∧
      ∀ C₀ : ℝ, ∃ h₁ C : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ θ ∈ M ∩ V, ∀ μ,
        IsUnitNormal M θ μ → ∀ x ∈ surfaceCap θ μ (C₀ * √h) (C₀ * h), ∀ s : ℝ, |s - 1| ≤ h →
          conePoint ν x s ∈ Ω ∧ 1 / 2 ≤ ‖conePoint ν x s‖ ∧ ‖conePoint ν x s‖ ≤ C₁ ∧
          direction (conePoint ν x s) ∈ K ∧
          ‖direction (conePoint ν x s) - direction (conePoint ν θ 1)‖ ≤ C * √h ∧
          |⟪x, ν⟫ + φ (conePoint ν x s)| ≤ C * h := by
  obtain ⟨ν, g, W, hν, hW, hyW, hg, hpos, hgraph⟩ := exists_convex_graph hω₀ h
  set φ := conePhase ν g with hφdef
  set Ω := coneDomain ν W with hΩdef
  have hφ : IsHomogeneousPhase φ Ω := isHomogeneousPhase_conePhase hν hW hg hpos
  set ξ₀ := conePoint ν ω₀ 1 with hξ₀
  have hmem1 : ∀ x : Space n, x - ⟪x, ν⟫ • ν ∈ W → conePoint ν x 1 ∈ Ω := fun x hx =>
    ⟨by rw [inner_conePoint hν]; exact one_pos, by rwa [slope_conePoint_one hν]⟩
  have hξ₀Ω : ξ₀ ∈ Ω := hmem1 _ hyW
  have hge1 : ∀ x : Space n, 1 ≤ ‖conePoint ν x 1‖ := fun x => by
    simpa using abs_le_norm_conePoint hν x 1
  have hφat : ContDiffAt ℝ ∞ φ ξ₀ := hφ.smooth.contDiffAt (hφ.isOpen.mem_nhds hξ₀Ω)
  -- the angular patch
  have hu₀ : direction ξ₀ ∈ Ω :=
    hφ.cone _ (inv_pos.2 (one_pos.trans_le (hge1 ω₀))) _ hξ₀Ω
  obtain ⟨ε, hε, hεΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hφ.isOpen.mem_nhds hu₀)
  set K := Metric.closedBall (direction ξ₀) ε ∩ Metric.sphere 0 1 with hK
  have hKp : IsAngularPatch K Ω :=
    ⟨(isCompact_closedBall _ _).inter_right Metric.isClosed_sphere, fun x hx => hεΩ hx.1,
      fun x hx => by simpa using hx.2⟩
  -- the function vanishing on `M`
  set F : Space n → ℝ := fun x => ⟪x, ν⟫ + φ (conePoint ν x 1) with hF
  have hin : ContDiff ℝ ∞ (fun x : Space n => ⟪x, ν⟫) := contDiff_id.inner ℝ contDiff_const
  have hFs : ContDiffAt ℝ ∞ F ω₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun x => conePoint ν x 1) ω₀ :=
      ((contDiff_id.sub (hin.smul contDiff_const)).add contDiff_const).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun x => φ (conePoint ν x 1)) ω₀ :=
      ContDiffAt.comp (g := φ) ω₀ hφat h1
    exact hin.contDiffAt.add h2
  have hF0 : ∀ᶠ x in 𝓝 ω₀, x ∈ M → F x = 0 := by
    filter_upwards [hgraph] with x hx hxM
    have h1 := (hx hxM).2
    simp only [hF, hφdef, conePhase_conePoint_one hν]
    linarith
  obtain ⟨δ₀, CF, hδ₀, hCF, hcap⟩ := exists_cap_bound (hFs.of_le two_le_infty) hF0
  obtain ⟨LΦ, t, ht, hLip⟩ := (hφat.of_le (by simp : (1 : ℕ∞ω) ≤ _)).exists_lipschitzOnWith
  -- a common radius
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Filter.eventually_mem_set.2 ht).and (hφ.isOpen.eventually_mem hξ₀Ω))
  obtain ⟨δ₃, hδ₃, hF0'⟩ := Metric.eventually_nhds_iff_ball.1 hF0
  obtain ⟨δ, hδ, hd1, hd2, hd3, hd4, hd5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 3 * δ ≤ δ₂ ∧ δ ≤ δ₃ ∧
      6 * δ ≤ ε ∧ 3 * δ ≤ 1 := by
    refine ⟨min (min δ₀ (δ₂ / 3)) (min δ₃ (min (ε / 6) (1 / 3))), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · have := (min_le_left (min δ₀ (δ₂ / 3)) (min δ₃ (min (ε / 6) (1 / 3)))).trans
        (min_le_right _ _)
      linarith
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (min δ₀ (δ₂ / 3)) (min δ₃ (min (ε / 6) (1 / 3)))).trans
        ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    · have := (min_le_right (min δ₀ (δ₂ / 3)) (min δ₃ (min (ε / 6) (1 / 3)))).trans
        ((min_le_right _ _).trans (min_le_right _ _))
      linarith
  have hnear : ∀ (x : Space n) (s : ℝ), ‖x - ω₀‖ < δ → |s - 1| < δ →
      ‖conePoint ν x s - ξ₀‖ < 3 * δ := fun x s hx hs =>
    (norm_conePoint_sub_le hν x ω₀ s 1).trans_lt (by linarith)
  have hgood : ∀ (x : Space n) (s : ℝ), ‖x - ω₀‖ < δ → |s - 1| < δ →
      conePoint ν x s ∈ t ∧ conePoint ν x s ∈ Ω ∧ 1 / 2 ≤ ‖conePoint ν x s‖ ∧
        ‖conePoint ν x s‖ ≤ ‖ξ₀‖ + 1 ∧ direction (conePoint ν x s) ∈ K := by
    intro x s hx hs
    have h1 := hnear x s hx hs
    have h2 := hball (conePoint ν x s) (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have h3 : 1 / 2 ≤ ‖conePoint ν x s‖ := by
      refine le_trans ?_ (abs_le_norm_conePoint hν x s)
      have := (abs_lt.1 hs).1
      exact le_trans (by linarith) (le_abs_self s)
    have h4 : ‖conePoint ν x s‖ ≤ ‖ξ₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub ξ₀ (conePoint ν x s)
      rw [norm_sub_rev] at this
      linarith
    refine ⟨h2.1, h2.2, h3, h4, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have := norm_direction_sub_le (a := conePoint ν x s) (hge1 ω₀)
      exact this.trans (by linarith)
    · have : conePoint ν x s ≠ 0 := norm_pos_iff.1 (by linarith)
      simpa using norm_direction this
  have h11 : |(1 : ℝ) - 1| < δ := by simpa using hδ
  refine ⟨ν, φ, Ω, K, Metric.ball ω₀ (δ / 2), (1 + LΦ) * ((‖ξ₀‖ + 1) * (1 + (‖ξ₀‖ + 1))),
    ‖ξ₀‖ + 1, hν, hφ, hKp, Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    by positivity, ?_, ?_, ?_⟩
  · rintro θ ⟨-, hθ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    exact (hgood θ 1 (by linarith) h11).2.2.2.2
  · rintro θ ⟨hθM, hθ⟩ θ' ⟨hθM', hθ'⟩
    rw [Metric.mem_ball, dist_eq_norm] at hθ hθ'
    have g1 := hgood θ 1 (by linarith) h11
    have g2 := hgood θ' 1 (by linarith) h11
    have f1 : F θ = 0 := hF0' θ (by rw [Metric.mem_ball, dist_eq_norm]; linarith) hθM
    have f2 : F θ' = 0 := hF0' θ' (by rw [Metric.mem_ball, dist_eq_norm]; linarith) hθM'
    simp only [hF] at f1 f2
    set a := conePoint ν θ 1 with ha
    set b := conePoint ν θ' 1 with hb
    have e : θ - θ' = (a - b) + (⟪θ, ν⟫ - ⟪θ', ν⟫) • ν := by
      rw [ha, hb, conePoint, conePoint, sub_smul]; abel
    have l1 : |⟪θ, ν⟫ - ⟪θ', ν⟫| ≤ LΦ * ‖a - b‖ := by
      have := hLip.norm_sub_le g2.1 g1.1
      rw [Real.norm_eq_abs, norm_sub_rev b a] at this
      have e2 : ⟪θ, ν⟫ - ⟪θ', ν⟫ = φ b - φ a := by linarith
      rwa [e2]
    have l2 : ‖θ - θ'‖ ≤ (1 + LΦ) * ‖a - b‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
      linarith
    have l3 := norm_sub_le_direction hν (inner_conePoint hν θ 1) (inner_conePoint hν θ' 1)
    rw [← ha, ← hb] at l3
    have l4 : ‖a‖ * (1 + ‖b‖) ≤ (‖ξ₀‖ + 1) * (1 + (‖ξ₀‖ + 1)) := by
      gcongr
      · exact g1.2.2.2.1
      · exact g2.2.2.2.1
    refine l2.trans ?_
    rw [mul_assoc]
    gcongr
    refine l3.trans ?_
    unfold direction
    gcongr
  · intro C₀
    set C := max C₀ 1 with hC
    have hC1 : 1 ≤ C := le_max_right _ _
    have hC0 : 0 < C := one_pos.trans_le hC1
    set κ := δ / (2 * C) with hκ
    have hκ0 : 0 < κ := by positivity
    have hκδ : C * κ = δ / 2 := by rw [hκ]; field_simp
    have hκ1 : κ ≤ δ / 2 := by nlinarith
    refine ⟨κ ^ 2, (4 * C + 2) + (CF * (C + C ^ 2) + LΦ), by positivity,
      fun h hh hh1 θ hθ μ hμ x hx s hs => ?_⟩
    obtain ⟨hθM, hθ⟩ := hθ
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    have hsq : √h < κ := by
      rw [Real.sqrt_lt' hκ0]; exact hh1
    have hsq0 : 0 < √h := Real.sqrt_pos.2 hh
    have hsqq : √h * √h = h := Real.mul_self_sqrt hh.le
    have hhs : h ≤ √h := by nlinarith
    have hxθ : ‖x - θ‖ ≤ C * √h := hx.1.trans (by gcongr; exact le_max_left _ _)
    have hxμ : |⟪x - θ, μ⟫| ≤ C * h := hx.2.trans (by gcongr; exact le_max_left _ _)
    have hxω : ‖x - ω₀‖ < δ := by
      have h1 : ‖x - ω₀‖ ≤ ‖x - θ‖ + ‖θ - ω₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith
    have hsδ : |s - 1| < δ := by linarith
    have g1 := hgood x s hxω hsδ
    have g2 := hgood x 1 hxω h11
    refine ⟨g1.2.1, g1.2.2.1, g1.2.2.2.1, g1.2.2.2.2, ?_, ?_⟩
    · have h1 := norm_direction_sub_le (a := conePoint ν x s) (hge1 θ)
      have h2 := norm_conePoint_sub_le hν x θ s 1
      have h3 : ‖direction (conePoint ν x s) - direction (conePoint ν θ 1)‖
          ≤ (4 * C + 2) * √h := by
        refine h1.trans ?_
        nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsq0.le)
    · have h1 := hcap θ hθM (by linarith) μ hμ x (by linarith)
      have h2 : ‖x - θ‖ ^ 2 ≤ C ^ 2 * h := by
        calc ‖x - θ‖ ^ 2 ≤ (C * √h) ^ 2 := by gcongr
          _ = C ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh.le]
      have h3 : |F x| ≤ CF * (C + C ^ 2) * h := by
        calc |F x| ≤ CF * (|⟪x - θ, μ⟫| + ‖x - θ‖ ^ 2) := h1
          _ ≤ CF * (C * h + C ^ 2 * h) := by gcongr
          _ = _ := by ring
      have h4 : |φ (conePoint ν x s) - φ (conePoint ν x 1)| ≤ LΦ * h := by
        have h5 := hLip.norm_sub_le g1.1 g2.1
        have h6 : conePoint ν x s - conePoint ν x 1 = (s - 1) • ν := by
          rw [conePoint, conePoint, sub_smul]; abel
        rw [h6, norm_smul, hν, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h5
        exact h5.trans (by gcongr)
      have h5 : ⟪x, ν⟫ + φ (conePoint ν x s)
          = F x + (φ (conePoint ν x s) - φ (conePoint ν x 1)) := by simp only [hF]; ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      have h6 : 0 ≤ (4 * C + 2) * h := by positivity
      linarith

end ReverseSquareKnapp.SurfaceSection
