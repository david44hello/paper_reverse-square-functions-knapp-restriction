-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.ChartEstimate
public import ReverseSquareKnapp.Energy.ChartFamily
public import ReverseSquareKnapp.Energy.Crude
public import ReverseSquareKnapp.Energy.Local.Slope
public import ReverseSquareKnapp.Energy.Local.Integral
public import ReverseSquareKnapp.Energy.Local.Error

/-! # Section 2: from charts to one angular ball -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The periodic estimate for small `h` and for frequencies whose directions lie in one ball of radius
`2 h^{η/4}` about a point of the patch. -/
def LocalEstimate (n : ℕ) (Cn : ℝ) : Prop :=
  ∀ (φ : Space n → ℝ) (Ω K : Set (Space n)), IsHomogeneousPhase φ Ω →
    IsAngularPatch K Ω → ∀ c c₁ C₁ C₀ η L : ℝ, 0 < c → 0 < c₁ → 0 < η → η < 1 / 8 → 0 < L →
    ∃ (A : ℝ≥0) (h₀ : ℝ), 0 < h₀ ∧ h₀ < 1 ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (m : ℕ) (θ : Fin m → Space n) (Λ : Fin m → Finset (Space n))
      (a : Fin m → Space n → ℂ), ∀ θ₀ ∈ K, IsSeparatedFamily K (c * √h) θ →
      (∀ j, ∀ ξ ∈ Λ j, ξ ∈ spatialCap K h c₁ C₁ (C₀ * h ^ (1 / 2 - η)) (θ j) ∧
        ξ ∈ torusFrequencies O L ∧ ‖‖ξ‖⁻¹ • ξ - θ₀‖ ≤ 2 * h ^ (η / 4)) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1)
          (ENNReal.ofReal (2 * n / (n - 1)))
          ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1)))
        ≤ A * ENNReal.ofReal (h ^ (-(Cn * η))) *
          eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
            (ENNReal.ofReal (2 * n / (n - 1))) (volume.restrict (torusCell O L))

/-- The covector `(a₁, a₀)`. -/
noncomputable def affineVec {d : ℕ} (a₀ : ℝ) (a₁ : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun j => a₁ j) a₀ : Fin (d + 1) → ℝ)

theorem inner_affineVec_local {d : ℕ} (a₀ : ℝ) (a₁ : Space d) {ζ : Space (d + 1)}
    (hζ : height ζ ≠ 0) :
    ⟪affineVec a₀ a₁, ζ⟫ = height ζ * (a₀ + ⟪a₁, slope ζ⟫) := by
  have h1 : ⟪affineVec a₀ a₁, ζ⟫ = ⟪a₁, initPart ζ⟫ + a₀ * height ζ := by
    simp [PiLp.inner_apply, Fin.sum_univ_castSucc, affineVec, initPart, height, mul_comm]
  have h2 : initPart ζ = height ζ • slope ζ := by
    rw [slope_eq_smul_init, smul_smul, mul_inv_cancel₀ hζ, one_smul]
  rw [h1, h2, real_inner_smul_right]
  ring

/-- The difference of the phase and of the phase of the chart, for one frequency. -/
theorem abs_phase_sub_le_local {d : ℕ} {φ : Space (d + 1) → ℝ} {Ω : Set (Space (d + 1))}
    (hφ : IsHomogeneousPhase φ Ω) (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) {f : Space d → ℝ}
    {a₀ : ℝ} {a₁ : Space d} {r₀ Cm : ℝ} {k : ℕ}
    (hf : ∀ v, ‖v‖ ≤ r₀ → R (ofSlope 1 v) ∈ Ω ∧
      |φ (R (ofSlope 1 v)) - a₀ - ⟪a₁, v⟫ - f v| ≤ Cm * ‖v‖ ^ (k + 1))
    {ξ : Space (d + 1)} (h0 : 0 < height (R.symm ξ)) (h1 : ‖slope (R.symm ξ)‖ ≤ r₀) :
    |φ ξ - (⟪affineVec a₀ a₁, R.symm ξ⟫ + chartPhase f (R.symm ξ))| ≤
      height (R.symm ξ) * (Cm * ‖slope (R.symm ξ)‖ ^ (k + 1)) := by
  obtain ⟨h2, h3⟩ := hf _ h1
  have h4 : φ ξ = height (R.symm ξ) * φ (R (ofSlope 1 (slope (R.symm ξ)))) := by
    rw [← hφ.homogeneous _ h0 _ h2, ← map_smul, height_smul_ofSlope_local h0.ne',
      R.apply_symm_apply]
  rw [inner_affineVec_local a₀ a₁ h0.ne', chartPhase, h4]
  have h5 : height (R.symm ξ) * φ (R (ofSlope 1 (slope (R.symm ξ)))) -
      (height (R.symm ξ) * (a₀ + ⟪a₁, slope (R.symm ξ)⟫) +
        height (R.symm ξ) * f (slope (R.symm ξ))) =
      height (R.symm ξ) * (φ (R (ofSlope 1 (slope (R.symm ξ)))) - a₀ -
        ⟪a₁, slope (R.symm ξ)⟫ - f (slope (R.symm ξ))) := by ring
  rw [h5, abs_mul, abs_of_pos h0]
  gcongr

theorem norm_symm_sub_lastVec {d : ℕ} {R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)} {θ₀ : Space (d + 1)}
    (hR : R (lastVec d) = θ₀) (u : Space (d + 1)) : ‖R.symm u - lastVec d‖ = ‖u - θ₀‖ := by
  rw [← R.norm_map, map_sub, R.apply_symm_apply, hR]

/-- Height and slope of a frequency whose direction is close to the axis of the chart. -/
theorem frequency_geometry {d : ℕ} {R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)} {θ₀ : Space (d + 1)}
    (hR : R (lastVec d) = θ₀) {ξ : Space (d + 1)} (hξ : 0 < ‖ξ‖)
    (h : ‖‖ξ‖⁻¹ • ξ - θ₀‖ ≤ 1 / 2) :
    ‖ξ‖ / 2 ≤ height (R.symm ξ) ∧ height (R.symm ξ) ≤ ‖ξ‖ ∧
      ‖slope (R.symm ξ)‖ ≤ 4 * ‖‖ξ‖⁻¹ • ξ - θ₀‖ ∧
      ∀ θ, ‖θ - θ₀‖ ≤ 1 / 2 →
        ‖slope (R.symm ξ) - slope (R.symm θ)‖ ≤ 4 * ‖‖ξ‖⁻¹ • ξ - θ‖ := by
  set u : Space (d + 1) := R.symm (‖ξ‖⁻¹ • ξ) with hu
  have h1 : ‖u - lastVec d‖ = ‖‖ξ‖⁻¹ • ξ - θ₀‖ := norm_symm_sub_lastVec hR _
  have h2 : ‖u - lastVec d‖ ≤ 1 / 2 := h1.trans_le h
  have h3 : R.symm ξ = ‖ξ‖ • u := by
    rw [hu, ← map_smul, smul_smul, mul_inv_cancel₀ hξ.ne', one_smul]
  have h4 : slope (R.symm ξ) = slope u := by rw [h3, slope_smul_local hξ.ne']
  refine ⟨?_, ?_, ?_, fun θ hθ => ?_⟩
  · rw [h3, height_smul_local]
    have := half_le_height h2
    nlinarith
  · have := (le_abs_self _).trans (abs_height_le (R.symm ξ))
    rwa [R.symm.norm_map] at this
  · rw [h4, ← h1]
    exact norm_slope_le h2
  · rw [h4]
    refine (norm_slope_sub_le h2 ((norm_symm_sub_lastVec hR θ).trans_le hθ)).trans ?_
    rw [hu, ← map_sub, R.symm.norm_map]

/-- Smallness of `h` for the geometry of the caps. -/
theorem exists_small_local {η r₀ C₀ : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) (hr₀ : 0 < r₀) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ h, 0 < h → h < t → 2 * h ^ (η / 4) ≤ 1 / 4 ∧
      8 * h ^ (η / 4) ≤ r₀ ∧ |C₀| * h ^ (1 / 2 - η) ≤ 1 / 4 := by
  obtain ⟨t, ht0, ht1, Ht⟩ := exists_rpow_lt (e := η / 4)
    (t := min (1 / 8) (min (r₀ / 8) (1 / (4 * (|C₀| + 1))))) (by positivity) (by positivity)
  refine ⟨t, ht0, ht1, fun h hh hht => ?_⟩
  have h1 := (Ht h hh hht).le
  simp only [le_min_iff] at h1
  obtain ⟨h2, h3, h4⟩ := h1
  have h5 : h ^ (1 / 2 - η) ≤ h ^ (η / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hh (hht.trans ht1).le (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  calc |C₀| * h ^ (1 / 2 - η) ≤ (|C₀| + 1) * (1 / (4 * (|C₀| + 1))) := by
        gcongr
        · linarith
        · exact h5.trans h4
    _ = 1 / 4 := by field_simp

theorem critical_eq_local {d : ℕ} :
    2 * ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 1) = 2 * ((d : ℝ) + 1) / d := by
  push_cast
  rw [add_sub_cancel_right]

/-- The error of the phase of a frequency is `O(h^{2n})`. -/
theorem phase_error_le_pow {κ Cm s h ε C₁ N : ℝ} {k : ℕ} (hh : 0 < h) (hh1 : h < 1)
    (hCm : 0 < Cm) (hs : 0 ≤ s) (hκ0 : 0 ≤ κ) (hκ : h * κ ≤ C₁) (hsl : s ≤ 8 * h ^ ε)
    (hk : N + 1 ≤ (k + 1) * ε) :
    κ * (Cm * s ^ (k + 1)) ≤ |C₁| * Cm * 8 ^ (k + 1) * h ^ N := by
  have h1 : κ ≤ |C₁| * h⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hh, mul_comm]
    exact hκ.trans (le_abs_self _)
  have h2 : (h ^ ε) ^ (k + 1) = h ^ ((k + 1) * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    congr 1
    push_cast
    ring
  have h3 : h⁻¹ * h ^ ((k + 1) * ε) ≤ h ^ N := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
  calc κ * (Cm * s ^ (k + 1)) ≤ |C₁| * h⁻¹ * (Cm * (8 * h ^ ε) ^ (k + 1)) := by gcongr
    _ = |C₁| * Cm * 8 ^ (k + 1) * (h⁻¹ * h ^ ((k + 1) * ε)) := by
        rw [mul_pow, h2]
        ring
    _ ≤ _ := by gcongr

/-- Rotation to the last axis, removal of the affine part of the phase, and replacement of the phase by
the phase of a chart. -/
theorem localEstimate_of_chart {d : ℕ} (hd : 1 ≤ d) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (H : ChartEstimate d Cd) : LocalEstimate (d + 1) Cd := by
  intro φ Ω K hφ hK c c₁ C₁ C₀ η L hc hc₁ hη hη' hL
  have hn : 2 ≤ d + 1 := by omega
  have hp2 := two_le_critical hn
  rw [critical_eq_local] at hp2 ⊢
  obtain ⟨k, hk3, hk⟩ : ∃ k : ℕ, 3 ≤ k ∧ (2 * (d + 1) : ℕ) + 1 ≤ ((k : ℝ) + 1) * (η / 4) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (((2 * (d + 1) : ℕ) + 1) / (η / 4) : ℝ)
    refine ⟨k + 3, by omega, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hk
    push_cast at hk ⊢
    nlinarith
  obtain ⟨r₀, ϱ, w₀, c₀, Cm, C, hr₀, hw₀, hw₀1, hwϱ, hc₀, hCm, HF⟩ :=
    exists_chart_family hd hφ hK k hk3
  obtain ⟨A, h₁, hA, hh₁, hh₁1, HC⟩ := H ⟨r₀, ϱ, w₀, c₀, C, η / 4, η / 4, L, c₁ / 2, C₁, 8⟩
    ⟨hr₀, hw₀, hw₀1, hwϱ, hc₀, by simpa using hη, by simp only; linarith, by simpa using hη,
      by simp only; linarith, hL, by simpa using hc₁, by norm_num⟩
    (c / 2) (4 * |C₀|) η (by positivity) hη hη' rfl rfl
  obtain ⟨t, ht0, ht1, Ht⟩ := exists_small_local (C₀ := C₀) hη hη' hr₀
  obtain ⟨E, hE, HE⟩ := exists_phase_error (n := d + 1) hn (c := c) (C₁ := C₁)
    (G := |C₁| * Cm * 8 ^ (k + 1)) hc hL (by positivity) hp2
  refine ⟨(max A 1 + E).toNNReal, min h₁ t, by positivity, (min_le_left _ _).trans_lt hh₁1, ?_⟩
  intro h hh hhlt O m θ Λ a θ₀ hθ₀ hθ hΛ
  have hhh₁ := hhlt.trans_le (min_le_left _ _)
  have hh1 : h < 1 := hhh₁.trans hh₁1
  obtain ⟨hs1, hs2, hs3⟩ := Ht h hh (hhlt.trans_le (min_le_right _ _))
  obtain ⟨R, hR⟩ := exists_rotation_lastVec (hK.unit θ₀ hθ₀)
  have hRK : R (EuclideanSpace.single (Fin.last d) 1) ∈ K := by
    change R (lastVec d) ∈ K
    rw [hR]
    exact hθ₀
  obtain ⟨f, Lf, a₀, a₁, hchart, hf⟩ := HF R hRK
  -- the caps with frequencies
  obtain ⟨m', e, he, hne, hsum⟩ := exists_nonempty_family Λ
  have hθ' : IsSeparatedFamily K (c * √h) fun i => θ (e i) :=
    ⟨fun i => hθ.mem _, fun i j hij => hθ.separated _ _ (he.ne hij)⟩
  have hsum1 : (fun z : Space (d + 1) × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1) =
      fun z => ∑ i, periodicWave φ (Λ (e i)) (a (e i)) z.2 z.1 := by
    funext z
    refine (hsum (fun j => periodicWave φ (Λ j) (a j) z.2 z.1) fun j hj => ?_).symm
    simp [periodicWave, hj]
  have hsum2 : squareFunction (fun j => periodicWave φ (Λ j) (a j) 0) =
      squareFunction fun i => periodicWave φ (Λ (e i)) (a (e i)) 0 := by
    funext x
    rw [squareFunction, squareFunction]
    congr 1
    refine (hsum (fun j => ‖periodicWave φ (Λ j) (a j) 0 x‖ ^ 2) fun j hj => ?_).symm
    simp [periodicWave, hj]
  rw [hsum1, hsum2]
  set ψ : Space (d + 1) → ℝ := fun ξ =>
    ⟪affineVec a₀ a₁, R.symm ξ⟫ + chartPhase f (R.symm ξ) with hψ
  set Q : ℝ≥0∞ := eLpNorm (squareFunction fun i => periodicWave φ (Λ (e i)) (a (e i)) 0)
    (ENNReal.ofReal (2 * ((d : ℝ) + 1) / d)) (volume.restrict (torusCell O L)) with hQ
  -- geometry of the frequencies
  have hgeo : ∀ i, ∀ ξ ∈ Λ (e i), 0 < ‖ξ‖ ∧ ‖‖ξ‖⁻¹ • ξ - θ₀‖ ≤ 1 / 2 := by
    intro i ξ hξ
    obtain ⟨h1, -, h3⟩ := hΛ _ ξ hξ
    refine ⟨?_, by linarith⟩
    have := h1.1
    by_contra hc'
    have h4 : ‖ξ‖ = 0 := le_antisymm (not_lt.1 hc') (norm_nonneg _)
    rw [h4, mul_zero] at this
    linarith
  have hC₀h : C₀ * h ^ (1 / 2 - η) ≤ |C₀| * h ^ (1 / 2 - η) := by
    gcongr
    exact le_abs_self _
  have hcen : ∀ i, ‖θ (e i) - θ₀‖ ≤ 1 / 2 := by
    intro i
    obtain ⟨ξ, hξ⟩ := hne i
    obtain ⟨h1, -, h3⟩ := hΛ _ ξ hξ
    have h4 := h1.2.2.2
    have h5 := norm_sub_le_norm_sub_add_norm_sub (θ (e i)) (‖ξ‖⁻¹ • ξ) θ₀
    rw [norm_sub_rev (θ (e i)) (‖ξ‖⁻¹ • ξ)] at h5
    linarith
  -- the error of the phase
  have herr := HE hK.unit h hh hh1 O m' (fun i => θ (e i)) (fun i => Λ (e i)) (fun i => a (e i))
    φ ψ hθ' fun i ξ hξ => by
      obtain ⟨h1, h2, h3⟩ := hΛ _ ξ hξ
      obtain ⟨g1, g2⟩ := hgeo i ξ hξ
      obtain ⟨g3, g4, g5, -⟩ := frequency_geometry hR g1 g2
      have g6 : ‖slope (R.symm ξ)‖ ≤ 8 * h ^ (η / 4) := by linarith
      refine ⟨h1.2.1, h2, (abs_phase_sub_le_local hφ R hf (by linarith) (g6.trans hs2)).trans ?_⟩
      have h4 := phase_error_le_pow (κ := height (R.symm ξ)) (C₁ := C₁) hh hh1 hCm
        (norm_nonneg (slope (R.symm ξ))) (by linarith)
        (le_trans (by gcongr) h1.2.1) g6 hk
      rwa [Real.rpow_natCast] at h4
  -- the main part
  have hAh : 1 ≤ h ^ (-(Cd * η)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by nlinarith)
  have hD : 1 ≤ max A 1 * h ^ (-(Cd * η)) :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) hAh
  have hmain := eLpNorm_le_of_rotated (O := O) (R := R) hL (by linarith : 1 ≤ 2 * ((d : ℝ) + 1) / d)
    hD φ (chartPhase f) (affineVec a₀ a₁) (fun i => Λ (e i)) (fun i => a (e i))
    (fun i ξ hξ => (hΛ _ ξ hξ).2.1) (by
      refine (HC f Lf (hchart _ _ _ _ _ _) h hh hhh₁ (rotFrame O R) m'
        (fun i => slope (R.symm (θ (e i)))) (fun i => rotFreq R (Λ (e i)))
        (fun i ζ => a (e i) (R ζ)) (fun i j hij => ?_) (fun i ζ hζ => ?_)).trans ?_
      · have hu : ∀ i, ‖R.symm (θ (e i))‖ = 1 := fun i => by
          rw [R.symm.norm_map, hK.unit _ (hθ.mem _)]
        have hpos : ∀ i, 0 < height (R.symm (θ (e i))) := fun i => by
          have := half_le_height ((norm_symm_sub_lastVec hR (θ (e i))).trans_le (hcen i))
          linarith
        have h1 := norm_sub_le_slope (hu i) (hu j) (hpos i) (hpos j)
        rw [← map_sub, R.symm.norm_map] at h1
        have h2 := hθ'.separated i j hij
        linarith
      · obtain ⟨ξ, hξ, rfl⟩ := mem_rotFreq.1 hζ
        obtain ⟨h1, h2, h3⟩ := hΛ _ ξ hξ
        obtain ⟨g1, g2⟩ := hgeo i ξ hξ
        obtain ⟨g3, g4, g5, g6⟩ := frequency_geometry hR g1 g2
        refine ⟨mem_torusFrequencies_rotFrame h2, ?_, le_trans (by gcongr) h1.2.1, ?_, ?_⟩
        · have h4 := h1.1
          calc c₁ / 2 ≤ h * (‖ξ‖ / 2) := by linarith
            _ ≤ _ := by gcongr
        · change _ ≤ 8 * h ^ (η / 4)
          linarith
        · refine (g6 _ (hcen i)).trans ?_
          have h4 := h1.2.2.2
          linarith
      · refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun X =>
          Real.rpow_nonneg (squareFunction_nonneg_local _ _) _)
        gcongr
        exact le_max_left _ _)
  -- the sum
  have hsplit : (fun z : Space (d + 1) × ℝ => ∑ i, periodicWave φ (Λ (e i)) (a (e i)) z.2 z.1) =
      (fun z => ∑ i, periodicWave ψ (Λ (e i)) (a (e i)) z.2 z.1) +
      fun z => ∑ i, periodicWave φ (Λ (e i)) (a (e i)) z.2 z.1 -
        ∑ i, periodicWave ψ (Λ (e i)) (a (e i)) z.2 z.1 := by
    funext z
    simp only [Pi.add_apply]
    ring
  rw [hsplit]
  refine (eLpNorm_add_le ?_).trans ((add_le_add hmain herr).trans ?_)
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hE]
    refine mul_le_mul_left ?_ _
    change _ ≤ ENNReal.ofReal (max A 1 + E) * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith

end ReverseSquareKnapp
