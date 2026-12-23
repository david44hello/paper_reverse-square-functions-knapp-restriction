-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Cutoff
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Geometry
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Wave

/-! # The estimate on one unit cube from the periodic estimate -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

variable {n : ℕ}

theorem cell_mono {L L' : ℝ} (h : L ≤ L') : cell n L ⊆ cell n L' :=
  fun _ hx i => ⟨(hx i).1, (hx i).2.trans_le h⟩

theorem continuous_periodicWave (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ) :
    Continuous fun z : Space n × ℝ => periodicWave φ Λ a z.2 z.1 := by
  unfold periodicWave
  fun_prop

theorem continuous_periodicWave_time (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ)
    (t : ℝ) : Continuous (periodicWave φ Λ a t) := by
  unfold periodicWave
  fun_prop

theorem periodicWave_zero (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ)
    (x : Space n) : periodicWave φ Λ a 0 x = ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪x, ξ⟫ : ℝ)) := by
  simp [periodicWave]

/-- Choice of a small loss parameter. -/
theorem exists_eta (Cn : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 8 ∧ Cn * η ≤ γ := by
  refine ⟨min (1 / 16) (γ / (|Cn| + 1)), by positivity, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · have h1 : 0 < |Cn| + 1 := by positivity
    calc Cn * min (1 / 16) (γ / (|Cn| + 1)) ≤ (|Cn| + 1) * (γ / (|Cn| + 1)) := by
          refine mul_le_mul ?_ (min_le_right _ _) (by positivity) h1.le
          linarith [le_abs_self Cn]
      _ = γ := by field_simp

/-- The data attached to one function: the finite frequency set and the coefficients of its
periodized cutoff, together with the comparison of the two waves. -/
theorem exists_periodic_data {φ : Space n → ℝ} {W : Set (Space n)} {κ : ℝ → 𝓢(Space n, ℂ)} {h : ℝ}
    (hh : 0 < h) (hκ : ∀ (t : ℝ) (ζ : Space n), h • ((2 * Real.pi) • ζ) ∈ W →
      𝓕 (κ t : Space n → ℂ) ζ = cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))))
    {χ : Space n → ℂ} (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C * wtr x) {ρ : ℝ}
    (hχF : ∀ (g : 𝓢(Space n, ℂ)) (ζ : Space n), 𝓕 (fun x => χ x * g x) ζ ≠ 0 →
      ∃ η, 𝓕 (g : Space n → ℂ) η ≠ 0 ∧ ‖ζ - η‖ ≤ ρ / (2 * Real.pi) / √h)
    {L : ℝ} (hL : 0 < L) {P P' : Set (Space n)} {R : ℝ}
    (hPP' : ∀ ξ₀ ∈ P, ∀ ξ, ‖ξ - ξ₀‖ ≤ ρ / √h → ξ ∈ P') (hρ : 0 < ρ)
    (hP'R : ∀ ξ ∈ P', ‖ξ‖ ≤ R) (hP'W : ∀ ξ ∈ P', h • ξ ∈ W)
    (g : 𝓢(Space n, ℂ)) (hg : FourierSupportedIn g P) :
    ∃ (Λ : Finset (Space n)) (a : Space n → ℂ),
      (∀ ξ ∈ Λ, ξ ∈ P' ∧ ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L) ∧
      (∀ y, per L (fun y => χ y * g y) y = periodicWave φ Λ a 0 y) ∧
      ∀ t x, freeWave φ t g x - periodicWave φ Λ a t x =
        ∫ y, κ t (x - y) * (g y - per L (fun y => χ y * g y) y) := by
  classical
  have hgP : ∀ ζ, 𝓕 (g : Space n → ℂ) ζ ≠ 0 → (2 * Real.pi) • ζ ∈ P := by
    intro ζ hζ
    refine hg _ ?_
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hgW : ∀ ζ, 𝓕 (g : Space n → ℂ) ζ ≠ 0 → h • ((2 * Real.pi) • ζ) ∈ W := by
    intro ζ hζ
    refine hP'W _ (hPP' _ (hgP ζ hζ) _ ?_)
    rw [sub_self, norm_zero]
    positivity
  set Λ : Finset (Space n) := (finite_freq_le (n := n) hL R).toFinset.filter fun ξ => ξ ∈ P' with hΛ
  have hΛm : ∀ ξ, ξ ∈ Λ ↔
      (ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L ∧ ‖ξ‖ ≤ R) ∧ ξ ∈ P' := by
    intro ξ
    rw [hΛ, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
  set a : Space n → ℂ := fun ξ => ((L ^ n)⁻¹ : ℝ) •
    𝓕 (fun y => χ y * g y) ((2 * Real.pi)⁻¹ • ξ) with ha
  have hGb : ∀ x, ‖χ x * g x‖ ≤ C * SchwartzMap.seminorm ℝ 0 0 g * wtr x := by
    intro x
    rw [norm_mul]
    calc ‖χ x‖ * ‖g x‖ ≤ C * wtr x * SchwartzMap.seminorm ℝ 0 0 g := by
          gcongr
          · exact (norm_nonneg _).trans (hC x)
          · exact hC x
          · exact SchwartzMap.norm_le_seminorm ℝ g x
      _ = _ := by ring
  have hper : ∀ y, per L (fun y => χ y * g y) y = ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪y, ξ⟫ : ℝ)) := by
    refine per_eq_sum hL (hχ.mul g.continuous) hGb Λ (fun ξ hξ => ((hΛm ξ).1 hξ).1.1) ?_
    intro ξ hξ hne
    obtain ⟨η, hη, hd⟩ := hχF g _ hne
    have h1 : ξ ∈ P' := by
      refine hPP' _ (hgP η hη) ξ ?_
      have h2 : ξ - (2 * Real.pi) • η = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ - η) := by
        rw [smul_sub, two_pi_smul_inv]
      have h3 : 0 < 2 * Real.pi := by positivity
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos h3]
      calc 2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ - η‖
          ≤ 2 * Real.pi * (ρ / (2 * Real.pi) / √h) := by gcongr
        _ = ρ / √h := by
            rw [div_right_comm]
            field_simp
    exact (hΛm ξ).2 ⟨⟨hξ, hP'R ξ h1⟩, h1⟩
  refine ⟨Λ, a, fun ξ hξ => ⟨((hΛm ξ).1 hξ).2, ((hΛm ξ).1 hξ).1.1⟩, fun y => ?_, fun t x => ?_⟩
  · rw [hper, periodicWave_zero]
  · exact wave_sub_eq (hκ t) g hgW Λ (fun ξ hξ => hP'W ξ ((hΛm ξ).1 hξ).2) a hper x

/-- Adding the comparison errors of all caps. -/
theorem enorm_sum_le_of_sub {m : ℕ} {u v d : Fin m → ℂ} (hd : ∀ j, u j - v j = d j) {Ce : ℝ≥0}
    {T : ℝ≥0∞} {Cc h : ℝ} (hh : 0 < h) (hm : (m : ℝ) ≤ Cc * h⁻¹ ^ n)
    (hb : ∀ j, ‖d j‖ₑ ≤ Ce * ENNReal.ofReal (h ^ n) * T) :
    ‖∑ j, u j‖ₑ ≤ ‖∑ j, v j‖ₑ + ENNReal.ofReal Cc * Ce * T := by
  have h1 : ∑ j, u j = ∑ j, v j + ∑ j, d j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hd j]
    ring
  rw [h1]
  refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (m : ℝ≥0∞) * ENNReal.ofReal (h ^ n) ≤ ENNReal.ofReal Cc := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (m : ℝ) * h ^ n ≤ Cc * h⁻¹ ^ n * h ^ n := by gcongr
      _ = Cc := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, mul_one]
  calc (m : ℝ≥0∞) * (Ce * ENNReal.ofReal (h ^ n) * T)
      = (m : ℝ≥0∞) * ENNReal.ofReal (h ^ n) * Ce * T := by ring
    _ ≤ _ := by gcongr

/-- Integrating a main term and a constant error. -/
theorem lintegral_rpow_le_of_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp1 : 1 < p) {u v : α → ℂ} {b T M E H w : ℝ≥0∞} (huv : ∀ᵐ z ∂μ, ‖u z‖ₑ ≤ ‖v z‖ₑ + b * T)
    (hv : ∫⁻ z, ‖v z‖ₑ ^ p ∂μ ≤ M * (H ^ p * E)) (hT : T ^ p ≤ w * E) (hH : 1 ≤ H) :
    ∫⁻ z, ‖u z‖ₑ ^ p ∂μ ≤ 2 ^ (p - 1) * (M + b ^ p * w * μ univ) * H ^ p * E := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 ≤ p - 1 := by linarith
  have h4 : (b * T) ^ p ≤ b ^ p * (w * (H ^ p * E)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine mul_le_mul' le_rfl (hT.trans (mul_le_mul' le_rfl ?_))
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_rpow hH hp0)
  calc ∫⁻ z, ‖u z‖ₑ ^ p ∂μ ≤ ∫⁻ z, 2 ^ (p - 1) * (‖v z‖ₑ ^ p + (b * T) ^ p) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [huv] with z hz
        exact (ENNReal.rpow_le_rpow hz hp0.le).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1.le)
    _ = 2 ^ (p - 1) * ((∫⁻ z, ‖v z‖ₑ ^ p ∂μ) + (b * T) ^ p * μ univ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1' (by simp)),
          lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ 2 ^ (p - 1) * (M * (H ^ p * E) + b ^ p * (w * (H ^ p * E)) * μ univ) := by
        exact mul_le_mul' le_rfl (add_le_add hv (mul_le_mul' h4 le_rfl))
    _ = _ := by ring

/-- The unit cube times the unit time range. -/
noncomputable def cubeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  (volume.restrict (cell n 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))

theorem cubeMeasure_univ_lt_top : cubeMeasure n univ < ⊤ := by
  rw [cubeMeasure, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (volume_cell_lt_top 1) (by simp)

theorem ae_cubeMeasure {q : Space n × ℝ → Prop}
    (hq : ∀ x ∈ cell n 1, ∀ t : ℝ, |t| ≤ 1 → q (x, t)) : ∀ᵐ z ∂(cubeMeasure n), q z := by
  rw [cubeMeasure, Measure.prod_restrict]
  exact ae_restrict_of_forall_mem ((measurableSet_cell 1).prod measurableSet_Icc)
    fun z hz => hq z.1 hz.1 z.2 (abs_le.2 hz.2)

/-- The periodic estimate, rewritten with integrals of powers and restricted to the unit cube. -/
theorem lintegral_periodic_le {φ : Space n → ℝ} {m : ℕ} {Λ : Fin m → Finset (Space n)}
    {a : Fin m → Space n → ℂ} {L p : ℝ} (hL : 1 ≤ L) (hp0 : 0 < p) {A B : ℝ≥0∞}
    (h1 : eLpNorm (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1)
        (ENNReal.ofReal p) ((volume.restrict (cell n L)).prod (volume.restrict (Icc (-1) 1))) ≤
      A * B * eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
        (ENNReal.ofReal p) (volume.restrict (cell n L))) :
    ∫⁻ z, ‖∑ j, periodicWave φ (Λ j) (a j) z.2 z.1‖ₑ ^ p ∂(cubeMeasure n) ≤
      A ^ p * B ^ p *
        ∫⁻ y in cell n L, ‖squareFunction (fun j => periodicWave φ (Λ j) (a j) 0) y‖ₑ ^ p := by
  have hPWc : Continuous fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1 :=
    continuous_finsetSum _ fun j _ => continuous_periodicWave _ _ _
  have hS0c : Continuous (squareFunction fun j => periodicWave φ (Λ j) (a j) 0) :=
    continuous_squareFunction fun j => continuous_periodicWave_time φ (Λ j) (a j) 0
  have h2 := ENNReal.rpow_le_rpow h1 hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_rpow_eq hp0 hPWc.aestronglyMeasurable,
    eLpNorm_rpow_eq hp0 hS0c.aestronglyMeasurable] at h2
  refine le_trans (lintegral_mono' ?_ le_rfl) h2
  exact Measure.prod_mono (Measure.restrict_mono (cell_mono hL) le_rfl) le_rfl

/-- The estimate on the unit cube, with a rapidly decaying weight on the data. -/
theorem exists_cube_bound {Cn : ℝ} (hper : PeriodicEstimate n Cn)
    {φ : Space n → ℝ} {Ω K : Set (Space n)} (hφ : IsHomogeneousPhase φ Ω)
    (hK : IsAngularPatch K Ω) {γ : ℝ} (hγ : 0 < γ) {c c₁ C₁ C₀ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    {p : ℝ} (hp : p = 2 * n / (n - 1)) (hp1 : 1 < p) :
    ∃ C : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (f j) (spatialCap K h c₁ C₁ (C₀ * √h) (θ j))) →
      ∫⁻ z, ‖∑ j, freeWave φ z.2 (f j) z.1‖ₑ ^ p ∂(cubeMeasure n) ≤
        C * ENNReal.ofReal (h ^ (-γ)) ^ p *
          ∫⁻ y, wt y * ‖squareFunction (fun j => ⇑(f j)) y‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  -- the parameters
  obtain ⟨K', δ, hδ, hK', hKK'⟩ := exists_larger_patch hφ hK
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ c₁ / 2 ∧ ρ ≤ δ * c₁ / 2 :=
    ⟨min (c₁ / 2) (δ * c₁ / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hc₁' : 0 < c₁ / 2 := by positivity
  obtain ⟨κ, D, hD, hκ1, hκ2, hκ3⟩ := exists_kernel hφ
    (isCompact_region hK'.isCompact (c₁ / 2) (C₁ + c₁ / 2)) (region_subset hφ hK'.subset hc₁')
  set R : ℝ := √n + D + 1 with hR
  have hR1 : 1 ≤ R := by
    have := Real.sqrt_nonneg (n : ℝ)
    linarith
  obtain ⟨χ, hχc, hχ1, hχ2, hχ3, hχF⟩ := exists_cutoff (n := n)
    (ρ := ρ / (2 * Real.pi)) (by positivity) hR1
  set L : ℝ := 5 * R with hLdef
  have hL : 0 < L := by linarith
  obtain ⟨η, hη, hη1, hη2⟩ := exists_eta Cn hγ
  obtain ⟨A, hA⟩ := hper φ Ω K' hφ hK' c (c₁ / 2) (C₁ + c₁ / 2) (|C₀| + 2 * ρ / c₁) η L hc hc₁' hη
    hη1 hL
  obtain ⟨Ce, hCe⟩ := exists_error_bound (κ := fun h t => ⇑(κ h t)) hκ1 hκ2 hχ1 hχ2 hχ3
    (by linarith) (by linarith) le_rfl n
  obtain ⟨Cp, hCp⟩ := exists_lintegral_per_le hL hχ1 hp1
  obtain ⟨Cc, hCc⟩ := exists_card_le hK hc
  obtain ⟨Cχ, hCχ⟩ := hχ1
  -- the volume factor and the weight mass
  have hμt : cubeMeasure n univ < ⊤ := cubeMeasure_univ_lt_top
  set w₀ : ℝ≥0∞ := ∫⁻ x : Space n, wt x with hw₀
  have hw₀t : w₀ < ⊤ := lintegral_wt_lt_top
  set Q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (p - 1) *
    ((A : ℝ≥0∞) ^ p * Cp + (ENNReal.ofReal Cc * Ce) ^ p * w₀ ^ (p - 1) *
      cubeMeasure n univ) with hQ
  have hp1' : 0 ≤ p - 1 := by linarith
  have hQt : Q ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp1' (by simp))
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
        (by simp), ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top (by simp) (by simp)))
          (ENNReal.rpow_ne_top_of_nonneg hp1' hw₀t.ne)) hμt.ne⟩)
  refine ⟨Q.toNNReal, fun h hh hh1 m θ f hθ hf => ?_⟩
  rw [ENNReal.coe_toNNReal hQt]
  -- the periodic data
  have hdata : ∀ j, ∃ (Λ : Finset (Space n)) (a : Space n → ℂ),
      (∀ ξ ∈ Λ, ξ ∈ spatialCap K' h (c₁ / 2) (C₁ + c₁ / 2)
          ((|C₀| + 2 * ρ / c₁) * h ^ (1 / 2 - η)) (θ j) ∧
        ξ ∈ torusFrequencies (LinearIsometryEquiv.refl ℝ (Space n)) L) ∧
      (∀ y, per L (fun y => χ h y * f j y) y = periodicWave φ Λ a 0 y) ∧
      ∀ t x, freeWave φ t (f j) x - periodicWave φ Λ a t x =
        ∫ y, κ h t (x - y) * (f j y - per L (fun y => χ h y * f j y) y) := by
    intro j
    refine exists_periodic_data hh (fun t ζ => hκ3 h hh t ζ) (hχc h) (hCχ h hh hh1)
      (hχF h hh hh1) hL (P := spatialCap K h c₁ C₁ (C₀ * √h) (θ j)) (R := (C₁ + c₁ / 2) / h)
      (fun ξ₀ hξ₀ ξ hξ => mem_spatialCap_of_near hc₁ hKK' hρ hρ1 hρ2 hh hh1 hη.le hξ₀ hξ) hρ
      (fun ξ hξ => ?_) (fun ξ hξ => smul_mem_region hc₁' hξ) (f j) (hf j)
    rw [le_div_iff₀ hh, mul_comm]
    exact hξ.2.1
  choose Λ a hΛ hP hW using hdata
  set S : Space n → ℝ := squareFunction fun j => ⇑(f j) with hS
  have hSc : Continuous S := continuous_squareFunction fun j => (f j).continuous
  set E : ℝ≥0∞ := ∫⁻ y, wt y * ‖S y‖ₑ ^ p with hE
  set H : ℝ≥0∞ := ENNReal.ofReal (h ^ (-γ)) with hH
  have hH1 : 1 ≤ H := by
    rw [hH, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by linarith))
  -- the periodic part
  have hsep : IsSeparatedFamily K' (c * √h) θ := by
    refine ⟨fun j => hKK' _ (hθ.mem j) _ (hK.unit _ (hθ.mem j)) ?_, hθ.separated⟩
    rw [sub_self, norm_zero]
    exact hδ.le
  have hS0 : (squareFunction fun j => periodicWave φ (Λ j) (a j) 0) =
      squareFunction fun j => per L fun y => χ h y * f j y := by
    ext y
    simp only [squareFunction, hP]
  have hmain : ∫⁻ z, ‖∑ j, periodicWave φ (Λ j) (a j) z.2 z.1‖ₑ ^ p ∂(cubeMeasure n) ≤
      (A : ℝ≥0∞) ^ p * Cp * (H ^ p * E) := by
    have h1 := hA h hh hh1 (LinearIsometryEquiv.refl ℝ (Space n)) m θ Λ a hsep hΛ
    rw [torusCell_refl, ← hp] at h1
    have h3 : ENNReal.ofReal (h ^ (-(Cn * η))) ≤ H :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith))
    refine (lintegral_periodic_le (by linarith) hp0 h1).trans ?_
    rw [hS0]
    have h4 := hCp h hh hh1 m (fun j => ⇑(f j)) (fun j => (f j).continuous)
      fun j => ⟨_, SchwartzMap.norm_le_seminorm ℝ (f j)⟩
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3 hp0.le)) h4).trans_eq ?_
    ring
  -- the error part
  set T : ℝ≥0∞ := ∫⁻ y, wt y * ‖S y‖ₑ with hT
  have hTp : T ^ p ≤ w₀ ^ (p - 1) * E :=
    lintegral_weight_rpow_le volume hp1 measurable_wt hSc.enorm.measurable
  have herr : ∀ x ∈ cell n 1, ∀ t : ℝ, |t| ≤ 1 → ‖∑ j, freeWave φ t (f j) x‖ₑ ≤
      ‖∑ j, periodicWave φ (Λ j) (a j) t x‖ₑ + ENNReal.ofReal Cc * Ce * T := by
    intro x hx t ht
    refine enorm_sum_le_of_sub (fun j => hW j t x) hh (hCc h hh hh1 m θ hθ) fun j => ?_
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (hCe h hh hh1 t ht x hx (f j) (f j).continuous
      ⟨_, SchwartzMap.norm_le_seminorm ℝ (f j)⟩).trans ?_
    refine mul_le_mul' le_rfl (lintegral_mono fun y => mul_le_mul' le_rfl ?_)
    exact enorm_le_squareFunction (fun j => ⇑(f j)) y j
  exact lintegral_rpow_le_of_add hp1 (ae_cubeMeasure herr) hmain hTp hH1

end ReverseSquareKnapp.FreePer
