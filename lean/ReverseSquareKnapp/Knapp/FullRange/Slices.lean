-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Decay

/-! # The phase integral of a bump is not in `L^p` at the critical exponent `p = 2(d+1)/d`

At a fixed height `t` the phase integral is a Fourier transform in the other variables. Plancherel
gives its `L²` norm, Plancherel for one derivative shows that half of it lies in a ball of radius
`K t`, and Hölder's inequality gives `∫ |·|^p ≥ κ / t`. The integral of `1 / t` diverges. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory FourierTransform SchwartzMap
  LineDeriv

variable {d : ℕ}

/-! ### Plancherel for Schwartz functions, with integrals in `[0, ∞]` -/

theorem lintegral_enorm_sq_eq_ofReal (f : 𝓢(Space d, ℂ)) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (μ := volume) (f := fun x => ‖f x‖ ^ 2)
    ((memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2))
    (ae_of_all _ fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem lintegral_enorm_sq_fourier (f : 𝓢(Space d, ℂ)) :
    ∫⁻ w, ‖(𝓕 f) w‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [lintegral_enorm_sq_eq_ofReal, lintegral_enorm_sq_eq_ofReal, SchwartzMap.integral_norm_sq_fourier]

/-- The second moment of the Fourier transform is bounded by the `L²` norms of the derivatives. -/
theorem lintegral_moment_fourier_le (f : 𝓢(Space d, ℂ)) {H : ℝ≥0∞}
    (hH : ∀ e : Space d, ‖e‖ = 1 → ∫⁻ x, ‖fderiv ℝ f x e‖ₑ ^ 2 ≤ H) :
    ∫⁻ w, ‖w‖ₑ ^ 2 * ‖(𝓕 f) w‖ₑ ^ 2 ≤ d * H := by
  have h1 : ∀ i : Fin d, ∫⁻ w : Space d, ‖w i‖ₑ ^ 2 * ‖(𝓕 f) w‖ₑ ^ 2 ≤ H := fun i => by
    set e : Space d := EuclideanSpace.single i 1 with he
    have he1 : ‖e‖ = 1 := by simp [he]
    refine le_trans ?_ (hH e he1)
    have h2 := lintegral_enorm_sq_fourier (∂_{e} f)
    simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h2
    rw [← h2]
    refine lintegral_mono fun w => ?_
    have h3 : (𝓕 (∂_{e} f)) w = (2 * Real.pi * I) * ((w i : ℂ) * (𝓕 f) w) := by
      have ht : (inner ℝ · e : Space d → ℝ).HasTemperateGrowth :=
        ((innerSL ℝ).flip e).hasTemperateGrowth
      rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply ht]
      simp [he, EuclideanSpace.inner_single_right]
    have h4 : (1 : ℝ≥0∞) ≤ ‖(2 * Real.pi * I : ℂ)‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
      linarith [Real.pi_gt_three]
    have h5 : ‖((w i : ℝ) : ℂ)‖ₑ = ‖w i‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    rw [h3, enorm_mul, enorm_mul ((w i : ℝ) : ℂ), h5, mul_pow, mul_pow]
    exact le_mul_of_one_le_left zero_le (one_le_pow₀ h4)
  calc ∫⁻ w, ‖w‖ₑ ^ 2 * ‖(𝓕 f) w‖ₑ ^ 2
      = ∫⁻ w : Space d, ∑ i, ‖w i‖ₑ ^ 2 * ‖(𝓕 f) w‖ₑ ^ 2 := by
        refine lintegral_congr fun w => ?_
        rw [← Finset.sum_mul]
        congr 1
        have : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [this, EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ∑ i, ∫⁻ w : Space d, ‖w i‖ₑ ^ 2 * ‖(𝓕 f) w‖ₑ ^ 2 := by
        refine lintegral_finsetSum _ fun i _ => ?_
        have h2 : Measurable (𝓕 f : 𝓢(Space d, ℂ)) := (𝓕 f).continuous.measurable
        have h3 : Measurable fun w : Space d => ‖w i‖ₑ ^ 2 := by fun_prop
        exact h3.mul (h2.enorm.pow_const 2)
    _ ≤ ∑ _i : Fin d, H := Finset.sum_le_sum fun i _ => h1 i
    _ = d * H := by simp

/-! ### The lower bound at one height -/

/-- If `f` has mass `m` and its derivatives have mass at most `D T²`, then the `L^p` norm of its
Fourier transform at `p = 2(d+1)/d` is bounded below by a multiple of `1 / T`. -/
theorem exists_le_lintegral_rpow_fourier (hd : 1 ≤ d) {m D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (f : 𝓢(Space d, ℂ)) (T : ℝ), 0 < T →
      ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal m →
      (∀ e : Space d, ‖e‖ = 1 → ∫⁻ x, ‖fderiv ℝ f x e‖ₑ ^ 2 ≤ ENNReal.ofReal (D * T ^ 2)) →
      ENNReal.ofReal (κ / T) ≤ ∫⁻ w, ‖(𝓕 f) w‖ₑ ^ (2 * ((d : ℝ) + 1) / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set vd : ℝ := volume.real (Metric.ball (0 : Space d) 1) with hvd
  have hvd0 : 0 < vd := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  set K : ℝ := 1 + 2 * (d * D) / m with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * (d * D) / m := by positivity
    linarith
  have hK2 : d * D ≤ K ^ 2 * (m / 2) := by
    have h1 : 2 * (d * D) / m ≤ K ^ 2 := by nlinarith
    rw [div_le_iff₀ hm] at h1
    linarith
  refine ⟨(m / 2) ^ (((d : ℝ) + 1) / d) / (K * vd ^ (1 / (d : ℝ))), by positivity,
    fun f T hT hmf hDf => ?_⟩
  set u : Space d → ℂ := ⇑(𝓕 f : 𝓢(Space d, ℂ)) with hu
  have hucont : Continuous u := (𝓕 f).continuous
  have hKT : 0 < K * T := by positivity
  set A : Set (Space d) := Metric.closedBall 0 (K * T) with hA
  have hAm : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have htot : ∫⁻ w, ‖u w‖ₑ ^ 2 = ENNReal.ofReal m := (lintegral_enorm_sq_fourier f).trans hmf
  have hmom : ∫⁻ w, ‖w‖ₑ ^ 2 * ‖u w‖ₑ ^ 2 ≤ ENNReal.ofReal (d * (D * T ^ 2)) := by
    refine (lintegral_moment_fourier_le f hDf).trans_eq ?_
    rw [ENNReal.ofReal_mul hdR.le, ENNReal.ofReal_natCast]
  -- half of the mass lies in the ball
  have hout : ∫⁻ w in Aᶜ, ‖u w‖ₑ ^ 2 ≤ ENNReal.ofReal (m / 2) := by
    have h1 : ENNReal.ofReal ((K * T) ^ 2) * ∫⁻ w in Aᶜ, ‖u w‖ₑ ^ 2 ≤
        ENNReal.ofReal ((K * T) ^ 2) * ENNReal.ofReal (m / 2) := by
      calc _ = ∫⁻ w in Aᶜ, ENNReal.ofReal ((K * T) ^ 2) * ‖u w‖ₑ ^ 2 :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ w in Aᶜ, ‖w‖ₑ ^ 2 * ‖u w‖ₑ ^ 2 := by
            refine setLIntegral_mono' hAm.compl fun w hw => ?_
            gcongr
            rw [ENNReal.ofReal_pow hKT.le, ← ofReal_norm]
            gcongr
            rw [hA, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
            exact hw.le
        _ ≤ ∫⁻ w, ‖w‖ₑ ^ 2 * ‖u w‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (d * (D * T ^ 2)) := hmom
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_right hK2 (sq_nonneg T)
            nlinarith
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).1 h1
  have hin : ENNReal.ofReal (m / 2) ≤ ∫⁻ w in A, ‖u w‖ₑ ^ 2 := by
    have h1 := lintegral_add_compl (μ := volume) (fun w => ‖u w‖ₑ ^ 2) hAm
    rw [htot, show m = m / 2 + m / 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := m / 2)) ?_
    rw [← h1]
    gcongr
  -- Hölder's inequality on the ball
  set X : ℝ≥0∞ := ∫⁻ w, ‖u w‖ₑ ^ (2 * ((d : ℝ) + 1) / d) with hX
  have hconj : (((d : ℝ) + 1) / d).HolderConjugate ((d : ℝ) + 1) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hdR]; linarith, by field_simp⟩
  have hhol : ∫⁻ w in A, ‖u w‖ₑ ^ 2 ≤
      X ^ (1 / (((d : ℝ) + 1) / d)) * volume A ^ (1 / ((d : ℝ) + 1)) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hconj
      (f := fun w => ‖u w‖ₑ ^ 2) (g := fun _ => 1) (by fun_prop) (by fun_prop)
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ] at h1
    refine h1.trans ?_
    gcongr
    refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun w => ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hvol : volume A ^ (1 / (d : ℝ)) = ENNReal.ofReal (K * T * vd ^ (1 / (d : ℝ))) := by
    rw [hA, Measure.addHaar_closedBall _ _ hKT.le, finrank_euclideanSpace_fin,
      ← ofReal_measureReal (measure_ball_lt_top).ne, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hvd0.le, ← Real.rpow_natCast, ← Real.rpow_mul hKT.le,
      mul_one_div_cancel hdR.ne', Real.rpow_one]
  have hfin : ENNReal.ofReal ((m / 2) ^ (((d : ℝ) + 1) / d)) ≤
      X * ENNReal.ofReal (K * T * vd ^ (1 / (d : ℝ))) := by
    have h1 := ENNReal.rpow_le_rpow (hin.trans hhol) (by positivity : 0 ≤ ((d : ℝ) + 1) / d)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by positivity), ENNReal.rpow_one,
      show 1 / ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) = 1 / d by field_simp, hvol] at h1
    exact h1
  have e : (m / 2) ^ (((d : ℝ) + 1) / d) / (K * vd ^ (1 / (d : ℝ))) / T =
      (m / 2) ^ (((d : ℝ) + 1) / d) / (K * T * vd ^ (1 / (d : ℝ))) := by
    field_simp
  rw [e, ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_of_le_mul hfin

/-! ### The phase integral at the critical exponent -/

/-- The phase integral at height `t` is a rescaled Fourier transform. -/
theorem phaseIntegral_eq_fourier (Ψ : Space d → ℝ) (b : Space d → ℂ) (x : Space d) (t : ℝ) :
    phaseIntegral Ψ b x t =
      𝓕 (fun v => cexp (I * (t * Ψ v : ℝ)) * b v) (-(2 * Real.pi)⁻¹ • x) := by
  rw [Real.fourier_eq', phaseIntegral]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [real_inner_smul_right, real_inner_comm]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem norm_fderiv_modulated_le {Ψ : Space d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {b : Space d → ℂ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 1 ≤ t) (v e : Space d) (he : ‖e‖ = 1) :
    ‖fderiv ℝ (fun v => cexp (I * (t * Ψ v : ℝ)) * b v) v e‖ ≤
      t * (‖fderiv ℝ Ψ v‖ * ‖b v‖ + ‖fderiv ℝ b v‖) := by
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ v) v := (hΨ.differentiable (by simp) v).hasFDerivAt
  have h2 : HasFDerivAt b (fderiv ℝ b v) v := (hb.differentiable (by simp) v).hasFDerivAt
  have h3 := (((Complex.ofRealCLM.hasFDerivAt.comp v (h1.const_mul t)).const_mul I).cexp).mul h2
  have h6 : fderiv ℝ (fun v => cexp (I * (t * Ψ v : ℝ)) * b v) v = _ := h3.fderiv
  rw [h6]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply]
  have hP : ‖fderiv ℝ Ψ v e‖ ≤ ‖fderiv ℝ Ψ v‖ := by
    simpa [he] using (fderiv ℝ Ψ v).le_opNorm e
  have hB : ‖fderiv ℝ b v e‖ ≤ ‖fderiv ℝ b v‖ := by
    simpa [he] using (fderiv ℝ b v).le_opNorm e
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_exp_I_mul, one_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
  have h4 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ t * ‖b v‖)
  have h5 : ‖fderiv ℝ b v‖ ≤ t * ‖fderiv ℝ b v‖ := le_mul_of_one_le_left (norm_nonneg _) ht
  nlinarith

/-- The phase integral of a nonzero smooth density with compact support is not in `L^p(ℝᵈ⁺¹)` for
`p = 2(d+1)/d`. -/
theorem lintegral_phaseIntegral_eq_top (hd : 1 ≤ d) {Ψ : Space d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {b : Space d → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {v₀ : Space d}
    (hb0 : b v₀ ≠ 0) :
    ∫⁻ z : Space d × ℝ, ‖phaseIntegral Ψ b z.1 z.2‖ₑ ^ (2 * ((d : ℝ) + 1) / d) = ⊤ := by
  have hsm : ∀ t : ℝ, ContDiff ℝ ∞ fun v => cexp (I * (t * Ψ v : ℝ)) * b v := fun t => by
    refine ContDiff.mul (ContDiff.cexp (contDiff_const.mul ?_)) hb
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΨ)
  set f : ℝ → 𝓢(Space d, ℂ) := fun t => HasCompactSupport.toSchwartzMap
    (f := fun v => cexp (I * (t * Ψ v : ℝ)) * b v) hc.mul_left (hsm t) with hf
  have hfv : ∀ t v, f t v = cexp (I * (t * Ψ v : ℝ)) * b v := fun _ _ => rfl
  have hfc : ∀ t, ⇑(f t) = fun v => cexp (I * (t * Ψ v : ℝ)) * b v := fun _ => rfl
  -- the two masses
  set m : ℝ := ∫ v, ‖b v‖ ^ 2 with hm
  have hbc := hb.continuous
  have hm0 : 0 < m := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := v₀) (by fun_prop) ?_
      (fun v => by positivity) (by simpa using hb0)
    exact hc.norm.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  set H : Space d → ℝ := fun v => ‖fderiv ℝ Ψ v‖ * ‖b v‖ + ‖fderiv ℝ b v‖ with hH
  have hHc : Continuous H := by
    have h1 := hΨ.continuous_fderiv (by simp)
    have h2 := hb.continuous_fderiv (by simp)
    fun_prop
  have hHs : HasCompactSupport fun v => H v ^ 2 := by
    refine HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) ?_ (by simp)
    exact (hc.norm.mul_left).add (hc.fderiv ℝ).norm
  set D : ℝ := ∫ v, H v ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun v => sq_nonneg _
  obtain ⟨κ, hκ, hlow⟩ := exists_le_lintegral_rpow_fourier hd hm0 hD0
  have hmass : ∀ t, ∫⁻ x, ‖f t x‖ₑ ^ 2 = ENNReal.ofReal m := fun t => by
    rw [lintegral_enorm_sq_eq_ofReal]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hfv, norm_mul, norm_exp_I_mul, one_mul]
  have hder : ∀ t, 1 ≤ t → ∀ e : Space d, ‖e‖ = 1 →
      ∫⁻ x, ‖fderiv ℝ (f t) x e‖ₑ ^ 2 ≤ ENNReal.ofReal (D * t ^ 2) := fun t ht e he => by
    have h1 : D * t ^ 2 = ∫ v, (t * H v) ^ 2 := by
      rw [hD, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun v => by ring)
    rw [h1, ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun v => sq_nonneg _)]
    · refine lintegral_mono fun v => ?_
      have h2 := norm_fderiv_modulated_le hΨ hb ht v e he
      rw [hfc, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    · have h2 : Integrable (fun v => t ^ 2 * H v ^ 2) :=
        ((hHc.pow 2).integrable_of_hasCompactSupport hHs).const_mul _
      exact h2.congr (ae_of_all _ fun v => by simp only; ring)
  -- the bound at height `t`
  set p : ℝ := 2 * ((d : ℝ) + 1) / d with hp
  set c : ℝ := -(2 * Real.pi)⁻¹ with hcdef
  have hc0 : c ≠ 0 := by
    have := Real.pi_pos
    rw [hcdef]
    exact neg_ne_zero.2 (by positivity)
  set s : ℝ := |(c ^ Module.finrank ℝ (Space d))⁻¹| with hs
  have hs0 : 0 < s := by positivity
  have hslice : ∀ t, 1 < t → ENNReal.ofReal (s * κ * t⁻¹) ≤
      ∫⁻ x, ‖phaseIntegral Ψ b x t‖ₑ ^ p := fun t ht => by
    have h1 := hlow (f t) t (by linarith) (hmass t) (hder t ht.le)
    have hcont : Continuous (𝓕 (f t) : 𝓢(Space d, ℂ)) := (𝓕 (f t)).continuous
    have h2 : ∀ x, phaseIntegral Ψ b x t = (𝓕 (f t) : 𝓢(Space d, ℂ)) (c • x) := fun x => by
      rw [phaseIntegral_eq_fourier, SchwartzMap.fourier_coe, hfc]
    simp_rw [h2]
    have h3 : ∫⁻ x : Space d, ‖(𝓕 (f t) : 𝓢(Space d, ℂ)) (c • x)‖ₑ ^ p =
        ENNReal.ofReal s * ∫⁻ y, ‖(𝓕 (f t) : 𝓢(Space d, ℂ)) y‖ₑ ^ p := by
      rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.map_addHaar_smul volume hc0,
        lintegral_map (by fun_prop) (by fun_prop)]
    rw [h3, show s * κ * t⁻¹ = s * (κ / t) by ring, ENNReal.ofReal_mul hs0.le]
    gcongr
  -- integration in `t`
  have hmeas : Measurable fun z : Space d × ℝ => ‖phaseIntegral Ψ b z.1 z.2‖ₑ ^ p := by
    have := (continuous_phaseIntegral hΨ.continuous hbc hc).measurable
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hmeas]
  refine eq_top_iff.2 (le_trans ?_ (setLIntegral_le_lintegral (Ioi (1 : ℝ)) _))
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioi fun t ht => hslice t ht)
  rw [top_le_iff]
  by_contra hcon
  have hint : IntegrableOn (fun t : ℝ => s * κ * t⁻¹) (Ioi 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.2 hcon
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : (0 : ℝ) < t := lt_trans one_pos ht
      simp only [Pi.zero_apply]
      positivity
  refine not_integrableOn_Ioi_inv (a := (1 : ℝ)) ?_
  refine (hint.const_mul (s * κ)⁻¹).congr (ae_of_all _ fun t => ?_)
  simp only
  field_simp

end ReverseSquareKnapp
