-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # Reproducing kernels on a bounded interval

For band-limited functions on the line we write the point evaluation as an integral against a
bounded kernel supported in `[-1, 1]`, up to a kernel that is small and decays rapidly. The first
kernel is a dilate of a fixed bounded function on `[0, 1]` whose moments of positive order up to a
fixed degree vanish. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff SchwartzMap Convolution

/-- A bounded measurable function supported in `[0, 1]` is integrable against polynomials. -/
theorem integrable_pow_mul_of_unit {H : ℝ → ℝ} (hm : Measurable H) {B : ℝ} (hB : ∀ u, |H u| ≤ B)
    (hs : ∀ u, u ∉ Icc (0 : ℝ) 1 → H u = 0) (i : ℕ) : Integrable fun u => u ^ i * H u := by
  have hsupp : Function.support (fun u => u ^ i * H u) ⊆ Icc (0 : ℝ) 1 := by
    intro u hu
    by_contra hcon
    exact hu (by simp [hs u hcon])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine Measure.integrableOn_of_bounded (M := B) (by simp)
    ((measurable_id.pow_const i).mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |u| ^ i * |H u| ≤ 1 * B := by
        refine mul_le_mul (pow_le_one₀ (abs_nonneg _) ?_) (hB u) (abs_nonneg _) zero_le_one
        rw [abs_of_nonneg hu.1]; exact hu.2
    _ = B := one_mul B

/-- A bounded function on `[0, 1]` with integral one and vanishing moments of orders `1, …, M`. -/
theorem exists_moment_kernel (M : ℕ) : ∃ H : ℝ → ℝ, Measurable H ∧ (∃ B, ∀ u, |H u| ≤ B) ∧
    (∀ u, u ∉ Icc (0 : ℝ) 1 → H u = 0) ∧
    ∀ i ≤ M, ∫ u, u ^ i * H u = if i = 0 then 1 else 0 := by
  induction M with
  | zero =>
    refine ⟨(Icc (0 : ℝ) 1).indicator fun _ => 1, measurable_const.indicator measurableSet_Icc,
      ⟨1, fun u => ?_⟩, fun u hu => indicator_of_notMem hu _, fun i hi => ?_⟩
    · by_cases hu : u ∈ Icc (0 : ℝ) 1 <;> simp [hu]
    · obtain rfl : i = 0 := by omega
      simp [integral_indicator measurableSet_Icc]
  | succ M ih =>
    obtain ⟨H, hm, ⟨B, hB⟩, hs, hmom⟩ := ih
    set q : ℝ := (1 / 2) ^ (M + 1) with hq
    have hq1 : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hq0 : 1 - q ≠ 0 := by linarith
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hdil : ∀ i : ℕ, ∫ u, u ^ i * (2 * H (2 * u)) = (1 / 2) ^ i * ∫ u, u ^ i * H u := by
      intro i
      have h1 := Measure.integral_comp_mul_left (fun y : ℝ => (1 / 2) ^ i * (y ^ i * H y) * 2) 2
      have h2 : (fun u : ℝ => u ^ i * (2 * H (2 * u)))
          = fun u : ℝ => (1 / 2) ^ i * ((2 * u) ^ i * H (2 * u)) * 2 := by
        funext u
        rw [mul_pow]
        have : ((1 : ℝ) / 2) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(u ^ i * H (2 * u)) * 2) * this
      rw [h2, h1, integral_mul_const, integral_const_mul]
      rw [abs_of_pos (by norm_num), smul_eq_mul]
      ring
    have hs2 : ∀ u, u ∉ Icc (0 : ℝ) 1 → H (2 * u) = 0 := by
      intro u hu
      refine hs _ fun hcon => hu ⟨by linarith [hcon.1], by linarith [hcon.1, hcon.2]⟩
    refine ⟨fun u => (1 - q)⁻¹ * (2 * H (2 * u)) - q * (1 - q)⁻¹ * H u, by fun_prop,
      ⟨|(1 - q)⁻¹| * (2 * B) + |q * (1 - q)⁻¹| * B, fun u => ?_⟩, fun u hu => ?_, fun i hi => ?_⟩
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul (q * _), abs_mul 2, abs_two]
      gcongr
      · exact hB _
      · exact hB _
    · simp [hs u hu, hs2 u hu]
    · have hi1 := (integrable_pow_mul_of_unit (H := fun u => 2 * H (2 * u)) (B := 2 * B)
        (by fun_prop) (fun u => by rw [abs_mul, abs_two]; gcongr; exact hB _)
        (fun u hu => by simp [hs2 u hu]) i).const_mul (1 - q)⁻¹
      have hi2 := (integrable_pow_mul_of_unit hm hB hs i).const_mul (q * (1 - q)⁻¹)
      have h3 : (fun u : ℝ => u ^ i * ((1 - q)⁻¹ * (2 * H (2 * u)) - q * (1 - q)⁻¹ * H u))
          = fun u => (1 - q)⁻¹ * (u ^ i * (2 * H (2 * u))) - q * (1 - q)⁻¹ * (u ^ i * H u) := by
        funext u; ring
      rw [h3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hdil]
      rcases Nat.lt_or_ge M i with hlt | hle
      · obtain rfl : i = M + 1 := by omega
        rw [← hq, ite_eq_right (by omega)]; ring
      · rw [hmom i hle]
        split_ifs with h0
        · subst h0; field_simp
        · simp

/-- Taylor's formula for a function of bounded decay, integrated against a kernel with vanishing
moments. -/
theorem norm_sub_integral_le {H : ℝ → ℝ} (hm : Measurable H) {B : ℝ} (hB : ∀ u, |H u| ≤ B)
    (hs : ∀ u, u ∉ Icc (0 : ℝ) 1 → H u = 0) {M : ℕ}
    (hmom : ∀ i ≤ M, ∫ u, u ^ i * H u = if i = 0 then 1 else 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (M + 1) f y‖ ≤ C) :
    ‖f 0 - ∫ u, (H u : ℂ) * f u‖ ≤ B * C := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  set P : ℝ → ℂ := fun u => taylorWithinEval f M (Icc 0 1) 0 u with hP
  have hPeq : ∀ u, (H u : ℂ) * P u = ∑ k ∈ Finset.range (M + 1),
      ((u ^ k * H u : ℝ) : ℂ) *
        (((k.factorial : ℝ)⁻¹ : ℝ) * iteratedDerivWithin k f (Icc 0 1) 0) := by
    intro u
    simp only [hP, taylor_within_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_zero, Complex.real_smul]
    push_cast
    ring
  have hint : ∀ k : ℕ, Integrable fun u : ℝ => ((u ^ k * H u : ℝ) : ℂ) := fun k =>
    (integrable_pow_mul_of_unit hm hB hs k).ofReal
  have hPint : Integrable fun u => (H u : ℂ) * P u := by
    simp_rw [hPeq]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  have hPval : ∫ u, (H u : ℂ) * P u = f 0 := by
    simp_rw [hPeq]
    rw [integral_finsetSum _ fun k _ => (hint k).mul_const _]
    have : ∀ k ∈ Finset.range (M + 1), ∫ u : ℝ, ((u ^ k * H u : ℝ) : ℂ) *
        (((k.factorial : ℝ)⁻¹ : ℝ) * iteratedDerivWithin k f (Icc 0 1) 0)
        = if k = 0 then f 0 else 0 := by
      intro k hk
      rw [integral_mul_const, integral_complex_ofReal, hmom k (by simpa [Nat.lt_succ_iff] using hk)]
      split_ifs with h0
      · subst h0; simp
      · simp
    rw [Finset.sum_congr rfl this]
    simp
  have hfint : Integrable fun u => (H u : ℂ) * f u := by
    have hsupp : Function.support (fun u => (H u : ℂ) * f u) ⊆ Icc (0 : ℝ) 1 := by
      intro u hu
      by_contra hcon
      exact hu (by simp [hs u hcon])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    have hc : ContinuousOn f (Icc 0 1) := hf.continuous.continuousOn
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine Measure.integrableOn_of_bounded (M := B * C') (by simp)
      ((by fun_prop : Measurable fun u => (H u : ℂ)).mul
        hf.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hB u) (hC' u hu) (norm_nonneg _) hB0
  rw [← hPval, ← integral_sub hPint hfint]
  have hzero : ∀ u, u ∉ Icc (0 : ℝ) 1 → (H u : ℂ) * P u - (H u : ℂ) * f u = 0 := by
    intro u hu; simp [hs u hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (norm_setIntegral_le_of_norm_le_const (C := B * C) (by simp)
    fun u hu => ?_).trans (by simp)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
  refine mul_le_mul (hB u) ?_ (norm_nonneg _) hB0
  have h1 := taylor_mean_remainder_bound (f := f) (n := M) (C := C) zero_le_one
    (hf.contDiffOn.of_le (by exact_mod_cast le_top)) hu fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hf.contDiffAt.of_le (by exact_mod_cast le_top)) hy]
      exact hC y hy
  refine h1.trans ?_
  rw [sub_zero, mul_div_assoc]
  refine mul_le_of_le_one_right hC0 ?_
  rw [div_le_one (by positivity)]
  exact (pow_le_one₀ hu.1 hu.2).trans
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 M.factorial_ne_zero)

/-- A Schwartz function whose Fourier transform is one on a given interval. -/
theorem exists_schwartz_fourier_eq_one (V : ℝ) :
    ∃ k : 𝓢(ℝ, ℂ), ∀ v : ℝ, |v| ≤ V → 𝓕 (k : ℝ → ℂ) v = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨|V| + 1, |V| + 2, by positivity, by linarith⟩
  have hcs : HasCompactSupport fun x => ((χ x : ℝ) : ℂ) :=
    χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ fun x => ((χ x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  refine ⟨𝓕⁻ (hcs.toSchwartzMap hcd), fun v hv => ?_⟩
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  change ((χ v : ℝ) : ℂ) = 1
  rw [χ.one_of_mem_closedBall, Complex.ofReal_one]
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  change |v| ≤ |V| + 1
  linarith [le_abs_self V]

/-- The integral with kernel `e^{-iuv}` as a Fourier transform. -/
theorem integral_mul_cexp_eq_fourier (F : ℝ → ℂ) (v : ℝ) :
    ∫ u, F u * cexp (-(I * (u * v : ℝ))) = 𝓕 F ((2 * Real.pi)⁻¹ * v) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

/-- Reproduction from a bounded interval: there are a kernel `a` supported in `[-1, 1]` and of size
`h^{-ε}`, and a kernel `b` of size `h^D` with decay of order `L`, whose sum has Fourier transform
one on `[-V, V]`. -/
theorem exists_reproducing_kernel (V : ℝ) (L D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h < 1 → ∃ a b : ℝ → ℂ, Measurable a ∧ Measurable b ∧
      Integrable a ∧ Integrable b ∧ (∀ u, ‖a u‖ ≤ C * h ^ (-ε)) ∧
      (∀ u, u ∉ Icc (-1 : ℝ) 1 → a u = 0) ∧
      (∀ u, ‖b u‖ ≤ C * h ^ D * ((1 + |u|) ^ L)⁻¹) ∧
      ∀ v, |v| ≤ V → ∫ u, (a u + b u) * cexp (-(I * (u * v : ℝ))) = 1 := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((D : ℝ) / ε)
  obtain ⟨H, hHm, ⟨B, hB⟩, hHs, hmom⟩ := exists_moment_kernel M
  obtain ⟨k, hk⟩ := exists_schwartz_fourier_eq_one V
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨Ck, hCk⟩ : ∃ Ck : ℝ, ∀ x, (1 + ‖x‖) ^ L * ‖iteratedFDeriv ℝ (M + 1) k x‖ ≤ Ck :=
    ⟨_, fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (L, M + 1)) le_rfl le_rfl
      k x⟩
  have hCk0 : 0 ≤ Ck := le_trans (by positivity) (hCk 0)
  refine ⟨B + B * (Ck * 2 ^ L) + 1, by positivity, fun h h0 h1 => ?_⟩
  set l : ℝ := h ^ (-ε) with hl
  have hl1 : 1 ≤ l := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by linarith)
  have hl0 : 0 < l := by linarith
  set a : ℝ → ℂ := fun u => ((l * H (l * u) : ℝ) : ℂ) with ha
  have ham : Measurable a := by fun_prop
  have has : ∀ u, u ∉ Icc (0 : ℝ) 1 → a u = 0 := by
    intro u hu
    have : H (l * u) = 0 := by
      refine hHs _ fun hcon => hu ⟨?_, ?_⟩
      · exact nonneg_of_mul_nonneg_right hcon.1 hl0
      · by_contra hlt
        push Not at hlt
        nlinarith [hcon.2]
    simp [ha, this]
  have hab : ∀ u, ‖a u‖ ≤ B * l := by
    intro u
    rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hl0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) hl0.le
  have hai : Integrable a := by
    have hsupp : Function.support a ⊆ Icc (0 : ℝ) 1 := fun u hu => by
      by_contra hcon
      exact hu (has u hcon)
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact Measure.integrableOn_of_bounded (M := B * l) (by simp) ham.aestronglyMeasurable
      (Eventually.of_forall hab)
  have hki : Integrable (k : ℝ → ℂ) := k.integrable
  have hci : Integrable (a ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : ℝ → ℂ)) :=
    hai.integrable_convolution _ hki
  have hcm : Measurable (a ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : ℝ → ℂ)) := by
    refine Continuous.measurable ?_
    refine BddAbove.continuous_convolution_right_of_integrable _ ?_ hai k.continuous
    obtain ⟨C0, -, hC0⟩ := k.decay 0 0
    refine ⟨C0, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa using hC0 x
  have hh : (l ^ (M + 1))⁻¹ ≤ h ^ D := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le ?_
    rw [div_le_iff₀ hε] at hM
    push_cast
    nlinarith
  refine ⟨a, fun s => k s - (a ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : ℝ → ℂ)) s, ham,
    k.continuous.measurable.sub hcm, hai, hki.sub hci, fun u => (hab u).trans ?_,
    fun u hu => has u fun hcon => hu ⟨by linarith [hcon.1], hcon.2⟩, fun s => ?_, fun v hv => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hl0.le
    have : 0 ≤ B * (Ck * 2 ^ L) := by positivity
    linarith
  · -- the size of the second kernel
    set f : ℝ → ℂ := fun w => k (s + -l⁻¹ * w) with hf
    have hfs : ContDiff ℝ ∞ f := (k.smooth ⊤).comp (by fun_prop)
    have hconv : (a ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : ℝ → ℂ)) s = ∫ w, (H w : ℂ) * f w := by
      rw [convolution_def]
      have h2 := Measure.integral_comp_mul_left (fun w => (H w : ℂ) * f w * l) l
      rw [integral_mul_const (l : ℂ) fun w => (H w : ℂ) * f w, abs_of_pos (inv_pos.2 hl0)] at h2
      have h3 : (l⁻¹ : ℝ) • ((∫ w, (H w : ℂ) * f w) * (l : ℂ)) = ∫ w, (H w : ℂ) * f w := by
        have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
        rw [Complex.real_smul, Complex.ofReal_inv]
        rw [mul_comm _ (l : ℂ), ← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
      rw [← h3, ← h2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [ContinuousLinearMap.mul_apply', ha, hf]
      have : s + -l⁻¹ * (l * t) = s - t := by field_simp; ring
      rw [this]
      push_cast
      ring
    have hder : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (M + 1) f y‖
        ≤ h ^ D * (Ck * 2 ^ L * ((1 + |s|) ^ L)⁻¹) := by
      intro y hy
      have h4 : iteratedDeriv (M + 1) f y
          = (-l⁻¹) ^ (M + 1) • iteratedDeriv (M + 1) (k : ℝ → ℂ) (s + -l⁻¹ * y) := by
        have h5 := congrFun (iteratedDeriv_comp_const_smul (n := M + 1)
          (f := fun z => k (s + z)) (((k.smooth ⊤).comp (contDiff_const.add contDiff_id)).of_le
            (by exact_mod_cast le_top)) (-l⁻¹)) y
        rw [iteratedDeriv_comp_const_add] at h5
        exact h5
      rw [h4, norm_smul, norm_pow, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hl0, inv_pow]
      refine mul_le_mul hh ?_ (norm_nonneg _) (by positivity)
      have h6 := hCk (s + -l⁻¹ * y)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h6
      have h7 : 1 + |s| ≤ 2 * (1 + |s + -l⁻¹ * y|) := by
        have h8 : |l⁻¹ * y| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hl0.le) hy.1)]
          exact (mul_le_of_le_one_left hy.1 (inv_le_one_of_one_le₀ hl1)).trans hy.2
        have h9 : |s| ≤ |s + -l⁻¹ * y| + |l⁻¹ * y| := by
          calc |s| = |(s + -l⁻¹ * y) + l⁻¹ * y| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        linarith [abs_nonneg (s + -l⁻¹ * y)]
      have h10 : (1 + |s|) ^ L ≤ 2 ^ L * (1 + |s + -l⁻¹ * y|) ^ L := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h7 L
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc ‖iteratedDeriv (M + 1) (k : ℝ → ℂ) (s + -l⁻¹ * y)‖ * (1 + |s|) ^ L
          ≤ ‖iteratedDeriv (M + 1) (k : ℝ → ℂ) (s + -l⁻¹ * y)‖
            * (2 ^ L * (1 + |s + -l⁻¹ * y|) ^ L) := by gcongr
        _ = ((1 + |s + -l⁻¹ * y|) ^ L * ‖iteratedDeriv (M + 1) (k : ℝ → ℂ) (s + -l⁻¹ * y)‖)
            * 2 ^ L := by ring
        _ ≤ Ck * 2 ^ L := by gcongr
    have h11 := norm_sub_integral_le hHm hB hHs hmom hfs hder
    have h12 : f 0 = k s := by simp [hf]
    rw [h12, ← hconv] at h11
    refine h11.trans ?_
    calc B * (h ^ D * (Ck * 2 ^ L * ((1 + |s|) ^ L)⁻¹))
        = (B * (Ck * 2 ^ L)) * (h ^ D * ((1 + |s|) ^ L)⁻¹) := by ring
      _ ≤ (B + B * (Ck * 2 ^ L) + 1) * (h ^ D * ((1 + |s|) ^ L)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = _ := by ring
  · -- the Fourier transform of the sum
    set w : ℝ := (2 * Real.pi)⁻¹ * v with hw
    have hwV : |w| ≤ V := by
      rw [hw, abs_mul, abs_of_pos (by positivity)]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) hv
      refine inv_le_one_of_one_le₀ ?_
      linarith [Real.pi_gt_three]
    have he : ∀ F : ℝ → ℂ, Integrable F → Integrable fun u => F u * cexp (-(I * (u * v : ℝ))) := by
      intro F hF
      refine hF.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun u => ?_)
      rw [Complex.norm_exp]
      simp
    have hsplit : (fun u => (a u + (k u - (a ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : ℝ → ℂ)) u))
        * cexp (-(I * (u * v : ℝ)))) = fun u => (a u * cexp (-(I * (u * v : ℝ))) +
          k u * cexp (-(I * (u * v : ℝ)))) -
          (a ⋆[ContinuousLinearMap.mul ℂ ℂ] (k : ℝ → ℂ)) u * cexp (-(I * (u * v : ℝ))) := by
      funext u; ring
    have hsum : Integrable fun u => a u * cexp (-(I * (u * v : ℝ))) +
        k u * cexp (-(I * (u * v : ℝ))) := (he _ hai).add (he _ hki)
    rw [hsplit, integral_sub hsum (he _ hci),
      integral_add (he _ hai) (he _ hki), integral_mul_cexp_eq_fourier,
      integral_mul_cexp_eq_fourier, integral_mul_cexp_eq_fourier,
      Real.fourier_mul_convolution_eq hai hki, ← hw, hk w hwV]
    ring

end ReverseSquareKnapp
