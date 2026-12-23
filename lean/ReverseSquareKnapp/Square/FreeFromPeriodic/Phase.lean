-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic

/-! # Rapid decay of oscillatory integrals without stationary points, uniformly in parameters -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The phase `⟨e, η⟩ - s φ(η)` with parameter `(e, s)`. -/
noncomputable def linPhase (φ : E → ℝ) (q : E × ℝ) (η : E) : ℝ := ⟪q.1, η⟫ - q.2 * φ η

/-- The derivative of the phase at `η` in the direction `e`, as a function of `(η, (e, s))`. -/
noncomputable def dirDeriv (φ : E → ℝ) (z : E × (E × ℝ)) : ℝ :=
  ⟪z.2.1, z.2.1⟫ - z.2.2 * fderiv ℝ φ z.1 z.2.1

/-- One integration by parts in the direction `e`. -/
noncomputable def ibpStep (φ : E → ℝ) (u : E × (E × ℝ) → ℂ) (z : E × (E × ℝ)) : ℂ :=
  fderiv ℝ (fun y => u y / ((dirDeriv φ y : ℝ) : ℂ)) z (z.2.1, 0)

theorem contDiff_dirDeriv {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dirDeriv φ) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ fun z : E × (E × ℝ) => fderiv ℝ φ z.1 z.2.1 :=
    (h1.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun z : E × (E × ℝ) => ⟪z.2.1, z.2.1⟫ :=
    (contDiff_fst.comp contDiff_snd).inner ℝ (contDiff_fst.comp contDiff_snd)
  exact h3.sub ((contDiff_snd.comp contDiff_snd).mul h2)

theorem isOpen_dirDeriv_ne {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsOpen {z | dirDeriv φ z ≠ 0} :=
  isOpen_ne.preimage (contDiff_dirDeriv hφ).continuous

theorem contDiffOn_quotient {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {u : E × (E × ℝ) → ℂ}
    (hu : ContDiffOn ℝ ∞ u {z | dirDeriv φ z ≠ 0}) :
    ContDiffOn ℝ ∞ (fun y => u y / ((dirDeriv φ y : ℝ) : ℂ)) {z | dirDeriv φ z ≠ 0} := by
  simp only [div_eq_mul_inv]
  refine hu.mul (ContDiffOn.inv ?_ fun z hz => by exact_mod_cast hz)
  exact (ofRealCLM.contDiff.comp (contDiff_dirDeriv hφ)).contDiffOn

theorem contDiffOn_ibpStep {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {u : E × (E × ℝ) → ℂ}
    (hu : ContDiffOn ℝ ∞ u {z | dirDeriv φ z ≠ 0}) :
    ContDiffOn ℝ ∞ (ibpStep φ u) {z | dirDeriv φ z ≠ 0} := by
  have h1 := (contDiffOn_quotient hφ hu).fderiv_of_isOpen (m := ∞) (isOpen_dirDeriv_ne hφ)
    (by simp)
  exact h1.clm_apply (((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffOn)

theorem ibpStep_eq_zero {φ : E → ℝ} {u : E × (E × ℝ) → ℂ} {B : Set E} (hB : IsClosed B)
    (hu : ∀ z, z.1 ∉ B → u z = 0) : ∀ z, z.1 ∉ B → ibpStep φ u z = 0 := by
  intro z hz
  have h1 : (fun y => u y / ((dirDeriv φ y : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
    have h2 : {y : E × (E × ℝ) | y.1 ∉ B} ∈ 𝓝 z :=
      (hB.isOpen_compl.preimage continuous_fst).mem_nhds hz
    filter_upwards [h2] with y hy
    rw [hu y hy, zero_div]
  rw [ibpStep, h1.fderiv_eq]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem norm_integral_ibpStep {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {u : E × (E × ℝ) → ℂ}
    (hu : ContDiffOn ℝ ∞ u {z | dirDeriv φ z ≠ 0}) {B : Set E} (hB : IsCompact B)
    (huB : ∀ z, z.1 ∉ B → u z = 0) {q : E × ℝ} (hq : ∀ η, dirDeriv φ (η, q) ≠ 0) (t : ℝ) :
    |t| * ‖∫ η, cexp (I * (t * linPhase φ q η : ℝ)) * u (η, q)‖ =
      ‖∫ η, cexp (I * (t * linPhase φ q η : ℝ)) * ibpStep φ u (η, q)‖ := by
  set v : E → ℂ := fun η => u (η, q) / ((dirDeriv φ (η, q) : ℝ) : ℂ) with hv
  have hopen := isOpen_dirDeriv_ne hφ
  have hv1 : ∀ η, HasFDerivAt v ((fderiv ℝ (fun y => u y / ((dirDeriv φ y : ℝ) : ℂ)) (η, q)).comp
      (ContinuousLinearMap.inl ℝ E (E × ℝ))) η := by
    intro η
    have h1 := ((contDiffOn_quotient hφ hu).contDiffAt (hopen.mem_nhds (hq η))).differentiableAt
      (by simp)
    exact HasFDerivAt.comp (f := fun η => (η, q)) η h1.hasFDerivAt (hasFDerivAt_prodMk_left η q)
  have hv2 : ∀ η, fderiv ℝ v η q.1 = ibpStep φ u (η, q) := by
    intro η
    rw [(hv1 η).fderiv]
    simp [ibpStep]
  have hslice : ∀ f : E × (E × ℝ) → ℂ, ContDiffOn ℝ ∞ f {z | dirDeriv φ z ≠ 0} →
      Continuous fun η => f (η, q) := by
    intro f hf
    exact hf.continuousOn.comp_continuous (by fun_prop) hq
  have huc : Continuous fun η => u (η, q) := hslice u hu
  have hsc : Continuous fun η => ibpStep φ u (η, q) := hslice _ (contDiffOn_ibpStep hφ hu)
  have hvc : Continuous v := hslice _ (contDiffOn_quotient hφ hu)
  have hucs : HasCompactSupport fun η => u (η, q) :=
    HasCompactSupport.intro hB fun η hη => huB _ hη
  have hscs : HasCompactSupport fun η => ibpStep φ u (η, q) :=
    HasCompactSupport.intro hB fun η hη => ibpStep_eq_zero hB.isClosed huB _ hη
  have hvcs : HasCompactSupport v :=
    HasCompactSupport.intro hB fun η hη => by simp [hv, huB (η, q) hη]
  set e : E → ℂ := fun w => cexp (I * (t * linPhase φ q w : ℝ)) with he
  have hed : ∀ w, HasFDerivAt e (e w • (I • (ofRealCLM.comp
      (t • (innerSL ℝ q.1 - q.2 • fderiv ℝ φ w))))) w := by
    intro w
    have h1 : HasFDerivAt φ (fderiv ℝ φ w) w :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ((t * linPhase φ q w : ℝ) : ℂ))
        (ofRealCLM.comp (t • (innerSL ℝ q.1 - q.2 • fderiv ℝ φ w))) w :=
      ofRealCLM.hasFDerivAt.comp w
        (((innerSL ℝ q.1).hasFDerivAt.sub (h1.const_mul q.2)).const_mul t)
    exact (h2.const_mul I).cexp
  have hec : Continuous e := by
    have := hφ.continuous
    simp only [he, linPhase]
    fun_prop
  have hkey : ∀ w, fderiv ℝ e w q.1 * v w = (I * t) * (e w * u (w, q)) := by
    intro w
    rw [(hed w).fderiv]
    have h1 : ((dirDeriv φ (w, q) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq w
    have h2 : (e w • (I • (ofRealCLM.comp (t • (innerSL ℝ q.1 - q.2 • fderiv ℝ φ w))))) q.1 =
        e w * (I * (t * ((dirDeriv φ (w, q) : ℝ) : ℂ))) := by
      simp [dirDeriv]
    rw [h2]
    simp only [hv]
    field_simp
  have hint : Integrable fun w => (I * t) * (e w * u (w, q)) :=
    (((hec.mul huc).integrable_of_hasCompactSupport hucs.mul_left)).const_mul _
  have hint2 : Integrable fun w => e w * ibpStep φ u (w, q) :=
    (hec.mul hsc).integrable_of_hasCompactSupport hscs.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := e) (g := v) (v := q.1) (by simpa only [hkey] using hint)
    (by simpa only [hv2] using hint2)
    ((hec.mul hvc).integrable_of_hasCompactSupport hvcs.mul_left)
    (fun w _ => (hed w).differentiableAt) (fun w _ => (hv1 w).differentiableAt)
  simp only [hkey, hv2] at hibp
  rw [integral_const_mul] at hibp
  rw [hibp, norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]

theorem exists_norm_integral_le_of_family {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {B : Set E}
    (hB : IsCompact B) {Q : Set (E × ℝ)} (hQ : IsCompact Q)
    (hQ0 : ∀ q ∈ Q, ∀ η, dirDeriv φ (η, q) ≠ 0) (N : ℕ) :
    ∀ u : E × (E × ℝ) → ℂ, ContDiffOn ℝ ∞ u {z | dirDeriv φ z ≠ 0} →
      (∀ z, z.1 ∉ B → u z = 0) → ∃ C : ℝ, ∀ q ∈ Q, ∀ t : ℝ, 0 < t →
        ‖∫ η, cexp (I * (t * linPhase φ q η : ℝ)) * u (η, q)‖ ≤ C * (t⁻¹) ^ N := by
  induction N with
  | zero =>
    intro u hu huB
    obtain ⟨M, hM⟩ := (hB.prod hQ).exists_bound_of_continuousOn
      (hu.continuousOn.mono fun z hz => hQ0 z.2 hz.2 z.1)
    refine ⟨M * volume.real B, fun q hq t _ => ?_⟩
    rw [pow_zero, mul_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      fun η hη => by rw [huB _ hη, mul_zero]]
    refine norm_setIntegral_le_of_norm_le_const hB.measure_lt_top fun η hη => ?_
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
    exact hM (η, q) ⟨hη, hq⟩
  | succ N ih =>
    intro u hu huB
    obtain ⟨C, hC⟩ := ih (ibpStep φ u) (contDiffOn_ibpStep hφ hu)
      (ibpStep_eq_zero hB.isClosed huB)
    refine ⟨C, fun q hq t ht => ?_⟩
    have h1 := norm_integral_ibpStep hφ hu hB huB (hQ0 q hq) t
    have h2 := hC q hq t ht
    rw [← h1, abs_of_pos ht] at h2
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
    exact h2

/-- Rapid decay in the large parameter `t`, uniformly over a compact set of phases without
critical points. -/
theorem exists_norm_integral_linPhase_le {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {ψ : E → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {Q : Set (E × ℝ)} (hQ : IsCompact Q)
    (hQ0 : ∀ q ∈ Q, ∀ η, dirDeriv φ (η, q) ≠ 0) (N : ℕ) :
    ∃ C : ℝ, ∀ q ∈ Q, ∀ t : ℝ, 0 < t →
      ‖∫ η, cexp (I * (t * linPhase φ q η : ℝ)) * ψ η‖ ≤ C * (t⁻¹) ^ N :=
  exists_norm_integral_le_of_family hφ hψc.isCompact hQ hQ0 N (fun z => ψ z.1)
    (hψ.comp contDiff_fst).contDiffOn fun _ hz => image_eq_zero_of_notMem_tsupport hz

end ReverseSquareKnapp.FreePer
