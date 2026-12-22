-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Curve.ChangeOfVariables
public import ReverseSquareKnapp.Knapp.Curve.Kernel
public import ReverseSquareKnapp.Knapp.Curve.Plane

/-! # The restricted bound for a plane curve, with a real parameter -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The extension integral of a plane curve with real parameter. -/
noncomputable def lineExtension (φ : ℝ → ℝ) (G : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∫ s, cexp (I * (z.1 * s + z.2 * φ s : ℝ)) * G s

theorem aestronglyMeasurable_lineExtension {φ : ℝ → ℝ} (hφ : Measurable φ) {G : ℝ → ℂ}
    (hG : Measurable G) : AEStronglyMeasurable (lineExtension φ G) volume := by
  have h : Measurable (Function.uncurry fun (z : ℝ × ℝ) (s : ℝ) =>
      cexp (I * (z.1 * s + z.2 * φ s : ℝ)) * G s) := by
    unfold Function.uncurry
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.aestronglyMeasurable

/-- The part of the parameter square at distance more than `ε` above the diagonal. -/
def sepSet (η ε : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-η) η ∧ p.2 ∈ Icc (-η) η ∧ p.1 + ε < p.2}

theorem measurableSet_sepSet (η ε : ℝ) : MeasurableSet (sepSet η ε) :=
  (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
    (measurableSet_lt (measurable_fst.add_const _) measurable_snd))

theorem volume_sepSet_lt_top (η ε : ℝ) : volume (sepSet η ε) < ⊤ := by
  have hsub : sepSet η ε ⊆ Icc (-η) η ×ˢ Icc (-η) η := fun p hp => ⟨hp.1, hp.2.1⟩
  refine (measure_mono hsub).trans_lt ?_
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

section Bound

variable {φ : ℝ → ℝ} {η c : ℝ} {A : Set ℝ} {G : ℝ → ℂ}

theorem enorm_mul_le_one (hGA : ∀ s, ‖G s‖ ≤ A.indicator (fun _ => (1 : ℝ)) s) (p : ℝ × ℝ) :
    ‖G p.1 * G p.2‖ₑ ≤ 1 := by
  have h1 : ∀ s, ‖G s‖ₑ ≤ 1 := fun s => by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((hGA s).trans ?_)
    by_cases hs : s ∈ A <;> simp [hs]
  rw [enorm_mul]
  exact mul_le_one' (h1 _) (h1 _)

theorem eq_zero_of_notMem (hGA : ∀ s, ‖G s‖ ≤ A.indicator (fun _ => (1 : ℝ)) s) {s : ℝ}
    (hs : s ∉ A) : G s = 0 := by
  have := hGA s
  rw [indicator_of_notMem hs] at this
  exact norm_le_zero_iff.1 this

theorem mul_eq_zero_of_notMem (hGA : ∀ s, ‖G s‖ ≤ A.indicator (fun _ => (1 : ℝ)) s) {p : ℝ × ℝ}
    (hp : p ∉ A ×ˢ A) : G p.1 * G p.2 = 0 := by
  by_cases h1 : p.1 ∈ A
  · have h2 : p.2 ∉ A := fun h2 => hp ⟨h1, h2⟩
    rw [eq_zero_of_notMem hGA h2, mul_zero]
  · rw [eq_zero_of_notMem hGA h1, zero_mul]

theorem le_abs_det
    (hmono : ∀ v ∈ Icc (-η) η, ∀ w ∈ Icc (-η) η, v ≤ w → c * (w - v) ≤ deriv φ w - deriv φ v)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ sepSet η ε) :
    c * |p.2 - p.1| ≤ |(curveMapDeriv φ p).det| ∧ ε < |p.2 - p.1| := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 : 0 < p.2 - p.1 := by linarith
  have h5 := hmono _ h1 _ h2 (by linarith)
  rw [det_curveMapDeriv, abs_of_pos h4]
  exact ⟨h5.trans (le_abs_self _), by linarith⟩

theorem rpow_neg_le_of_le {x y : ℝ≥0∞} (h : x ≤ y) {b : ℝ} (hb : 0 ≤ b) : y ^ (-b) ≤ x ^ (-b) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hb)

/-- The transported tensor square on the separated part, with its three norm bounds. -/
theorem exists_density (hc : 0 < c) (hφ : ∀ s ∈ Icc (-η) η, DifferentiableAt ℝ φ s)
    (hmono : ∀ v ∈ Icc (-η) η, ∀ w ∈ Icc (-η) η, v ≤ w → c * (w - v) ≤ deriv φ w - deriv φ v)
    (hG : Measurable G) (hGA : ∀ s, ‖G s‖ ≤ A.indicator (fun _ => (1 : ℝ)) s)
    (hA : MeasurableSet A) (hAf : volume A < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ × ℝ → ℂ, Integrable F ∧ MemLp F 2 ∧
      (∀ e : ℝ × ℝ → ℂ, ∫ y, e y * F y =
        ∫ p in sepSet η ε, e (curveMap φ p) * (G p.1 * G p.2)) ∧
      ∀ b : ℝ, 0 ≤ b → b < 1 → ∫⁻ y, ‖F y‖ₑ ^ (1 + b) ≤
        ENNReal.ofReal c ^ (-b) * ((2 * ENNReal.ofReal (1 / (1 - b)) + 1) *
          volume A ^ (2 - b)) := by
  have hD := measurableSet_sepSet η ε
  have hdetpos : ∀ p ∈ sepSet η ε, c * ε ≤ |(curveMapDeriv φ p).det| := fun p hp => by
    obtain ⟨h1, h2⟩ := le_abs_det hmono hε hp
    exact (mul_le_mul_of_nonneg_left h2.le hc.le).trans h1
  have hstrict : ∀ v ∈ Icc (-η) η, ∀ w ∈ Icc (-η) η, v < w → deriv φ v < deriv φ w :=
    fun v hv w hw hvw => by
      have := hmono v hv w hw hvw.le
      nlinarith [mul_pos hc (sub_pos.2 hvw)]
  have hinj : InjOn (curveMap φ) (sepSet η ε) :=
    (injOn_curveMap ordConnected_Icc hφ hstrict).mono
      fun (p : ℝ × ℝ) hp => (⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩ :
        p.1 ∈ Icc (-η) η ∧ p.2 ∈ Icc (-η) η ∧ p.1 < p.2)
  obtain ⟨F, hFm, hFi, hFr⟩ := exists_transport (Θ := curveMap φ) (Θ' := curveMapDeriv φ)
    (h := fun p : ℝ × ℝ => G p.1 * G p.2) hD
    (fun p hp => (hasFDerivAt_curveMap (hφ _ hp.1) (hφ _ hp.2.1)).hasFDerivWithinAt) hinj
    (fun p hp => by
      have := hdetpos p hp
      exact abs_pos.1 (lt_of_lt_of_le (mul_pos hc hε) this))
    (by simp_rw [det_curveMapDeriv]
        exact ((measurable_deriv φ).comp measurable_snd).sub
          ((measurable_deriv φ).comp measurable_fst))
    (by fun_prop)
  have hbound : ∀ b : ℝ, 0 ≤ b → ∫⁻ y, ‖F y‖ₑ ^ (1 + b) ≤
      ENNReal.ofReal (c * ε) ^ (-b) * volume (sepSet η ε) := fun b hb => by
    rw [hFr (1 + b) (by linarith), ← setLIntegral_const]
    refine setLIntegral_mono' hD fun p hp => ?_
    rw [show 1 - (1 + b) = -b by ring]
    calc _ ≤ ENNReal.ofReal (c * ε) ^ (-b) * 1 := by
          exact mul_le_mul' (rpow_neg_le_of_le (ENNReal.ofReal_le_ofReal (hdetpos p hp)) hb)
            (ENNReal.rpow_le_one (enorm_mul_le_one hGA p) (by linarith))
      _ = _ := mul_one _
  have hfin : ∀ b : ℝ, 0 ≤ b → ∫⁻ y, ‖F y‖ₑ ^ (1 + b) < ⊤ := fun b hb =>
    (hbound b hb).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero
      (by simpa using mul_pos hc hε) ENNReal.ofReal_ne_top).lt_top (volume_sepSet_lt_top η ε))
  refine ⟨F, ⟨hFm.aestronglyMeasurable, ?_⟩, ?_, hFi, fun b hb0 hb1 => ?_⟩
  · have := hfin 0 le_rfl
    simpa [hasFiniteIntegral_iff_enorm] using this
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hFm.aestronglyMeasurable]
    have := hfin 1 zero_le_one
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at this
    simpa using this
  · rw [hFr (1 + b) (by linarith)]
    calc ∫⁻ p in sepSet η ε, ENNReal.ofReal |(curveMapDeriv φ p).det| ^ (1 - (1 + b)) *
          ‖G p.1 * G p.2‖ₑ ^ (1 + b)
        ≤ ∫⁻ p in sepSet η ε, (A ×ˢ A).indicator
            (fun p => ENNReal.ofReal c ^ (-b) * ENNReal.ofReal |p.2 - p.1| ^ (-b)) p := by
          refine setLIntegral_mono' hD fun p hp => ?_
          by_cases hpA : p ∈ A ×ˢ A
          · rw [indicator_of_mem hpA, show 1 - (1 + b) = -b by ring]
            obtain ⟨h1, h2⟩ := le_abs_det hmono hε hp
            have h3 : ENNReal.ofReal |p.2 - p.1| ≠ 0 := by
              rw [Ne, ENNReal.ofReal_eq_zero, not_le]
              linarith
            rw [← ENNReal.mul_rpow_of_ne_zero (by simpa using hc) h3,
              ← ENNReal.ofReal_mul hc.le]
            calc _ ≤ ENNReal.ofReal (c * |p.2 - p.1|) ^ (-b) * 1 := by
                  exact mul_le_mul' (rpow_neg_le_of_le (ENNReal.ofReal_le_ofReal h1) hb0)
                    (ENNReal.rpow_le_one (enorm_mul_le_one hGA p) (by linarith))
              _ = _ := mul_one _
          · rw [mul_eq_zero_of_notMem hGA hpA]
            simp [show 0 < 1 + b by linarith]
      _ ≤ ∫⁻ p, (A ×ˢ A).indicator
            (fun p => ENNReal.ofReal c ^ (-b) * ENNReal.ofReal |p.2 - p.1| ^ (-b)) p :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal c ^ (-b) * ∫⁻ p in A ×ˢ A, ENNReal.ofReal |p.2 - p.1| ^ (-b) := by
          rw [lintegral_indicator (hA.prod hA), lintegral_const_mul _ (by fun_prop)]
      _ ≤ _ := by
          gcongr
          exact lintegral_lintegral_abs_sub_rpow_neg_le hb0 hb1 hA hAf

/-- The restricted bound with real parameter. -/
theorem lineExtension_restricted {q : ℝ} (hq : 4 < q) (hc : 0 < c) (hφm : Measurable φ)
    (hφ : ∀ s ∈ Icc (-η) η, DifferentiableAt ℝ φ s)
    (hmono : ∀ v ∈ Icc (-η) η, ∀ w ∈ Icc (-η) η, v ≤ w → c * (w - v) ≤ deriv φ w - deriv φ v) :
    ∃ C : ℝ≥0, ∀ (A : Set ℝ) (G : ℝ → ℂ), MeasurableSet A → A ⊆ Icc (-η) η → Measurable G →
      (∀ s, ‖G s‖ ≤ A.indicator (fun _ => (1 : ℝ)) s) →
      eLpNorm (lineExtension φ G) (ENNReal.ofReal q) volume ≤ C * volume A ^ (1 - 3 / q) := by
  have hq2 : 2 < q / 2 := by linarith
  obtain ⟨C₀, hC₀⟩ := hausdorff_young_plane hq2
  -- the dual exponent is `1 + b`
  set b : ℝ := 1 / (q / 2 - 1) with hb
  have hb0 : 0 < b := by rw [hb]; exact one_div_pos.2 (by linarith)
  have hb1 : b < 1 := by rw [hb, div_lt_one (by linarith)]; linarith
  have hdual : q / 2 / (q / 2 - 1) = 1 + b := by
    have h1 : q / 2 - 1 ≠ 0 := by linarith
    rw [hb, div_eq_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
    ring
  set M : ℝ≥0∞ := (ENNReal.ofReal c ^ (-b) * (2 * ENNReal.ofReal (1 / (1 - b)) + 1)) ^
    (1 / (1 + b)) with hM
  have hMtop : M ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ?_ ?_)
    · exact ENNReal.rpow_ne_top_of_ne_zero (by simpa using hc) ENNReal.ofReal_ne_top
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top, by simp⟩
  have hexp : (2 - b) * (1 / (1 + b)) = 2 * (1 - 3 / q) := by
    rw [← hdual, hb]
    have h1 : q / 2 - 1 ≠ 0 := by linarith
    have h2 : q ≠ 0 := by linarith
    have h3 : q - 2 ≠ 0 := by linarith
    field_simp
    ring
  set C₁ : ℝ≥0∞ := 2 * (C₀ * M) with hC₁
  have hC₁top : C₁ ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.coe_ne_top hMtop)
  refine ⟨(C₁ ^ (1 / 2 : ℝ)).toNNReal, fun A G hA hAK hG hGA => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₁top)]
  have hAf : volume A < ⊤ := (measure_mono hAK).trans_lt isCompact_Icc.measure_lt_top
  have hGi : Integrable G := by
    refine integrable_of_le_indicator (H := 1) hA hAf hG.aestronglyMeasurable fun s => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hGA s)).trans_eq ?_
    by_cases hs : s ∈ A <;> simp [hs]
  set E := lineExtension φ G with hE
  have hEm : AEStronglyMeasurable E volume := aestronglyMeasurable_lineExtension hφm hG
  -- the truncated squares
  set u : ℝ × ℝ → ℝ → ℂ := fun z s => cexp (I * (z.1 * s + z.2 * φ s : ℝ)) * G s with hu
  have hui : ∀ z, Integrable (u z) := fun z => by
    refine hGi.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => (norm_cexp_I_mul_real _).le)
  set S : ℕ → ℝ × ℝ → ℂ := fun n z =>
    2 * ∫ p in sepSet η (1 / ((n : ℝ) + 1)), u z p.1 * u z p.2 with hS
  have hlim : ∀ z, Tendsto (fun n => S n z) atTop (𝓝 (E z ^ 2)) := fun z =>
    tendsto_sq_integral (hui z) measurableSet_Icc fun s hs => by
      simp only [hu]
      rw [eq_zero_of_notMem hGA fun h => hs (hAK h), mul_zero]
  have hSn : ∀ n, eLpNorm (S n) (ENNReal.ofReal (q / 2)) volume ≤
      C₁ * volume A ^ (2 * (1 - 3 / q)) := fun n => by
    obtain ⟨F, hF1, hF2, hFi, hFb⟩ := exists_density hc hφ hmono hG hGA hA hAf
      (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hSF : S n = (2 : ℂ) • fun z : ℝ × ℝ =>
        ∫ y : ℝ × ℝ, cexp (I * (z.1 * y.1 + z.2 * y.2 : ℝ)) * F y := by
      funext z
      simp only [hS, Pi.smul_apply, smul_eq_mul]
      rw [hFi fun y => cexp (I * (z.1 * y.1 + z.2 * y.2 : ℝ))]
      congr 1
      refine setIntegral_congr_fun (measurableSet_sepSet _ _) fun p _ => ?_
      simp only [hu, curveMap]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hFs : eLpNorm F (ENNReal.ofReal (q / 2 / (q / 2 - 1))) volume ≤
        M * volume A ^ (2 * (1 - 3 / q)) := by
      rw [hdual, eLpNorm_eq_lintegral_rpow_enorm_toReal
        (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
        ENNReal.ofReal_ne_top hF1.1, ENNReal.toReal_ofReal (by linarith)]
      refine (ENNReal.rpow_le_rpow (hFb b hb0.le hb1) (by positivity)).trans_eq ?_
      rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hexp]
    rw [hSF, eLpNorm_const_smul]
    calc _ ≤ ‖(2 : ℂ)‖ₑ * (C₀ * (M * volume A ^ (2 * (1 - 3 / q)))) := by
          gcongr
          exact (hC₀ F hF1 hF2).trans (by gcongr)
      _ = _ := by
          rw [hC₁, show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm]; simp]
          ring
  have hSnm : ∀ n, AEStronglyMeasurable (S n) volume := fun n =>
    aestronglyMeasurable_of_eLpNorm_ne_top ((hSn n).trans_lt (ENNReal.mul_lt_top hC₁top.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by
        have : 3 / q < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith) hAf.ne))).ne
  have hE2m : AEStronglyMeasurable (fun z => E z ^ 2) volume := hEm.pow 2
  have hsq : eLpNorm (fun z => E z ^ 2) (ENNReal.ofReal (q / 2)) volume ≤
      C₁ * volume A ^ (2 * (1 - 3 / q)) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hSnm _ hE2m
      (Eventually.of_forall hlim)).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall hSn)).trans (liminf_const _).le
  have hroot : eLpNorm E (ENNReal.ofReal q) volume =
      eLpNorm (fun z => E z ^ 2) (ENNReal.ofReal (q / 2)) volume ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
        ENNReal.ofReal_ne_top hEm, eLpNorm_eq_lintegral_rpow_enorm_toReal
        (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
        ENNReal.ofReal_ne_top hE2m, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith), ← ENNReal.rpow_mul]
    congr 1
    · refine lintegral_congr fun z => ?_
      rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      push_cast
      ring
    · have : q ≠ 0 := by linarith
      field_simp
  rw [hroot]
  refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  congr 2
  ring

end Bound

end ReverseSquareKnapp
