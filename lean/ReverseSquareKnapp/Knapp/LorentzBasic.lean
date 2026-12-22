-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Elementary facts on Lorentz quasi-norms -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The function `t ↦ t μ(|f| > t)^{1/p}` in the definition of the Lorentz quasi-norm. -/
noncomputable def lorentzProfile (f : α → ℂ) (p : ℝ) (μ : Measure α) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p)

theorem measurable_lorentzProfile (f : α → ℂ) (p : ℝ) :
    Measurable (lorentzProfile f p μ) := by
  have hanti : Antitone fun t : ℝ => μ {x | ENNReal.ofReal t < ‖f x‖ₑ} := fun s t hst =>
    measure_mono fun x hx => (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  exact ENNReal.measurable_ofReal.mul (hanti.measurable.pow_const _)

theorem eLorentzNorm_top (f : α → ℂ) (p : ℝ) :
    eLorentzNorm f p ⊤ μ = ⨆ t : ℝ≥0, lorentzProfile f p μ t := by
  simp [eLorentzNorm, lorentzProfile]

theorem eLorentzNorm_of_ne_top (f : α → ℂ) (p : ℝ) {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    eLorentzNorm f p u μ = (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      lorentzProfile f p μ t ^ u.toReal * ENNReal.ofReal t⁻¹) ^ (1 / u.toReal) := by
  simp [eLorentzNorm, lorentzProfile, hu]

theorem eLorentzNorm_rpow (f : α → ℂ) (p : ℝ) {u : ℝ≥0∞} (hu : u ≠ ⊤) (h1 : 1 ≤ u) :
    eLorentzNorm f p u μ ^ u.toReal = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      lorentzProfile f p μ t ^ u.toReal * ENNReal.ofReal t⁻¹ := by
  have h0 : u.toReal ≠ 0 := (ENNReal.toReal_pos (by positivity) hu).ne'
  rw [eLorentzNorm_of_ne_top f p hu, ← ENNReal.rpow_mul, one_div_mul_cancel h0, ENNReal.rpow_one]

theorem setLIntegral_rpow_mul_inv {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ t in Ioc 0 s, ENNReal.ofReal t ^ u * ENNReal.ofReal t⁻¹ = ENNReal.ofReal (s ^ u / u) := by
  have h1 : ∫⁻ t in Ioc 0 s, ENNReal.ofReal t ^ u * ENNReal.ofReal t⁻¹ =
      ∫⁻ t in Ioc 0 s, ENNReal.ofReal (t ^ (u - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [ENNReal.ofReal_rpow_of_pos ht.1, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      Real.rpow_sub_one ht.1.ne', div_eq_mul_inv]
  have hint : IntegrableOn (fun t : ℝ => t ^ (u - 1)) (Ioc 0 s) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hs,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hu.ne', sub_zero]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

/-- `L^{p,p} = L^p` with equal norms. -/
theorem eLorentzNorm_self {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm f p (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  rw [eLorentzNorm_of_ne_top f p ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]
  congr 1
  have h1 : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  rw [h1, lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun x => norm_nonneg _)
    hf.norm.aemeasurable hp0]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h2 : {x | ENNReal.ofReal t < ‖f x‖ₑ} = {x | t < ‖f x‖} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le]
  simp only [lorentzProfile]
  rw [h2, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos ht0, mul_right_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), Real.rpow_sub_one ht0.ne', div_eq_mul_inv,
    mul_comm]

theorem eLorentzNorm_mono_ae {f g : α → ℂ} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) {p : ℝ} (hp : 0 < p)
    (u : ℝ≥0∞) : eLorentzNorm f p u μ ≤ eLorentzNorm g p u μ := by
  have hprof : ∀ t, lorentzProfile f p μ t ≤ lorentzProfile g p μ t := fun t => by
    have : μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ≤ μ {x | ENNReal.ofReal t < ‖g x‖ₑ} :=
      measure_mono_ae (h.mono fun x hx hx' => lt_of_lt_of_le hx' hx)
    unfold lorentzProfile
    gcongr
  by_cases hu : u = ⊤
  · subst hu
    rw [eLorentzNorm_top, eLorentzNorm_top]
    exact iSup_mono fun t => hprof t
  · rw [eLorentzNorm_of_ne_top _ _ hu, eLorentzNorm_of_ne_top _ _ hu]
    gcongr with t
    exact hprof t

/-- The weak bound in `L^{p,u}`. -/
theorem lorentzProfile_rpow_le (f : α → ℂ) {p : ℝ} (hp : 0 < p) {u : ℝ≥0∞} (hu : u ≠ ⊤)
    (h1 : 1 ≤ u) {t : ℝ} (ht : 0 < t) :
    lorentzProfile f p μ t ^ u.toReal ≤
      ENNReal.ofReal (u.toReal / p) * eLorentzNorm f p u μ ^ u.toReal := by
  have h0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) hu
  rw [eLorentzNorm_rpow f p hu h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ hp.ne']
  set m := μ {x | ENNReal.ofReal t < ‖f x‖ₑ} with hm
  have hmeas : Measurable fun s : ℝ => ENNReal.ofReal s ^ u.toReal * ENNReal.ofReal s⁻¹ := by
    fun_prop
  have h2 : (∫⁻ s in Ioc 0 t, ENNReal.ofReal s ^ u.toReal * ENNReal.ofReal s⁻¹) *
      (m ^ (1 / p)) ^ u.toReal ≤ ∫⁻ s in Ioi (0 : ℝ),
        lorentzProfile f p μ s ^ u.toReal * ENNReal.ofReal s⁻¹ := by
    rw [← lintegral_mul_const _ hmeas]
    refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0))
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    have h3 : m ≤ μ {x | ENNReal.ofReal s < ‖f x‖ₑ} :=
      measure_mono fun x hx => (ENNReal.ofReal_le_ofReal hs.2).trans_lt hx
    rw [mul_right_comm, ← ENNReal.mul_rpow_of_nonneg _ _ h0.le]
    unfold lorentzProfile
    gcongr
  calc lorentzProfile f p μ t ^ u.toReal
      = ENNReal.ofReal u.toReal * (ENNReal.ofReal (t ^ u.toReal / u.toReal) *
          (m ^ (1 / p)) ^ u.toReal) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul h0.le, mul_div_cancel₀ _ h0.ne',
          ← ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.mul_rpow_of_nonneg _ _ h0.le]
        rfl
    _ ≤ _ := by
        rw [setLIntegral_rpow_mul_inv h0 ht.le] at h2
        gcongr

/-- The weak bound in `L^{p,u}`, with the exponent removed. -/
theorem lorentzProfile_le (f : α → ℂ) {p : ℝ} (hp : 0 < p) {u : ℝ≥0∞} (hu : u ≠ ⊤)
    (h1 : 1 ≤ u) (t : ℝ) :
    lorentzProfile f p μ t ≤
      ENNReal.ofReal (u.toReal / p) ^ (1 / u.toReal) * eLorentzNorm f p u μ := by
  have h0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) hu
  rcases le_or_gt t 0 with ht | ht
  · simp [lorentzProfile, ENNReal.ofReal_of_nonpos ht]
  · have := ENNReal.rpow_le_rpow (lorentzProfile_rpow_le (μ := μ) f hp hu h1 ht)
      (one_div_nonneg.2 h0.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 h0.le), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel h0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at this

/-- Lorentz spaces increase with the second index. -/
theorem eLorentzNorm_mono_index {p : ℝ} (hp : 0 < p) {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ f : α → ℂ, eLorentzNorm f p w μ ≤ C * eLorentzNorm f p u μ := by
  by_cases hut : u = ⊤
  · have hw : w = ⊤ := top_le_iff.1 (hut ▸ huw)
    subst hut hw
    exact ⟨1, fun f => by simp⟩
  have h0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) hut
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (u.toReal / p) ^ (1 / u.toReal) with hC₀
  have hC₀t : C₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  by_cases hwt : w = ⊤
  · subst hwt
    refine ⟨C₀.toNNReal, fun f => ?_⟩
    rw [ENNReal.coe_toNNReal hC₀t, eLorentzNorm_top]
    exact iSup_le fun t => lorentzProfile_le f hp hut hu t
  have hw1 : 1 ≤ w := hu.trans huw
  have hw0 : 0 < w.toReal := ENNReal.toReal_pos (by positivity) hwt
  have hle : 0 ≤ w.toReal - u.toReal := sub_nonneg.2 (ENNReal.toReal_mono hwt huw)
  have hC₁t : (C₀ ^ (w.toReal - u.toReal)) ^ (1 / w.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.rpow_ne_top_of_nonneg hle hC₀t)
  refine ⟨((C₀ ^ (w.toReal - u.toReal)) ^ (1 / w.toReal)).toNNReal, fun f => ?_⟩
  rw [ENNReal.coe_toNNReal hC₁t]
  set N := eLorentzNorm f p u μ with hN
  have key : eLorentzNorm f p w μ ^ w.toReal ≤ C₀ ^ (w.toReal - u.toReal) * N ^ w.toReal := by
    have hsplit : ∀ y : ℝ≥0∞, y ^ w.toReal = y ^ u.toReal * y ^ (w.toReal - u.toReal) := fun y => by
      rw [← ENNReal.rpow_add_of_nonneg _ _ h0.le hle, add_sub_cancel]
    have hmeas : Measurable fun t : ℝ =>
        lorentzProfile f p μ t ^ u.toReal * ENNReal.ofReal t⁻¹ :=
      ((measurable_lorentzProfile f p).pow_const _).mul (by fun_prop)
    rw [eLorentzNorm_rpow f p hwt hw1]
    calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          lorentzProfile f p μ t ^ w.toReal * ENNReal.ofReal t⁻¹
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (lorentzProfile f p μ t ^ u.toReal * ENNReal.ofReal t⁻¹) *
            (C₀ * N) ^ (w.toReal - u.toReal) := by
          gcongr ENNReal.ofReal p * ?_
          refine lintegral_mono fun t => ?_
          rw [hsplit, mul_right_comm]
          gcongr
          exact lorentzProfile_le f hp hut hu t
      _ = N ^ u.toReal * (C₀ * N) ^ (w.toReal - u.toReal) := by
          rw [lintegral_mul_const _ hmeas, ← mul_assoc, ← eLorentzNorm_rpow f p hut hu]
      _ = C₀ ^ (w.toReal - u.toReal) * N ^ w.toReal := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hle, hsplit N]
          ring
  have := ENNReal.rpow_le_rpow key (one_div_nonneg.2 hw0.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hw0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hw0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul N,
    mul_one_div_cancel hw0.ne', ENNReal.rpow_one] at this

/-! ### Fatou's lemma -/

/-- Lower semicontinuity of the distribution function under convergence almost everywhere, composed
with a continuous increasing function. -/
theorem comp_distribution_le_liminf {f : ℕ → α → ℂ} {F : α → ℂ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (F x))) (s : ℝ≥0∞) {Φ : ℝ≥0∞ → ℝ≥0∞}
    (hΦ : Continuous Φ) (hmono : Monotone Φ) :
    Φ (μ {x | s < ‖F x‖ₑ}) ≤ liminf (fun k => Φ (μ {x | s < ‖f k x‖ₑ})) atTop := by
  set E : ℕ → Set α := fun N => {x | ∀ k, N ≤ k → s < ‖f k x‖ₑ} with hE
  have hEmono : Monotone E := fun N M hNM x hx k hk => hx k (hNM.trans hk)
  have hsub : μ {x | s < ‖F x‖ₑ} ≤ μ (⋃ N, E N) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with x hx hxF
    have h1 : ∀ᶠ k in atTop, s < ‖f k x‖ₑ := hx.enorm.eventually (lt_mem_nhds hxF)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact mem_iUnion.2 ⟨N, hN⟩
  have hlim : Tendsto (fun N => Φ (μ (E N))) atTop (𝓝 (Φ (μ (⋃ N, E N)))) :=
    (hΦ.tendsto _).comp (tendsto_measure_iUnion_atTop hEmono)
  refine (hmono hsub).trans (le_of_tendsto' hlim fun N => ?_)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hmono (measure_mono fun x hx => hx k hk)

/-- Fatou's lemma for Lorentz quasi-norms under convergence in measure. -/
theorem eLorentzNorm_le_of_tendstoInMeasure {f : ℕ → α → ℂ} {F : α → ℂ}
    (hf : ∀ R, AEStronglyMeasurable (f R) μ) (hF : AEStronglyMeasurable F μ)
    (h : TendstoInMeasure μ f atTop F) {p : ℝ} (hp : 0 < p) {u : ℝ≥0∞} (hu : 1 ≤ u) {B : ℝ≥0∞}
    (hB : ∀ R, eLorentzNorm (f R) p u μ ≤ B) : eLorentzNorm F p u μ ≤ B := by
  obtain ⟨ns, -, hlim⟩ := h.exists_seq_tendsto_ae
  have hp1 : 0 ≤ 1 / p := by positivity
  have hcont : ∀ t : ℝ, Continuous fun m : ℝ≥0∞ => ENNReal.ofReal t * m ^ (1 / p) := fun t =>
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp ENNReal.continuous_rpow_const
  by_cases hut : u = ⊤
  · subst hut
    rw [eLorentzNorm_top]
    refine iSup_le fun t => ?_
    refine (comp_distribution_le_liminf hlim (ENNReal.ofReal t) (hcont t)
      (fun m m' hm => by gcongr)).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    refine le_trans ?_ (hB (ns k))
    rw [eLorentzNorm_top]
    exact le_iSup (fun t : ℝ≥0 => lorentzProfile (f (ns k)) p μ t) t
  have h0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) hut
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hbound : ∀ k, ∫⁻ t in Ioi (0 : ℝ),
      lorentzProfile (f (ns k)) p μ t ^ u.toReal * ENNReal.ofReal t⁻¹ ≤
        B ^ u.toReal / ENNReal.ofReal p := fun k => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp') (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ← eLorentzNorm_rpow _ p hut hu]
    exact ENNReal.rpow_le_rpow (hB _) h0.le
  have hF' : ∫⁻ t in Ioi (0 : ℝ), lorentzProfile F p μ t ^ u.toReal * ENNReal.ofReal t⁻¹ ≤
      B ^ u.toReal / ENNReal.ofReal p := by
    calc ∫⁻ t in Ioi (0 : ℝ), lorentzProfile F p μ t ^ u.toReal * ENNReal.ofReal t⁻¹
        ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun k =>
            lorentzProfile (f (ns k)) p μ t ^ u.toReal * ENNReal.ofReal t⁻¹) atTop := by
          refine lintegral_mono fun t => ?_
          exact comp_distribution_le_liminf hlim (ENNReal.ofReal t)
            (Φ := fun m => (ENNReal.ofReal t * m ^ (1 / p)) ^ u.toReal * ENNReal.ofReal t⁻¹)
            ((ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp
              (ENNReal.continuous_rpow_const.comp (hcont t)))
            (fun m m' hm => by dsimp only; gcongr)
      _ ≤ liminf (fun k => ∫⁻ t in Ioi (0 : ℝ),
            lorentzProfile (f (ns k)) p μ t ^ u.toReal * ENNReal.ofReal t⁻¹) atTop :=
          lintegral_liminf_le fun k =>
            ((measurable_lorentzProfile _ p).pow_const _).mul (by fun_prop)
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  rw [← ENNReal.rpow_le_rpow_iff h0, eLorentzNorm_rpow F p hut hu, mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hp') (Or.inl ENNReal.ofReal_ne_top)).1 hF'

/-! ### Splitting between two Lebesgue spaces -/

theorem lorentzProfile_rpow_self (f : α → ℂ) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    lorentzProfile f p μ t ^ p = ENNReal.ofReal t ^ p * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
  rw [lorentzProfile, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem memLp_of_distribution {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 ≤ p)
    (h : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t ^ p * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} *
      ENNReal.ofReal t⁻¹ < ⊤) : MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  change eLpNorm f (ENNReal.ofReal p) μ < ⊤
  rw [← eLorentzNorm_self hf hp, eLorentzNorm_of_ne_top f p ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
  simp_rw [lorentzProfile_rpow_self f hp0]
  exact h.ne

theorem setLIntegral_Ioi_rpow_lt_top {r : ℝ} (hr : r < 0) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (r - 1)) < ⊤ :=
  (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).lintegral_lt_top

theorem ofReal_rpow_mul_le {m W : ℝ≥0∞} {a b t : ℝ} (ht : 0 < t)
    (h : ENNReal.ofReal t ^ a * m ≤ W) :
    ENNReal.ofReal t ^ b * m * ENNReal.ofReal t⁻¹ ≤ W * ENNReal.ofReal (t ^ (b - a - 1)) := by
  have h1 : ENNReal.ofReal t ^ b = ENNReal.ofReal (t ^ (b - a)) * ENNReal.ofReal t ^ a := by
    rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos ht,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, sub_add_cancel]
  calc ENNReal.ofReal t ^ b * m * ENNReal.ofReal t⁻¹
      = (ENNReal.ofReal t ^ a * m) * (ENNReal.ofReal (t ^ (b - a)) * ENNReal.ofReal t⁻¹) := by
        rw [h1]; ring
    _ ≤ W * (ENNReal.ofReal (t ^ (b - a)) * ENNReal.ofReal t⁻¹) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_sub_one ht.ne',
          div_eq_mul_inv]

/-- Cutting at height one splits a function in `L^{a,u}` between two Lebesgue spaces. -/
theorem memLp_split_of_eLorentzNorm {g : α → ℂ} (hg : AEStronglyMeasurable g μ) {a₀ a a₁ : ℝ}
    (ha₀ : 1 ≤ a₀) (h₀ : a₀ < a) (h₁ : a < a₁) {u : ℝ≥0∞} (hu : 1 ≤ u)
    (hfin : eLorentzNorm g a u μ < ⊤) :
    MemLp ({x | 1 < ‖g x‖}.indicator g) (ENNReal.ofReal a₀) μ ∧
      MemLp ({x | ‖g x‖ ≤ 1}.indicator g) (ENNReal.ofReal a₁) μ := by
  have ha : 0 < a := by linarith
  obtain ⟨C, hC⟩ := eLorentzNorm_mono_index (α := α) (μ := μ) ha hu le_top
  have hweak : eLorentzNorm g a ⊤ μ < ⊤ :=
    (hC g).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)
  set W : ℝ≥0∞ := eLorentzNorm g a ⊤ μ ^ a with hW
  have hWt : W < ⊤ := ENNReal.rpow_lt_top_of_nonneg ha.le hweak.ne
  have hdist : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t ^ a * μ {x | ENNReal.ofReal t < ‖g x‖ₑ} ≤ W := fun t ht => by
    rw [← lorentzProfile_rpow_self g ha, hW, eLorentzNorm_top]
    refine ENNReal.rpow_le_rpow ?_ ha.le
    have := le_iSup (fun s : ℝ≥0 => lorentzProfile g a μ s) t.toNNReal
    simpa [Real.coe_toNNReal t ht.le] using this
  have hnorm : ∀ x, (1 < ‖g x‖ ↔ (1 : ℝ≥0∞) < ‖g x‖ₑ) := fun x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one]
  have hmeas : NullMeasurableSet {x | 1 < ‖g x‖} μ :=
    nullMeasurableSet_lt aemeasurable_const hg.norm.aemeasurable
  have hmeas' : NullMeasurableSet {x | ‖g x‖ ≤ 1} μ :=
    nullMeasurableSet_le hg.norm.aemeasurable aemeasurable_const
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  constructor
  · refine memLp_of_distribution (hg.indicator₀ hmeas) ha₀ ?_
    rw [hunion]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, W * (ENNReal.ofReal t ^ a₀ * ENNReal.ofReal t⁻¹) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            have h1 : μ {x | ENNReal.ofReal t < ‖{x | 1 < ‖g x‖}.indicator g x‖ₑ} ≤ W := by
              refine le_trans (measure_mono fun x hx => ?_) (by simpa using hdist 1 one_pos)
              by_contra hx'
              have hx1 : x ∉ {x | 1 < ‖g x‖} := fun h' => hx' ((hnorm x).1 h')
              rw [mem_ofPred_eq, indicator_of_notMem hx1, enorm_zero] at hx
              exact not_lt_zero hx
            calc _ ≤ ENNReal.ofReal t ^ a₀ * W * ENNReal.ofReal t⁻¹ := by gcongr
              _ = _ := by ring
        _ = W * ENNReal.ofReal (1 ^ a₀ / a₀) := by
            rw [lintegral_const_mul _ (by fun_prop),
              setLIntegral_rpow_mul_inv (by linarith) zero_le_one]
        _ < ⊤ := ENNReal.mul_lt_top hWt ENNReal.ofReal_lt_top
    · calc _ ≤ ∫⁻ t in Ioi (1 : ℝ), W * ENNReal.ofReal (t ^ (a₀ - a - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            have ht0 : (0 : ℝ) < t := one_pos.trans ht
            refine ofReal_rpow_mul_le ht0 (le_trans ?_ (hdist t ht0))
            gcongr with x
            exact enorm_indicator_le_enorm_self _ _
        _ = W * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (a₀ - a - 1)) :=
            lintegral_const_mul' _ _ hWt.ne
        _ < ⊤ := ENNReal.mul_lt_top hWt (setLIntegral_Ioi_rpow_lt_top (by linarith))
  · refine memLp_of_distribution (hg.indicator₀ hmeas') (by linarith) ?_
    rw [hunion]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, W * (ENNReal.ofReal t ^ (a₁ - a) * ENNReal.ofReal t⁻¹) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            have h1 : ENNReal.ofReal t ^ a *
                μ {x | ENNReal.ofReal t < ‖{x | ‖g x‖ ≤ 1}.indicator g x‖ₑ} ≤ W := by
              refine le_trans ?_ (hdist t ht.1)
              gcongr with x
              exact enorm_indicator_le_enorm_self _ _
            refine (ofReal_rpow_mul_le ht.1 h1).trans_eq ?_
            rw [ENNReal.ofReal_rpow_of_pos ht.1, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
              Real.rpow_sub_one ht.1.ne', div_eq_mul_inv]
        _ = W * ENNReal.ofReal (1 ^ (a₁ - a) / (a₁ - a)) := by
            rw [lintegral_const_mul _ (by fun_prop),
              setLIntegral_rpow_mul_inv (by linarith) zero_le_one]
        _ < ⊤ := ENNReal.mul_lt_top hWt ENNReal.ofReal_lt_top
    · refine lt_of_eq_of_lt ?_ ENNReal.zero_lt_top
      rw [← lintegral_zero (α := ℝ) (μ := volume.restrict (Ioi 1))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have h1 : {x | ENNReal.ofReal t < ‖{x | ‖g x‖ ≤ 1}.indicator g x‖ₑ} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        by_cases hx1 : x ∈ {x | ‖g x‖ ≤ 1}
        · rw [mem_ofPred_eq, indicator_of_mem hx1, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (one_pos.trans ht).le] at hx
          exact absurd (hx.trans_le hx1) (not_lt.2 (le_of_lt ht))
        · rw [mem_ofPred_eq, indicator_of_notMem hx1, enorm_zero] at hx
          exact not_lt_zero hx
      simp [h1]

/-! ### Geometric levels -/

theorem sum_inv_le_of_geometric {J : ℕ} {H : Fin J → ℝ≥0} (hH : ∀ i j, i < j → 2 * H i ≤ H j)
    (s : Finset (Fin J)) : ∀ h : ℝ≥0, 0 < h → (∀ j ∈ s, 2 * h ≤ H j) →
      ∑ j ∈ s, (H j)⁻¹ ≤ h⁻¹ := by
  induction s using Finset.induction_on_min with
  | empty => intro h _ _; simp
  | insert a s ha ih =>
    intro h hh hs
    have hnot : a ∉ s := fun h' => lt_irrefl _ (ha a h')
    have h2 : 2 * h ≤ H a := hs a (Finset.mem_insert_self _ _)
    have hpos : 0 < H a := lt_of_lt_of_le (by positivity) h2
    rw [Finset.sum_insert hnot]
    calc (H a)⁻¹ + ∑ j ∈ s, (H j)⁻¹ ≤ (H a)⁻¹ + (H a)⁻¹ := by
          gcongr
          exact ih (H a) hpos fun j hj => hH a j (ha j hj)
      _ = 2 * (H a)⁻¹ := by ring
      _ ≤ 2 * (2 * h)⁻¹ := by gcongr
      _ = h⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

theorem exists_sum_inv_le {J : ℕ} {H : Fin J → ℝ≥0} (hH : ∀ i j, i < j → 2 * H i ≤ H j)
    (s : Finset (Fin J)) (hs : s.Nonempty) (hpos : ∀ j ∈ s, 0 < H j) :
    ∃ i ∈ s, ∑ j ∈ s, (H j)⁻¹ ≤ 2 * (H i)⁻¹ := by
  refine ⟨s.min' hs, s.min'_mem hs, ?_⟩
  rw [← Finset.add_sum_erase _ _ (s.min'_mem hs), two_mul]
  gcongr
  refine sum_inv_le_of_geometric hH _ _ (hpos _ (s.min'_mem hs)) fun j hj => hH _ _ ?_
  exact lt_of_le_of_ne (s.min'_le j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm

/-- The distribution function of a function with geometric levels. -/
theorem distribution_levels {a : ℝ} (ha : 1 ≤ a) {K : ℝ≥0} {J : ℕ} {A : Fin J → Set α}
    {H : Fin J → ℝ≥0} {f : α → ℂ} (hfA : ∀ j, ∀ x ∈ A j, ‖f x‖ₑ ≤ H j)
    (hf0 : ∀ x, x ∉ ⋃ j, A j → f x = 0) (hK : ∀ j, (H j : ℝ≥0∞) ^ a * μ (A j) ≤ K)
    (hH : ∀ i j, i < j → 2 * H i ≤ H j) (t : ℝ≥0) :
    (t : ℝ≥0∞) ^ a * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} = 0 ∨
      ∃ i, t < H i ∧ (t : ℝ≥0∞) ^ a * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ≤
        2 * K * ((t : ℝ≥0∞) * (H i : ℝ≥0∞)⁻¹) := by
  classical
  have ha0 : 0 < a := by linarith
  set s : Finset (Fin J) := Finset.univ.filter fun j => t < H j with hs
  have hsub : {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ⊆ ⋃ j ∈ s, A j := fun x hx => by
    rw [mem_ofPred_eq] at hx
    by_cases hxA : x ∈ ⋃ j, A j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hxA
      refine mem_iUnion₂.2 ⟨j, ?_, hj⟩
      simpa [hs] using hx.trans_le (hfA j x hj)
    · rw [hf0 x hxA, enorm_zero] at hx
      exact absurd hx not_lt_zero
  have hpos : ∀ j ∈ s, 0 < H j := fun j hj =>
    lt_of_le_of_lt (zero_le (a := t)) (Finset.mem_filter.1 hj).2
  have hterm : ∀ j ∈ s, (t : ℝ≥0∞) ^ a * μ (A j) ≤ K * ((t * (H j)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro j hj
    have hjt : t < H j := (Finset.mem_filter.1 hj).2
    have hj0 : H j ≠ 0 := (hpos j hj).ne'
    have h1 : t * (H j)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ hjt.le (zero_le)
    have h2 : (t : ℝ≥0∞) = ((t * (H j)⁻¹ : ℝ≥0) : ℝ≥0∞) * (H j : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, inv_mul_cancel_right₀ hj0]
    calc (t : ℝ≥0∞) ^ a * μ (A j)
        = ((t * (H j)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ a * ((H j : ℝ≥0∞) ^ a * μ (A j)) := by
          conv_lhs => rw [h2]
          rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le, mul_assoc]
      _ ≤ ((t * (H j)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * K := by
          gcongr ?_ * ?_
          · exact ENNReal.rpow_le_rpow_of_exponent_ge (by exact_mod_cast h1) ha
          · exact hK j
      _ = _ := by rw [ENNReal.rpow_one, mul_comm]
  rcases s.eq_empty_or_nonempty with he | hne
  · left
    have : μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} = 0 := by
      refine measure_mono_null hsub ?_
      simp [he]
    rw [this, mul_zero]
  · right
    obtain ⟨i, his, hi⟩ := exists_sum_inv_le hH s hne hpos
    refine ⟨i, (Finset.mem_filter.1 his).2, ?_⟩
    calc (t : ℝ≥0∞) ^ a * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ}
        ≤ (t : ℝ≥0∞) ^ a * ∑ j ∈ s, μ (A j) := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ j ∈ s, K * ((t * (H j)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hterm
      _ = ((K * (t * ∑ j ∈ s, (H j)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          push_cast
          rfl
      _ ≤ ((K * (t * (2 * (H i)⁻¹)) : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = _ := by
          rw [← ENNReal.coe_inv (hpos i his).ne']
          push_cast
          ring

/-- The contribution of one level to the quasi-norm. -/
theorem setLIntegral_level {v : ℝ} (hv : 0 < v) (K h : ℝ≥0) :
    ∫⁻ t in Ioc 0 (h : ℝ), (2 * K * (ENNReal.ofReal t * (h : ℝ≥0∞)⁻¹)) ^ v * ENNReal.ofReal t⁻¹ ≤
      (2 * K : ℝ≥0∞) ^ v * ENNReal.ofReal (1 / v) := by
  rcases eq_or_ne h 0 with h0 | h0
  · simp [h0]
  have h0' : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
  have hpos : (0 : ℝ) < h := by exact_mod_cast pos_iff_ne_zero.2 h0
  calc _ = ∫⁻ t in Ioc 0 (h : ℝ), (2 * K * (h : ℝ≥0∞)⁻¹) ^ v *
        (ENNReal.ofReal t ^ v * ENNReal.ofReal t⁻¹) := by
        refine lintegral_congr fun t => ?_
        rw [← mul_assoc _ _ (ENNReal.ofReal t⁻¹), ← ENNReal.mul_rpow_of_nonneg _ _ hv.le]
        congr 2
        ring
    _ = (2 * K * (h : ℝ≥0∞)⁻¹) ^ v * ENNReal.ofReal ((h : ℝ) ^ v / v) := by
        rw [lintegral_const_mul _ (by fun_prop), setLIntegral_rpow_mul_inv hv hpos.le]
    _ = (2 * K : ℝ≥0∞) ^ v * ENNReal.ofReal (1 / v) := by
        rw [div_eq_mul_one_div, ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
          ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_coe_nnreal, ← mul_assoc,
          ← ENNReal.mul_rpow_of_nonneg _ _ hv.le, mul_assoc,
          ENNReal.inv_mul_cancel h0' ENNReal.coe_ne_top, mul_one]
    _ ≤ _ := le_rfl

/-- Upper bound for a sum of `J` pieces on disjoint sets with geometric heights. -/
theorem eLorentzNorm_levels_le {a : ℝ} (ha : 1 ≤ a) {u : ℝ≥0∞} (hu : 1 ≤ u) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (J : ℕ), 1 ≤ J → ∀ (A : Fin J → Set α) (H : Fin J → ℝ≥0) (f : α → ℂ),
      (∀ j, MeasurableSet (A j)) → Pairwise (Function.onFun Disjoint A) →
      (∀ j, ∀ x ∈ A j, ‖f x‖ₑ ≤ H j) → (∀ x, x ∉ ⋃ j, A j → f x = 0) →
      (∀ j, (H j : ℝ≥0∞) ^ a * μ (A j) ≤ K) → (∀ i j, i < j → 2 * H i ≤ H j) →
      eLorentzNorm f a u μ ≤ C * (J : ℝ≥0∞) ^ (if u = ⊤ then 0 else 1 / u.toReal) := by
  have ha0 : 0 < a := by linarith
  have h2K : (2 * K : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
  have hprof : ∀ (f : α → ℂ) (t : ℝ≥0), lorentzProfile f a μ t =
      ((t : ℝ≥0∞) ^ a * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ}) ^ (1 / a) := fun f t => by
    have := lorentzProfile_rpow_self (μ := μ) f ha0 (t : ℝ)
    rw [ENNReal.ofReal_coe_nnreal] at this
    rw [← this, ← ENNReal.rpow_mul, mul_one_div_cancel ha0.ne', ENNReal.rpow_one]
  by_cases hut : u = ⊤
  · subst hut
    have hCt : (2 * K : ℝ≥0∞) ^ (1 / a) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) h2K
    refine ⟨((2 * K : ℝ≥0∞) ^ (1 / a)).toNNReal, fun J _ A H f _ _ hfA hf0 hK hH => ?_⟩
    rw [ENNReal.coe_toNNReal hCt, ite_eq_left rfl, ENNReal.rpow_zero, mul_one, eLorentzNorm_top]
    refine iSup_le fun t => ?_
    rw [hprof]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rcases distribution_levels ha hfA hf0 hK hH t with h | ⟨i, hi, h⟩
    · rw [h]; exact zero_le
    · refine h.trans (mul_le_of_le_one_right (zero_le) ?_)
      rw [← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hi.le)
  have h0 : 0 < u.toReal := ENNReal.toReal_pos (by positivity) hut
  set v : ℝ := u.toReal / a with hv
  have hv0 : 0 < v := by positivity
  set D : ℝ≥0∞ := ENNReal.ofReal a * ((2 * K : ℝ≥0∞) ^ v * ENNReal.ofReal (1 / v)) with hD
  have hDt : D ^ (1 / u.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hv0.le h2K) ENNReal.ofReal_ne_top)
  refine ⟨(D ^ (1 / u.toReal)).toNNReal, fun J _ A H f _ _ hfA hf0 hK hH => ?_⟩
  rw [ENNReal.coe_toNNReal hDt, ite_eq_right hut, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    eLorentzNorm_of_ne_top f a hut]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  set G : Fin J → ℝ → ℝ≥0∞ := fun j => (Ioc 0 (H j : ℝ)).indicator fun t =>
    (2 * K * (ENNReal.ofReal t * (H j : ℝ≥0∞)⁻¹)) ^ v * ENNReal.ofReal t⁻¹ with hG
  have hGm : ∀ j, Measurable (G j) := fun j =>
    Measurable.indicator (by fun_prop) measurableSet_Ioc
  have hpt : ∀ t ∈ Ioi (0 : ℝ), lorentzProfile f a μ t ^ u.toReal * ENNReal.ofReal t⁻¹ ≤
      ∑ j, G j t := fun t ht => by
    lift t to ℝ≥0 using (le_of_lt ht)
    have ht0 : (0 : ℝ) < t := ht
    rw [hprof, ← ENNReal.rpow_mul, one_div_mul_eq_div, ← hv]
    rcases distribution_levels ha hfA hf0 hK hH t with h | ⟨i, hi, h⟩
    · rw [h, ENNReal.zero_rpow_of_pos hv0, zero_mul]; exact zero_le
    · refine le_trans ?_ (Finset.single_le_sum (f := fun j => G j t) (fun _ _ => zero_le)
        (Finset.mem_univ i))
      have hmem : (t : ℝ) ∈ Ioc 0 (H i : ℝ) := ⟨ht0, by exact_mod_cast hi.le⟩
      simp only [hG]
      rw [indicator_of_mem hmem, ENNReal.ofReal_coe_nnreal]
      gcongr
  calc _ ≤ ENNReal.ofReal a * ∫⁻ t in Ioi (0 : ℝ), ∑ j, G j t := by
        gcongr ENNReal.ofReal a * ?_
        exact setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal a * ∑ j, ∫⁻ t in Ioi (0 : ℝ), G j t := by
        rw [lintegral_finsetSum _ fun j _ => hGm j]
    _ ≤ ENNReal.ofReal a * ∑ _j : Fin J, (2 * K : ℝ≥0∞) ^ v * ENNReal.ofReal (1 / v) := by
        gcongr with j
        refine le_trans (le_of_eq ?_) (setLIntegral_level hv0 K (H j))
        rw [hG, setLIntegral_indicator measurableSet_Ioc,
          inter_eq_left.2 (Ioc_subset_Ioi_self : Ioc 0 (H j : ℝ) ⊆ Ioi 0)]
    _ = D * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
        ring

theorem setLIntegral_inv_half {h : ℝ} (hh : 0 < h) :
    ∫⁻ t in Ioc (h / 2) h, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log 2) := by
  have hle : h / 2 ≤ h := by linarith
  have h2 : 0 < h / 2 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc (h / 2) h) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine intervalIntegral.intervalIntegrable_inv (fun t ht => ?_) continuousOn_id
    rw [uIcc_of_le hle] at ht
    exact (h2.trans_le ht.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hle,
    integral_inv_of_pos h2 hh]
  · congr 2
    field_simp
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact inv_nonneg.2 (h2.trans ht.1).le

/-- Lower bound for a function that is large on `J` sets with geometric heights. -/
theorem le_eLorentzNorm_levels {q : ℝ} (hq : 1 ≤ q) {w : ℝ≥0∞} (hw : 1 ≤ w) {κ : ℝ≥0}
    (hκ : 0 < κ) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (J : ℕ), 1 ≤ J → ∀ (B : Fin J → Set α) (H : Fin J → ℝ≥0) (F : α → ℂ),
      (∀ j, 0 < H j) → (∀ j, ∀ x ∈ B j, (H j : ℝ≥0∞) ≤ ‖F x‖ₑ) →
      (∀ j, (κ : ℝ≥0∞) ≤ (H j : ℝ≥0∞) ^ q * μ (B j)) → (∀ i j, i < j → 2 * H i ≤ H j) →
      c * (J : ℝ≥0∞) ^ (if w = ⊤ then 0 else 1 / w.toReal) ≤ eLorentzNorm F q w μ := by
  have hq0 : 0 < q := by linarith
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hκ.ne'
  set c₀ : ℝ≥0∞ := (κ : ℝ≥0∞) ^ (1 / q) / 2 with hc₀
  have hc₀0 : c₀ ≠ 0 :=
    (ENNReal.div_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hκ0) ENNReal.coe_ne_top).ne'
      (by simp)).ne'
  have hc₀t : c₀ ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top) (by simp)
  have hprof : ∀ (B : Set α) (h : ℝ≥0) (F : α → ℂ), (∀ x ∈ B, (h : ℝ≥0∞) ≤ ‖F x‖ₑ) →
      (κ : ℝ≥0∞) ≤ (h : ℝ≥0∞) ^ q * μ B → ∀ t : ℝ, (h : ℝ) / 2 ≤ t → t < h →
      c₀ ≤ lorentzProfile F q μ t := by
    intro B h F hB hκB t ht1 ht2
    have h1 : (h : ℝ≥0∞) ≤ 2 * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by simp)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : B ⊆ {x | ENNReal.ofReal t < ‖F x‖ₑ} := fun x hx => by
      refine lt_of_lt_of_le ?_ (hB x hx)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by have := h.2; linarith)).2 ht2
    refine ENNReal.div_le_of_le_mul ?_
    calc (κ : ℝ≥0∞) ^ (1 / q) ≤ ((h : ℝ≥0∞) ^ q * μ B) ^ (1 / q) := by gcongr
      _ = h * μ B ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ 2 * ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖F x‖ₑ} ^ (1 / q) := by gcongr
      _ = lorentzProfile F q μ t * 2 := by rw [lorentzProfile]; ring
  by_cases hwt : w = ⊤
  · subst hwt
    refine ⟨c₀.toNNReal, ENNReal.toNNReal_pos hc₀0 hc₀t, fun J hJ B H F hH0 hB hκB _ => ?_⟩
    rw [ENNReal.coe_toNNReal hc₀t, ite_eq_left rfl, ENNReal.rpow_zero, mul_one, eLorentzNorm_top]
    let j : Fin J := ⟨0, hJ⟩
    have hj : (0 : ℝ) < H j := by exact_mod_cast hH0 j
    refine le_trans ?_ (le_iSup (fun t : ℝ≥0 => lorentzProfile F q μ t) (H j / 2))
    refine hprof (B j) (H j) F (hB j) (hκB j) _ (by simp) ?_
    push_cast
    linarith
  have h0 : 0 < w.toReal := ENNReal.toReal_pos (by positivity) hwt
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D : ℝ≥0∞ := ENNReal.ofReal q * (c₀ ^ w.toReal * ENNReal.ofReal (Real.log 2)) with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h0.le hc₀t) ENNReal.ofReal_ne_top)
  have hD0 : 0 < D := ENNReal.mul_pos (by simpa using hq0)
    (ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc₀0) hc₀t).ne' (by simpa using hlog)).ne'
  have hD't : D ^ (1 / w.toReal) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hDt
  refine ⟨(D ^ (1 / w.toReal)).toNNReal, ENNReal.toNNReal_pos (ENNReal.rpow_pos hD0 hDt).ne' hD't,
    fun J _ B H F hH0 hB hκB hH => ?_⟩
  rw [ENNReal.coe_toNNReal hD't, ite_eq_right hwt, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    eLorentzNorm_of_ne_top F q hwt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hHr : ∀ j, (0 : ℝ) < H j := fun j => by exact_mod_cast hH0 j
  set I : Fin J → Set ℝ := fun j => Ioo ((H j : ℝ) / 2) (H j) with hI
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    have hlt : ∀ i j, i < j → Disjoint (I i) (I j) := fun i j hij => by
      have h2 : 2 * (H i : ℝ) ≤ H j := by exact_mod_cast hH i j hij
      refine Set.disjoint_left.2 fun t hti htj => ?_
      have h3 := hti.2
      have h4 := htj.1
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hsub : ⋃ j, I j ⊆ Ioi (0 : ℝ) := iUnion_subset fun j t ht => by
    have := hHr j
    exact lt_trans (by linarith) ht.1
  calc D * J = ENNReal.ofReal q * ∑ _j : Fin J, c₀ ^ w.toReal * ENNReal.ofReal (Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
        ring
    _ ≤ ENNReal.ofReal q * ∑ j, ∫⁻ t in I j,
          lorentzProfile F q μ t ^ w.toReal * ENNReal.ofReal t⁻¹ := by
        gcongr with j
        rw [← setLIntegral_inv_half (hHr j), ← lintegral_const_mul _ (by fun_prop),
          ← setLIntegral_congr Ioo_ae_eq_Ioc]
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        gcongr
        exact hprof (B j) (H j) F (hB j) (hκB j) t ht.1.le ht.2
    _ = ENNReal.ofReal q * ∫⁻ t in ⋃ j, I j,
          lorentzProfile F q μ t ^ w.toReal * ENNReal.ofReal t⁻¹ := by
        rw [lintegral_iUnion (fun j => measurableSet_Ioo) hdisj, tsum_fintype]
    _ ≤ _ := by
        gcongr ENNReal.ofReal q * ?_
        exact lintegral_mono_set hsub

end ReverseSquareKnapp
