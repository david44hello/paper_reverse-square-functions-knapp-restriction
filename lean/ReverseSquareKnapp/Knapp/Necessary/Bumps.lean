-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Caps on graphs: bumps, phases on boxes, lower bounds, and a disjoint family of caps -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-! ### Second-order Taylor bound -/

/-- A smooth function on a ball differs from its first-order expansion by at most a multiple of the
squared distance, uniformly on smaller closed balls. -/
theorem exists_taylor_bound {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) (hηδ : η < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Metric.closedBall (0 : Space d) η,
      ∀ v ∈ Metric.closedBall (0 : Space d) η,
      |ψ v - ψ p - fderiv ℝ ψ p (v - p)| ≤ K * ‖v - p‖ ^ 2 := by
  have hsub : Metric.closedBall (0 : Space d) η ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball hηδ
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ ψ) (Metric.ball 0 δ) :=
    hψ.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  obtain ⟨K, hK⟩ := (h1.mono hsub).exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  have hd0 : ∀ x ∈ Metric.closedBall (0 : Space d) η, DifferentiableAt ℝ ψ x := fun x hx =>
    (hψ.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hx))
  refine ⟨K, K.2, fun p hp v hv => ?_⟩
  have hseg : segment ℝ p v ⊆ Metric.closedBall (0 : Space d) η :=
    (convex_closedBall _ _).segment_subset hp hv
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := ψ)
    (f' := fderiv ℝ ψ) (φ := fderiv ℝ ψ p) (C := K * ‖v - p‖) (s := segment ℝ p v)
    (fun x hx => (hd0 x (hseg hx)).hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
    (convex_segment p v) (left_mem_segment ℝ p v) (right_mem_segment ℝ p v)
  · rw [Real.norm_eq_abs] at key
    calc _ ≤ _ := key
      _ = _ := by ring
  · refine (hK.norm_sub_le (hseg hx) hp).trans ?_
    gcongr
    exact norm_sub_le_of_mem_segment hx

/-! ### The box dual to a cap -/

/-- The points at which the phase of a cap of radius `r` with normal slope `G` varies by a bounded
multiple of `c`. -/
def knappBox (G : Space d) (c r : ℝ) : Set (Space d × ℝ) :=
  {y | ‖y.1 + y.2 • G‖ ≤ c / r ∧ |y.2| ≤ c / r ^ 2}

theorem isClosed_knappBox (G : Space d) (c r : ℝ) : IsClosed (knappBox G c r) := by
  have h1 : IsClosed {y : Space d × ℝ | ‖y.1 + y.2 • G‖ ≤ c / r} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {y : Space d × ℝ | |y.2| ≤ c / r ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

theorem isBounded_knappBox (G : Space d) (c r : ℝ) : Bornology.IsBounded (knappBox G c r) := by
  refine (isBounded_iff_forall_norm_le).2
    ⟨max (c / r + c / r ^ 2 * ‖G‖) (c / r ^ 2), fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hy
  rw [Prod.norm_def]
  refine max_le_max ?_ (by simpa using h2)
  calc ‖y.1‖ = ‖(y.1 + y.2 • G) - y.2 • G‖ := by simp
    _ ≤ ‖y.1 + y.2 • G‖ + ‖y.2 • G‖ := norm_sub_le _ _
    _ ≤ c / r + c / r ^ 2 * ‖G‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr

theorem volume_knappBox (G : Space d) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    volume (knappBox G c r) = ENNReal.ofReal
      (2 * c ^ (d + 1) * volume.real (Metric.ball (0 : Space d) 1) * r ^ (-((d : ℝ) + 2))) := by
  have hsec : ∀ t : ℝ, volume ((fun x : Space d => (x, t)) ⁻¹' knappBox G c r) =
      (Icc (-(c / r ^ 2)) (c / r ^ 2)).indicator
        (fun _ => ENNReal.ofReal ((c / r) ^ d) * volume (Metric.ball (0 : Space d) 1)) t := by
    intro t
    by_cases ht : t ∈ Icc (-(c / r ^ 2)) (c / r ^ 2)
    · rw [indicator_of_mem ht]
      have : (fun x : Space d => (x, t)) ⁻¹' knappBox G c r =
          Metric.closedBall (-(t • G)) (c / r) := by
        ext x
        have h3 : |t| ≤ c / r ^ 2 := abs_le.2 ht
        simp [knappBox, h3, dist_eq_norm]
      rw [this, Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
    · rw [indicator_of_notMem ht]
      have : (fun x : Space d => (x, t)) ⁻¹' knappBox G c r = ∅ := by
        ext x
        simp only [knappBox, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun _ h => ht (abs_le.1 h)
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (isClosed_knappBox G c r).measurableSet]
  simp_rw [hsec]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ← ofReal_measureReal (measure_ball_lt_top).ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_neg hr.le, show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  rw [div_pow, pow_succ c d, pow_add r d 2]
  field_simp
  ring

/-- On the box of a cap the phase varies little over the cap. -/
theorem abs_phase_sub_le {ψ : Space d → ℝ} {K c r : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hr : 0 < r)
    {p v : Space d}
    (hT : |ψ v - ψ p - fderiv ℝ ψ p (v - p)| ≤ K * ‖v - p‖ ^ 2) (hv : v ∈ Metric.closedBall p r)
    {y : Space d × ℝ} (hy : y ∈ knappBox (gradient ψ p) c r) :
    |(⟪y.1, v⟫ + y.2 * ψ v) - (⟪y.1, p⟫ + y.2 * ψ p)| ≤ c * (1 + K) := by
  obtain ⟨h1, h2⟩ := hy
  have hv' : ‖v - p‖ ≤ r := by rwa [← dist_eq_norm]
  have hG : fderiv ℝ ψ p (v - p) = ⟪gradient ψ p, v - p⟫ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have e : (⟪y.1, v⟫ + y.2 * ψ v) - (⟪y.1, p⟫ + y.2 * ψ p) =
      ⟪y.1 + y.2 • gradient ψ p, v - p⟫ + y.2 * (ψ v - ψ p - fderiv ℝ ψ p (v - p)) := by
    rw [hG, inner_add_left, real_inner_smul_left, inner_sub_right]
    ring
  rw [e]
  calc _ ≤ |⟪y.1 + y.2 • gradient ψ p, v - p⟫| + |y.2 * (ψ v - ψ p - fderiv ℝ ψ p (v - p))| :=
        abs_add_le _ _
    _ ≤ c / r * r + c / r ^ 2 * (K * r ^ 2) := by
        rw [abs_mul]
        refine add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_
        · gcongr
        · refine mul_le_mul h2 (hT.trans ?_) (abs_nonneg _) (by positivity)
          gcongr
    _ = c * (1 + K) := by field_simp

/-! ### Bumps -/

/-- A smooth bump for the ball of radius `r` about `p`, equal to one on the half ball. -/
theorem exists_cap_bump (p : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ b : Space d → ℝ, ContDiff ℝ ∞ b ∧ (∀ v, 0 ≤ b v) ∧ (∀ v, b v ≤ 1) ∧
      (∀ v ∈ Metric.closedBall p (r / 2), b v = 1) ∧ (∀ v, v ∉ Metric.closedBall p r → b v = 0) ∧
      tsupport (fun v => (b v : ℂ)) ⊆ Metric.closedBall p r := by
  let f : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : tsupport f = Metric.closedBall p r := f.tsupport_eq
  refine ⟨f, f.contDiff, fun v => f.nonneg, fun v => f.le_one, fun v hv =>
    f.one_of_mem_closedBall hv, fun v hv => image_eq_zero_of_notMem_tsupport (hs ▸ hv), ?_⟩
  rw [← hs]
  refine closure_mono fun v hv => ?_
  simpa using hv

/-- The integral of a cap bump against a phase that varies by at most one on the cap. -/
theorem le_norm_integral_bump {D : Set (Space d)} (hD : IsCompact D) {φ : Space d → ℝ}
    (hφ : ContinuousOn φ D) {p : Space d} {r : ℝ} (hsub : Metric.closedBall p r ⊆ D)
    (hr : 0 < r) {b : Space d → ℝ} (hb : Continuous b) (hb0 : ∀ v, 0 ≤ b v)
    (hb1 : ∀ v ∈ Metric.closedBall p (r / 2), b v = 1)
    (hbs : ∀ v, v ∉ Metric.closedBall p r → b v = 0) {φ₀ : ℝ}
    (hosc : ∀ v ∈ Metric.closedBall p r, |φ v - φ₀| ≤ 1) :
    volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d ≤
      ‖∫ v in D, cexp (I * (φ v : ℝ)) * (b v : ℂ)‖ := by
  have hhalf : Metric.closedBall p (r / 2) ⊆ D :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hsub
  have hcont : ContinuousOn (fun v => cexp (I * (φ v : ℝ)) * (b v : ℂ)) D := by fun_prop
  have hint : IntegrableOn
      (fun v => cexp (-(I * (φ₀ : ℝ))) * (cexp (I * (φ v : ℝ)) * (b v : ℂ))) D :=
    (hcont.integrableOn_compact hD).const_mul _
  have hpt : ∀ v, (cexp (-(I * (φ₀ : ℝ))) * (cexp (I * (φ v : ℝ)) * (b v : ℂ))).re =
      Real.cos (φ v - φ₀) * b v := fun v => by
    rw [← mul_assoc, ← Complex.exp_add, re_mul_ofReal,
      show -(I * (φ₀ : ℝ)) + I * (φ v : ℝ) = ((φ v - φ₀ : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_re]
  have hnorm : ‖∫ v in D, cexp (I * (φ v : ℝ)) * (b v : ℂ)‖ =
      ‖∫ v in D, cexp (-(I * (φ₀ : ℝ))) * (cexp (I * (φ v : ℝ)) * (b v : ℂ))‖ := by
    rw [integral_const_mul, norm_mul, show -(I * (φ₀ : ℝ)) = ((-φ₀ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have hre : (∫ v in D, cexp (-(I * (φ₀ : ℝ))) * (cexp (I * (φ v : ℝ)) * (b v : ℂ))).re =
      ∫ v in D, Real.cos (φ v - φ₀) * b v := by
    rw [← integral_congr_ae (ae_of_all _ hpt)]
    exact (integral_re hint).symm
  have hint' : IntegrableOn (fun v => Real.cos (φ v - φ₀) * b v) D := by
    refine (Integrable.re hint).congr (ae_of_all _ fun v => ?_)
    exact hpt v
  rw [hnorm]
  refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
  rw [hre]
  calc volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d
      = ∫ v in D, (Metric.closedBall p (r / 2)).indicator (fun _ => (1 / 2 : ℝ)) v := by
        rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet,
          inter_eq_right.2 hhalf, setIntegral_const,
          Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
          smul_eq_mul, div_pow, pow_succ]
        field_simp
    _ ≤ _ := by
        refine integral_mono ?_ hint' fun v => ?_
        · exact IntegrableOn.indicator (integrableOn_const hD.measure_lt_top.ne)
            Metric.isClosed_closedBall.measurableSet
        · have hcos : ∀ v ∈ Metric.closedBall p r, 1 / 2 ≤ Real.cos (φ v - φ₀) := fun v hv => by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := φ v - φ₀)
            have h2 := (sq_le_one_iff_abs_le_one _).2 (hosc v hv)
            linarith
          by_cases hv : v ∈ Metric.closedBall p (r / 2)
          · have hv' := Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r) hv
            simp only [indicator_of_mem hv, hb1 v hv, mul_one]
            exact hcos v hv'
          · simp only [indicator_of_notMem hv]
            by_cases hv' : v ∈ Metric.closedBall p r
            · exact mul_nonneg (by linarith [hcos v hv']) (hb0 v)
            · simp [hbs v hv']

/-- The extension of a cap bump is large on the box of the cap. -/
theorem exists_box_lower_bound {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) (hηδ : η < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : Space d) (r : ℝ) (b : Space d → ℝ), 0 < r →
      Metric.closedBall p r ⊆ Metric.closedBall 0 η → Continuous b → (∀ v, 0 ≤ b v) →
      (∀ v ∈ Metric.closedBall p (r / 2), b v = 1) → (∀ v, v ∉ Metric.closedBall p r → b v = 0) →
      ∀ y ∈ knappBox (gradient ψ p) c r,
        volume.real (Metric.ball (0 : Space d) 1) / 2 ^ (d + 1) * r ^ d ≤
          ‖graphExtension ψ (Metric.closedBall 0 η) (fun v => (b v : ℂ)) y‖ := by
  obtain ⟨K, hK, hT⟩ := exists_taylor_bound hψ hηδ
  refine ⟨(1 + K)⁻¹, by positivity, fun p r b hr hsub hb hb0 hb1 hbs y hy => ?_⟩
  have hψc : ContinuousOn ψ (Metric.closedBall 0 η) :=
    hψ.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  refine le_norm_integral_bump (isCompact_closedBall _ _) (φ := fun v => ⟪y.1, v⟫ + y.2 * ψ v)
    (by fun_prop) hsub hr hb hb0 hb1 hbs (φ₀ := ⟪y.1, p⟫ + y.2 * ψ p) fun v hv => ?_
  refine (abs_phase_sub_le hK (by positivity) hr
    (hT p (hsub (Metric.mem_closedBall_self hr.le)) v (hsub hv)) hv hy).trans ?_
  rw [inv_mul_cancel₀ (by positivity)]

/-! ### A disjoint family of caps with geometric radii -/

/-- Disjoint caps in a ball, with radii decreasing so fast that the given powers of the radii are
geometric sequences. -/
theorem exists_caps (hd : 1 ≤ d) {η α β : ℝ} (hη : 0 < η) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (p : ℕ → Space d) (r : ℕ → ℝ), (∀ j, 0 < r j) ∧
      (∀ j, Metric.closedBall (p j) (r j) ⊆ Metric.ball 0 η) ∧
      (∀ i j, i < j → Disjoint (Metric.closedBall (p i) (r i)) (Metric.closedBall (p j) (r j))) ∧
      (∀ i j, i < j → 2 * r i ^ (-α) ≤ r j ^ (-α)) ∧ ∀ i j, i < j → 2 * r j ^ β ≤ r i ^ β := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max α⁻¹ β⁻¹))
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmα : 1 ≤ m * α := by
    have : α⁻¹ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    calc 1 = α⁻¹ * α := (inv_mul_cancel₀ hα.ne').symm
      _ ≤ m * α := by gcongr
  have hmβ : 1 ≤ m * β := by
    have : β⁻¹ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    calc 1 = β⁻¹ * β := (inv_mul_cancel₀ hβ.ne').symm
      _ ≤ m * β := by gcongr
  set e : Space d := EuclideanSpace.single ⟨0, hd⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set r : ℕ → ℝ := fun j => η / 16 * (1 / 2) ^ (m * j) with hr
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hrle : ∀ j, r j ≤ η / 16 * (1 / 2) ^ j := fun j => by
    simp only [hr]
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left j hm1)
  have hrr : ∀ i j, i < j → 2 ^ m * r j ≤ r i := fun i j hij => by
    simp only [hr]
    have h1 : ((1 : ℝ) / 2) ^ (m * j) ≤ (1 / 2) ^ (m * (i + 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left m hij)
    calc (2 : ℝ) ^ m * (η / 16 * (1 / 2) ^ (m * j))
        ≤ 2 ^ m * (η / 16 * (1 / 2) ^ (m * (i + 1))) := by
          gcongr
      _ = η / 16 * (1 / 2) ^ (m * i) * (2 * (1 / 2)) ^ m := by rw [mul_add, pow_add, mul_pow]; ring
      _ = _ := by norm_num
  have hpow : ∀ γ : ℝ, 0 < γ → 1 ≤ m * γ → ∀ i j, i < j → 2 * r j ^ γ ≤ r i ^ γ := by
    intro γ hγ hmγ i j hij
    calc 2 * r j ^ γ ≤ (2 : ℝ) ^ (m * γ) * r j ^ γ := by
          gcongr
          calc (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmγ
      _ = (2 ^ m * r j) ^ γ := by
          rw [Real.mul_rpow (by positivity) (hr0 j).le, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
      _ ≤ r i ^ γ := Real.rpow_le_rpow (by have := hr0 j; positivity) (hrr i j hij) hγ.le
  refine ⟨fun j => (η / 2 * (1 / 2) ^ j) • e, r, hr0, fun j v hv => ?_, fun i j hij => ?_,
    fun i j hij => ?_, hpow β hβ hmβ⟩
  · have hv' : ‖v - (η / 2 * (1 / 2) ^ j) • e‖ ≤ r j := by rwa [← dist_eq_norm]
    have h1 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 < ((1 : ℝ) / 2) ^ j := by positivity
    rw [mem_ball_zero_iff]
    calc ‖v‖ = ‖(v - (η / 2 * (1 / 2) ^ j) • e) + (η / 2 * (1 / 2) ^ j) • e‖ := by simp
      _ ≤ r j + η / 2 * (1 / 2) ^ j := by
          refine (norm_add_le _ _).trans (add_le_add hv' ?_)
          rw [norm_smul, hen, mul_one, Real.norm_of_nonneg (by positivity)]
      _ < η := by nlinarith [hrle j]
  · refine Metric.closedBall_disjoint_closedBall ?_
    have h2 : 0 < ((1 : ℝ) / 2) ^ i := by positivity
    have h3 : ((1 : ℝ) / 2) ^ j ≤ (1 / 2) ^ i * (1 / 2) := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    rw [dist_eq_norm, ← sub_smul, norm_smul, hen, mul_one]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [hrle i, hrle j]
  · have h1 := hpow α hα hmα i j hij
    rw [Real.rpow_neg (hr0 i).le, Real.rpow_neg (hr0 j).le]
    have h2 : 0 < r j ^ α := Real.rpow_pos_of_pos (hr0 j) _
    have h3 : 0 < r i ^ α := Real.rpow_pos_of_pos (hr0 i) _
    rw [← div_eq_mul_inv, div_le_iff₀ h3, inv_mul_eq_div, le_div_iff₀ h2]
    exact h1

end ReverseSquareKnapp
