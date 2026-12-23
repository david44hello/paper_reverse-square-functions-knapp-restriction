-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Gluing.PhaseError

/-! # One convex phase containing scaled copies of a sequence of phases -/

@[expose] public section

namespace ReverseSquareKnapp.Gluing

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-- The centers of the copies. -/
noncomputable def gluePoint (b : ℝ) (e : Space d) (k : ℕ) : Space d := (b * (1 / 2) ^ k) • e

/-- The `k`-th perturbation, scaled by `2⁻ᵏ` and moved to the `k`-th center. -/
noncomputable def glueTerm (F : ℕ → Space d → ℝ) (b : ℝ) (e : Space d) (k : ℕ) (w : Space d) : ℝ :=
  (1 / 4 : ℝ) ^ k * F k ((2 : ℝ) ^ k • (w - gluePoint b e k))

/-- The allowed size of the derivatives of the `k`-th perturbation. -/
noncomputable def glueTol (η : ℝ) (k : ℕ) : ℝ := η / 2 / 2 ^ k / 2 ^ (k * k)

theorem glueTol_pos {η : ℝ} (hη : 0 < η) (k : ℕ) : 0 < glueTol η k := by
  unfold glueTol; positivity

theorem glue_scale_le {m k : ℕ} (h : m ≤ 2 ∨ m ≤ k) :
    (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ m ≤ 2 ^ (k * k) := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rcases h with h | h
  · calc (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ m ≤ (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 := by gcongr
      _ = 1 := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
      _ ≤ 2 ^ (k * k) := one_le_pow₀ (by norm_num)
  · calc (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ m ≤ 1 * ((2 : ℝ) ^ k) ^ k := by
          gcongr
          exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 2 ^ (k * k) := by rw [one_mul, ← pow_mul]

theorem contDiff_glueTerm {F : ℕ → Space d → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) (b : ℝ)
    (e : Space d) (k : ℕ) : ContDiff ℝ ∞ (glueTerm F b e k) :=
  contDiff_const.mul ((hF k).comp ((contDiff_id.sub contDiff_const).const_smul _))

theorem norm_iteratedFDeriv_glueTerm {F : ℕ → Space d → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) (b : ℝ)
    (e : Space d) (k m : ℕ) (w : Space d) :
    ‖iteratedFDeriv ℝ m (glueTerm F b e k) w‖ = (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ m *
      ‖iteratedFDeriv ℝ m (F k) ((2 : ℝ) ^ k • (w - gluePoint b e k))‖ := by
  have hm : ((m : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have h1 : ContDiff ℝ m fun w => F k ((2 : ℝ) ^ k • (w - gluePoint b e k)) :=
    ((hF k).comp ((contDiff_id.sub contDiff_const).const_smul _)).of_le hm
  have h2 := iteratedFDeriv_const_smul_apply' (a := (1 / 4 : ℝ) ^ k) (x := w) h1.contDiffAt
  have h3 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun u => F k ((2 : ℝ) ^ k • u)) m
    (gluePoint b e k) w
  have h4 := congrFun (iteratedFDeriv_comp_const_smul (i := m) ((2 : ℝ) ^ k) ((hF k).of_le hm))
    (w - gluePoint b e k)
  have h5 : iteratedFDeriv ℝ m (glueTerm F b e k) w = (1 / 4 : ℝ) ^ k • ((2 : ℝ) ^ k) ^ m •
      iteratedFDeriv ℝ m (F k) ((2 : ℝ) ^ k • (w - gluePoint b e k)) := by
    rw [← h4, ← h3, ← h2]
    rfl
  rw [h5, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_assoc]

section bounds

variable {F : ℕ → Space d → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) {η : ℝ} (hη : 0 < η)
  (hb : ∀ k, ∀ m ≤ k + 2, ∀ v, ‖iteratedFDeriv ℝ m (F k) v‖ ≤ glueTol η k) (b : ℝ) (e : Space d)

include hF hη hb

theorem norm_iteratedFDeriv_glueTerm_le {m k : ℕ} (h : m ≤ 2 ∨ m ≤ k) (w : Space d) :
    ‖iteratedFDeriv ℝ m (glueTerm F b e k) w‖ ≤ η / 2 / 2 ^ k := by
  rw [norm_iteratedFDeriv_glueTerm hF]
  calc _ ≤ 2 ^ (k * k) * glueTol η k :=
        mul_le_mul (glue_scale_le h) (hb k m (by omega) _) (norm_nonneg _) (by positivity)
    _ = η / 2 / 2 ^ k := by unfold glueTol; field_simp

theorem contDiff_glueSum : ContDiff ℝ ∞ fun w => ∑' k, glueTerm F b e k w := by
  refine contDiff_tsum_of_eventually (v := fun _ k => η / 2 / 2 ^ k)
    (contDiff_glueTerm hF b e) (fun m _ => (hasSum_geometric_two' η).summable) fun m _ => ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop m] with k hk w
  exact norm_iteratedFDeriv_glueTerm_le hF hη hb b e (Or.inr hk) w

theorem norm_iteratedFDeriv_two_glueSum_le (w : Space d) :
    ‖iteratedFDeriv ℝ 2 (fun w => ∑' k, glueTerm F b e k w) w‖ ≤ η := by
  have h1 := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := 2) (v := fun _ k => η / 2 / 2 ^ k)
    (f := glueTerm F b e)
    (fun k => (contDiff_glueTerm hF b e k).of_le (by exact_mod_cast le_top))
    (fun m _ => (hasSum_geometric_two' η).summable)
    (fun m k x hm => norm_iteratedFDeriv_glueTerm_le hF hη hb b e
      (Or.inl (by exact_mod_cast hm)) x) (k := 2) (by norm_num) w
  rw [h1]
  exact tsum_of_norm_bounded (hasSum_geometric_two' η)
    fun k => norm_iteratedFDeriv_glueTerm_le hF hη hb b e (Or.inl le_rfl) w

end bounds

/-! ### Positivity of the Hessian -/

theorem exists_coercive {B : Space d →L[ℝ] Space d →L[ℝ] ℝ} (hB : ∀ w, w ≠ 0 → 0 < B w w) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, c * ‖w‖ ^ 2 ≤ B w w := by
  have hunit : ∀ w : Space d, w ≠ 0 → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Space d) 1 := by
    intro w hw
    have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp [norm_smul, this]
  rcases (Metric.sphere (0 : Space d) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w => ?_⟩
    have hw : w = 0 := by
      by_contra hw
      have := hunit w hw
      rw [h] at this
      exact this
    simp [hw]
  · obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : Space d) 1).exists_isMinOn h
      (f := fun w => B w w) (by fun_prop)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    refine ⟨B x x, hB x hx0, fun w => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have h1 : B x x ≤ B (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := hmin (hunit w hw)
      have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h3 : B w w = ‖w‖ ^ 2 * B (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := by
        simp
        field_simp
      rw [h3, mul_comm]
      gcongr

/-- The quadratic form at `z₀` plus the glued perturbations. -/
noncomputable def gluedPhase (ψ : Space d → ℝ) (z₀ : Space d) (F : ℕ → Space d → ℝ) (b : ℝ)
    (e : Space d) (w : Space d) : ℝ :=
  halfHessian ψ z₀ w + ∑' k, glueTerm F b e k w

theorem iteratedFDeriv_two_halfHessian {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ v w : Space d) :
    iteratedFDeriv ℝ 2 (halfHessian ψ z₀) v ![w, w] = hessian ψ z₀ w w := by
  have h1 : fderiv ℝ (halfHessian ψ z₀) = hessian ψ z₀ :=
    funext fun u => (hasFDerivAt_halfHessian hψ z₀ u).fderiv
  rw [iteratedFDeriv_two_apply, h1, ContinuousLinearMap.fderiv]
  rfl

theorem gluedPhase_hessian_pos {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {z₀ : Space d}
    {F : ℕ → Space d → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w, c * ‖w‖ ^ 2 ≤ hessian ψ z₀ w w)
    (hb : ∀ k, ∀ m ≤ k + 2, ∀ v, ‖iteratedFDeriv ℝ m (F k) v‖ ≤ glueTol (c / 2) k) (b : ℝ)
    (e v w : Space d) (hw : w ≠ 0) :
    0 < iteratedFDeriv ℝ 2 (gluedPhase ψ z₀ F b e) v ![w, w] := by
  have h2' : ∀ m : ℕ, (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun m => by exact_mod_cast le_top
  have h2 := h2' 2
  have h1 := iteratedFDeriv_add_apply (x := v)
    ((contDiff_halfHessian ψ z₀).of_le h2).contDiffAt
    ((contDiff_glueSum hF (half_pos hc) hb b e).of_le h2).contDiffAt
  have h3 : gluedPhase ψ z₀ F b e =
      halfHessian ψ z₀ + fun w => ∑' k, glueTerm F b e k w := rfl
  rw [h3, h1, add_apply, iteratedFDeriv_two_halfHessian hψ]
  have h4 := (iteratedFDeriv ℝ 2 (fun w => ∑' k, glueTerm F b e k w) v).le_opNorm ![w, w]
  have h5 := norm_iteratedFDeriv_two_glueSum_le hF (half_pos hc) hb b e v
  have h6 : ∏ i, ‖(![w, w] : Fin 2 → Space d) i‖ = ‖w‖ ^ 2 := by
    simp [Fin.prod_univ_two, sq]
  rw [h6, Real.norm_eq_abs] at h4
  have h7 := neg_abs_le ((iteratedFDeriv ℝ 2 (fun w => ∑' k, glueTerm F b e k w) v) ![w, w])
  have h8 : 0 < ‖w‖ ^ 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_right h5 h8.le
  have h10 := hcoer w
  nlinarith

/-! ### The copies inside the glued phase -/

theorem glue_separated {ϱ : ℝ} (hϱ : 0 < ϱ) {e v : Space d} (he : ‖e‖ = 1) (hv : ‖v‖ ≤ ϱ)
    {j k : ℕ} (hjk : j ≠ k) :
    2 * ϱ ≤ ‖(2 : ℝ) ^ j • (gluePoint (8 * ϱ) e k + (1 / 2 : ℝ) ^ k • v
      - gluePoint (8 * ϱ) e j)‖ := by
  set T : ℝ := 2 ^ j * (1 / 2) ^ k with hT
  have hjj : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h1 : (2 : ℝ) ^ j • (gluePoint (8 * ϱ) e k + (1 / 2 : ℝ) ^ k • v - gluePoint (8 * ϱ) e j)
      = (8 * ϱ * (T - 1)) • e + T • v := by
    simp only [gluePoint, smul_sub, smul_add, smul_smul]
    rw [add_sub_right_comm, ← sub_smul]
    congr 2
    rw [hT]
    linear_combination (-(8 * ϱ)) * hjj
  have hT0 : 0 < T := by positivity
  have h2 : 8 * ϱ * |T - 1| - T * ϱ ≤ ‖(8 * ϱ * (T - 1)) • e + T • v‖ := by
    have h3 := norm_sub_le_norm_add ((8 * ϱ * (T - 1)) • e) (T • v)
    rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 8 * ϱ), abs_of_pos hT0] at h3
    have : T * ‖v‖ ≤ T * ϱ := by gcongr
    linarith
  rw [h1]
  refine le_trans ?_ h2
  rcases lt_or_gt_of_ne hjk with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hT1 : T ≤ 1 / 2 := by
      have h4 : T = (1 / 2) ^ n * (1 / 2) := by
        rw [hT, pow_succ, pow_add, ← mul_assoc, ← mul_assoc, hjj, one_mul]
      rw [h4]
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [abs_of_neg (by linarith)]
    nlinarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hkk : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hT1 : 2 ≤ T := by
      have h4 : T = 2 ^ n * 2 := by
        rw [hT, pow_succ, pow_add]
        linear_combination (2 ^ n * 2) * hkk
      rw [h4]
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      linarith
    rw [abs_of_pos (by linarith)]
    nlinarith

theorem halfHessian_add_smul {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ p v : Space d) (ρ : ℝ) :
    halfHessian ψ z₀ (p + ρ • v)
      = halfHessian ψ z₀ p + (ρ • hessian ψ z₀ p) v + ρ ^ 2 * halfHessian ψ z₀ v := by
  have h := hessian_symm hψ z₀ v p
  simp only [halfHessian, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, h]
  ring

theorem gluedPhase_copy {χ ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z₀ : Space d) (z : ℕ → Space d)
    (r : ℕ → ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) (hχ1 : ∀ v, ‖v‖ ≤ ϱ → χ v = 1)
    (hχ0 : ∀ v, 2 * ϱ ≤ ‖v‖ → χ v = 0) {e : Space d} (he : ‖e‖ = 1) (k : ℕ) {v : Space d}
    (hv : ‖v‖ ≤ ϱ) :
    gluedPhase ψ z₀ (fun k => cutError χ ψ z₀ (z k) (r k)) (8 * ϱ) e
        (gluePoint (8 * ϱ) e k + (1 / 2 : ℝ) ^ k • v)
      = halfHessian ψ z₀ (gluePoint (8 * ϱ) e k)
        + ((1 / 2 : ℝ) ^ k • hessian ψ z₀ (gluePoint (8 * ϱ) e k)) v
        + ((1 / 2 : ℝ) ^ k) ^ 2 * rescaledPhase ψ (z k) (r k) v := by
  have h1 : ∑' j, glueTerm (fun k => cutError χ ψ z₀ (z k) (r k)) (8 * ϱ) e j
      (gluePoint (8 * ϱ) e k + (1 / 2 : ℝ) ^ k • v)
      = ((1 / 2 : ℝ) ^ k) ^ 2 * (rescaledPhase ψ (z k) (r k) v - halfHessian ψ z₀ v) := by
    rw [tsum_eq_single k]
    · have h2 : (2 : ℝ) ^ k • (gluePoint (8 * ϱ) e k + (1 / 2 : ℝ) ^ k • v - gluePoint (8 * ϱ) e k)
          = v := by
        rw [add_sub_cancel_left, smul_smul, ← mul_pow]
        norm_num
      have h3 : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [glueTerm, h2, h3, cutError, hχ1 v hv, one_mul, phaseError]
    · intro j hj
      rw [glueTerm, cutError, hχ0 _ (glue_separated hϱ he hv hj), zero_mul, mul_zero]
  rw [gluedPhase, h1, halfHessian_add_smul hψ]
  ring

end ReverseSquareKnapp.Gluing
