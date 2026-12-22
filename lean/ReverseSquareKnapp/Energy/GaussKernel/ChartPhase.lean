-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.GaussKernel.Family

/-! # The exponents of a chart have bounded derivatives, uniformly over a class of charts -/

@[expose] public section

namespace ReverseSquareKnapp.GaussKer

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {P : Params} {ι : Type*}

theorem mem_closedBall_form {B : Space d →L[ℝ] Space d →L[ℝ] ℝ} {r : ℝ} (h : ‖B‖ ≤ r) :
    B ∈ Metric.closedBall (0 : Space d →L[ℝ] Space d →L[ℝ] ℝ) r :=
  Metric.mem_closedBall.2 ((dist_zero_right B).trans_le h)

theorem norm_fderiv_chart_le {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    {v : Space d} (hv : ‖v‖ ≤ P.r₀) : ‖fderiv ℝ f v‖ ≤ P.C 1 := by
  simpa [norm_iteratedFDeriv_one] using hf.bound 1 v hv

theorem norm_fderiv_fderiv_chart_le {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    {v : Space d} (hv : ‖v‖ ≤ P.r₀) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ P.C 2 := by
  have h := hf.bound 2 v hv
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h

theorem chart_coercive {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    {v : Space d} (hv : ‖v‖ ≤ P.r₀) (w : Space d) :
    P.c₀ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) v w w := by
  have h := hf.hessian v hv w
  rw [iteratedFDeriv_two_apply] at h
  simpa using h

/-- The differential vanishes at the origin, so it is at most `C |v|`. -/
theorem norm_fderiv_chart_le_mul {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    {v : Space d} (hv : ‖v‖ ≤ P.r₀) : ‖fderiv ℝ f v‖ ≤ P.C 2 * ‖v‖ := by
  have h0 : fderiv ℝ f 0 = 0 := by
    rw [← toDual_gradient, hf.gradient_zero, map_zero]
  have hr : 0 ≤ P.r₀ := (norm_nonneg v).trans hv
  have h1 := (convex_closedBall (0 : Space d) P.r₀).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := fderiv ℝ f) (C := P.C 2)
    (fun x _ => ((hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x)
    (fun x hx => norm_fderiv_fderiv_chart_le hf (by simpa using hx))
    (Metric.mem_closedBall_self hr) (by simpa using hv)
  simpa [h0] using h1

theorem outerPoint_mem {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L) {W : CSpace d}
    (hW : ‖W‖ ≤ 2) {a b κ : ℝ} (hκ : κ ∈ Icc a b) {v : Space d} (hv : ‖v‖ ≤ P.r₀) :
    outerPoint f W κ v ∈ outerSet d a b P.c₀ (P.C 1) (P.C 2) := by
  refine ⟨⟨hκ, ?_, ?_, ?_⟩, chart_coercive hf hv⟩
  · exact mem_closedBall_form (norm_fderiv_fderiv_chart_le hf hv)
  · simpa [outerPoint] using norm_fderiv_chart_le hf hv
  · simpa [outerPoint] using hW

theorem ubound_chart (f : ι → Space d → ℝ) (L : ι → CSpace d → ℂ)
    (hf : ∀ i, IsChart P (f i) (L i)) :
    UBound (fun _ => Metric.ball 0 P.r₀) (fun _ => 1) f :=
  ⟨fun i => (hf i).smooth.contDiffOn, fun j => ⟨P.C j, fun i v hv => by
    simpa using (hf i).bound j v (by simpa using (mem_ball_zero_iff.1 hv).le)⟩⟩

/-- A bounded family on the slope ball, composed with the slope. -/
theorem ubound_comp_slope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ι → Space d → V} {r : ℝ} (hg : UBound (fun _ => Metric.ball 0 r) (fun _ => 1) g)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    UBound (fun _ => slopeBall d a b r) (fun _ => 1) (fun i η => g i (slope η)) :=
  UBound.comp' (fun _ => isOpen_slopeBall ha.le b r) (fun _ => zero_le_one)
    (fun _ => Metric.isOpen_ball) hg (ubound_slopeBall contDiffOn_slope ha b r)
    fun _ η hη => mem_ball_zero_iff.2 hη.2.2

/-- The Gaussian exponent has bounded derivatives, uniformly over the class. -/
theorem ubound_gauss_exponent (hP : P.Valid) (f : ι → Space d → ℝ) (L : ι → CSpace d → ℂ)
    (hf : ∀ i, IsChart P (f i) (L i)) (W : ι → CSpace d) (hW : ∀ i, ‖W i‖ ≤ 2) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    UBound (fun _ => slopeBall d a b P.r₀) (fun _ => 1)
      (fun i η => outerForm (outerPoint (f i) (W i) (height η) (slope η))) := by
  have hU : ∀ _ : ι, IsOpen (slopeBall d a b P.r₀) := fun _ => isOpen_slopeBall ha.le b _
  have h1 : ∀ _ : ι, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hb : ∀ _ : ι, IsOpen (Metric.ball (0 : Space d) P.r₀) := fun _ => Metric.isOpen_ball
  have hD1 := (ubound_chart f L hf).fderiv hb
  have hD2 := hD1.fderiv hb
  have hp : UBound (fun _ => slopeBall d a b P.r₀) (fun _ => 1)
      (fun i η => outerPoint (f i) (W i) (height η) (slope η)) :=
    UBound.prodMk hU h1 (ubound_slopeBall contDiff_height.contDiffOn ha b _)
      (UBound.prodMk hU h1 (ubound_comp_slope hD2 ha b)
        (UBound.prodMk hU h1 (ubound_comp_slope hD1 ha b) (ubound_const h1 hW)))
  exact UBound.comp_compact hU h1 isOpen_outerDom contDiffOn_outerForm
    (isCompact_outerSet a b P.c₀ (P.C 1) (P.C 2)) (outerSet_subset hP.c₀_pos) hp
    fun i η hη => outerPoint_mem (hf i) (hW i) ⟨hη.1.le, hη.2.1.le⟩ hη.2.2.le

/-- The homogeneous phase has bounded derivatives, uniformly over the class. -/
theorem ubound_time_exponent (f : ι → Space d → ℝ) (L : ι → CSpace d → ℂ)
    (hf : ∀ i, IsChart P (f i) (L i)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    UBound (fun _ => slopeBall d a b P.r₀) (fun _ => 1)
      (fun i η => height η * f i (slope η)) :=
  UBound.mul (fun _ => isOpen_slopeBall ha.le b _) (fun _ => zero_le_one)
    (ubound_slopeBall contDiff_height.contDiffOn ha b _)
    (ubound_comp_slope (ubound_chart f L hf) ha b)

/-- The Gaussian exponent is nonnegative. -/
theorem gauss_exponent_nonneg (hP : P.Valid) {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) (W : CSpace d) {κ : ℝ} (hκ : 0 ≤ κ) {v : Space d} (hv : ‖v‖ ≤ P.r₀) :
    0 ≤ outerForm (outerPoint f W κ v) :=
  outerForm_nonneg hP.c₀_pos hκ (chart_coercive hf hv)

/-- The Gaussian exponent is `O(t²)` if `W` and the slope are `O(t)`. -/
theorem exists_gauss_exponent_le (d : ℕ) (hP : P.Valid) (a b D : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L →
      ∀ (t : ℝ) (W : CSpace d) (κ : ℝ) (v : Space d), 0 < t → ‖W‖ ≤ 2 * t → κ ∈ Icc a b →
        ‖v‖ ≤ P.r₀ → ‖v‖ ≤ D * t → outerForm (outerPoint f W κ v) ≤ t ^ 2 * M := by
  obtain ⟨M, hM⟩ := (isCompact_outerSet (d := d) a b P.c₀ (|P.C 2| * |D|) (P.C 2)
    ).exists_bound_of_continuousOn
    (contDiffOn_outerForm.continuousOn.mono (outerSet_subset hP.c₀_pos))
  refine ⟨|M|, abs_nonneg M, fun f L hf t W κ v ht hW hκ hv hvt => ?_⟩
  have hscale : outerPoint f W κ v =
      (κ, fderiv ℝ (fderiv ℝ f) v, t • (t⁻¹ • fderiv ℝ f v), t • (t⁻¹ • W)) := by
    simp only [outerPoint, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hscale, outerForm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  refine ((le_abs_self _).trans (hM _ ?_)).trans (le_abs_self M)
  refine ⟨⟨hκ, ?_, ?_, ?_⟩, chart_coercive hf hv⟩
  · exact mem_closedBall_form (norm_fderiv_fderiv_chart_le hf hv)
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]
    calc ‖fderiv ℝ f v‖ ≤ P.C 2 * ‖v‖ := norm_fderiv_chart_le_mul hf hv
      _ ≤ |P.C 2| * (|D| * t) := by
        refine mul_le_mul (le_abs_self _) (hvt.trans ?_) (norm_nonneg v) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_abs_self D) ht.le
      _ = t * (|P.C 2| * |D|) := by ring
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, mul_comm t]
    exact hW

end ReverseSquareKnapp.GaussKer
