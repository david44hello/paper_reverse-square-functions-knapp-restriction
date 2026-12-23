-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic

/-!
# A hypersurface with definite second fundamental form as a convex graph over its normal direction
-/

@[expose] public section

namespace ReverseSquareKnapp.SurfaceSection

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem two_le_infty : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

/-- A continuous linear map of the line that is nonzero at `1` is invertible. -/
theorem isInvertible_of_apply_one_ne_zero {A : ℝ →L[ℝ] ℝ} (hA : A 1 ≠ 0) : A.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (A 1) hA), ?_⟩
  ext
  simp

/-- The implicit function theorem for one scalar unknown, with smoothness on a neighborhood. -/
theorem exists_smooth_implicit [CompleteSpace E] {f : E × ℝ → ℝ} {u : E × ℝ}
    (hf : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ f v) (hd : fderiv ℝ f u (0, 1) ≠ 0) :
    ∃ g : E → ℝ, g u.1 = u.2 ∧ (∀ᶠ y in 𝓝 u.1, ContDiffAt ℝ ∞ g y ∧ f (y, g y) = f u) ∧
      ∀ᶠ v in 𝓝 u, f v = f u → g v.1 = v.2 := by
  have hinv : ∀ v : E × ℝ, fderiv ℝ f v (0, 1) ≠ 0 →
      (fderiv ℝ f v ∘L .inr ℝ E ℝ).IsInvertible := fun v hv =>
    isInvertible_of_apply_one_ne_zero (by simpa using hv)
  have h0 : ContDiffAt ℝ ∞ f u := hf.self_of_nhds
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set g := h0.implicitFunction hn (hinv u hd) with hg
  have hgu : g u.1 = u.2 := h0.implicitFunction_apply_self hn (hinv u hd)
  have hgs : ContDiffAt ℝ ∞ g u.1 := h0.contDiffAt_implicitFunction hn (hinv u hd)
  have hge : ∀ᶠ y in 𝓝 u.1, f (y, g y) = f u := h0.eventually_apply_implicitFunction hn (hinv u hd)
  refine ⟨g, hgu, ?_, ?_⟩
  · have hgc : ∀ᶠ y in 𝓝 u.1, ContinuousAt g y := by
      have h1 : ContDiffAt ℝ 1 g u.1 := hgs.of_le (by simp)
      filter_upwards [h1.eventually (by simp)] with y hy using hy.continuousAt
    have ht : Tendsto (fun y => (y, g y)) (𝓝 u.1) (𝓝 u) := by
      have := (continuousAt_id (x := u.1)).prodMk hgs.continuousAt
      simpa [ContinuousAt, hgu] using this
    have hdc : ∀ᶠ v in 𝓝 u, fderiv ℝ f v (0, 1) ≠ 0 := by
      have h1 : ContinuousAt (fderiv ℝ f) u :=
        (h0.fderiv_right (m := 0) (by simp)).continuousAt
      exact (h1.clm_apply continuousAt_const).eventually_ne hd
    filter_upwards [hgc, ht.eventually hf, ht.eventually hdc, hge, eventually_eventually_nhds.2 hge]
      with y hy1 hy2 hy3 hy4 hy5
    refine ⟨?_, hy4⟩
    have hG := hy2.contDiffAt_implicitFunction hn (hinv _ hy3)
    have hE := hy2.eventually_apply_eq_iff_implicitFunction hn (hinv _ hy3)
    have ht' : Tendsto (fun y => (y, g y)) (𝓝 y) (𝓝 (y, g y)) :=
      (continuousAt_id (x := y)).prodMk hy1
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [ht'.eventually hE, hy5] with y' h1 h2
    exact (h1.1 (h2.trans hy4.symm)).symm
  · filter_upwards [h0.eventually_apply_eq_iff_implicitFunction hn (hinv u hd)] with v hv using hv.1

theorem hasDerivAt_line (x v : E) (τ : ℝ) : HasDerivAt (fun τ : ℝ => x + τ • v) v τ := by
  simpa using ((hasDerivAt_id τ).smul_const v).const_add x

theorem tendsto_line (x v : E) : Tendsto (fun τ : ℝ => x + τ • v) (𝓝 0) (𝓝 x) := by
  have := (hasDerivAt_line x v 0).continuousAt
  simpa [ContinuousAt] using this

theorem hasDerivAt_comp_line {f : E → ℝ} {x v : E} {τ : ℝ}
    (hf : DifferentiableAt ℝ f (x + τ • v)) :
    HasDerivAt (fun τ : ℝ => f (x + τ • v)) (fderiv ℝ f (x + τ • v) v) τ :=
  hf.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_line x v τ)

theorem hasDerivAt_fderiv_comp_line {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasDerivAt (fun τ : ℝ => fderiv ℝ f (x + τ • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact h1.hasFDerivAt
  have h3 : HasDerivAt (fun τ : ℝ => fderiv ℝ f (x + τ • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x v 0)
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa only [map_zero, add_zero] using h4

/-- The second derivative from the second derivative along a line. -/
theorem hessian_eq_of_line {f : E → ℝ} {x v : E} {k : ℝ → ℝ} {k' : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (h1 : ∀ᶠ τ : ℝ in 𝓝 0, HasDerivAt (fun τ : ℝ => f (x + τ • v)) (k τ) τ)
    (h2 : HasDerivAt k k' 0) : iteratedFDeriv ℝ 2 f x ![v, v] = k' := by
  have h3 : ∀ᶠ τ : ℝ in 𝓝 0, DifferentiableAt ℝ f (x + τ • v) := by
    refine (tendsto_line x v).eventually ?_
    filter_upwards [hf.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have h4 : (fun τ : ℝ => fderiv ℝ f (x + τ • v) v) =ᶠ[𝓝 0] k := by
    filter_upwards [h1, h3] with τ h1 h3 using (hasDerivAt_comp_line h3).unique h1
  have h5 := (hasDerivAt_fderiv_comp_line hf v).congr_of_eventuallyEq h4.symm
  rw [iteratedFDeriv_two_apply]
  simpa using h5.unique h2

/-- The first and second derivatives of an implicitly defined graph. -/
theorem hessian_implicit {ρ g : E → ℝ} {ν y : E} (hρ : ContDiffAt ℝ 2 ρ (y - g y • ν))
    (hg : ContDiffAt ℝ 2 g y) (h0 : ∀ᶠ y' in 𝓝 y, ρ (y' - g y' • ν) = 0) (w : E) :
    fderiv ℝ ρ (y - g y • ν) (w - fderiv ℝ g y w • ν) = 0 ∧
      iteratedFDeriv ℝ 2 ρ (y - g y • ν) ![w - fderiv ℝ g y w • ν, w - fderiv ℝ g y w • ν]
        = iteratedFDeriv ℝ 2 g y ![w, w] * fderiv ℝ ρ (y - g y • ν) ν := by
  have hgd : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ g y' := by
    filter_upwards [hg.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have hXc : Tendsto (fun y' => y' - g y' • ν) (𝓝 y) (𝓝 (y - g y • ν)) :=
    (continuousAt_id.sub (hg.continuousAt.smul continuousAt_const))
  have hρd : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ ρ (y' - g y' • ν) := by
    refine hXc.eventually ?_
    filter_upwards [hρ.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have hX : ∀ τ : ℝ, DifferentiableAt ℝ g (y + τ • w) →
      HasDerivAt (fun τ : ℝ => y + τ • w - g (y + τ • w) • ν)
        (w - fderiv ℝ g (y + τ • w) w • ν) τ := fun τ hτ =>
    (hasDerivAt_line y w τ).sub ((hasDerivAt_comp_line hτ).smul_const ν)
  have h1 : (fun τ : ℝ => fderiv ℝ ρ (y + τ • w - g (y + τ • w) • ν)
      (w - fderiv ℝ g (y + τ • w) w • ν)) =ᶠ[𝓝 0] fun _ => 0 := by
    have e1 := (tendsto_line y w).eventually (hgd.and (hρd.and (eventually_eventually_nhds.2 h0)))
    filter_upwards [e1] with τ hτ
    have d1 := hτ.2.1.hasFDerivAt.comp_hasDerivAt τ (hX τ hτ.1)
    have hc : Tendsto (fun τ : ℝ => y + τ • w) (𝓝 τ) (𝓝 (y + τ • w)) :=
      (hasDerivAt_line y w τ).continuousAt
    have d2 : (ρ ∘ fun τ : ℝ => y + τ • w - g (y + τ • w) • ν) =ᶠ[𝓝 τ] fun _ => 0 :=
      hc.eventually hτ.2.2
    exact (d1.congr_of_eventuallyEq d2.symm).unique (hasDerivAt_const τ 0)
  have h2 : HasDerivAt (fun τ : ℝ => fderiv ℝ ρ (y + τ • w - g (y + τ • w) • ν)
      (w - fderiv ℝ g (y + τ • w) w • ν))
      (fderiv ℝ (fderiv ℝ ρ) (y - g y • ν) (w - fderiv ℝ g y w • ν) (w - fderiv ℝ g y w • ν)
        + fderiv ℝ ρ (y - g y • ν) (0 - fderiv ℝ (fderiv ℝ g) y w w • ν)) 0 := by
    have a1 : DifferentiableAt ℝ (fderiv ℝ ρ) (y + (0 : ℝ) • w - g (y + (0 : ℝ) • w) • ν) := by
      simpa using (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have a2 := a1.hasFDerivAt.comp_hasDerivAt 0 (hX 0 (by simpa using hgd.self_of_nhds))
    have a3 := (hasDerivAt_const (0 : ℝ) w).sub ((hasDerivAt_fderiv_comp_line hg w).smul_const ν)
    simpa using a2.clm_apply a3
  have h3 := (h2.congr_of_eventuallyEq h1.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  refine ⟨by simpa using h1.self_of_nhds, ?_⟩
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [zero_sub, map_neg, map_smul, smul_eq_mul] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Positivity of a second derivative on a hyperplane is an open condition. -/
theorem eventually_hessian_pos {n : ℕ} {g : Space n → ℝ} {y₀ ν : Space n}
    (hg : ContDiffAt ℝ 2 g y₀)
    (h : ∀ w : Space n, ⟪w, ν⟫ = 0 → w ≠ 0 → 0 < iteratedFDeriv ℝ 2 g y₀ ![w, w]) :
    ∀ᶠ y in 𝓝 y₀, ∀ w : Space n, ⟪w, ν⟫ = 0 → w ≠ 0 → 0 < iteratedFDeriv ℝ 2 g y ![w, w] := by
  have hK : IsCompact (Metric.sphere (0 : Space n) 1 ∩ {w | ⟪w, ν⟫ = 0}) :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ g)) y₀ :=
    ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by simp)).continuousAt
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ w ∈ Metric.sphere (0 : Space n) 1 ∩ {w | ⟪w, ν⟫ = 0},
      0 < fderiv ℝ (fderiv ℝ g) y w w := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun y w => 0 < fderiv ℝ (fderiv ℝ g) y w w) fun w hw => ?_
    have hw0 : w ≠ 0 := by
      rintro rfl; simp at hw
    have hp := h w hw.2 hw0
    rw [iteratedFDeriv_two_apply] at hp
    have hc' : ContinuousAt (fun z : Space n × Space n => fderiv ℝ (fderiv ℝ g) z.1 z.2 z.2)
        (y₀, w) :=
      ((ContinuousAt.comp (f := Prod.fst) (x := (y₀, w)) hc continuousAt_fst).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd
    exact hc'.eventually_const_lt (by simpa using hp)
  filter_upwards [h1] with y hy w hw hw0
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h2 := hy (‖w‖⁻¹ • w) ⟨by simp [norm_smul, hn.ne'], by
    simp [real_inner_smul_left, hw]⟩
  rw [iteratedFDeriv_two_apply]
  simp only [map_smul, smul_apply, smul_eq_mul] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : 0 < ‖w‖⁻¹ := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 h3.le) h3.le

/-- Near a point with definite second fundamental form the hypersurface satisfies
`⟪x, ν⟫ = - g (x - ⟪x, ν⟫ ν)` with `g` smooth and strictly convex along `ν^⊥`. -/
theorem exists_convex_graph {n : ℕ} {M : Set (Space n)} {ω₀ : Space n} (hω₀ : ω₀ ∈ M)
    (h : HasDefiniteSecondForm M ω₀) :
    ∃ (ν : Space n) (g : Space n → ℝ) (W : Set (Space n)), ‖ν‖ = 1 ∧ IsOpen W ∧
      ω₀ - ⟪ω₀, ν⟫ • ν ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      (∀ y ∈ W, ∀ w : Space n, ⟪w, ν⟫ = 0 → w ≠ 0 → 0 < iteratedFDeriv ℝ 2 g y ![w, w]) ∧
      ∀ᶠ x in 𝓝 ω₀, x ∈ M → x - ⟪x, ν⟫ • ν ∈ W ∧ ⟪x, ν⟫ = - g (x - ⟪x, ν⟫ • ν) := by
  obtain ⟨U, ρ, hU, hpos⟩ := h
  have hρ0 : ρ ω₀ = 0 := (hU.zeroSet.subset ⟨hω₀, hU.mem⟩).2
  set G : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ ρ ω₀) with hG
  have hGv : ∀ v, fderiv ℝ ρ ω₀ v = ⟪G, v⟫ := fun v => by
    rw [hG, InnerProductSpace.toDual_symm_apply]
  have hG0 : G ≠ 0 := by
    intro h0
    refine hU.fderiv_ne_zero (ContinuousLinearMap.ext fun v => ?_)
    rw [hGv, h0]; simp
  have hGn : 0 < ‖G‖ := norm_pos_iff.2 hG0
  set ν : Space n := ‖G‖⁻¹ • G with hν
  have hν1 : ‖ν‖ = 1 := by rw [hν, norm_smul]; simp [hGn.ne']
  have hGν : G = ‖G‖ • ν := by rw [hν, smul_smul, mul_inv_cancel₀ hGn.ne', one_smul]
  have hρv : ∀ v, fderiv ℝ ρ ω₀ v = ‖G‖ * ⟪v, ν⟫ := fun v => by
    rw [hGv, hGν, real_inner_smul_left, real_inner_comm, norm_smul, hν1]; simp
  have hρν : 0 < fderiv ℝ ρ ω₀ ν := by
    rw [hρv, real_inner_self_eq_norm_sq, hν1]; simpa using hGn
  -- the implicit equation
  set y₀ : Space n := ω₀ - ⟪ω₀, ν⟫ • ν with hy₀
  let q : Space n × ℝ → Space n := fun v => v.1 - v.2 • ν
  have hq : ContDiff ℝ ∞ q := contDiff_fst.sub (contDiff_snd.smul contDiff_const)
  let u : Space n × ℝ := (y₀, -⟪ω₀, ν⟫)
  have hqu : q u = ω₀ := by simp [q, u, hy₀]
  have hUn : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x := fun x hx =>
    hU.smooth.contDiffAt (hU.isOpen.mem_nhds hx)
  have hf : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (ρ ∘ q) v := by
    have h1 : ∀ᶠ v in 𝓝 u, q v ∈ U :=
      hq.continuous.continuousAt.eventually (by rw [hqu]; exact hU.isOpen.mem_nhds hU.mem)
    filter_upwards [h1] with v hv using (hUn _ hv).comp v hq.contDiffAt
  have hqd : HasFDerivAt q (ContinuousLinearMap.fst ℝ (Space n) ℝ -
      (ContinuousLinearMap.snd ℝ (Space n) ℝ).smulRight ν) u :=
    (ContinuousLinearMap.fst ℝ (Space n) ℝ -
      (ContinuousLinearMap.snd ℝ (Space n) ℝ).smulRight ν).hasFDerivAt
  have hd : fderiv ℝ (ρ ∘ q) u (0, 1) ≠ 0 := by
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ ω₀) (q u) := by
      rw [hqu]; exact ((hUn _ hU.mem).differentiableAt (by simp)).hasFDerivAt
    rw [(h1.comp u hqd).fderiv]
    simpa using hρν.ne'
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_smooth_implicit hf hd
  have hfu : (ρ ∘ q) u = 0 := by simp only [Function.comp_apply, hqu, hρ0]
  rw [hfu] at hg1 hg2
  have hgy₀ : y₀ - g y₀ • ν = ω₀ := by
    have : g y₀ = -⟪ω₀, ν⟫ := hg0
    rw [this]; exact hqu
  have hhess : ∀ w : Space n, ⟪w, ν⟫ = 0 → w ≠ 0 → 0 < iteratedFDeriv ℝ 2 g y₀ ![w, w] := by
    intro w hw hw0
    have h1 : ContDiffAt ℝ 2 ρ (y₀ - g y₀ • ν) := by
      rw [hgy₀]; exact (hUn _ hU.mem).of_le two_le_infty
    have h2 : ContDiffAt ℝ 2 g y₀ := hg1.self_of_nhds.1.of_le two_le_infty
    obtain ⟨h3, h4⟩ := hessian_implicit h1 h2 (hg1.mono fun y hy => hy.2) w
    rw [hgy₀] at h3 h4
    have h5 : fderiv ℝ g y₀ w = 0 := by
      rw [map_sub, map_smul, hρv w, hw, mul_zero, zero_sub, smul_eq_mul, neg_eq_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_right hρν.ne'
    rw [h5, zero_smul, sub_zero] at h4
    have h6 := hpos w (by rw [hρv, hw, mul_zero]) hw0
    rw [h4] at h6
    exact pos_of_mul_pos_left h6 hρν.le
  have hev := (hg1.and (eventually_hessian_pos
    (hg1.self_of_nhds.1.of_le two_le_infty) hhess))
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hev
  refine ⟨ν, g, W, hν1, hWo, hyW, fun y hy => (hW y hy).1.1.contDiffWithinAt,
    fun y hy => (hW y hy).2, ?_⟩
  have hc : ContinuousAt (fun x : Space n => (x - ⟪x, ν⟫ • ν, -⟪x, ν⟫)) ω₀ := by fun_prop
  have hc1 : ContinuousAt (fun x : Space n => x - ⟪x, ν⟫ • ν) ω₀ := by fun_prop
  filter_upwards [hc.eventually hg2, hc1.eventually (hWo.mem_nhds hyW),
    hU.isOpen.mem_nhds hU.mem] with x h1 h2 h3 hxM
  refine ⟨h2, ?_⟩
  have h4 : q (x - ⟪x, ν⟫ • ν, -⟪x, ν⟫) = x := by simp [q]
  have h5 := h1 (by
    simp only [Function.comp_apply, h4]; exact (hU.zeroSet.subset ⟨hxM, h3⟩).2)
  linarith

end ReverseSquareKnapp.SurfaceSection
