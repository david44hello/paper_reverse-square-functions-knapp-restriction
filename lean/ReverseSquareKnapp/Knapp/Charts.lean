-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Graph charts of a hypersurface, area measure in charts, and localization to graphs -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The point of `ℝᵈ⁺¹` over `v` on the graph of `ψ`, in the frame `O` at `ξ₀`. -/
noncomputable def graphPoint {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) (ψ : Space d → ℝ) (v : Space d) : Space (d + 1) :=
  ξ₀ + O.symm (WithLp.toLp 2 (v, ψ v))

/-! ### A smooth implicit function on a ball -/

theorem isInvertible_of_apply_one_ne_zero {A : ℝ →L[ℝ] ℝ} (hA : A 1 ≠ 0) : A.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hA), ?_⟩
  ext
  simp

/-- The implicit function theorem for a scalar equation, with a solution smooth on a whole ball. -/
theorem exists_smooth_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R : E × ℝ → ℝ} {W : Set (E × ℝ)} (hW : IsOpen W) (h0 : (0, 0) ∈ W)
    (hR : ContDiffOn ℝ ∞ R W) (hR0 : R (0, 0) = 0) (ht : fderiv ℝ R (0, 0) (0, 1) ≠ 0) :
    ∃ (ψ : E → ℝ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ) ∧ ψ 0 = 0 ∧
      (∀ v ∈ Metric.ball (0 : E) δ, |ψ v| < ε) ∧
      ∀ v ∈ Metric.ball (0 : E) δ, ∀ t : ℝ, |t| < ε → (v, t) ∈ W ∧ (R (v, t) = 0 ↔ ψ v = t) := by
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have cd : ∀ p ∈ W, ContDiffAt ℝ ∞ R p := fun p hp => hR.contDiffAt (hW.mem_nhds hp)
  have inv : ∀ p : E × ℝ, fderiv ℝ R p (0, 1) ≠ 0 →
      (fderiv ℝ R p ∘L .inr ℝ E ℝ).IsInvertible := fun p hp =>
    isInvertible_of_apply_one_ne_zero (by simpa using hp)
  set ψ : E → ℝ := (cd _ h0).implicitFunction hinf (inv _ ht) with hψ
  have hψ0 : ψ 0 = 0 := (cd _ h0).implicitFunction_apply_self hinf (inv _ ht)
  have hψc : ContinuousAt ψ 0 :=
    ((cd _ h0).contDiffAt_implicitFunction hinf (inv _ ht)).continuousAt
  have e1 : ∀ᶠ p in 𝓝 ((0 : E), (0 : ℝ)), R p = 0 ↔ ψ p.1 = p.2 := by
    have := (cd _ h0).eventually_apply_eq_iff_implicitFunction hinf (inv _ ht)
    rwa [hR0] at this
  have e2 : ∀ᶠ p in 𝓝 ((0 : E), (0 : ℝ)), fderiv ℝ R p (0, 1) ≠ 0 := by
    have hc : ContinuousAt (fun p => fderiv ℝ R p (0, 1)) ((0 : E), (0 : ℝ)) :=
      ((cd _ h0).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    exact hc.eventually_ne ht
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (hW.eventually_mem h0)))
  have hmem : ∀ (v : E) (t : ℝ), v ∈ Metric.ball (0 : E) r → |t| < r →
      (v, t) ∈ Metric.ball ((0 : E), (0 : ℝ)) r := by
    intro v t hv ht
    rw [← ball_prod_same]
    exact ⟨hv, by simpa using ht⟩
  have hsmall : ∀ᶠ v in 𝓝 (0 : E), |ψ v| < r := by
    have : ContinuousAt (fun v => |ψ v|) 0 := hψc.abs
    exact this.eventually_lt continuousAt_const (by simpa [hψ0] using hr)
  obtain ⟨δ', hδ', hδs⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  have hsub : Metric.ball (0 : E) (min δ' r) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hsub' : Metric.ball (0 : E) (min δ' r) ⊆ Metric.ball 0 δ' :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨ψ, min δ' r, r, lt_min hδ' hr, hr, ?_, hψ0, fun v hv => hδs v (hsub' hv), ?_⟩
  · intro v hv
    have hu := hmem v (ψ v) (hsub hv) (hδs v (hsub' hv))
    obtain ⟨hu1, hu2, hu3⟩ := hball _ hu
    have hRu : R (v, ψ v) = 0 := hu1.2 rfl
    set χ : E → ℝ := (cd _ hu3).implicitFunction hinf (inv _ hu2) with hχ
    have hχv : χ v = ψ v := (cd _ hu3).implicitFunction_apply_self hinf (inv _ hu2)
    have hχs : ContDiffAt ℝ ∞ χ v := (cd _ hu3).contDiffAt_implicitFunction hinf (inv _ hu2)
    have hχR : ∀ᶠ x in 𝓝 v, R (x, χ x) = R (v, ψ v) :=
      (cd _ hu3).eventually_apply_implicitFunction hinf (inv _ hu2)
    have hχb : ∀ᶠ x in 𝓝 v, (x, χ x) ∈ Metric.ball ((0 : E), (0 : ℝ)) r := by
      have hc : ContinuousAt (fun x => (x, χ x)) v := continuousAt_id.prodMk hχs.continuousAt
      refine hc.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
      rw [hχv]
      exact hu
    have heq : ψ =ᶠ[𝓝 v] χ := by
      filter_upwards [hχR, hχb] with x hx1 hx2
      exact (hball _ hx2).1.1 (hx1.trans hRu)
    exact (hχs.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro v hv t ht
    obtain ⟨h1, -, h3⟩ := hball _ (hmem v t (hsub hv) ht)
    exact ⟨h3, h1⟩

/-! ### Second derivative of a graph contained in a zero set -/

/-- Differentiate `ρ (ξ₀ + L (v, ψ v)) = 0` once and twice. -/
theorem fderiv_graph_relations {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : F → ℝ} {ψ : E → ℝ} {ξ₀ : F}
    (L : E × ℝ →L[ℝ] F) {x : E} (hρ : ContDiffAt ℝ ∞ ρ (ξ₀ + L (x, ψ x)))
    (hψ : ContDiffAt ℝ ∞ ψ x) (h : ∀ᶠ v in 𝓝 x, ρ (ξ₀ + L (v, ψ v)) = 0) (w : E) :
    fderiv ℝ ρ (ξ₀ + L (x, ψ x)) (L (w, fderiv ℝ ψ x w)) = 0 ∧
      fderiv ℝ (fderiv ℝ ρ) (ξ₀ + L (x, ψ x)) (L (w, fderiv ℝ ψ x w)) (L (w, fderiv ℝ ψ x w)) +
        fderiv ℝ ρ (ξ₀ + L (x, ψ x)) (L (0, fderiv ℝ (fderiv ℝ ψ) x w w)) = 0 := by
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hG : ∀ v, ContDiffAt ℝ ∞ ψ v → HasFDerivAt (fun v => ξ₀ + L (v, ψ v))
      (L ∘L (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ v)) v := by
    intro v hv
    exact (L.hasFDerivAt.comp v
      ((hasFDerivAt_id v).prodMk (hv.differentiableAt hinf).hasFDerivAt)).const_add ξ₀
  have hψe : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ 1 ψ v :=
    (hψ.of_le (by simp)).eventually (by simp)
  have hGc : ContinuousAt (fun v => ξ₀ + L (v, ψ v)) x := (hG x hψ).continuousAt
  have hρe : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ 1 ρ (ξ₀ + L (v, ψ v)) :=
    hGc.eventually ((hρ.of_le (by simp)).eventually (by simp))
  have first : ∀ᶠ v in 𝓝 x,
      fderiv ℝ ρ (ξ₀ + L (v, ψ v)) (L (w, fderiv ℝ ψ v w)) = 0 := by
    filter_upwards [h.eventually_nhds, hψe, hρe] with v hv h1 h2
    have hGv : HasFDerivAt (fun v => ξ₀ + L (v, ψ v))
        (L ∘L (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ v)) v :=
      (L.hasFDerivAt.comp v
        ((hasFDerivAt_id v).prodMk (h1.differentiableAt one_ne_zero).hasFDerivAt)).const_add ξ₀
    have hc := (h2.differentiableAt one_ne_zero).hasFDerivAt.comp v hGv
    have hz : HasFDerivAt (ρ ∘ fun v => ξ₀ + L (v, ψ v)) (0 : E →L[ℝ] ℝ) v :=
      (hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hv
    simpa using congrArg (fun A : E →L[ℝ] ℝ => A w) (hc.unique hz)
  refine ⟨first.self_of_nhds, ?_⟩
  have hA : HasFDerivAt (fun v => fderiv ℝ ρ (ξ₀ + L (v, ψ v)))
      (fderiv ℝ (fderiv ℝ ρ) (ξ₀ + L (x, ψ x)) ∘L
        (L ∘L (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ x))) x :=
    HasFDerivAt.comp x (g := fderiv ℝ ρ)
      (((hρ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt) (hG x hψ)
  have hψ2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
    ((hψ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hB : HasFDerivAt (fun v => L (w, fderiv ℝ ψ v w))
      (L ∘L (0 : E →L[ℝ] E).prod ((fderiv ℝ (fderiv ℝ ψ) x).flip w)) x := by
    have h1 : HasFDerivAt (fun v => fderiv ℝ ψ v w) ((fderiv ℝ (fderiv ℝ ψ) x).flip w) x := by
      simpa using hψ2.clm_apply (hasFDerivAt_const w x)
    exact L.hasFDerivAt.comp x ((hasFDerivAt_const w x).prodMk h1)
  have hz : HasFDerivAt (fun v => fderiv ℝ ρ (ξ₀ + L (v, ψ v)) (L (w, fderiv ℝ ψ v w)))
      (0 : E →L[ℝ] ℝ) x := (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq first
  have key := congrArg (fun A : E →L[ℝ] ℝ => A w) ((hA.clm_apply hB).unique hz)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
    zero_apply, ContinuousLinearMap.id_apply] at key
  linarith

/-! ### Positivity of the Hessian near a point -/

/-- A Hessian which is positive definite at the origin stays positive definite nearby. -/
theorem eventually_hessian_pos {d : ℕ} {ψ : Space d → ℝ} (hψ : ContDiffAt ℝ ∞ ψ 0)
    (h : ∀ w : Space d, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) 0 w w) :
    ∀ᶠ v in 𝓝 (0 : Space d), ∀ w : Space d, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) v w w := by
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ ψ)) 0 :=
    ((hψ.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0) (by simp)).continuousAt
  have hK : ∀ᶠ v in 𝓝 (0 : Space d), ∀ w ∈ Metric.sphere (0 : Space d) 1,
      0 < fderiv ℝ (fderiv ℝ ψ) v w w := by
    refine (isCompact_sphere (0 : Space d) 1).eventually_forall_of_forall_eventually ?_
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have h1 : ContinuousAt (fun z : Space d × Space d => fderiv ℝ (fderiv ℝ ψ) z.1) (0, w) :=
      ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ ψ)) hc continuousAt_fst
    have h2 : ContinuousAt (fun z : Space d × Space d => fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2)
        (0, w) := (h1.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact continuousAt_const.eventually_lt h2 (h w hw0)
  filter_upwards [hK] with v hv w hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := hv (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have h2 : 0 < ‖w‖⁻¹ := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2.le) h2.le

/-! ### Frames adapted to a unit vector -/

theorem finrank_withLp_prod (d : ℕ) : Module.finrank ℝ (WithLp 2 (Space d × ℝ)) = d + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Space d × ℝ)).finrank_eq]
  simp

theorem exists_chart_frame {d : ℕ} (e : Space (d + 1)) (he : ‖e‖ = 1) :
    ∃ O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ), O.symm (WithLp.toLp 2 (0, 1)) = e := by
  have hfr : Module.finrank ℝ (Space (d + 1)) = Module.finrank ℝ (WithLp 2 (Space d × ℝ)) := by
    rw [finrank_withLp_prod]
    simp
  let O₁ : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ) :=
    (stdOrthonormalBasis ℝ (Space (d + 1))).equiv
      (stdOrthonormalBasis ℝ (WithLp 2 (Space d × ℝ))) (finCongr hfr)
  let f : WithLp 2 (Space d × ℝ) := WithLp.toLp 2 (0, 1)
  have hf : ‖f‖ = 1 := by simp [f]
  have hn : ‖O₁ e‖ = ‖f‖ := by rw [O₁.norm_map, he, hf]
  refine ⟨O₁.trans (Submodule.reflection (Submodule.span ℝ {O₁ e - f})ᗮ), ?_⟩
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (Submodule.reflection_sub hn).symm

/-- The linear part of the parametrization in a frame. -/
noncomputable def frameMap {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) :
    Space d × ℝ →L[ℝ] Space (d + 1) :=
  (O.symm.toContinuousLinearEquiv : WithLp 2 (Space d × ℝ) →L[ℝ] Space (d + 1)) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ).symm :
      Space d × ℝ →L[ℝ] WithLp 2 (Space d × ℝ))

theorem frameMap_apply {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (p : Space d × ℝ) : frameMap O p = O.symm (WithLp.toLp 2 p) := rfl

theorem graphPoint_eq {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) (ψ : Space d → ℝ) (v : Space d) :
    graphPoint O ξ₀ ψ v = ξ₀ + frameMap O (v, ψ v) := rfl

theorem frame_graphPoint {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) (ψ : Space d → ℝ) (v : Space d) :
    O (graphPoint O ξ₀ ψ v - ξ₀) = WithLp.toLp 2 (v, ψ v) := by
  simp [graphPoint]

/-- Near a point with definite second fundamental form, a smooth hypersurface is the graph of a
convex phase over its tangent space. -/
theorem exists_graph_chart {d : ℕ} {M : Set (Space (d + 1))} {ξ₀ : Space (d + 1)} (hξ₀ : ξ₀ ∈ M)
    (h : HasDefiniteSecondForm M ξ₀) :
    ∃ (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ψ : Space d → ℝ) (δ : ℝ)
      (V : Set (Space (d + 1))), IsConvexPhase ψ δ ∧ ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧ IsOpen V ∧
        ξ₀ ∈ V ∧ M ∩ V = graphPoint O ξ₀ ψ '' Metric.ball 0 δ := by
  obtain ⟨U, ρ, ⟨hU, hξU, hρ, hzero, hne⟩, hpos⟩ := h
  -- the gradient and the frame
  let N : Space (d + 1) := (InnerProductSpace.toDual ℝ (Space (d + 1))).symm (fderiv ℝ ρ ξ₀)
  have hN : ∀ y, fderiv ℝ ρ ξ₀ y = ⟪N, y⟫ := fun y => by
    simp [N, InnerProductSpace.toDual_symm_apply]
  have hN0 : N ≠ 0 := by simpa [N] using hne
  have hNn : 0 < ‖N‖ := norm_pos_iff.2 hN0
  obtain ⟨O, hO⟩ := exists_chart_frame (-(‖N‖⁻¹ • N)) (by simp [norm_smul, hNn.ne'])
  have hNe : N = -(‖N‖ • O.symm (WithLp.toLp 2 (0, 1))) := by
    rw [hO, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hNn.ne', one_smul]
  have hD : ∀ p : Space d × ℝ, fderiv ℝ ρ ξ₀ (frameMap O p) = -(‖N‖ * p.2) := by
    intro p
    rw [hN]
    nth_rewrite 1 [hNe]
    rw [inner_neg_left, real_inner_smul_left, frameMap_apply, O.symm.inner_map_map,
      WithLp.prod_inner_apply]
    simp
  -- the equation in coordinates
  let R : Space d × ℝ → ℝ := fun p => ρ (ξ₀ + frameMap O p)
  let W : Set (Space d × ℝ) := (fun p => ξ₀ + frameMap O p) ⁻¹' U
  have hcont : Continuous fun p : Space d × ℝ => ξ₀ + frameMap O p := by fun_prop
  have hz : ξ₀ + frameMap O ((0 : Space d), (0 : ℝ)) = ξ₀ := by
    have : ((0 : Space d), (0 : ℝ)) = 0 := rfl
    rw [this, map_zero, add_zero]
  have hW : IsOpen W := hU.preimage hcont
  have h0W : ((0 : Space d), (0 : ℝ)) ∈ W := by
    change ξ₀ + frameMap O (0, 0) ∈ U
    rwa [hz]
  have hRs : ContDiffOn ℝ ∞ R W :=
    hρ.comp (contDiff_const.add (frameMap O).contDiff).contDiffOn fun p hp => hp
  have hρξ : ρ ξ₀ = 0 := (hzero.subset ⟨hξ₀, hξU⟩).2
  have hR0 : R (0, 0) = 0 := by
    change ρ (ξ₀ + frameMap O (0, 0)) = 0
    rw [hz, hρξ]
  have hρat : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y := fun y hy => hρ.contDiffAt (hU.mem_nhds hy)
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hRt : fderiv ℝ R (0, 0) (0, 1) ≠ 0 := by
    have h1 : HasFDerivAt (fun p => ξ₀ + frameMap O p) (frameMap O) ((0 : Space d), (0 : ℝ)) :=
      (frameMap O).hasFDerivAt.const_add ξ₀
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ ξ₀) (ξ₀ + frameMap O ((0 : Space d), (0 : ℝ))) := by
      rw [hz]
      exact ((hρat _ hξU).differentiableAt hinf).hasFDerivAt
    have h3 : HasFDerivAt R (fderiv ℝ ρ ξ₀ ∘L frameMap O) (0, 0) :=
      HasFDerivAt.comp ((0 : Space d), (0 : ℝ)) (g := ρ) h2 h1
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, hD]
    simpa using hNn.ne'
  obtain ⟨ψ, δ₁, ε, hδ₁, hε, hψs, hψ0, hψε, hiff⟩ := exists_smooth_implicit hW h0W hRs hR0 hRt
  have hψat : ContDiffAt ℝ ∞ ψ 0 := hψs.contDiffAt (Metric.ball_mem_nhds _ hδ₁)
  -- first and second derivative at the origin
  have hev : ∀ᶠ v in 𝓝 (0 : Space d), ρ (ξ₀ + frameMap O (v, ψ v)) = 0 := by
    filter_upwards [Metric.ball_mem_nhds _ hδ₁] with v hv
    exact ((hiff v hv (ψ v) (hψε v hv)).2).2 rfl
  have hz' : ξ₀ + frameMap O ((0 : Space d), ψ 0) = ξ₀ := by rw [hψ0, hz]
  have hrel := fun w => fderiv_graph_relations (ξ₀ := ξ₀) (frameMap O) (x := 0)
    (by rw [hz']; exact hρat _ hξU) hψat hev w
  rw [hz'] at hrel
  have hdψ : fderiv ℝ ψ 0 = 0 := by
    ext1 w
    have := (hrel w).1
    rw [hD] at this
    simpa [hNn.ne'] using this
  have hhess : ∀ w : Space d, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) 0 w w := by
    intro w hw
    have h2 := (hrel w).2
    rw [hD, hdψ, zero_apply] at h2
    have hne0 : frameMap O (w, 0) ≠ 0 := by
      rw [frameMap_apply]
      simpa using hw
    have h3 := hpos (frameMap O (w, 0)) (by rw [hD]; simp) hne0
    rw [iteratedFDeriv_two_apply] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    have h4 : 0 < ‖N‖ * fderiv ℝ (fderiv ℝ ψ) 0 w w := by linarith
    exact pos_of_mul_pos_right h4 hNn.le
  obtain ⟨δ₂, hδ₂, hδ₂h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_hessian_pos hψat hhess)
  -- the chart
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hs1 : Metric.ball (0 : Space d) δ ⊆ Metric.ball 0 δ₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hs2 : Metric.ball (0 : Space d) δ ⊆ Metric.ball 0 δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have c1 : Continuous fun x : Space (d + 1) => (O (x - ξ₀)).fst := by fun_prop
  have c2 : Continuous fun x : Space (d + 1) => (O (x - ξ₀)).snd := by fun_prop
  have hrepr : ∀ x : Space (d + 1), ξ₀ + frameMap O ((O (x - ξ₀)).fst, (O (x - ξ₀)).snd) = x := by
    intro x
    rw [frameMap_apply]
    have : WithLp.toLp 2 ((O (x - ξ₀)).fst, (O (x - ξ₀)).snd) = O (x - ξ₀) := rfl
    rw [this, O.symm_apply_apply]
    abel
  refine ⟨O, ψ, δ, {x | (O (x - ξ₀)).fst ∈ Metric.ball 0 δ} ∩ {x | |(O (x - ξ₀)).snd| < ε},
    ⟨hδ, hψs.mono hs1, ?_⟩, hψ0, hdψ, ?_, ?_, ?_⟩
  · intro v hv w hw
    rw [iteratedFDeriv_two_apply]
    exact hδ₂h v (hs2 hv) w hw
  · exact (Metric.isOpen_ball.preimage c1).inter (isOpen_lt c2.abs continuous_const)
  · constructor
    · simpa using hδ
    · simpa using hε
  · ext x
    constructor
    · rintro ⟨hxM, hx1, hx2⟩
      obtain ⟨h1, h2⟩ := hiff _ (hs1 hx1) _ hx2
      have hxU : x ∈ U := by
        have : ξ₀ + frameMap O ((O (x - ξ₀)).fst, (O (x - ξ₀)).snd) ∈ U := h1
        rwa [hrepr] at this
      have hρx : R ((O (x - ξ₀)).fst, (O (x - ξ₀)).snd) = 0 := by
        change ρ (ξ₀ + frameMap O _) = 0
        rw [hrepr]
        exact (hzero.subset ⟨hxM, hxU⟩).2
      refine ⟨_, hx1, ?_⟩
      rw [graphPoint_eq, h2.1 hρx, hrepr]
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := hiff v (hs1 hv) (ψ v) (hψε v (hs1 hv))
      refine ⟨(hzero.superset ⟨h1, h2.2 rfl⟩).1, ?_, ?_⟩
      · change (O (graphPoint O ξ₀ ψ v - ξ₀)).fst ∈ Metric.ball 0 δ
        rw [frame_graphPoint]
        exact hv
      · change |(O (graphPoint O ξ₀ ψ v - ξ₀)).snd| < ε
        rw [frame_graphPoint]
        exact hψε v (hs1 hv)

/-! ### Area in a chart -/

theorem euclideanHausdorffMeasure_image_le {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {K : ℝ≥0}
    {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K ^ d : ℝ≥0) * (μHE[d] : Measure X) s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at h
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ d * μH[d] s) := by gcongr
    _ = _ := by push_cast; ring

/-- Area on a graph is comparable to Lebesgue measure in the parameter. -/
theorem area_graph_bounds {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) {ψ : Space d → ℝ} {δ η : ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ))
    (hη : 0 < η) (hηδ : η < δ) :
    ∃ L : ℝ≥0, ∀ A : Set (Space d), A ⊆ Metric.closedBall 0 η →
      volume A ≤ μHE[d] (graphPoint O ξ₀ ψ '' A) ∧
        μHE[d] (graphPoint O ξ₀ ψ '' A) ≤ L * volume A := by
  have hψ' : ContDiffOn ℝ ∞ ψ (Metric.closedBall 0 η) :=
    hψ.mono (Metric.closedBall_subset_ball hηδ)
  have hG : ContDiffOn ℝ ∞ (graphPoint O ξ₀ ψ) (Metric.closedBall 0 η) :=
    contDiffOn_const.add ((frameMap O).contDiff.comp_contDiffOn (contDiffOn_id.prodMk hψ'))
  obtain ⟨K, hK⟩ := hG.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨K ^ d, fun A hA => ⟨?_, ?_⟩⟩
  · let P : Space (d + 1) → Space d := fun x => (O (x - ξ₀)).fst
    have hP : LipschitzWith 1 P := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      refine (WithLp.dist_fst_le _ _).trans ?_
      rw [O.dist_map, dist_sub_right]
      simp
    have hPG : P '' (graphPoint O ξ₀ ψ '' A) = A := by
      rw [image_image]
      have : ∀ v, P (graphPoint O ξ₀ ψ v) = v := fun v => by
        change (O (graphPoint O ξ₀ ψ v - ξ₀)).fst = v
        rw [frame_graphPoint, WithLp.toLp_fst]
      simp [this]
    have h := euclideanHausdorffMeasure_image_le
      (hP.lipschitzOnWith (s := graphPoint O ξ₀ ψ '' A)) d
    rw [hPG, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
    simpa using h
  · have h := euclideanHausdorffMeasure_image_le (hK.mono hA) d
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h

theorem areaMeasure_lt_top {n : ℕ} (hn : 1 ≤ n) {M S : Set (Space n)} (hS : IsEllipticPatch M S) :
    areaMeasure S univ < ⊤ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [areaMeasure, Measure.restrict_apply_univ, Nat.add_sub_cancel]
  refine hS.isCompact.measure_lt_top_of_nhdsWithin fun ξ hξ => ?_
  obtain ⟨O, ψ, δ, V, hψ, hψ0, -, hV, hξV, hMV⟩ :=
    exists_graph_chart (hS.subset hξ) (hS.definite ξ hξ)
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ hψ.smooth (half_pos hψ.pos) (half_lt_self hψ.pos)
  have c1 : Continuous fun x : Space (d + 1) => (O (x - ξ)).fst := by fun_prop
  let V' : Set (Space (d + 1)) := V ∩ {x | (O (x - ξ)).fst ∈ Metric.ball 0 (δ / 2)}
  have hV' : V' ∈ 𝓝 ξ := by
    refine (hV.inter (Metric.isOpen_ball.preimage c1)).mem_nhds ⟨hξV, ?_⟩
    simpa using hψ.pos
  refine ⟨S ∩ V', inter_mem_nhdsWithin _ hV', ?_⟩
  have hsub : S ∩ V' ⊆ graphPoint O ξ ψ '' Metric.closedBall 0 (δ / 2) := by
    rintro x ⟨hxS, hxV, hx⟩
    obtain ⟨v, -, rfl⟩ := hMV.subset ⟨hS.subset hxS, hxV⟩
    refine ⟨v, Metric.ball_subset_closedBall ?_, rfl⟩
    have : (O (graphPoint O ξ ψ v - ξ)).fst ∈ Metric.ball (0 : Space d) (δ / 2) := hx
    rwa [frame_graphPoint] at this
  refine (measure_mono hsub).trans_lt (((hL _ subset_rfl).2).trans_lt ?_)
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_closedBall_lt_top

end ReverseSquareKnapp
