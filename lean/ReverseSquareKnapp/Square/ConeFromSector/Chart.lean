-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.ConeFromSector.Homogeneous
public import ReverseSquareKnapp.Knapp.Charts

/-! # Homogeneous graph charts of a cone with definite transverse curvature -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- The ray is tangent to the cone. -/
theorem IsLocalDefining.fderiv_self_eq_zero {N : ℕ} {Γ : Set (Space N)} {ζ : Space N}
    {U : Set (Space N)} {ρ : Space N → ℝ} (h : IsLocalDefining Γ ζ U ρ)
    (hc : ∀ r : ℝ, 0 < r → ∀ ζ ∈ Γ, r • ζ ∈ Γ) (hζ : ζ ∈ Γ) : fderiv ℝ ρ ζ ζ = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s • ζ) ζ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ζ
  have h2 : HasFDerivAt ρ (fderiv ℝ ρ ζ) ((1 : ℝ) • ζ) := by
    rw [one_smul]
    exact ((h.smooth.contDiffAt (h.isOpen.mem_nhds h.mem)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => ρ (s • ζ)) (fderiv ℝ ρ ζ ζ) 1 := h2.comp_hasDerivAt 1 h1
  refine h3.unique ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  have hU : ∀ᶠ s : ℝ in 𝓝 1, s • ζ ∈ U := by
    have : ContinuousAt (fun s : ℝ => s • ζ) 1 := by fun_prop
    refine this.eventually_mem (h.isOpen.mem_nhds ?_)
    simpa using h.mem
  filter_upwards [lt_mem_nhds one_pos, hU] with s hs hsU
  exact (h.zeroSet.subset ⟨hc s hs ζ hζ, hsU⟩).2

/-- A homogeneous graph chart of the cone `Γ` near `ζ₀`: in the frame `O` the cone is the graph of
`-φ`. -/
structure IsConeChart {n : ℕ} (Γ : Set (Space (n + 1))) (ζ₀ : Space (n + 1))
    (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)) (φ : Space n → ℝ) (Ω : Set (Space n)) :
    Prop where
  phase : IsHomogeneousPhase φ Ω
  graph : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ Γ → (O ζ).fst ∈ Ω ∧ (O ζ).snd = -φ (O ζ).fst
  mem : ∀ ξ ∈ Ω, O.symm (WithLp.toLp 2 (ξ, -φ ξ)) ∈ Γ
  norm_fst : ‖(O ζ₀).fst‖ = 1
  fst_mem : (O ζ₀).fst ∈ Ω

theorem exists_cone_chart {n : ℕ} {Γ : Set (Space (n + 1))} (hΓ : IsEllipticCone Γ)
    {ζ₀ : Space (n + 1)} (hζ₀ : ζ₀ ∈ Γ) (h1 : ‖ζ₀‖ = 1) :
    ∃ (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)) (φ : Space n → ℝ) (Ω : Set (Space n)),
      IsConeChart Γ ζ₀ O φ Ω := by
  obtain ⟨U, ρ, hdef, hpos⟩ := hΓ.definite ζ₀ hζ₀
  have hray := hdef.fderiv_self_eq_zero hΓ.cone hζ₀
  obtain ⟨hU, hξU, hρ, hzero, hne⟩ := hdef
  -- the gradient and the frame
  let N : Space (n + 1) := (InnerProductSpace.toDual ℝ (Space (n + 1))).symm (fderiv ℝ ρ ζ₀)
  have hN : ∀ y, fderiv ℝ ρ ζ₀ y = ⟪N, y⟫ := fun y => by
    simp [N, InnerProductSpace.toDual_symm_apply]
  have hN0 : N ≠ 0 := by simpa [N] using hne
  have hNn : 0 < ‖N‖ := norm_pos_iff.2 hN0
  obtain ⟨O, hO⟩ := exists_chart_frame (‖N‖⁻¹ • N) (by simp [norm_smul, hNn.ne'])
  have hNe : N = ‖N‖ • O.symm (WithLp.toLp 2 (0, 1)) := by
    rw [hO, smul_smul, mul_inv_cancel₀ hNn.ne', one_smul]
  have hD : ∀ p : Space n × ℝ, fderiv ℝ ρ ζ₀ (frameMap O p) = ‖N‖ * p.2 := by
    intro p
    rw [hN]
    nth_rewrite 1 [hNe]
    rw [real_inner_smul_left, frameMap_apply, O.symm.inner_map_map, WithLp.prod_inner_apply]
    simp
  have hrepr : ∀ x : Space (n + 1), frameMap O ((O x).fst, (O x).snd) = x := by
    intro x
    rw [frameMap_apply]
    have : WithLp.toLp 2 ((O x).fst, (O x).snd) = O x := rfl
    rw [this, O.symm_apply_apply]
  have hOf : ∀ p : Space n × ℝ, O (frameMap O p) = WithLp.toLp 2 p := fun p => by
    rw [frameMap_apply, O.apply_symm_apply]
  -- the base point
  set e₀ : Space n := (O ζ₀).fst with he₀
  have hs0 : (O ζ₀).snd = 0 := by
    have := hD ((O ζ₀).fst, (O ζ₀).snd)
    rw [hrepr, hray] at this
    simpa [hNn.ne'] using this.symm
  have hζe : frameMap O (e₀, 0) = ζ₀ := by
    have := hrepr ζ₀
    rwa [hs0] at this
  have he₀1 : ‖e₀‖ = 1 := by
    have h2 : ‖O ζ₀‖ = 1 := by rw [O.norm_map, h1]
    rw [← hζe, hOf] at h2
    simpa using h2
  have hadd : ∀ (v : Space n) (t : ℝ), ζ₀ + frameMap O (v, t) = frameMap O (e₀ + v, t) := by
    intro v t
    rw [← hζe, ← map_add]
    simp
  -- the equation in coordinates
  let R : Space n × ℝ → ℝ := fun p => ρ (ζ₀ + frameMap O p)
  let W : Set (Space n × ℝ) := (fun p => ζ₀ + frameMap O p) ⁻¹' U
  have hcont : Continuous fun p : Space n × ℝ => ζ₀ + frameMap O p := by fun_prop
  have hz : ζ₀ + frameMap O ((0 : Space n), (0 : ℝ)) = ζ₀ := by
    have : ((0 : Space n), (0 : ℝ)) = 0 := rfl
    rw [this, map_zero, add_zero]
  have hW : IsOpen W := hU.preimage hcont
  have h0W : ((0 : Space n), (0 : ℝ)) ∈ W := by
    change ζ₀ + frameMap O (0, 0) ∈ U
    rwa [hz]
  have hRs : ContDiffOn ℝ ∞ R W :=
    hρ.comp (contDiff_const.add (frameMap O).contDiff).contDiffOn fun p hp => hp
  have hρξ : ρ ζ₀ = 0 := (hzero.subset ⟨hζ₀, hξU⟩).2
  have hR0 : R (0, 0) = 0 := by
    change ρ (ζ₀ + frameMap O (0, 0)) = 0
    rw [hz, hρξ]
  have hρat : ContDiffAt ℝ ∞ ρ ζ₀ := hρ.contDiffAt (hU.mem_nhds hξU)
  have hRt : fderiv ℝ R (0, 0) (0, 1) ≠ 0 := by
    have h1 : HasFDerivAt (fun p => ζ₀ + frameMap O p) (frameMap O) ((0 : Space n), (0 : ℝ)) :=
      (frameMap O).hasFDerivAt.const_add ζ₀
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ ζ₀) (ζ₀ + frameMap O ((0 : Space n), (0 : ℝ))) := by
      rw [hz]
      exact (hρat.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt R (fderiv ℝ ρ ζ₀ ∘L frameMap O) (0, 0) :=
      HasFDerivAt.comp ((0 : Space n), (0 : ℝ)) (g := ρ) h2 h1
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, hD]
    simpa using hNn.ne'
  obtain ⟨ψ, δ₁, ε, hδ₁, hε, hψs, hψ0, hψε, hiff⟩ := exists_smooth_implicit hW h0W hRs hR0 hRt
  -- the homogeneous phase
  have hφ := conePhase_homogeneous (e₀ := e₀) hψs
  set φ : Space n → ℝ := conePhase e₀ ψ with hφd
  have hdir₀ : ‖e₀‖⁻¹ • e₀ - e₀ = 0 := by simp [he₀1]
  have hemem : e₀ ∈ coneOver e₀ δ₁ := by
    refine ⟨norm_pos_iff.1 (by rw [he₀1]; exact one_pos), ?_⟩
    rw [hdir₀]
    exact Metric.mem_ball_self hδ₁
  have hφe : φ e₀ = 0 := by rw [hφd, conePhase, hdir₀, hψ0, mul_zero, neg_zero]
  have hgraph : ∀ ξ ∈ coneOver e₀ δ₁, frameMap O (ξ, -φ ξ) ∈ Γ := by
    rintro ξ ⟨hξ0, hξ⟩
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
    obtain ⟨h2, h3⟩ := hiff _ hξ _ (hψε _ hξ)
    have h4 : ζ₀ + frameMap O (‖ξ‖⁻¹ • ξ - e₀, ψ (‖ξ‖⁻¹ • ξ - e₀)) ∈ Γ :=
      (hzero.superset ⟨h2, h3.2 rfl⟩).1
    have h5 := hΓ.cone _ hn _ h4
    rw [hadd, ← map_smul, add_sub_cancel, Prod.smul_mk, smul_inv_smul₀ hn.ne'] at h5
    simpa [hφd, conePhase] using h5
  -- the Hessian at the base point
  let χ : Space n → ℝ := fun ξ => -φ ξ
  have hχat : ContDiffAt ℝ ∞ χ e₀ := (hφ.contDiffAt hemem).neg
  have hχe : χ e₀ = 0 := by simp [χ, hφe]
  have hz' : (0 : Space (n + 1)) + frameMap O (e₀, χ e₀) = ζ₀ := by rw [zero_add, hχe, hζe]
  have hev : ∀ᶠ v in 𝓝 e₀, ρ (0 + frameMap O (v, χ v)) = 0 := by
    have hc : ContinuousAt (fun v => (0 : Space (n + 1)) + frameMap O (v, χ v)) e₀ :=
      continuousAt_const.add
        ((frameMap O).continuous.continuousAt.comp (continuousAt_id.prodMk hχat.continuousAt))
    have h2 : ∀ᶠ v in 𝓝 e₀, (0 : Space (n + 1)) + frameMap O (v, χ v) ∈ U :=
      hc.eventually_mem (by rw [hz']; exact hU.mem_nhds hξU)
    filter_upwards [h2, hφ.isOpen.mem_nhds hemem] with v hv hv'
    refine (hzero.subset ⟨?_, hv⟩).2
    rw [zero_add]
    exact hgraph v hv'
  have hrel := fun w => fderiv_graph_relations (ξ₀ := 0) (frameMap O) (x := e₀)
    (by rw [hz']; exact hρat) hχat hev w
  rw [hz'] at hrel
  have hdχ : fderiv ℝ χ e₀ = 0 := by
    ext1 w
    have := (hrel w).1
    rw [hD] at this
    simpa [hNn.ne'] using this
  have hχφ : fderiv ℝ (fderiv ℝ χ) e₀ = -fderiv ℝ (fderiv ℝ φ) e₀ := by
    have : fderiv ℝ χ = fun ξ => -fderiv ℝ φ ξ := funext fun ξ => fderiv_fun_neg
    rw [this, fderiv_fun_neg]
  have hhess : ∀ w : Space n, ⟪e₀, w⟫ = 0 → w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) e₀ w w := by
    intro w hw hw0
    have h2 := (hrel w).2
    rw [hD, hdχ, zero_apply, hχφ] at h2
    have hne0 : frameMap O (w, 0) ≠ 0 := by
      rw [frameMap_apply]
      simpa using hw0
    have hperp : ⟪ζ₀, frameMap O (w, 0)⟫ = 0 := by
      rw [← hζe, frameMap_apply, frameMap_apply, O.symm.inner_map_map, WithLp.prod_inner_apply]
      simpa using hw
    have h3 := hpos (frameMap O (w, 0)) (by rw [hD]; simp) hperp hne0
    rw [iteratedFDeriv_two_apply] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    simp only [neg_apply] at h2
    have h4 : 0 < ‖N‖ * fderiv ℝ (fderiv ℝ φ) e₀ w w := by linarith
    exact pos_of_mul_pos_right h4 hNn.le
  obtain ⟨δ, hδ, hsub, hphase⟩ := hφ.exists_phase he₀1 hemem hhess
  have hemem' : e₀ ∈ coneOver e₀ δ := by
    refine ⟨hemem.1, ?_⟩
    rw [hdir₀]
    exact Metric.mem_ball_self hδ
  refine ⟨O, φ, coneOver e₀ δ, hphase, ?_, fun ξ hξ => hgraph ξ (hsub hξ), he₀1, hemem'⟩
  have c1 : ContinuousAt (fun ζ : Space (n + 1) => (O ζ).fst) ζ₀ := by fun_prop
  have c2 : ContinuousAt (fun ζ : Space (n + 1) => ‖(O ζ).fst‖⁻¹ * (O ζ).snd) ζ₀ := by
    have c3 : ContinuousAt (fun ζ : Space (n + 1) => (O ζ).snd) ζ₀ := by fun_prop
    refine (c1.norm.inv₀ ?_).mul c3
    rw [← he₀, he₀1]
    exact one_ne_zero
  have c4 : ∀ᶠ ζ in 𝓝 ζ₀, |‖(O ζ).fst‖⁻¹ * (O ζ).snd| < ε :=
    c2.abs.eventually_lt continuousAt_const (by simpa [hs0] using hε)
  filter_upwards [c1.eventually_mem (hphase.isOpen.mem_nhds hemem'), c4] with ζ hζ1 hζ2 hζΓ
  refine ⟨hζ1, ?_⟩
  set ξ : Space n := (O ζ).fst with hξ
  have hξ1 := hsub hζ1
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hζ1.1
  have hψmem : ‖ξ‖⁻¹ • ξ - e₀ ∈ Metric.ball (0 : Space n) δ₁ := by
    by_contra hcon
    exact hcon (hsub hζ1).2
  obtain ⟨h2, h3⟩ := hiff _ hψmem _ hζ2
  have h4 : ζ₀ + frameMap O (‖ξ‖⁻¹ • ξ - e₀, ‖ξ‖⁻¹ * (O ζ).snd) = ‖ξ‖⁻¹ • ζ := by
    rw [hadd, add_sub_cancel, ← smul_eq_mul, ← Prod.smul_mk, map_smul, hξ, hrepr]
  have h5 : ρ (ζ₀ + frameMap O (‖ξ‖⁻¹ • ξ - e₀, ‖ξ‖⁻¹ * (O ζ).snd)) = 0 := by
    refine (hzero.subset ⟨?_, h2⟩).2
    beta_reduce
    rw [h4]
    exact hΓ.cone _ (inv_pos.2 hn) _ hζΓ
  have h6 := h3.1 h5
  rw [hφd, conePhase, neg_neg, h6, mul_inv_cancel_left₀ hn.ne']

end ReverseSquareKnapp
