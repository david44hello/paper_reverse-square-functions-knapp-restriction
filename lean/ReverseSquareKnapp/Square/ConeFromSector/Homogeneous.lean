-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction

/-! # Smooth homogeneous functions of degree one on open cones -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- A smooth function on an open cone, positively homogeneous of degree one. -/
structure IsSmoothHomogeneous {n : ℕ} (φ : Space n → ℝ) (Ω : Set (Space n)) : Prop where
  isOpen : IsOpen Ω
  zero_notMem : (0 : Space n) ∉ Ω
  cone : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Ω, r • ξ ∈ Ω
  smooth : ContDiffOn ℝ ∞ φ Ω
  homogeneous : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Ω, φ (r • ξ) = r * φ ξ

theorem IsHomogeneousPhase.toSmooth {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (h : IsHomogeneousPhase φ Ω) : IsSmoothHomogeneous φ Ω :=
  ⟨h.isOpen, h.zero_notMem, h.cone, h.smooth, h.homogeneous⟩

namespace IsSmoothHomogeneous

variable {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)} (h : IsSmoothHomogeneous φ Ω)

include h

theorem contDiffAt {ξ : Space n} (hξ : ξ ∈ Ω) : ContDiffAt ℝ ∞ φ ξ :=
  h.smooth.contDiffAt (h.isOpen.mem_nhds hξ)

theorem differentiableAt {ξ : Space n} (hξ : ξ ∈ Ω) : DifferentiableAt ℝ φ ξ :=
  (h.contDiffAt hξ).differentiableAt (by simp)

theorem contDiffAt_fderiv {ξ : Space n} (hξ : ξ ∈ Ω) : ContDiffAt ℝ ∞ (fderiv ℝ φ) ξ :=
  (h.contDiffAt hξ).fderiv_right (by simp)

theorem differentiableAt_fderiv {ξ : Space n} (hξ : ξ ∈ Ω) : DifferentiableAt ℝ (fderiv ℝ φ) ξ :=
  (h.contDiffAt_fderiv hξ).differentiableAt (by simp)

/-- The derivative is homogeneous of degree zero. -/
theorem fderiv_smul {r : ℝ} (hr : 0 < r) {ξ : Space n} (hξ : ξ ∈ Ω) :
    fderiv ℝ φ (r • ξ) = fderiv ℝ φ ξ := by
  have h1 : (fun x => φ (r • x)) =ᶠ[𝓝 ξ] fun x => r • φ x := by
    filter_upwards [h.isOpen.mem_nhds hξ] with x hx
    exact h.homogeneous r hr x hx
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_fun_const_smul (h.differentiableAt hξ)] at h2
  exact smul_right_injective _ hr.ne' h2

/-- The second derivative is homogeneous of degree minus one. -/
theorem fderiv_fderiv_smul {r : ℝ} (hr : 0 < r) {ξ : Space n} (hξ : ξ ∈ Ω) :
    r • fderiv ℝ (fderiv ℝ φ) (r • ξ) = fderiv ℝ (fderiv ℝ φ) ξ := by
  have h1 : (fun x => fderiv ℝ φ (r • x)) =ᶠ[𝓝 ξ] fderiv ℝ φ := by
    filter_upwards [h.isOpen.mem_nhds hξ] with x hx
    exact h.fderiv_smul hr hx
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rwa [fderiv_comp_smul] at h2

theorem eventually_smul_mem {ξ : Space n} (hξ : ξ ∈ Ω) : ∀ᶠ s : ℝ in 𝓝 1, 0 < s ∧ s • ξ ∈ Ω := by
  filter_upwards [lt_mem_nhds one_pos] with s hs
  exact ⟨hs, h.cone s hs ξ hξ⟩

/-- Euler's relation. -/
theorem fderiv_self {ξ : Space n} (hξ : ξ ∈ Ω) : fderiv ℝ φ ξ ξ = φ ξ := by
  have h1 : HasDerivAt (fun s : ℝ => s • ξ) ξ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ
  have h2 : HasFDerivAt φ (fderiv ℝ φ ξ) ((1 : ℝ) • ξ) := by
    rw [one_smul]
    exact (h.differentiableAt hξ).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => φ (s • ξ)) (fderiv ℝ φ ξ ξ) 1 := h2.comp_hasDerivAt 1 h1
  have h4 : HasDerivAt (fun s : ℝ => s * φ ξ) (φ ξ) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (φ ξ)
  refine h3.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds one_pos] with s hs
  exact h.homogeneous s hs ξ hξ

/-- The ray lies in the kernel of the second derivative. -/
theorem fderiv_fderiv_self {ξ : Space n} (hξ : ξ ∈ Ω) : fderiv ℝ (fderiv ℝ φ) ξ ξ = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s • ξ) ξ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) ξ) ((1 : ℝ) • ξ) := by
    rw [one_smul]
    exact (h.differentiableAt_fderiv hξ).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ φ (s • ξ)) (fderiv ℝ (fderiv ℝ φ) ξ ξ) 1 :=
    h2.comp_hasDerivAt 1 h1
  refine h3.unique ((hasDerivAt_const (1 : ℝ) (fderiv ℝ φ ξ)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds one_pos] with s hs
  exact h.fderiv_smul hs hξ

theorem fderiv_fderiv_apply_self {ξ : Space n} (hξ : ξ ∈ Ω) (w : Space n) :
    fderiv ℝ (fderiv ℝ φ) ξ w ξ = 0 := by
  rw [((h.contDiffAt hξ).isSymmSndFDerivAt (by simp)) w ξ, h.fderiv_fderiv_self hξ]
  rfl

/-- Multiples of the ray do not change the second derivative. -/
theorem fderiv_fderiv_add_smul {ξ : Space n} (hξ : ξ ∈ Ω) (w : Space n) (s : ℝ) :
    fderiv ℝ (fderiv ℝ φ) ξ (w + s • ξ) (w + s • ξ) = fderiv ℝ (fderiv ℝ φ) ξ w w := by
  simp [h.fderiv_fderiv_self hξ, h.fderiv_fderiv_apply_self hξ]

end IsSmoothHomogeneous

/-! ### Extension of a function on directions -/

/-- The cone over the ball of radius `δ` about `e₀`. -/
def coneOver {n : ℕ} (e₀ : Space n) (δ : ℝ) : Set (Space n) :=
  {ξ | ξ ≠ 0 ∧ ‖ξ‖⁻¹ • ξ - e₀ ∈ Metric.ball (0 : Space n) δ}

/-- The homogeneous extension of degree one of `-ψ(· - e₀)`. -/
noncomputable def conePhase {n : ℕ} (e₀ : Space n) (ψ : Space n → ℝ) (ξ : Space n) : ℝ :=
  -(‖ξ‖ * ψ (‖ξ‖⁻¹ • ξ - e₀))

theorem contDiffAt_direction {n : ℕ} {ξ : Space n} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Space n => ‖x‖⁻¹ • x) ξ :=
  ((contDiffAt_norm ℝ hξ).inv (norm_ne_zero_iff.2 hξ)).smul contDiffAt_id

theorem direction_smul {n : ℕ} {r : ℝ} (hr : 0 < r) (ξ : Space n) :
    ‖r • ξ‖⁻¹ • r • ξ = ‖ξ‖⁻¹ • ξ := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hr.ne', one_mul]

theorem isOpen_coneOver {n : ℕ} (e₀ : Space n) (δ : ℝ) : IsOpen (coneOver e₀ δ) := by
  rw [isOpen_iff_mem_nhds]
  rintro ξ ⟨h0, h1⟩
  have hc : ContinuousAt (fun x : Space n => ‖x‖⁻¹ • x - e₀) ξ :=
    (contDiffAt_direction h0).continuousAt.sub continuousAt_const
  exact inter_mem (isOpen_ne.mem_nhds h0) (hc (Metric.isOpen_ball.mem_nhds h1))

theorem smul_mem_coneOver {n : ℕ} {e₀ : Space n} {δ r : ℝ} (hr : 0 < r) {ξ : Space n}
    (hξ : ξ ∈ coneOver e₀ δ) : r • ξ ∈ coneOver e₀ δ :=
  ⟨smul_ne_zero hr.ne' hξ.1, by rw [direction_smul hr]; exact hξ.2⟩

theorem conePhase_homogeneous {n : ℕ} {e₀ : Space n} {ψ : Space n → ℝ} {δ : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) :
    IsSmoothHomogeneous (conePhase e₀ ψ) (coneOver e₀ δ) where
  isOpen := isOpen_coneOver _ _
  zero_notMem := fun h => h.1 rfl
  cone := fun r hr ξ hξ => smul_mem_coneOver hr hξ
  smooth := by
    rintro ξ ⟨h0, h1⟩
    have h2 : ContDiffAt ℝ ∞ (fun x : Space n => ‖x‖⁻¹ • x - e₀) ξ :=
      (contDiffAt_direction h0).sub contDiffAt_const
    have h3 : ContDiffAt ℝ ∞ (fun x : Space n => ψ (‖x‖⁻¹ • x - e₀)) ξ :=
      ContDiffAt.comp ξ (g := ψ) (hψ.contDiffAt (Metric.isOpen_ball.mem_nhds h1)) h2
    exact (((contDiffAt_norm ℝ h0).mul h3).neg).contDiffWithinAt
  homogeneous := by
    intro r hr ξ _
    unfold conePhase
    rw [direction_smul hr, norm_smul, Real.norm_of_nonneg hr.le]
    ring

theorem IsSmoothHomogeneous.mono {n : ℕ} {φ : Space n → ℝ} {Ω Ω' : Set (Space n)}
    (h : IsSmoothHomogeneous φ Ω) (hΩ' : IsOpen Ω') (hc : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Ω', r • ξ ∈ Ω')
    (hs : Ω' ⊆ Ω) : IsSmoothHomogeneous φ Ω' :=
  ⟨hΩ', fun h0 => h.zero_notMem (hs h0), hc, h.smooth.mono hs,
    fun r hr ξ hξ => h.homogeneous r hr ξ (hs hξ)⟩

/-! ### Positivity of the transverse Hessian -/

/-- A bilinear form which is positive definite at a point stays positive definite nearby. -/
theorem eventually_form_pos {X : Type*} [TopologicalSpace X] {d : ℕ}
    {B : X → Space d →L[ℝ] Space d →L[ℝ] ℝ} {x₀ : X} (hB : ContinuousAt B x₀)
    (h : ∀ w : Space d, w ≠ 0 → 0 < B x₀ w w) :
    ∀ᶠ x in 𝓝 x₀, ∀ w : Space d, w ≠ 0 → 0 < B x w w := by
  have hK : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ Metric.sphere (0 : Space d) 1, 0 < B x w w := by
    refine (isCompact_sphere (0 : Space d) 1).eventually_forall_of_forall_eventually ?_
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have h1 : ContinuousAt (fun z : X × Space d => B z.1) (x₀, w) :=
      ContinuousAt.comp (g := B) hB continuousAt_fst
    have h2 : ContinuousAt (fun z : X × Space d => B z.1 z.2 z.2) (x₀, w) :=
      (h1.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact continuousAt_const.eventually_lt h2 (h w hw0)
  filter_upwards [hK] with v hv w hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := hv (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have h2 : 0 < ‖w‖⁻¹ := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2.le) h2.le

/-- If the second derivative of a homogeneous function is positive on `e₀^⊥` at the unit vector
`e₀`, then the function is a phase on a small cone about `e₀`. -/
theorem IsSmoothHomogeneous.exists_phase {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (h : IsSmoothHomogeneous φ Ω) {e₀ : Space n} (he₀ : ‖e₀‖ = 1) (hmem : e₀ ∈ Ω)
    (hpos : ∀ w : Space n, ⟪e₀, w⟫ = 0 → w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ φ) e₀ w w) :
    ∃ δ, 0 < δ ∧ coneOver e₀ δ ⊆ Ω ∧ IsHomogeneousPhase φ (coneOver e₀ δ) := by
  let B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun ξ =>
    fderiv ℝ (fderiv ℝ φ) ξ + (innerSL ℝ e₀).smulRight (innerSL ℝ e₀)
  have hBa : ∀ ξ w, B ξ w w = fderiv ℝ (fderiv ℝ φ) ξ w w + ⟪e₀, w⟫ * ⟪e₀, w⟫ := by
    intro ξ w
    simp [B]
  have hB : ContinuousAt B e₀ :=
    (((h.contDiffAt_fderiv hmem).fderiv_right (m := 0) (by simp)).continuousAt).add
      continuousAt_const
  have hB0 : ∀ w : Space n, w ≠ 0 → 0 < B e₀ w w := by
    intro w hw
    rw [hBa]
    by_cases h0 : ⟪e₀, w⟫ = 0
    · simpa [h0] using hpos w h0 hw
    · have h1 : 0 < ⟪e₀, w⟫ * ⟪e₀, w⟫ := mul_self_pos.2 h0
      have h2 : 0 ≤ fderiv ℝ (fderiv ℝ φ) e₀ w w := by
        rw [← h.fderiv_fderiv_add_smul hmem w (-⟪e₀, w⟫)]
        by_cases h3 : w + (-⟪e₀, w⟫) • e₀ = 0
        · rw [h3]
          simp
        · refine (hpos _ ?_ h3).le
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]
          ring
      linarith
  have hin : ∀ᶠ ξ in 𝓝 e₀, 0 < ⟪e₀, ξ⟫ := by
    have : ContinuousAt (fun ξ : Space n => ⟪e₀, ξ⟫) e₀ := by fun_prop
    exact continuousAt_const.eventually_lt this (by simp [he₀])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_form_pos hB hB0).and (hin.and (h.isOpen.eventually_mem hmem)))
  have hdir : ∀ ξ ∈ coneOver e₀ δ, ‖ξ‖⁻¹ • ξ ∈ Metric.ball e₀ δ := by
    intro ξ hξ
    have := hξ.2
    rwa [mem_ball_zero_iff, ← dist_eq_norm] at this
  have hself : ∀ ξ ∈ coneOver e₀ δ, 0 < ‖ξ‖ ∧ ‖ξ‖ • ‖ξ‖⁻¹ • ξ = ξ := by
    intro ξ hξ
    have h0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ.1
    exact ⟨h0, smul_inv_smul₀ h0.ne' ξ⟩
  have hsub : coneOver e₀ δ ⊆ Ω := by
    intro ξ hξ
    obtain ⟨h0, h1⟩ := hself ξ hξ
    rw [← h1]
    exact h.cone _ h0 _ (hball _ (hdir ξ hξ)).2.2
  have hs := h.mono (isOpen_coneOver e₀ δ) (fun r hr ξ hξ => smul_mem_coneOver hr hξ) hsub
  refine ⟨δ, hδ, hsub, ⟨hs.isOpen, hs.zero_notMem, hs.cone, hs.smooth, hs.homogeneous, ?_⟩⟩
  intro ξ hξ w hw hw0
  obtain ⟨h0, h1⟩ := hself ξ hξ
  obtain ⟨hBpos, hinn, heΩ⟩ := hball _ (hdir ξ hξ)
  set e : Space n := ‖ξ‖⁻¹ • ξ with he
  have hwe : ⟪e, w⟫ = 0 := by rw [he, real_inner_smul_left, hw, mul_zero]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 := h.fderiv_fderiv_smul h0 heΩ
  rw [h1] at h2
  have h3 : 0 < fderiv ℝ (fderiv ℝ φ) e w w := by
    let s : ℝ := -(⟪e₀, w⟫ / ⟪e₀, e⟫)
    have hs0 : ⟪e₀, w + s • e⟫ = 0 := by
      rw [inner_add_right, real_inner_smul_right]
      simp only [s]
      field_simp
      ring
    have hne : w + s • e ≠ 0 := by
      intro hz
      have : ⟪w, w + s • e⟫ = 0 := by rw [hz, inner_zero_right]
      rw [inner_add_right, real_inner_smul_right, real_inner_comm e w, hwe,
        mul_zero, add_zero, inner_self_eq_zero] at this
      exact hw0 this
    have := hBpos _ hne
    rwa [hBa, hs0, h.fderiv_fderiv_add_smul heΩ, mul_zero, add_zero] at this
  rw [← h2, smul_apply, smul_apply, smul_eq_mul] at h3
  exact pos_of_mul_pos_right h3 h0.le

end ReverseSquareKnapp
