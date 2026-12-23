-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # The rescaled phases are elliptic, uniformly -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ} {ψ : Space d → ℝ}

theorem natCast_le_smooth (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

theorem norm_le_sqrt_of_mem_cube {v : Space d}
    (hv : v ∈ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2) : ‖v‖ ≤ √d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨h1, h2⟩ := hv i
        simp only at h1 h2
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
    _ = d := by simp

theorem hasFDerivAt_affine_arg (z : Space d) (R : ℝ) (v : Space d) :
    HasFDerivAt (fun v : Space d => z + R • v) (R • ContinuousLinearMap.id ℝ (Space d)) v :=
  ((hasFDerivAt_id v).const_smul R).const_add z

theorem hasFDerivAt_rescaledPhase_of_differentiableAt {z : Space d} {R : ℝ} (hR : R ≠ 0)
    {v : Space d} (h : DifferentiableAt ℝ ψ (z + R • v)) :
    HasFDerivAt (rescaledPhase ψ z R) (R⁻¹ • (fderiv ℝ ψ (z + R • v) - fderiv ℝ ψ z)) v := by
  have h1 := h.hasFDerivAt.comp v (hasFDerivAt_affine_arg z R v)
  have h2 := (((h1.sub_const (ψ z)).sub ((fderiv ℝ ψ z).hasFDerivAt.const_mul R)).const_mul
    (R⁻¹ ^ 2))
  refine h2.congr_fderiv ?_
  ext w
  simp
  field_simp

theorem fderiv_rescaledPhase {z : Space d} {R : ℝ} (hR : R ≠ 0) {v : Space d}
    (h : DifferentiableAt ℝ ψ (z + R • v)) :
    fderiv ℝ (rescaledPhase ψ z R) v = R⁻¹ • (fderiv ℝ ψ (z + R • v) - fderiv ℝ ψ z) :=
  (hasFDerivAt_rescaledPhase_of_differentiableAt hR h).fderiv

theorem rescaledPhase_zero (z : Space d) (R : ℝ) : rescaledPhase ψ z R 0 = 0 := by
  simp [rescaledPhase]

theorem contDiffAt_rescaledPhase {z : Space d} {R : ℝ} {v : Space d} {n : ℕ∞ω}
    (h : ContDiffAt ℝ n ψ (z + R • v)) : ContDiffAt ℝ n (rescaledPhase ψ z R) v := by
  have h1 : ContDiffAt ℝ n (fun v : Space d => ψ (z + R • v)) v :=
    h.comp v (contDiffAt_const.add (contDiffAt_id.const_smul R))
  exact contDiffAt_const.mul ((h1.sub contDiffAt_const).sub
    (contDiffAt_const.mul (fderiv ℝ ψ z).contDiff.contDiffAt))

/-- Iterated derivatives of a composition with a dilation, without smoothness assumptions. -/
theorem iteratedFDeriv_comp_affine (z : Space d) {R : ℝ} (hR : R ≠ 0) (k : ℕ) (v : Space d) :
    iteratedFDeriv ℝ k (fun v : Space d => ψ (z + R • v)) v =
      R ^ k • iteratedFDeriv ℝ k ψ (z + R • v) := by
  let g : Space d ≃L[ℝ] Space d := ContinuousLinearEquiv.smulLeft (Units.mk0 R hR)
  have hg : ∀ v, g v = R • v := fun v => rfl
  have h := g.iteratedFDerivWithin_comp_right (fun u => ψ (z + u)) uniqueDiffOn_univ
    (x := v) (mem_univ _) k
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have h2 : (fun v : Space d => ψ (z + R • v)) = (fun u => ψ (z + u)) ∘ g := by
    ext v; simp [hg]
  rw [h2, h, hg, iteratedFDeriv_comp_add_left]
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.smul_apply, ContinuousLinearEquiv.coe_coe, hg]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

theorem iteratedFDeriv_affine_eq_zero (c : ℝ) (L : Space d →L[ℝ] ℝ) (j : ℕ) (v : Space d) :
    iteratedFDeriv ℝ (j + 2) (fun v => c + L v) v = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ (fun v => c + L v) = fun _ => L := by
    ext1 v
    exact (L.hasFDerivAt.const_add c).fderiv
  rw [this, iteratedFDeriv_succ_const]
  simp

theorem iteratedFDeriv_rescaledPhase {z : Space d} {R : ℝ} (hR : R ≠ 0) {v : Space d}
    (h : ContDiffAt ℝ ∞ ψ (z + R • v)) (j : ℕ) :
    iteratedFDeriv ℝ (j + 2) (rescaledPhase ψ z R) v =
      R ^ j • iteratedFDeriv ℝ (j + 2) ψ (z + R • v) := by
  have h1 : ContDiffAt ℝ ∞ (fun v : Space d => ψ (z + R • v)) v :=
    h.comp v (contDiffAt_const.add (contDiffAt_id.const_smul R))
  have e : rescaledPhase ψ z R = fun v => (R⁻¹ ^ 2) • ψ (z + R • v) -
      ((R⁻¹ ^ 2 * ψ z) + ((R⁻¹ ^ 2 * R) • fderiv ℝ ψ z) v) := by
    ext v
    simp [rescaledPhase]
    ring
  have hle := natCast_le_smooth (j + 2)
  rw [e, fun_iteratedFDeriv_sub_apply ((h1.const_smul (R⁻¹ ^ 2)).of_le hle)
    ((contDiff_const.add (ContinuousLinearMap.contDiff _)).contDiffAt),
    iteratedFDeriv_affine_eq_zero, sub_zero, iteratedFDeriv_const_smul_apply' (h1.of_le hle),
    iteratedFDeriv_comp_affine z hR, smul_smul]
  congr 1
  field_simp
  ring

/-- Rescaling in two steps. -/
theorem rescaledPhase_rescaledPhase {z : Space d} {l r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0)
    (h : DifferentiableAt ℝ ψ (l • z)) :
    rescaledPhase (rescaledPhase ψ 0 l) z r = rescaledPhase ψ (l • z) (l * r) := by
  ext v
  have h' : DifferentiableAt ℝ ψ (0 + l • z) := by simpa using h
  rw [rescaledPhase, fderiv_rescaledPhase hl h']
  simp only [rescaledPhase, zero_add, smul_add, smul_smul, map_add, map_smul, smul_eq_mul,
    _root_.smul_apply, _root_.sub_apply]
  field_simp
  ring

/-- A symmetric bilinear form that is the squared norm on the diagonal is the inner product. -/
theorem norm_hessian_le_one (h : ContDiffAt ℝ ∞ ψ 0)
    (hnorm : ∀ w : Space d, iteratedFDeriv ℝ 2 ψ 0 ![w, w] = ‖w‖ ^ 2) :
    ‖iteratedFDeriv ℝ 2 ψ 0‖ ≤ 1 := by
  have hsymm : IsSymmSndFDerivAt ℝ ψ 0 := h.isSymmSndFDerivAt (by simp)
  have hB : ∀ w, fderiv ℝ (fderiv ℝ ψ) 0 w w = ‖w‖ ^ 2 := fun w => by
    rw [← hnorm w, iteratedFDeriv_two_apply]; rfl
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, one_mul]
  have key : fderiv ℝ (fderiv ℝ ψ) 0 (m 0) (m 1) = ⟪m 0, m 1⟫ := by
    have h1 := hB (m 0 + m 1)
    have h2 := hsymm (m 0) (m 1)
    rw [norm_add_sq_real] at h1
    simp only [map_add, _root_.add_apply, hB] at h1
    linarith
  rw [key]
  exact abs_real_inner_le_norm _ _

theorem exists_derivative_bound {δ : ℝ} (hψ : IsConvexPhase ψ δ) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ k ≤ N, ∀ v ∈ Metric.closedBall (0 : Space d) (δ / 2),
      ‖iteratedFDeriv ℝ k ψ v‖ ≤ M := by
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ v ∈ Metric.closedBall (0 : Space d) (δ / 2),
      ‖iteratedFDeriv ℝ k ψ v‖ ≤ M := by
    intro k
    refine (isCompact_closedBall _ _).exists_bound_of_continuousOn fun v hv => ?_
    have hv' : v ∈ Metric.ball (0 : Space d) δ :=
      Metric.closedBall_subset_ball (by linarith [hψ.pos]) hv
    exact ((hψ.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hv')).continuousAt_iteratedFDeriv
      (natCast_le_smooth k)).continuousWithinAt
  choose M hM using hb
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), |M k|, by positivity, fun k hk v hv => ?_⟩
  calc ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k := hM k v hv
    _ ≤ |M k| := le_abs_self _
    _ ≤ ∑ k ∈ Finset.range (N + 1), |M k| :=
        Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
    _ ≤ _ := by linarith

theorem lower_derivative_bounds {Φ : Space d → ℝ}
    (hsm : ∀ v : Space d, ‖v‖ ≤ √d → ContDiffAt ℝ ∞ Φ v) (h0 : Φ 0 = 0) (h1 : fderiv ℝ Φ 0 = 0)
    (hD2 : ∀ v : Space d, ‖v‖ ≤ √d → ‖iteratedFDeriv ℝ 2 Φ v‖ ≤ 2) :
    (∀ v : Space d, ‖v‖ ≤ √d → ‖fderiv ℝ Φ v‖ ≤ 2 * √d) ∧
      ∀ v : Space d, ‖v‖ ≤ √d → ‖Φ v‖ ≤ 2 * √d * √d := by
  have hconv : Convex ℝ (Metric.closedBall (0 : Space d) √d) := convex_closedBall _ _
  have hD1 : ∀ v : Space d, ‖v‖ ≤ √d → ‖fderiv ℝ Φ v‖ ≤ 2 * √d := by
    intro v hv
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ Φ) (C := 2) (x := 0) (y := v)
      (fun u hu => ((hsm u (by simpa using hu)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by simp))
      (fun u hu => by
        have := hD2 u (by simpa using hu)
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this)
      (by simp) (by simpa using hv)
    rw [h1, sub_zero, sub_zero] at this
    exact this.trans (by gcongr)
  refine ⟨hD1, fun v hv => ?_⟩
  have := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := Φ) (C := 2 * √d) (x := 0) (y := v)
    (fun u hu => (hsm u (by simpa using hu)).differentiableAt (by simp))
    (fun u hu => hD1 u (by simpa using hu)) (by simp) (by simpa using hv)
  rw [h0, sub_zero, sub_zero] at this
  exact this.trans (by gcongr)

theorem hessian_bounds {B B₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space d) ℝ}
    (hB₀ : ∀ w : Space d, B₀ ![w, w] = ‖w‖ ^ 2) {ε : ℝ} (h : ‖B - B₀‖ ≤ ε) (w : Space d) :
    (1 - ε) * ‖w‖ ^ 2 ≤ B ![w, w] ∧ B ![w, w] ≤ (1 + ε) * ‖w‖ ^ 2 := by
  have h2 := (B - B₀).le_opNorm ![w, w]
  rw [_root_.sub_apply, hB₀, Fin.prod_univ_two, Real.norm_eq_abs] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have h3 : |B ![w, w] - ‖w‖ ^ 2| ≤ ε * ‖w‖ ^ 2 := by
    refine h2.trans ?_
    rw [← sq]
    gcongr
  rw [abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

theorem exists_smooth_nhds {δ δ' : ℝ} (hψ : IsConvexPhase ψ δ) (hδ : δ' < δ) {z : Space d} {R : ℝ}
    (h : ∀ v : Space d, ‖v‖ ≤ √d → z + R • v ∈ Metric.closedBall (0 : Space d) δ') :
    ∃ V : Set (Space d), IsOpen V ∧ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 ⊆ V ∧
      ContDiffOn ℝ ∞ (rescaledPhase ψ z R) V := by
  have hc : Continuous fun v : Space d => z + R • v := by fun_prop
  refine ⟨{v | z + R • v ∈ Metric.ball (0 : Space d) δ}, Metric.isOpen_ball.preimage hc, ?_, ?_⟩
  · intro v hv
    have h1 := h v (norm_le_sqrt_of_mem_cube hv)
    have h2 : z + R • v ∈ Metric.ball (0 : Space d) δ := Metric.closedBall_subset_ball hδ h1
    exact h2
  · intro v hv
    have hv' : z + R • v ∈ Metric.ball (0 : Space d) δ := hv
    have h1 : ContDiffAt ℝ ∞ ψ (z + R • v) :=
      hψ.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hv')
    exact (contDiffAt_rescaledPhase h1).contDiffWithinAt

theorem bound_of_cases {Φ : Space d → ℝ} {N : ℕ}
    (hD0 : ∀ v : Space d, ‖v‖ ≤ √d → ‖Φ v‖ ≤ 2 * √d * √d)
    (hD1 : ∀ v : Space d, ‖v‖ ≤ √d → ‖fderiv ℝ Φ v‖ ≤ 2 * √d)
    (hD2 : ∀ v : Space d, ‖v‖ ≤ √d → ‖iteratedFDeriv ℝ 2 Φ v‖ ≤ 2)
    (hD3 : ∀ v : Space d, ‖v‖ ≤ √d → ∀ j, j + 3 ≤ N → ‖iteratedFDeriv ℝ (j + 3) Φ v‖ ≤ 1) :
    ∀ k ≤ N, ∀ v ∈ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2,
      ‖iteratedFDeriv ℝ k Φ v‖ ≤ 2 * (√d + 1) ^ 2 := by
  intro k hk v hv
  have hv' := norm_le_sqrt_of_mem_cube hv
  have hsq : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  rcases k with _ | _ | _ | j
  · rw [norm_iteratedFDeriv_zero]
    exact (hD0 v hv').trans (by nlinarith)
  · rw [zero_add, norm_iteratedFDeriv_one]
    exact (hD1 v hv').trans (by nlinarith)
  · exact (hD2 v hv').trans (by nlinarith)
  · exact (hD3 v hv' j hk).trans (by nlinarith)

/-- The rescaled phases at small scales near the origin are elliptic, with a bound `A` that depends
only on the dimension. -/
theorem exists_isEllipticPhase {δ : ℝ} (hψ : IsConvexPhase ψ δ)
    (hnorm : ∀ w : Space d, iteratedFDeriv ℝ 2 ψ 0 ![w, w] = ‖w‖ ^ 2) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (z : Space d) (R : ℝ), ‖z‖ ≤ ρ → 0 < R → R ≤ ρ →
      IsEllipticPhase (2 * (√d + 1) ^ 2) N ε (rescaledPhase ψ z R) := by
  have hδ := hψ.pos
  have hsq : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hcd : ∀ v ∈ Metric.ball (0 : Space d) δ, ContDiffAt ℝ ∞ ψ v := fun v hv =>
    hψ.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
  have h0 : ContDiffAt ℝ ∞ ψ 0 := hcd 0 (Metric.mem_ball_self hδ)
  have hcont : ContinuousAt (iteratedFDeriv ℝ 2 ψ) 0 :=
    h0.continuousAt_iteratedFDeriv (natCast_le_smooth 2)
  obtain ⟨ρ₁, hρ₁, hclose⟩ := Metric.continuousAt_iff.1 hcont (min ε 1) (by positivity)
  obtain ⟨M, hM, hbound⟩ := exists_derivative_bound hψ N
  set K : ℝ := √d + 1 with hK
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  set ρ₂ : ℝ := min (min (ρ₁ / 2) (δ / 2)) 1 with hρ₂
  have hρ₂0 : 0 < ρ₂ := by positivity
  refine ⟨min (ρ₂ / K) (1 / M), by positivity, fun z R hz hR hRρ => ?_⟩
  have hR0 : R ≠ 0 := hR.ne'
  have hRK : R ≤ ρ₂ / K := hRρ.trans (min_le_left _ _)
  have hzK : ‖z‖ ≤ ρ₂ / K := hz.trans (min_le_left _ _)
  have hRM : R * M ≤ 1 := by
    have := hRρ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hM] at this
  have hR1 : R ≤ 1 := hRK.trans ((div_le_self hρ₂0.le hK1).trans (min_le_right _ _))
  -- all points stay near the origin
  have hpt : ∀ v : Space d, ‖v‖ ≤ √d → ‖z + R • v‖ ≤ ρ₂ := by
    intro v hv
    calc ‖z + R • v‖ ≤ ‖z‖ + R * ‖v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hR.le]
      _ ≤ ρ₂ / K + ρ₂ / K * √d := by gcongr
      _ = ρ₂ := by rw [hK]; field_simp; ring
  have hptδ : ∀ v : Space d, ‖v‖ ≤ √d → z + R • v ∈ Metric.closedBall (0 : Space d) (δ / 2) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    exact (hpt v hv).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hptb : ∀ v : Space d, ‖v‖ ≤ √d → ContDiffAt ℝ ∞ ψ (z + R • v) := fun v hv =>
    hcd _ (Metric.closedBall_subset_ball (by linarith) (hptδ v hv))
  have hhess : ∀ v : Space d, ‖v‖ ≤ √d →
      ‖iteratedFDeriv ℝ 2 (rescaledPhase ψ z R) v - iteratedFDeriv ℝ 2 ψ 0‖ ≤ min ε 1 := by
    intro v hv
    rw [iteratedFDeriv_rescaledPhase hR0 (hptb v hv) 0, pow_zero, one_smul, ← dist_eq_norm]
    refine (hclose ?_).le
    rw [dist_zero_right]
    refine (hpt v hv).trans_lt ?_
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hD2 : ∀ v : Space d, ‖v‖ ≤ √d → ‖iteratedFDeriv ℝ 2 (rescaledPhase ψ z R) v‖ ≤ 2 := by
    intro v hv
    calc ‖iteratedFDeriv ℝ 2 (rescaledPhase ψ z R) v‖
        = ‖(iteratedFDeriv ℝ 2 (rescaledPhase ψ z R) v - iteratedFDeriv ℝ 2 ψ 0) +
            iteratedFDeriv ℝ 2 ψ 0‖ := by rw [sub_add_cancel]
      _ ≤ min ε 1 + 1 := (norm_add_le _ _).trans
          (add_le_add (hhess v hv) (norm_hessian_le_one h0 hnorm))
      _ ≤ 2 := by linarith [min_le_right ε 1]
  have hsm : ∀ v : Space d, ‖v‖ ≤ √d → ContDiffAt ℝ ∞ (rescaledPhase ψ z R) v := fun v hv =>
    contDiffAt_rescaledPhase (hptb v hv)
  have hzero : fderiv ℝ (rescaledPhase ψ z R) 0 = 0 := by
    have hz0 : DifferentiableAt ℝ ψ (z + R • 0) :=
      (hptb 0 (by simp)).differentiableAt (by simp)
    rw [fderiv_rescaledPhase hR0 hz0]
    simp
  obtain ⟨hD1, hD0⟩ := lower_derivative_bounds hsm (rescaledPhase_zero z R) hzero hD2
  have hD3 : ∀ v : Space d, ‖v‖ ≤ √d → ∀ j, j + 3 ≤ N →
      ‖iteratedFDeriv ℝ (j + 3) (rescaledPhase ψ z R) v‖ ≤ 1 := by
    intro v hv j hj
    rw [iteratedFDeriv_rescaledPhase hR0 (hptb v hv) (j + 1), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ hRM
    exact mul_le_mul (pow_le_of_le_one hR.le hR1 (by simp)) (hbound _ hj _ (hptδ v hv))
      (norm_nonneg _) hR.le
  refine ⟨?_, bound_of_cases hD0 hD1 hD2 hD3, rescaledPhase_zero z R, hzero, ?_⟩
  · exact exists_smooth_nhds hψ (by linarith) hptδ
  · intro v hv w
    exact hessian_bounds hnorm
      ((hhess v (norm_le_sqrt_of_mem_cube hv)).trans (min_le_left _ _)) w

end ReverseSquareKnapp
