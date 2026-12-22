-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.Extension

/-! # Gradient and Laplacian in three variables: product and chain rules -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- `f` is twice continuously differentiable at `z` with gradient `G` and Laplacian `L` there. -/
structure HasGradLap (f : Space 3 → ℝ) (z G : Space 3) (L : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 f z
  fderiv_eq : fderiv ℝ f z = innerSL ℝ G
  laplacian_eq : ∑ i, iteratedFDeriv ℝ 2 f z
    ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = L

/-- The second derivative as an iterated `fderiv`. -/
theorem iteratedFDeriv_two_pair (f : Space 3 → ℝ) (z v : Space 3) :
    iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fderiv ℝ f) z v v := by
  simp [iteratedFDeriv_two_apply]

theorem eventually_differentiableAt {f : Space 3 → ℝ} {z : Space 3} (hf : ContDiffAt ℝ 2 f z) :
    ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
  (hf.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)

theorem differentiableAt_fderiv_three {f : Space 3 → ℝ} {z : Space 3} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- The second derivative of a product. -/
theorem second_fderiv_mul {f g : Space 3 → ℝ} {z : Space 3} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) (v : Space 3) :
    fderiv ℝ (fderiv ℝ fun x => f x * g x) z v v =
      f z * fderiv ℝ (fderiv ℝ g) z v v + g z * fderiv ℝ (fderiv ℝ f) z v v +
        2 * (fderiv ℝ f z v * fderiv ℝ g z v) := by
  have h1 : (fderiv ℝ fun x => f x * g x) =ᶠ[𝓝 z]
      fun x => f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with x hx hy
    exact fderiv_fun_mul hx hy
  have df := hf.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  have d2f := differentiableAt_fderiv_three hf
  have d2g := differentiableAt_fderiv_three hg
  have h2 : HasFDerivAt (fun x => f x • fderiv ℝ g x + g x • fderiv ℝ f x) _ z :=
    (df.hasFDerivAt.smul d2g.hasFDerivAt).add (dg.hasFDerivAt.smul d2f.hasFDerivAt)
  rw [h1.fderiv_eq, h2.fderiv]
  simp
  ring

/-- The second derivative of a composition with a function of one variable. -/
theorem second_fderiv_comp {f : Space 3 → ℝ} {z : Space 3} {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    (hf : ContDiffAt ℝ 2 f z) (h1 : ∀ᶠ y in 𝓝 (f z), HasDerivAt φ (φ' y) y)
    (h2 : HasDerivAt φ' φ'' (f z)) (v : Space 3) :
    fderiv ℝ (fderiv ℝ fun x => φ (f x)) z v v =
      φ' (f z) * fderiv ℝ (fderiv ℝ f) z v v + φ'' * fderiv ℝ f z v ^ 2 := by
  have df := hf.differentiableAt (by norm_num)
  have d2f := differentiableAt_fderiv_three hf
  have h3 : (fderiv ℝ fun x => φ (f x)) =ᶠ[𝓝 z] fun x => φ' (f x) • fderiv ℝ f x := by
    filter_upwards [eventually_differentiableAt hf, df.continuousAt.eventually h1] with x hx hy
    exact (hy.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have h4 : HasFDerivAt (fun x => φ' (f x)) (φ'' • fderiv ℝ f z) z :=
    h2.comp_hasFDerivAt z df.hasFDerivAt
  rw [h3.fderiv_eq, fderiv_fun_smul h4.differentiableAt d2f, h4.fderiv]
  simp
  ring

theorem inner_eq_sum_three (G H : Space 3) :
    ⟪G, H⟫ = ∑ i, innerSL ℝ G (EuclideanSpace.single i 1) *
      innerSL ℝ H (EuclideanSpace.single i 1) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

namespace HasGradLap

variable {f g : Space 3 → ℝ} {z G H : Space 3} {L M : ℝ}

theorem congr_grad (hf : HasGradLap f z G L) (hG : G = H) (hL : L = M) : HasGradLap f z H M := by
  subst hG hL; exact hf

theorem const (c : ℝ) (z : Space 3) : HasGradLap (fun _ => c) z 0 0 where
  contDiffAt := contDiffAt_const
  fderiv_eq := by simp
  laplacian_eq := by simp [iteratedFDeriv_two_pair]

theorem mul (hf : HasGradLap f z G L) (hg : HasGradLap g z H M) :
    HasGradLap (fun x => f x * g x) z (f z • H + g z • G) (f z * M + g z * L + 2 * ⟪G, H⟫) where
  contDiffAt := hf.contDiffAt.mul hg.contDiffAt
  fderiv_eq := by
    rw [fderiv_fun_mul (hf.contDiffAt.differentiableAt (by norm_num))
      (hg.contDiffAt.differentiableAt (by norm_num)), hf.fderiv_eq, hg.fderiv_eq]
    simp
  laplacian_eq := by
    simp only [iteratedFDeriv_two_pair, second_fderiv_mul hf.contDiffAt hg.contDiffAt,
      Finset.sum_add_distrib, ← Finset.mul_sum, hf.fderiv_eq, hg.fderiv_eq]
    rw [← inner_eq_sum_three]
    simp only [← hf.laplacian_eq, ← hg.laplacian_eq, iteratedFDeriv_two_pair]

theorem add (hf : HasGradLap f z G L) (hg : HasGradLap g z H M) :
    HasGradLap (fun x => f x + g x) z (G + H) (L + M) where
  contDiffAt := hf.contDiffAt.add hg.contDiffAt
  fderiv_eq := by
    rw [fderiv_fun_add (hf.contDiffAt.differentiableAt (by norm_num))
      (hg.contDiffAt.differentiableAt (by norm_num)), hf.fderiv_eq, hg.fderiv_eq]
    simp
  laplacian_eq := by
    have h1 : (fderiv ℝ fun x => f x + g x) =ᶠ[𝓝 z] fun x => fderiv ℝ f x + fderiv ℝ g x := by
      filter_upwards [eventually_differentiableAt hf.contDiffAt,
        eventually_differentiableAt hg.contDiffAt] with x hx hy
      exact fderiv_fun_add hx hy
    simp only [iteratedFDeriv_two_pair, h1.fderiv_eq,
      fderiv_fun_add (differentiableAt_fderiv_three hf.contDiffAt)
        (differentiableAt_fderiv_three hg.contDiffAt), ← hf.laplacian_eq, ← hg.laplacian_eq]
    simp [Finset.sum_add_distrib]

theorem const_mul (c : ℝ) (hf : HasGradLap f z G L) :
    HasGradLap (fun x => c * f x) z (c • G) (c * L) :=
  ((const c z).mul hf).congr_grad (by simp) (by simp)

theorem comp {φ φ' : ℝ → ℝ} {φ'' : ℝ} (hf : HasGradLap f z G L) (h0 : ContDiffAt ℝ 2 φ (f z))
    (h1 : ∀ᶠ y in 𝓝 (f z), HasDerivAt φ (φ' y) y) (h2 : HasDerivAt φ' φ'' (f z)) :
    HasGradLap (fun x => φ (f x)) z (φ' (f z) • G) (φ' (f z) * L + φ'' * ‖G‖ ^ 2) where
  contDiffAt := h0.comp z hf.contDiffAt
  fderiv_eq := by
    have := (h1.self_of_nhds.comp_hasFDerivAt z
      (hf.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [hf.fderiv_eq] at this
    simpa [Function.comp_def] using this
  laplacian_eq := by
    simp only [iteratedFDeriv_two_pair, second_fderiv_comp hf.contDiffAt h1 h2,
      Finset.sum_add_distrib, ← Finset.mul_sum, hf.fderiv_eq]
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_three]
    simp only [← hf.laplacian_eq, iteratedFDeriv_two_pair, pow_two]

theorem congr (hf : HasGradLap f z G L) (h : g =ᶠ[𝓝 z] f) : HasGradLap g z G L where
  contDiffAt := hf.contDiffAt.congr_of_eventuallyEq h
  fderiv_eq := by rw [h.fderiv_eq, hf.fderiv_eq]
  laplacian_eq := by
    simp only [iteratedFDeriv_two_pair, h.fderiv.fderiv_eq, ← hf.laplacian_eq]

theorem coord (i : Fin 3) (z : Space 3) :
    HasGradLap (fun x => x i) z (EuclideanSpace.single i 1) 0 := by
  have h : (fun x : Space 3 => x i) = innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [h]
  refine ⟨(innerSL ℝ _).contDiff.contDiffAt, (innerSL ℝ _).fderiv, ?_⟩
  have h2 : fderiv ℝ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) : Space 3 → ℝ) =
      fun _ => innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext1 x; exact (innerSL ℝ _).fderiv
  simp only [iteratedFDeriv_two_pair]
  rw [h2]
  simp

theorem rpow (hf : HasGradLap f z G L) (hz : 0 < f z) (a : ℝ) :
    HasGradLap (fun x => f x ^ a) z ((a * f z ^ (a - 1)) • G)
      (a * f z ^ (a - 1) * L + a * ((a - 1) * f z ^ (a - 1 - 1)) * ‖G‖ ^ 2) :=
  hf.comp (φ := fun y => y ^ a) (φ' := fun y => a * y ^ (a - 1))
    (Real.contDiffAt_rpow_const (Or.inl hz.ne'))
    ((lt_mem_nhds hz).mono fun y hy => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy)))
    ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul a)

/-- The function `s² = |τ|²`. -/
theorem axisSq (z : Space 3) :
    HasGradLap (fun x => x 1 ^ 2 + x 2 ^ 2) z
      ((2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1)) 4 := by
  have h := ((coord 1 z).mul (coord 1 z)).add ((coord 2 z).mul (coord 2 z))
  simp only [← pow_two] at h
  refine h.congr_grad ?_ ?_
  · module
  · simp; norm_num

/-- The function `R² = |z|²`. -/
theorem normSq (z : Space 3) :
    HasGradLap (fun x => x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2)) z ((2 : ℝ) • z) 6 := by
  have h := ((coord 0 z).mul (coord 0 z)).add (axisSq z)
  simp only [← pow_two] at h
  refine h.congr_grad ?_ ?_
  · ext i; fin_cases i <;> (simp; try ring)
  · simp; norm_num

end HasGradLap

theorem norm_sq_axisGrad (z : Space 3) :
    ‖(2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1 : Space 3)‖ ^ 2 =
      4 * (z 1 ^ 2 + z 2 ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three]; ring

theorem norm_axisGrad (z : Space 3) :
    ‖(2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1 : Space 3)‖ =
      2 * √(z 1 ^ 2 + z 2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_axisGrad, Real.sqrt_mul (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem norm_sq_three (z : Space 3) : ‖z‖ ^ 2 = z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring

theorem inner_axisGrad_normGrad (z : Space 3) :
    ⟪(2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1 : Space 3),
      (2 : ℝ) • z⟫ = 4 * (z 1 ^ 2 + z 2 ^ 2) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem rpow_sub_one_mul_base {u : ℝ} (hu : 0 < u) (a : ℝ) : u ^ (a - 1) * u = u ^ a := by
  rw [Real.rpow_sub_one hu.ne']; field_simp

/-- Powers of `s²`, away from the axis. -/
theorem HasGradLap.axisRpow {z : Space 3} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) (a : ℝ) :
    HasGradLap (fun x => (x 1 ^ 2 + x 2 ^ 2) ^ a) z
      ((a * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) •
        ((2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1)))
      (4 * a ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) := by
  refine ((axisSq z).rpow hz a).congr_grad rfl ?_
  rw [norm_sq_axisGrad]
  linear_combination 4 * a * (a - 1) * rpow_sub_one_mul_base hz (a - 1)

/-- Powers of `R²`, away from the origin. -/
theorem HasGradLap.normRpow {z : Space 3} (hz : 0 < z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) (c : ℝ) :
    HasGradLap (fun x => (x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2)) ^ c) z
      ((c * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (c - 1)) • ((2 : ℝ) • z))
      (2 * c * (2 * c + 1) * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (c - 1)) := by
  refine ((normSq z).rpow hz c).congr_grad rfl ?_
  rw [norm_smul, mul_pow, norm_sq_three, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linear_combination 4 * c * (c - 1) * rpow_sub_one_mul_base hz (c - 1)

/-- Superlevel sets are compact if they lie in a compact set on which the function is continuous. -/
theorem isCompact_superlevel {O C : Set (Space 3)} {g : Space 3 → ℝ} {ε : ℝ} (hC : IsCompact C)
    (hg : ContinuousOn g C) (h1 : ∀ z ∈ O, ε ≤ g z → z ∈ C) (h2 : ∀ z ∈ C, ε ≤ g z → z ∈ O) :
    IsCompact {z | z ∈ O ∧ ε ≤ g z} := by
  have h : {z | z ∈ O ∧ ε ≤ g z} = C ∩ g ⁻¹' Ici ε := by
    ext z
    exact ⟨fun h => ⟨h1 z h.1 h.2, h.2⟩, fun h => ⟨h2 z h.1 h.2, h.2⟩⟩
  rw [h]
  exact hC.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hC.isClosed isClosed_Ici)
    inter_subset_left

theorem continuous_axis : Continuous fun z : Space 3 => √(z 1 ^ 2 + z 2 ^ 2) := by fun_prop

/-- The set `{r ≤ s, ‖z‖ ≤ t}` is compact. -/
theorem isCompact_shell (r t : ℝ) :
    IsCompact {z : Space 3 | r ≤ √(z 1 ^ 2 + z 2 ^ 2) ∧ ‖z‖ ≤ t} := by
  refine (isCompact_closedBall (0 : Space 3) t).of_isClosed_subset ?_
    fun z hz => by simpa using hz.2
  exact (isClosed_le continuous_const continuous_axis).inter
    (isClosed_le continuous_norm continuous_const)

/-- The set `{r ≤ s ≤ t, |T| ≤ m}` is compact. -/
theorem isCompact_band (r t m : ℝ) : IsCompact {z : Space 3 | |z 0| ≤ m ∧
    r ≤ √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) ≤ t} := by
  refine (isCompact_shell r (|m| + |t|)).of_isClosed_subset ?_ fun z hz => ⟨hz.2.1, ?_⟩
  · have h0 : Continuous fun z : Space 3 => |z 0| := by fun_prop
    exact (isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const continuous_axis).inter
        (isClosed_le continuous_axis continuous_const))
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_sq_three]
    have h1 : |z 0| ≤ |m| := hz.1.trans (le_abs_self m)
    have h2 : √(z 1 ^ 2 + z 2 ^ 2) ≤ |t| := hz.2.2.trans (le_abs_self t)
    have h3 := Real.sq_sqrt (by positivity : 0 ≤ z 1 ^ 2 + z 2 ^ 2)
    have h4 := sq_abs (z 0)
    have h5 := Real.sqrt_nonneg (z 1 ^ 2 + z 2 ^ 2)
    nlinarith [abs_nonneg (z 0), abs_nonneg m, abs_nonneg t]

end ReverseSquareKnapp
