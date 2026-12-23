-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic
public import ReverseSquareKnapp.Square.SectorFromFree.Kernel
public import ReverseSquareKnapp.Square.SectorFromFree.Packing
public import ReverseSquareKnapp.Square.SectorFromFree.Propagator
public import ReverseSquareKnapp.Square.SectorFromFree.Slices

/-! # Space-time sectors from free waves

A function with Fourier support in a sector is an average over `|u| ≤ 1` of the free waves at time
`u` of its own time slices, up to a small remainder. The average is estimated by the free wave
estimate at each time slice, and the remainder by the triangle inequality over the caps. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

theorem eLpNorm_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*}
    [NormedAddCommGroup F] {f : α → F} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le]

theorem continuous_squareFunction_of_forall {α : Type*} [TopologicalSpace α] {m : ℕ}
    {f : Fin m → α → ℂ} (hf : ∀ j, Continuous (f j)) : Continuous (squareFunction f) := by
  unfold squareFunction
  fun_prop

theorem enorm_le_enorm_squareFunction {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (j : Fin m) (x : α) :
    ‖f j x‖ₑ ≤ ‖squareFunction f x‖ₑ := by
  rw [enorm_le_iff_norm_le]
  unfold squareFunction
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖f i x‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j)

/-- The size of the remainder kernel against the polynomial bound of the propagator. -/
theorem lintegral_remainder_le (n : ℕ) {C h : ℝ} (hC : 0 ≤ C) (h0 : 0 < h) (h1 : h < 1)
    {b : ℝ → ℂ} (hb : ∀ u, ‖b u‖ ≤ C * h ^ (2 * n + 1) * ((1 + |u|) ^ (n + 3))⁻¹) :
    ∫⁻ u, ‖b u‖ₑ * ENNReal.ofReal ((1 + |u| / h) ^ (n + 1))
      ≤ ENNReal.ofReal (C * h ^ n) * ∫⁻ u : ℝ, ENNReal.ofReal ((1 + ‖u‖) ^ (-(2 : ℝ))) := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun u => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 1 + |u| / h ≤ (1 + |u|) / h := by
    rw [add_div]
    gcongr
    rw [le_div_iff₀ h0]; linarith
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two]
  calc ‖b u‖ * (1 + |u| / h) ^ (n + 1)
      ≤ (C * h ^ (2 * n + 1) * ((1 + |u|) ^ (n + 3))⁻¹) * ((1 + |u|) / h) ^ (n + 1) := by
        gcongr
        exact hb u
    _ = _ := by
        rw [div_pow]
        have h3 : (1 + |u|) ≠ 0 := by positivity
        field_simp
        ring

theorem sectorEstimate_of_free {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ K' : Set (Space n), IsAngularPatch K' Ω → ∀ γ : ℝ, 0 < γ → FreeEstimate φ K' r γ)
    {γ : ℝ} (hγ : 0 < γ) : SectorEstimate φ K r γ := by
  intro c c₁ C₁ C₀ hc hc₁
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hγ2 : 0 < γ / 2 := by positivity
  obtain ⟨A, hA⟩ := h K hK (γ / 2) hγ2 c c₁ C₁ C₀ hc hc₁
  obtain ⟨Ck, hCk0, hker⟩ := exists_reproducing_kernel C₀ (n + 3) (2 * n + 1) hγ2
  obtain ⟨p, hpc, hpφ, Cp, hprop⟩ := exists_propagator_bound (C₁ := C₁) hφ hK hc₁
  obtain ⟨Cm, hCm0, hcard⟩ := exists_card_mul_pow_le hK.unit hc
  set J : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal ((1 + ‖u‖) ^ (-(2 : ℝ))) with hJ
  have hJt : J ≠ ⊤ := (finite_integral_one_add_norm (E := ℝ) (r := 2) (by simp)).ne
  refine ⟨2 * Ck.toNNReal * A + (Cp + 1) * (Cm * Ck).toNNReal * J.toNNReal,
    fun h h0 h1 m θ g hθ hg => ?_⟩
  obtain ⟨a, b, ham, hbm, hai, hbi, ha, has, hb, hab⟩ := hker h h0 h1
  -- the measurable phase
  set q : Space n → ℝ := fun η => h⁻¹ * p (h • (2 * Real.pi) • η) with hq
  have hqm : Measurable q := by
    have : Continuous q := by fun_prop
    exact this.measurable
  have hqφ : ∀ j η, (2 * Real.pi) • η ∈ spatialCap K h c₁ C₁ (C₀ * √h) (θ j) →
      q η = φ ((2 * Real.pi) • η) := by
    intro j η hη
    have hmem := smul_mem_unitPatch h0 hη
    have hΩ : (2 * Real.pi) • η ∈ Ω := by
      have := hφ.cone h⁻¹ (inv_pos.2 h0) _ (unitPatch_subset hφ hK hc₁ hmem)
      rwa [smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at this
    rw [hq]
    simp only
    rw [hpφ _ hmem, hφ.homogeneous h h0 _ hΩ, inv_mul_cancel_left₀ h0.ne']
  -- the free waves of the slices
  set W : Fin m → Space n × ℝ × ℝ → ℂ := fun j p => freeWave φ p.2.1 (sliceX (g j) p.2.2) p.1
    with hW
  have hWm : ∀ j, Measurable (W j) := fun j => measurable_freeWave_sliceX (hg j) hqm (hqφ j)
  have hrep : ∀ j x t, g j (WithLp.toLp 2 (x, t)) = ∫ u, (a u + b u) * W j (x, u, t - u) :=
    fun j x t => (reproducing_formula (hg j) hqm (hqφ j) (hai.add hbi) hab x t).symm
  have hWi : ∀ j x t, Integrable fun u => (a u + b u) * W j (x, u, t - u) := fun j x t =>
    integrable_mul_freeWave_sliceX (hg j) hqm (hqφ j) (hai.add hbi) x t
  set S : WithLp 2 (Space n × ℝ) → ℝ := squareFunction fun j => ⇑(g j) with hS
  have hSc : Continuous S := continuous_squareFunction_of_forall fun j => (g j).continuous
  have hSm : Measurable fun z : Space n × ℝ => ‖S (WithLp.toLp 2 z)‖ₑ ^ r :=
    ((hSc.comp (WithLp.prod_continuous_toLp 2 _ _)).measurable.enorm).pow_const r
  set NS : ℝ≥0∞ := ∫⁻ z, ‖S z‖ₑ ^ r with hNS
  -- the main term and the remainder
  set Ma : ℝ≥0∞ := ENNReal.ofReal (Ck * h ^ (-(γ / 2))) with hMa
  set T₁ : Space n × ℝ → ℝ≥0∞ := fun z =>
    ∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun _ => Ma) u * ‖∑ j, W j (z.1, u, z.2 - u)‖ₑ with hT₁
  set T₂ : Fin m → Space n × ℝ → ℝ≥0∞ := fun j z =>
    ∫⁻ u, ‖b u‖ₑ * ‖W j (z.1, u, z.2 - u)‖ₑ with hT₂
  have hΦ1 : Measurable fun p : Space n × ℝ × ℝ => ‖∑ j, W j p‖ₑ :=
    (Finset.measurable_fun_sum _ fun j _ => hWm j).enorm
  have hind : Measurable ((Icc (-1 : ℝ) 1).indicator fun _ => Ma) :=
    measurable_const.indicator measurableSet_Icc
  have hT₁m : Measurable T₁ := Measurable.lintegral_prod_right'
    (f := fun p : (Space n × ℝ) × ℝ => (Icc (-1 : ℝ) 1).indicator (fun _ => Ma) p.2 *
      ‖∑ j, W j (p.1.1, p.2, p.1.2 - p.2)‖ₑ)
    ((hind.comp measurable_snd).mul (hΦ1.comp (by fun_prop)))
  have hT₂m : ∀ j, Measurable (T₂ j) := fun j => Measurable.lintegral_prod_right'
    (f := fun p : (Space n × ℝ) × ℝ => ‖b p.2‖ₑ * ‖W j (p.1.1, p.2, p.1.2 - p.2)‖ₑ)
    ((hbm.comp measurable_snd).enorm.mul ((hWm j).enorm.comp (by fun_prop)))
  have hpt : ∀ z : Space n × ℝ, ‖∑ j, g j (WithLp.toLp 2 z)‖ₑ ≤ T₁ z + ∑ j, T₂ j z := by
    rintro ⟨x, t⟩
    simp_rw [hrep]
    rw [← integral_finsetSum _ fun j _ => hWi j x t]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h3 : ∀ u, ‖∑ j, (a u + b u) * W j (x, u, t - u)‖ₑ
        ≤ (Icc (-1 : ℝ) 1).indicator (fun _ => Ma) u * ‖∑ j, W j (x, u, t - u)‖ₑ
          + ∑ j, ‖b u‖ₑ * ‖W j (x, u, t - u)‖ₑ := by
      intro u
      have h4 : ‖a u‖ₑ ≤ (Icc (-1 : ℝ) 1).indicator (fun _ => Ma) u := by
        by_cases hu : u ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem hu, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (ha u)
        · simp [has u hu]
      rw [← Finset.mul_sum, add_mul]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [enorm_mul]
        gcongr
      · rw [Finset.mul_sum]
        refine (enorm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [enorm_mul]
    refine (lintegral_mono h3).trans (le_of_eq ?_)
    rw [lintegral_add_left, lintegral_finsetSum]
    · intro j _
      exact hbm.enorm.mul ((hWm j).enorm.comp (by fun_prop))
    · exact hind.mul (hΦ1.comp (by fun_prop))
  -- the main term
  have hmain : ∫⁻ z : Space n × ℝ, T₁ z ^ r ∂(volume.prod volume)
      ≤ (2 * Ma * (A * ENNReal.ofReal (h ^ (-(γ / 2))))) ^ r * NS := by
    rw [hNS, lintegral_spacetime, lintegral_prod_symm' _ hSm]
    refine lintegral_average_le_of_Icc hr1 hΦ1 (fun s => ?_) (Measurable.lintegral_prod_left' hSm)
    have h5 := hA h h0 h1 m θ (fun j => sliceX (g j) s) hθ
      (fun j => fourierSupportedIn_sliceX (hg j) s)
    have hm1 : AEStronglyMeasurable (fun z : Space n × ℝ =>
        ∑ j, freeWave φ z.2 (sliceX (g j) s) z.1)
        (volume.prod (volume.restrict (Icc (-1) 1))) :=
      (Finset.measurable_fun_sum _ fun j _ => (hWm j).comp
        (by fun_prop : Measurable fun z : Space n × ℝ => (z.1, z.2, s))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (squareFunction fun j => ⇑(sliceX (g j) s)) volume :=
      (continuous_squareFunction_of_forall fun j =>
        (sliceX (g j) s).continuous).aestronglyMeasurable
    rw [eLpNorm_ofReal_eq hm1 hr0, eLpNorm_ofReal_eq hm2 hr0] at h5
    have h6 := ENNReal.rpow_le_rpow h5 hr0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h6
    exact h6
  -- the remainder
  have hrem : ∀ j, ∫⁻ z : Space n × ℝ, T₂ j z ^ r ∂(volume.prod volume)
      ≤ ((Cp + 1 : ℝ≥0) * (ENNReal.ofReal (Ck * h ^ n) * J)) ^ r * NS := by
    intro j
    set l : ℝ → ℝ≥0∞ := fun u => (Cp + 1 : ℝ≥0) * ENNReal.ofReal ((1 + |u| / h) ^ (n + 1)) with hl
    have hlm : Measurable l := by fun_prop
    have hl0 : ∀ u, l u ≠ 0 := by
      intro u
      refine mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ≥0) < Cp + 1).ne') ?_
      have : 0 < (1 + |u| / h) ^ (n + 1) := by positivity
      simpa using this
    have hlt : ∀ u, l u ≠ ⊤ := fun u => ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have h7 : ∀ u, ∫⁻ s, ∫⁻ x, ‖W j (x, u, s)‖ₑ ^ r ≤ l u ^ r * NS := by
      intro u
      have h8 : ∀ s, ∫⁻ x, ‖W j (x, u, s)‖ₑ ^ r
          ≤ l u ^ r * ∫⁻ x, ‖S (WithLp.toLp 2 (x, s))‖ₑ ^ r := by
        intro s
        refine (hprop r hr1 h h0 u (sliceX (g j) s) fun ξ hξ =>
          smul_mem_unitPatch h0 (fourierSupportedIn_sliceX (hg j) s ξ hξ)).trans ?_
        refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ hr0.le) (lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (enorm_le_enorm_squareFunction (fun j => ⇑(g j)) j _) hr0.le)
        change _ ≤ (Cp + 1 : ℝ≥0) * ENNReal.ofReal ((1 + |u| / h) ^ (n + 1))
        gcongr
        exact le_self_add
      refine (lintegral_mono h8).trans (le_of_eq ?_)
      rw [lintegral_const_mul _ (Measurable.lintegral_prod_left' hSm), hNS, lintegral_spacetime,
        lintegral_prod_symm' _ hSm]
    refine (lintegral_average_le_of_slices hr1 hbm.enorm hlm hl0 hlt (hWm j).enorm h7).trans ?_
    gcongr
    have h9 : ∀ u, ‖b u‖ₑ * l u = (Cp + 1 : ℝ≥0) *
        (‖b u‖ₑ * ENNReal.ofReal ((1 + |u| / h) ^ (n + 1))) := by
      intro u; rw [hl]; ring
    simp_rw [h9]
    rw [lintegral_const_mul _ (show Measurable fun u => ‖b u‖ₑ *
      ENNReal.ofReal ((1 + |u| / h) ^ (n + 1)) from hbm.enorm.mul (by fun_prop))]
    gcongr
    exact lintegral_remainder_le n hCk0.le h0 h1 hb
  -- conclusion
  have hroot : ∀ {X B : ℝ≥0∞}, X ≤ B ^ r * NS → X ^ (1 / r) ≤ B * NS ^ (1 / r) := by
    intro X B hX
    refine (ENNReal.rpow_le_rpow hX (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have hSn : eLpNorm S (ENNReal.ofReal r) volume = NS ^ (1 / r) :=
    eLpNorm_ofReal_eq hSc.aestronglyMeasurable hr0
  have hsumc : Continuous fun z => ∑ j, g j z := continuous_finsetSum _ fun j _ => (g j).continuous
  rw [hSn, eLpNorm_ofReal_eq hsumc.aestronglyMeasurable hr0, lintegral_spacetime]
  have hmink : ∀ s : Finset (Fin m), (∫⁻ z : Space n × ℝ, (∑ j ∈ s, T₂ j z) ^ r
      ∂(volume.prod volume)) ^ (1 / r)
      ≤ s.card * (((Cp + 1 : ℝ≥0) * (ENNReal.ofReal (Ck * h ^ n) * J)) * NS ^ (1 / r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hr0]
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      refine (ENNReal.lintegral_Lp_add_le (hT₂m j).aemeasurable
        (Finset.measurable_fun_sum _ fun j _ => hT₂m j).aemeasurable hr1).trans ?_
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact add_le_add ih (hroot (hrem j))
  have hhγ : 1 ≤ h ^ (-γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by linarith)
  calc (∫⁻ z : Space n × ℝ, ‖∑ j, g j (WithLp.toLp 2 z)‖ₑ ^ r ∂(volume.prod volume)) ^ (1 / r)
      ≤ (∫⁻ z : Space n × ℝ, (T₁ z + ∑ j, T₂ j z) ^ r ∂(volume.prod volume)) ^ (1 / r) := by
        gcongr with z
        exact hpt z
    _ ≤ (∫⁻ z : Space n × ℝ, T₁ z ^ r ∂(volume.prod volume)) ^ (1 / r)
        + (∫⁻ z : Space n × ℝ, (∑ j, T₂ j z) ^ r ∂(volume.prod volume)) ^ (1 / r) :=
        ENNReal.lintegral_Lp_add_le hT₁m.aemeasurable
          (Finset.measurable_fun_sum _ fun j _ => hT₂m j).aemeasurable hr1
    _ ≤ (2 * Ma * (A * ENNReal.ofReal (h ^ (-(γ / 2))))) * NS ^ (1 / r)
        + m * (((Cp + 1 : ℝ≥0) * (ENNReal.ofReal (Ck * h ^ n) * J)) * NS ^ (1 / r)) := by
        refine add_le_add (hroot hmain) ?_
        simpa using hmink Finset.univ
    _ ≤ (2 * Ck.toNNReal * A * ENNReal.ofReal (h ^ (-γ))) * NS ^ (1 / r)
        + ((Cp + 1 : ℝ≥0) * (Cm * Ck).toNNReal * J * ENNReal.ofReal (h ^ (-γ)))
          * NS ^ (1 / r) := by
        refine add_le_add (le_of_eq ?_) ?_
        · congr 1
          have h10 : h ^ (-γ) = h ^ (-(γ / 2)) * h ^ (-(γ / 2)) := by
            rw [← Real.rpow_add h0]; congr 1; ring
          rw [hMa, h10, ENNReal.ofReal_mul hCk0.le, ENNReal.ofReal_mul (by positivity)]
          change _ = 2 * ENNReal.ofReal Ck * A * _
          ring
        · rw [← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          change _ ≤ (Cp + 1 : ℝ≥0) * ENNReal.ofReal (Cm * Ck) * J * ENNReal.ofReal (h ^ (-γ))
          have h11 : (m : ℝ≥0∞) * ENNReal.ofReal (Ck * h ^ n) ≤ ENNReal.ofReal (Cm * Ck) := by
            rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (m : ℝ) * (Ck * h ^ n) = (m * h ^ n) * Ck := by ring
              _ ≤ Cm * Ck := by gcongr; exact hcard h h0 h1 m θ hθ
          calc (m : ℝ≥0∞) * ((Cp + 1 : ℝ≥0) * (ENNReal.ofReal (Ck * h ^ n) * J))
              = (Cp + 1 : ℝ≥0) * (m * ENNReal.ofReal (Ck * h ^ n)) * J * 1 := by ring
            _ ≤ (Cp + 1 : ℝ≥0) * ENNReal.ofReal (Cm * Ck) * J * ENNReal.ofReal (h ^ (-γ)) := by
              gcongr
              exact ENNReal.one_le_ofReal.2 hhγ
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hJt]
        ring

end ReverseSquareKnapp
