-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Symbol.Identity

/-! # Cutting off a uniform family in the scaled variables -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

/-- The region on which the families live before the cutoff. -/
def pairRegion (d : ℕ) (K R : ℝ) : Set ((ℝ × Space d) × (ℝ × Space d)) :=
  {q | (|q.1.1| < K ∧ ‖q.1.2‖ < 3 * R) ∧ |q.2.1| < K ∧ ‖q.2.2‖ < 3 * R}

theorem isOpen_pairRegion (K R : ℝ) : IsOpen (pairRegion d K R) := by
  have h1 : IsOpen {q : ((ℝ × Space d) × (ℝ × Space d)) | |q.1.1| < K} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {q : ((ℝ × Space d) × (ℝ × Space d)) | ‖q.1.2‖ < 3 * R} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {q : ((ℝ × Space d) × (ℝ × Space d)) | |q.2.1| < K} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h4 : IsOpen {q : ((ℝ × Space d) × (ℝ × Space d)) | ‖q.2.2‖ < 3 * R} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact (h1.inter h2).inter (h3.inter h4)

section Unif

variable {ι E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed function with bounded derivatives, composed with scaled linear maps `z ↦ c + t T z`. -/
theorem UnifSym.comp_affine {S : ι → Set E} (hS : ∀ i, IsOpen (S i)) {O : Set V} (hO : IsOpen O)
    {g : ι → V → G} (hg : UnifSym (fun _ : ι => O) (fun _ => (1 : ℝ)) g) (T : E →L[ℝ] V) (c : ι → V)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ 1) (hm : ∀ i, MapsTo (fun z => c i + t i • T z) (S i) O) :
    UnifSym S (fun _ => (1 : ℝ)) (fun i z => g i (c i + t i • T z)) := by
  have hd : ∀ i z, _root_.fderiv ℝ (fun z => c i + t i • T z) z = t i • T := fun i z =>
    ((T.hasFDerivAt.const_smul (t i)).const_add (c i)).fderiv
  refine UnifSym.comp hS (fun _ => hO) (fun _ => zero_le_one) hg (fun i => by fun_prop) ?_ hm
  refine UnifSym.congr hS (u := fun i _ => t i • T) ?_ fun i z _ => hd i z
  refine UnifSym.const _ ⟨‖T‖, norm_nonneg _, fun i => ?_⟩ fun _ => zero_le_one
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)

theorem UnifSym.linear {S : ι → Set E} (hS : ∀ i, IsOpen (S i)) (T : E →L[ℝ] G) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i, ∀ z ∈ S i, ‖T z‖ ≤ K) : UnifSym S (fun _ => (1 : ℝ)) (fun _ z => T z) := by
  refine UnifSym.of_fderiv (fun i => T.contDiff.contDiffOn)
    ⟨K, hK, fun i z hz => by simpa using h i z hz⟩ ?_
  refine UnifSym.congr hS (u := fun _ _ => T) ?_ fun i z _ => T.fderiv
  exact UnifSym.const _ ⟨‖T‖, norm_nonneg _, fun i => by simp⟩ fun _ => zero_le_one

/-- A smooth function with compact support has bounded derivatives. -/
theorem unifSym_of_hasCompactSupport {χ : V → G} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    UnifSym (fun _ : ι => (univ : Set V)) (fun _ => (1 : ℝ)) (fun _ => χ) := by
  refine ⟨fun _ => hχ.contDiffOn, fun j => ?_⟩
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hχ.continuous_iteratedFDeriv (m := j) (mod_cast le_top))
  exact ⟨max C 0, le_max_right _ _, fun _ z _ => by
    rw [mul_one]; exact (hC z).trans (le_max_left _ _)⟩

end Unif

/-- A smooth function on the line, one on `[κ₁, κ₂]` and supported in `[κ₁/2, κ₂ + κ₁/2]`. -/
theorem exists_radial_cutoff {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (h2 : κ₁ ≤ κ₂) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, κ₁ ≤ x → x ≤ κ₂ → χ x = 1) ∧
      ∀ x, χ x ≠ 0 → κ₁ / 2 ≤ x ∧ x ≤ κ₂ + κ₁ / 2 := by
  let χ : ContDiffBump ((κ₁ + κ₂) / 2 : ℝ) :=
    ⟨(κ₂ - κ₁) / 2 + κ₁ / 4, (κ₂ - κ₁) / 2 + κ₁ / 2, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x hx hx' => χ.one_of_mem_closedBall ?_,
    fun x hx => ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [χ] <;> linarith
  · have h3 : x ∈ Function.support χ := hx
    rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h3
    simp only [χ] at h3
    constructor <;> linarith [h3.1, h3.2]

/-- A smooth function on `ℝᵈ`, one on the unit ball and supported in the ball of radius two. -/
theorem exists_ball_cutoff (d : ℕ) : ∃ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    (∀ x, ‖x‖ ≤ 1 → ψ x = 1) ∧ ∀ x, ψ x ≠ 0 → ‖x‖ ≤ 2 := by
  let ψ : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport,
    fun x hx => ψ.one_of_mem_closedBall (by simpa [ψ] using hx), fun x hx => ?_⟩
  have h3 : x ∈ Function.support ψ := hx
  rw [ψ.support_eq, mem_ball_zero_iff] at h3
  exact h3.le

/-- The four coordinate projections. -/
noncomputable def prK (d : ℕ) : ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Space d)) ∘L ContinuousLinearMap.fst ℝ _ _
noncomputable def prK' (d : ℕ) : ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Space d)) ∘L ContinuousLinearMap.snd ℝ _ _
noncomputable def prY (d : ℕ) : ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] Space d :=
  (ContinuousLinearMap.snd ℝ ℝ (Space d)) ∘L ContinuousLinearMap.fst ℝ _ _
noncomputable def prY' (d : ℕ) : ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] Space d :=
  (ContinuousLinearMap.snd ℝ ℝ (Space d)) ∘L ContinuousLinearMap.snd ℝ _ _

theorem prK_apply (q : ((ℝ × Space d) × (ℝ × Space d))) : prK d q = q.1.1 := rfl
theorem prK'_apply (q : ((ℝ × Space d) × (ℝ × Space d))) : prK' d q = q.2.1 := rfl
theorem prY_apply (q : ((ℝ × Space d) × (ℝ × Space d))) : prY d q = q.1.2 := rfl
theorem prY'_apply (q : ((ℝ × Space d) × (ℝ × Space d))) : prY' d q = q.2.2 := rfl

/-- A uniform family on the regions, multiplied by cutoffs, is a family of global smooth functions
with support in slightly smaller regions, which agree with the given ones where the cutoffs are
one. -/
theorem exists_cutoff_of_unif {ι : Type*} {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (h2 : κ₁ ≤ κ₂) {R A : ι → ℝ}
    (hR : ∀ i, 1 ≤ R i) (hA : ∀ i, 0 ≤ A i) {T : ι → ((ℝ × Space d) × (ℝ × Space d)) → ℝ}
    (hT : UnifSym (fun i => pairRegion d (κ₁ + κ₂ + 1) (R i)) A T) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ T' : ((ℝ × Space d) × (ℝ × Space d)) → ℝ, ContDiff ℝ ∞ T' ∧
      (∀ q, T' q ≠ 0 → (κ₁ / 2 ≤ q.1.1 ∧ q.1.1 ≤ κ₁ + κ₂ ∧ ‖q.1.2‖ ≤ 2 * R i) ∧
        κ₁ / 2 ≤ q.2.1 ∧ q.2.1 ≤ κ₁ + κ₂ ∧ ‖q.2.2‖ ≤ 2 * R i) ∧
      (∀ j ≤ J, ∀ q, ‖iteratedFDeriv ℝ j T' q‖ ≤ C * A i) ∧
      ∀ q : ((ℝ × Space d) × (ℝ × Space d)), κ₁ ≤ q.1.1 → q.1.1 ≤ κ₂ → κ₁ ≤ q.2.1 → q.2.1 ≤ κ₂ →
        ‖q.1.2‖ ≤ R i → ‖q.2.2‖ ≤ R i → T' q = T i q := by
  obtain ⟨χ, hχ, hχc, hχ1, hχs⟩ := exists_radial_cutoff h1 h2
  obtain ⟨ψ, hψ, hψc, hψ1, hψs⟩ := exists_ball_cutoff d
  set S : ι → Set ((ℝ × Space d) × (ℝ × Space d)) :=
    fun i => pairRegion d (κ₁ + κ₂ + 1) (R i) with hSdef
  have hS : ∀ i, IsOpen (S i) := fun i => isOpen_pairRegion _ _
  have hR0 : ∀ i, 0 < R i := fun i => zero_lt_one.trans_le (hR i)
  have hRi : ∀ i, |(R i)⁻¹| ≤ 1 := fun i => by
    rw [abs_of_pos (inv_pos.2 (hR0 i))]; exact inv_le_one_of_one_le₀ (hR i)
  have a1 := UnifSym.comp_affine hS isOpen_univ (unifSym_of_hasCompactSupport (ι := ι) hχ hχc)
    (prK d) (fun _ => 0) (fun _ => 1) (fun _ => by simp) (fun i => mapsTo_univ _ _)
  have a2 := UnifSym.comp_affine hS isOpen_univ (unifSym_of_hasCompactSupport (ι := ι) hχ hχc)
    (prK' d) (fun _ => 0) (fun _ => 1) (fun _ => by simp) (fun i => mapsTo_univ _ _)
  have a3 := UnifSym.comp_affine hS isOpen_univ (unifSym_of_hasCompactSupport (ι := ι) hψ hψc)
    (prY d) (fun _ => 0) (fun i => (R i)⁻¹) hRi (fun i => mapsTo_univ _ _)
  have a4 := UnifSym.comp_affine hS isOpen_univ (unifSym_of_hasCompactSupport (ι := ι) hψ hψc)
    (prY' d) (fun _ => 0) (fun i => (R i)⁻¹) hRi (fun i => mapsTo_univ _ _)
  have b1 := UnifSym.bilin hS (ContinuousLinearMap.mul ℝ ℝ) (fun _ => by norm_num)
    (UnifSym.bilin hS (ContinuousLinearMap.mul ℝ ℝ) (fun _ => by norm_num) a1 a2)
    (UnifSym.bilin hS (ContinuousLinearMap.mul ℝ ℝ) (fun _ => zero_le_one) a3 a4)
  have b2 := UnifSym.bilin hS (ContinuousLinearMap.mul ℝ ℝ) (fun _ => by norm_num) b1 hT
  simp only [ContinuousLinearMap.mul_apply', one_mul, one_smul, zero_add, prK_apply, prK'_apply,
    prY_apply, prY'_apply] at b2
  set T' : ι → ((ℝ × Space d) × (ℝ × Space d)) → ℝ := fun i q => χ q.1.1 * χ q.2.1 *
    (ψ ((R i)⁻¹ • q.1.2) * ψ ((R i)⁻¹ • q.2.2)) * T i q with hT'
  have hball : ∀ i (y : Space d), ψ ((R i)⁻¹ • y) ≠ 0 → ‖y‖ ≤ 2 * R i := fun i y hy => by
    have := hψs _ hy
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR0 i).le, inv_mul_le_iff₀ (hR0 i)] at this
    linarith
  have hsupp : ∀ i q, T' i q ≠ 0 → (κ₁ / 2 ≤ q.1.1 ∧ q.1.1 ≤ κ₂ + κ₁ / 2 ∧ ‖q.1.2‖ ≤ 2 * R i) ∧
      κ₁ / 2 ≤ q.2.1 ∧ q.2.1 ≤ κ₂ + κ₁ / 2 ∧ ‖q.2.2‖ ≤ 2 * R i := fun i q hq => by
    simp only [hT', mul_ne_zero_iff] at hq
    obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, -⟩ := hq
    exact ⟨⟨(hχs _ c1).1, (hχs _ c1).2, hball i _ c3⟩, (hχs _ c2).1, (hχs _ c2).2, hball i _ c4⟩
  have hout : ∀ i, ∀ q ∉ S i, T' i =ᶠ[𝓝 q] fun _ => 0 := fun i q hq => by
    set Z : Set ((ℝ × Space d) × (ℝ × Space d)) :=
      {q | (|q.1.1| ≤ κ₂ + κ₁ / 2 ∧ ‖q.1.2‖ ≤ 2 * R i) ∧
      |q.2.1| ≤ κ₂ + κ₁ / 2 ∧ ‖q.2.2‖ ≤ 2 * R i} with hZ
    have hZc : IsClosed Z := by
      have h1 : IsClosed {q : ((ℝ × Space d) × (ℝ × Space d)) | |q.1.1| ≤ κ₂ + κ₁ / 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have h2 : IsClosed {q : ((ℝ × Space d) × (ℝ × Space d)) | ‖q.1.2‖ ≤ 2 * R i} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have h3 : IsClosed {q : ((ℝ × Space d) × (ℝ × Space d)) | |q.2.1| ≤ κ₂ + κ₁ / 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have h4 : IsClosed {q : ((ℝ × Space d) × (ℝ × Space d)) | ‖q.2.2‖ ≤ 2 * R i} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact (h1.inter h2).inter (h3.inter h4)
    have hqZ : q ∈ Zᶜ := fun hz => hq (by
      have := hR0 i
      obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    filter_upwards [hZc.isOpen_compl.mem_nhds hqZ] with x hx
    by_contra hne
    obtain ⟨⟨z1, z2, z3⟩, z4, z5, z6⟩ := hsupp i x hne
    exact hx ⟨⟨abs_le.2 ⟨by linarith, z2⟩, z3⟩, abs_le.2 ⟨by linarith, z5⟩, z6⟩
  choose C hC hb using b2.bound
  refine ⟨∑ j ∈ Finset.range (J + 1), C j, Finset.sum_nonneg fun j _ => hC j, fun i =>
    ⟨T' i, ?_, fun q hq => ?_, fun j hj q => ?_, fun q q1 q2 q3 q4 q5 q6 => ?_⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ S i
    · exact b2.contDiffAt hS hq
    · exact contDiffAt_const.congr_of_eventuallyEq (hout i q hq)
  · obtain ⟨⟨z1, z2, z3⟩, z4, z5, z6⟩ := hsupp i q hq
    exact ⟨⟨z1, by linarith, z3⟩, z4, by linarith, z6⟩
  · have hle : C j * A i ≤ (∑ j ∈ Finset.range (J + 1), C j) * A i :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun j _ => hC j)
        (Finset.mem_range.2 (by omega))) (hA i)
    by_cases hq : q ∈ S i
    · exact (hb j i q hq).trans hle
    · rw [((hout i q hq).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      have h0 : 0 ≤ C j * A i := mul_nonneg (hC j) (hA i)
      simpa using h0.trans hle
  · have hy : ∀ y : Space d, ‖y‖ ≤ R i → ψ ((R i)⁻¹ • y) = 1 := fun y hy => hψ1 _ (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR0 i).le, inv_mul_le_iff₀ (hR0 i)]
      linarith)
    simp only [hT', hχ1 _ q1 q2, hχ1 _ q3 q4, hy _ q5, hy _ q6, one_mul]

end ReverseSquareKnapp
