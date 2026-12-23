-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation
public import ReverseSquareKnapp.Knapp.LorentzBasic
public import ReverseSquareKnapp.Knapp.BlockSum.Kernel
public import ReverseSquareKnapp.Knapp.BlockSum.Reproduce
public import ReverseSquareKnapp.Knapp.BlockSum.Operator

/-! # Sums of products with separated horizontal frequencies -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory FourierTransform

/-- A finite family of functions as one function on `ℕ × (Space d × ℝ)`. -/
noncomputable def packFamily {d : ℕ} {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (P : ι → Space d × ℝ → ℂ) (p : ℕ × (Space d × ℝ)) : ℂ :=
  ∑ i, if e i = p.1 then P i p.2 else 0

section

variable {d : ℕ} {ι : Type*} [Fintype ι] {e : ι → ℕ} {P : ι → Space d × ℝ → ℂ}

theorem packFamily_apply (he : Function.Injective e) (i : ι) (z : Space d × ℝ) :
    packFamily e P (e i, z) = P i z := by
  classical
  unfold packFamily
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [he.ne hj]
  · simp

theorem packFamily_of_notMem {n : ℕ} (hn : n ∉ range e) (z : Space d × ℝ) :
    packFamily e P (n, z) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right]
  exact fun h => hn ⟨i, h⟩

theorem measurable_packFamily (hP : ∀ i, Measurable (P i)) : Measurable (packFamily e P) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ ((hP i).comp measurable_snd) measurable_const
  exact measurable_fst (measurableSet_singleton (e i)) |>.congr (by ext p; simp [eq_comm])

theorem norm_packFamily_le (he : Function.Injective e) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i z, ‖P i z‖ ≤ B) (p : ℕ × (Space d × ℝ)) : ‖packFamily e P p‖ ≤ B := by
  obtain ⟨n, z⟩ := p
  by_cases hn : n ∈ range e
  · obtain ⟨i, rfl⟩ := hn
    rw [packFamily_apply he]
    exact hB i z
  · rw [packFamily_of_notMem hn, norm_zero]
    exact hB0

theorem eLpNorm_packFamily (he : Function.Injective e) (hP : ∀ i, Measurable (P i)) {s : ℝ}
    (hs : 0 < s) :
    eLpNorm (packFamily e P) (ENNReal.ofReal s) (blockMeasure d) =
      (∑ i, eLpNorm (P i) (ENNReal.ofReal s) volume ^ s) ^ (1 / s) := by
  have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
  have hm := measurable_packFamily (e := e) hP
  have hPi : ∀ i, eLpNorm (P i) (ENNReal.ofReal s) volume ^ s = ∫⁻ z, ‖P i z‖ₑ ^ s := by
    intro i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 ENNReal.ofReal_ne_top
      (hP i).aestronglyMeasurable, ENNReal.toReal_ofReal hs.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hs.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hs.le, lintegral_prod _ (hm.enorm.pow_const s).aemeasurable,
    lintegral_count]
  congr 1
  simp_rw [hPi]
  have hsupp : Function.support (fun n : ℕ => ∫⁻ z : Space d × ℝ, ‖packFamily e P (n, z)‖ₑ ^ s) ⊆
      range e := by
    intro n hn
    by_contra hne
    apply hn
    simp [packFamily_of_notMem hne, hs]
  rw [← he.tsum_eq hsupp, tsum_fintype]
  simp_rw [packFamily_apply he]

end

/-- Frequency cubes about `p₁ i + p₂ i` overlap boundedly. -/
theorem card_overlap_le {d : ℕ} {ι : Type*} [Finite ι] {r : ℝ} (hr : 0 < r) {K : ℕ}
    {p₁ p₂ : ι → Space d} (hsep : ∀ i l, |p₁ i l - p₂ i l| ≤ 4 * r)
    (hcard : ∀ i, Nat.card {j | ∀ l, |p₁ j l - p₁ i l| ≤ 20 * r} ≤ K) {Q : ι → Prop}
    (ξ : Space d) (hQ : ∀ i, Q i → ∀ l, |ξ l - (p₁ i l + p₂ i l + r)| ≤ 4 * r) :
    Nat.card {i | Q i} ≤ K := by
  rcases isEmpty_or_nonempty {i | Q i} with hem | ⟨⟨i₀, hi₀⟩⟩
  · simp
  refine (Nat.card_mono (Set.toFinite _) ?_).trans (hcard i₀)
  intro j hj l
  have h1 := abs_le.1 (hQ i₀ hi₀ l)
  have h2 := abs_le.1 (hQ j hj l)
  have h3 := abs_le.1 (hsep i₀ l)
  have h4 := abs_le.1 (hsep j l)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Let `g i, h i` be bounded and supported in cubes of side `r` whose coordinates differ by at most
`4 r`, and let at most `K` of the first cubes have corners within `20 r` of a given one. Then the
`L^s` norm of the sum of the products of extensions is at most a constant times the `ℓ^s` sum of the
individual norms, for `1 < s < 2`. -/
theorem block_sum {d : ℕ} {s : ℝ} (hs : 1 < s) (hs2 : s < 2) (K : ℕ) :
    ∃ C : ℝ≥0, ∀ (ι : Type) [Fintype ι] (ψ : Space d → ℝ) (D : Set (Space d)) (r : ℝ)
      (p₁ p₂ : ι → Space d) (g h : ι → Space d → ℂ), Measurable ψ → MeasurableSet D → 0 < r →
      (∀ i, ∀ v ∈ closedCube (p₁ i) r, ∀ w ∈ closedCube (p₂ i) r, ∀ l, |v l - w l| ≤ 4 * r) →
      (∀ i, Nat.card {j | ∀ l, |p₁ j l - p₁ i l| ≤ 20 * r} ≤ K) →
      (∀ i, Measurable (g i) ∧ Measurable (h i)) →
      (∀ i, ∃ B : ℝ, ∀ v, ‖g i v‖ ≤ B ∧ ‖h i v‖ ≤ B) →
      (∀ i v, g i v ≠ 0 → v ∈ closedCube (p₁ i) r) →
      (∀ i v, h i v ≠ 0 → v ∈ closedCube (p₂ i) r) →
      eLpNorm (fun z => ∑ i, graphExtension ψ D (g i) z * graphExtension ψ D (h i) z)
          (ENNReal.ofReal s) volume
        ≤ C * (∑ i, eLpNorm (fun z => graphExtension ψ D (g i) z * graphExtension ψ D (h i) z)
            (ENNReal.ofReal s) volume ^ s) ^ (1 / s) := by
  classical
  have hs0 : 0 < s := by linarith
  obtain ⟨M, hM⟩ := exists_kernels d
  obtain ⟨C, hC⟩ := lorentz_of_restricted (α := ℕ × (Space d × ℝ)) (β := Space d × ℝ)
    (μ := blockMeasure d) (ν := volume) (a₀ := 1) (a := s) (a₁ := 2) (q₀ := 1) (q := s) (q₁ := 2)
    (γ := -1) le_rfl hs.le one_le_two le_rfl hs hs2 (by norm_num) (by ring) (by ring)
    (u := ENNReal.ofReal s) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le)
    ((K + 1) * M)
  refine ⟨C + 1, ?_⟩
  intro ι _ ψ D r p₁ p₂ g h hψ _ hr hsep hcard hmeas hbdd hgs hhs
  set P : ι → Space d × ℝ → ℂ := fun i z => graphExtension ψ D (g i) z * graphExtension ψ D (h i) z
    with hP
  -- the products are bounded and measurable
  have hgi : ∀ i, Integrable (g i) := fun i =>
    integrable_of_cube (hmeas i).1 (fun v => ((hbdd i).choose_spec v).1) hr.le (hgs i)
  have hhi : ∀ i, Integrable (h i) := fun i =>
    integrable_of_cube (hmeas i).2 (fun v => ((hbdd i).choose_spec v).2) hr.le (hhs i)
  have hPm : ∀ i, Measurable (P i) := fun i =>
    (measurable_graphExtension hψ D (hmeas i).1).mul (measurable_graphExtension hψ D (hmeas i).2)
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, ‖P i z‖ ≤ B := by
    set b : ι → ℝ := fun i => (∫ v in D, ‖g i v‖) * ∫ v in D, ‖h i v‖ with hb
    have hb0 : ∀ i, 0 ≤ b i := fun i =>
      mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    refine ⟨∑ i, b i, Finset.sum_nonneg fun i _ => hb0 i, fun i z => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => hb0 i) (Finset.mem_univ i))
    rw [hP, norm_mul]
    exact mul_le_mul (norm_graphExtension_le ψ D (hgi i) z) (norm_graphExtension_le ψ D (hhi i) z)
      (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  -- the kernels
  set c : ι → Space d := fun i => WithLp.toLp 2 fun l => p₁ i l + p₂ i l + r with hc
  choose k hkc hki hkM hk1 hk0 using fun i => hM r (c i) hr
  have hkm : ∀ i, Measurable (k i) := fun i => (hkc i).measurable
  have hcorner : ∀ (p : Space d), p ∈ closedCube p r := fun p l => ⟨le_rfl, by linarith⟩
  have hK : ∀ ζ, Nat.card {i | 𝓕 (k i) ζ ≠ 0} ≤ K := fun ζ =>
    card_overlap_le hr (fun i l => hsep i _ (hcorner _) _ (hcorner _) l) hcard
      ((2 * Real.pi) • ζ) fun i hi l => hk0 i ζ hi l
  -- the embedding of the index set
  set e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ) with he'
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin ι).injective
  have hGm : Measurable (packFamily e P) := measurable_packFamily hPm
  have hGB : ∀ p, ‖packFamily e P p‖ ≤ B := norm_packFamily_le he hB0 hB
  have hrep : blockOp e k (packFamily e P) = fun z => ∑ i, P i z := by
    ext ⟨x, t⟩
    unfold blockOp
    simp_rw [packFamily_apply he]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine integral_kernel_mul_product hψ D (hgi i) (hhi i) (hki i)
      (S := {η | ∀ l, |η l - c i l| ≤ r}) (fun η hη => hk1 i η hη) ?_ x t
    intro v w hv hw l
    have h1 := hgs i v hv l
    have h2 := hhs i w hw l
    change |v l + w l - (p₁ i l + p₂ i l + r)| ≤ r
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hnorm := eLpNorm_packFamily he hPm hs0
  change eLpNorm (fun z => ∑ i, P i z) (ENNReal.ofReal s) volume ≤
    ((C + 1 : ℝ≥0) : ℝ≥0∞) * (∑ i, eLpNorm (P i) (ENNReal.ofReal s) volume ^ s) ^ (1 / s)
  rw [← hnorm]
  by_cases hfin : eLpNorm (packFamily e P) (ENNReal.ofReal s) (blockMeasure d) = ⊤
  · rw [hfin, ENNReal.mul_top (by simp)]
    exact le_top
  have hGL := eLorentzNorm_self (μ := blockMeasure d) hGm.aestronglyMeasurable hs.le
  -- interpolation
  set T : (ℕ × (Space d × ℝ) → ℂ) → Space d × ℝ → ℂ := fun f =>
    if Measurable f then blockOp e k f else 0 with hT
  have hTm : ∀ f, Measurable f → T f = blockOp e k f := fun f hf => ite_eq_left hf
  have hmain := hC T (packFamily e P) hGm (by rw [hGL]; exact lt_top_iff_ne_top.2 hfin) ?_ ?_ ?_
  · rw [hTm _ hGm, hGL, eLorentzNorm_self (measurable_blockOp hkm hGm).aestronglyMeasurable hs.le,
      hrep] at hmain
    refine hmain.trans ?_
    gcongr
    exact le_self_add
  · intro f
    by_cases hf : Measurable f
    · rw [hTm f hf]
      exact (measurable_blockOp hkm hf).aestronglyMeasurable
    · simp only [hT, ite_eq_right hf]
      exact aestronglyMeasurable_const
  · intro A H f hA hAfin hf hfA
    rw [hTm f hf]
    have hres := blockOp_restricted he hkm hki hkM hK hf hA hAfin hfA
    simpa using hres
  · intro S hS hd hcov
    rw [hTm _ hGm]
    simp_rw [hTm _ (hGm.indicator (hS _))]
    exact enorm_blockOp_le_tsum hki hGm hGB S hS hd hcov

end ReverseSquareKnapp
