-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.BlockSum.Plancherel

/-! # Sums of horizontal convolutions as an operator on sequences of functions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory FourierTransform

/-- Counting measure times Lebesgue measure. -/
noncomputable abbrev blockMeasure (d : ℕ) : Measure (ℕ × (Space d × ℝ)) :=
  (Measure.count : Measure ℕ).prod volume

/-- The sum of the convolutions, in the horizontal variable, of kernels `k i` with the components
`e i` of a sequence of functions. -/
noncomputable def blockOp {d : ℕ} {ι : Type*} [Fintype ι] (e : ι → ℕ) (k : ι → Space d → ℂ)
    (f : ℕ × (Space d × ℝ) → ℂ) (z : Space d × ℝ) : ℂ :=
  ∑ i, ∫ y, k i y * f (e i, (z.1 - y, z.2))

theorem measurable_shift (d : ℕ) :
    Measurable fun p : (Space d × ℝ) × Space d => ((p.1.1 - p.2, p.1.2) : Space d × ℝ) := by
  fun_prop

theorem lintegral_shift {d : ℕ} {w : Space d → ℝ≥0∞} {F : Space d × ℝ → ℝ≥0∞} (hw : Measurable w)
    (hF : Measurable F) :
    ∫⁻ z : Space d × ℝ, ∫⁻ y, w y * F (z.1 - y, z.2) = (∫⁻ y, w y) * ∫⁻ z, F z := by
  have hm : Measurable (Function.uncurry fun (z : Space d × ℝ) (y : Space d) =>
      w y * F (z.1 - y, z.2)) :=
    (hw.comp measurable_snd).mul (hF.comp (measurable_shift d))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h : ∀ y, ∫⁻ z : Space d × ℝ, w y * F (z.1 - y, z.2) = w y * ∫⁻ z, F z := by
    intro y
    have hy : Measurable fun z : Space d × ℝ => F (z.1 - y, z.2) := hF.comp (by fun_prop)
    rw [lintegral_const_mul _ hy]
    congr 1
    have : (volume : Measure (Space d × ℝ)).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have h2 := lintegral_sub_right_eq_self (μ := (volume : Measure (Space d × ℝ))) F (y, (0 : ℝ))
    rw [← h2]
    congr 1
    ext z
    congr 1
    ext <;> simp
  simp_rw [h]
  rw [lintegral_mul_const _ hw]

theorem ae_ae_shift_eq_zero {d : ℕ} {F : Space d × ℝ → ℝ≥0∞} (hF : Measurable F)
    (h0 : ∫⁻ z, F z = 0) : ∀ᵐ z : Space d × ℝ, ∀ᵐ y : Space d, F (z.1 - y, z.2) = 0 := by
  have h := lintegral_shift (d := d) (w := fun _ => 1) measurable_const hF
  simp only [one_mul, h0, mul_zero] at h
  have hm : Measurable fun p : (Space d × ℝ) × Space d => F (p.1.1 - p.2, p.1.2) :=
    hF.comp (measurable_shift d)
  have hm' : Measurable fun z : Space d × ℝ => ∫⁻ y : Space d, F (z.1 - y, z.2) :=
    hm.lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff hm').1 h] with z hz
  have hmz : Measurable fun y : Space d => F (z.1 - y, z.2) := hF.comp (by fun_prop)
  exact (lintegral_eq_zero_iff hmz).1 hz

theorem ae_ae_shift_notMem {d : ℕ} {V : Set (Space d × ℝ)} (hV : MeasurableSet V)
    (h0 : volume V = 0) : ∀ᵐ z : Space d × ℝ, ∀ᵐ y : Space d, (z.1 - y, z.2) ∉ V := by
  have h := ae_ae_shift_eq_zero (F := V.indicator 1) (measurable_one.indicator hV)
    (by rw [lintegral_indicator_one hV, h0])
  filter_upwards [h] with z hz
  filter_upwards [hz] with y hy hmem
  rw [indicator_of_mem hmem] at hy
  exact one_ne_zero hy

theorem sum_lintegral_le {d : ℕ} {ι : Type*} [Fintype ι] {e : ι → ℕ} (he : Function.Injective e)
    {F : ℕ × (Space d × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∑ i, ∫⁻ z, F (e i, z) ≤ ∫⁻ p, F p ∂(blockMeasure d) := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_count,
    ← tsum_fintype (L := SummationFilter.unconditional ι)]
  exact ENNReal.tsum_comp_le_tsum_of_injective he fun n => ∫⁻ z, F (n, z)

section

variable {d : ℕ} {ι : Type*} [Fintype ι] {e : ι → ℕ} {k : ι → Space d → ℂ}
  {f : ℕ × (Space d × ℝ) → ℂ}

theorem measurable_blockOp (hk : ∀ i, Measurable (k i)) (hf : Measurable f) :
    Measurable (blockOp e k f) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable (Function.uncurry fun (z : Space d × ℝ) (y : Space d) =>
      k i y * f (e i, (z.1 - y, z.2))) :=
    ((hk i).comp measurable_snd).mul (hf.comp (measurable_const.prodMk (measurable_shift d)))
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem lintegral_blockOp_le (he : Function.Injective e) (hk : ∀ i, Measurable (k i)) {M : ℝ≥0}
    (hM : ∀ i, ∫⁻ y, ‖k i y‖ₑ ≤ M) (hf : Measurable f) :
    ∫⁻ z, ‖blockOp e k f z‖ₑ ≤ M * ∫⁻ p, ‖f p‖ₑ ∂(blockMeasure d) := by
  have hfi : ∀ i, Measurable fun z : Space d × ℝ => ‖f (e i, z)‖ₑ := fun i =>
    (hf.comp measurable_prodMk_left).enorm
  have hmi : ∀ i, Measurable fun z : Space d × ℝ =>
      ∫⁻ y, ‖k i y‖ₑ * ‖f (e i, (z.1 - y, z.2))‖ₑ := by
    intro i
    have h : Measurable fun p : (Space d × ℝ) × Space d =>
        ‖k i p.2‖ₑ * ‖f (e i, (p.1.1 - p.2, p.1.2))‖ₑ :=
      ((hk i).comp measurable_snd).enorm.mul ((hfi i).comp (measurable_shift d))
    exact h.lintegral_prod_right'
  calc ∫⁻ z, ‖blockOp e k f z‖ₑ
      ≤ ∫⁻ z : Space d × ℝ, ∑ i, ∫⁻ y, ‖k i y‖ₑ * ‖f (e i, (z.1 - y, z.2))‖ₑ := by
        refine lintegral_mono fun z => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp_rw [enorm_mul]
    _ = ∑ i, (∫⁻ y, ‖k i y‖ₑ) * ∫⁻ z, ‖f (e i, z)‖ₑ := by
        rw [lintegral_finsetSum _ fun i _ => hmi i]
        exact Finset.sum_congr rfl fun i _ => lintegral_shift (hk i).enorm (hfi i)
    _ ≤ ∑ i, M * ∫⁻ z, ‖f (e i, z)‖ₑ := by
        gcongr with i
        exact hM i
    _ ≤ M * ∫⁻ p, ‖f p‖ₑ ∂(blockMeasure d) := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_lintegral_le he hf.enorm

theorem lintegral_blockOp_sq_le (he : Function.Injective e) (hk : ∀ i, Measurable (k i))
    (hki : ∀ i, Integrable (k i)) {M : ℝ≥0} (hM : ∀ i, ∫⁻ y, ‖k i y‖ₑ ≤ M) {K : ℕ}
    (hK : ∀ ζ, Nat.card {i | 𝓕 (k i) ζ ≠ 0} ≤ K) (hf : Measurable f) {B : ℝ}
    (hB : ∀ p, ‖f p‖ ≤ B) (hfin : ∫⁻ p, ‖f p‖ₑ ∂(blockMeasure d) < ⊤) :
    ∫⁻ z, ‖blockOp e k f z‖ₑ ^ 2 ≤ K * M ^ 2 * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂(blockMeasure d) := by
  have hfi : ∀ i, Measurable fun z : Space d × ℝ => ‖f (e i, z)‖ₑ := fun i =>
    (hf.comp measurable_prodMk_left).enorm
  have hae : ∀ᵐ t : ℝ, ∀ i, ∫⁻ x : Space d, ‖f (e i, (x, t))‖ₑ < ⊤ := by
    rw [ae_all_iff]
    intro i
    have h1 : ∫⁻ z : Space d × ℝ, ‖f (e i, z)‖ₑ < ⊤ :=
      ((Finset.single_le_sum (f := fun i => ∫⁻ z : Space d × ℝ, ‖f (e i, z)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans (sum_lintegral_le he hf.enorm)).trans_lt
        hfin
    rw [Measure.volume_eq_prod, lintegral_prod_symm' _ (hfi i)] at h1
    exact ae_lt_top (hfi i).lintegral_prod_left' h1.ne
  calc ∫⁻ z, ‖blockOp e k f z‖ₑ ^ 2
      = ∫⁻ t : ℝ, ∫⁻ x : Space d, ‖blockOp e k f (x, t)‖ₑ ^ 2 := by
        rw [Measure.volume_eq_prod,
          lintegral_prod_symm' _ ((measurable_blockOp hk hf).enorm.pow_const 2)]
    _ ≤ ∫⁻ t : ℝ, K * M ^ 2 * ∑ i, ∫⁻ x : Space d, ‖f (e i, (x, t))‖ₑ ^ 2 := by
        apply lintegral_mono_ae
        filter_upwards [hae] with t ht
        refine lintegral_sum_convolution_sq_le k (fun i x => f (e i, (x, t))) M K hki hM hK
          (fun i => ⟨?_, ht i⟩) fun i => ⟨B, fun x => hB _⟩
        exact (hf.comp (by fun_prop : Measurable fun x : Space d =>
          ((e i, (x, t)) : ℕ × (Space d × ℝ)))).aestronglyMeasurable
    _ = K * M ^ 2 * ∑ i, ∫⁻ z : Space d × ℝ, ‖f (e i, z)‖ₑ ^ 2 := by
        have hm : ∀ i, Measurable fun z : Space d × ℝ => ‖f (e i, z)‖ₑ ^ 2 := fun i =>
          (hfi i).pow_const 2
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hm i).lintegral_prod_left'),
          lintegral_finsetSum _ fun i _ => (hm i).lintegral_prod_left']
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Measure.volume_eq_prod, lintegral_prod_symm' _ (hm i)]
    _ ≤ K * M ^ 2 * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂(blockMeasure d) := by
        gcongr
        exact sum_lintegral_le he (hf.enorm.pow_const 2)

/-- The restricted bounds at the exponents one and two. -/
theorem blockOp_restricted (he : Function.Injective e) (hk : ∀ i, Measurable (k i))
    (hki : ∀ i, Integrable (k i)) {M : ℝ≥0} (hM : ∀ i, ∫⁻ y, ‖k i y‖ₑ ≤ M) {K : ℕ}
    (hK : ∀ ζ, Nat.card {i | 𝓕 (k i) ζ ≠ 0} ≤ K) (hf : Measurable f)
    {A : Set (ℕ × (Space d × ℝ))} {H : ℝ≥0} (hA : MeasurableSet A) (hAfin : blockMeasure d A < ⊤)
    (hfA : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) :
    eLpNorm (blockOp e k f) 1 volume ≤ ((K + 1) * M : ℝ≥0) * H * blockMeasure d A ∧
      eLpNorm (blockOp e k f) 2 volume
        ≤ ((K + 1) * M : ℝ≥0) * H * blockMeasure d A ^ (1 / 2 : ℝ) := by
  have hmeas := (measurable_blockOp (e := e) hk hf).aestronglyMeasurable (μ := volume)
  have hK1 : ((K : ℝ≥0∞) + 1) * M = (((K + 1) * M : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  have hI1 : ∫⁻ p, ‖f p‖ₑ ∂(blockMeasure d) ≤ H * blockMeasure d A := by
    refine (lintegral_mono hfA).trans ?_
    rw [lintegral_indicator_const hA]
  have hI2 : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂(blockMeasure d) ≤ H ^ 2 * blockMeasure d A := by
    calc ∫⁻ p, ‖f p‖ₑ ^ 2 ∂(blockMeasure d)
        ≤ ∫⁻ p, A.indicator (fun _ => (H : ℝ≥0∞) ^ 2) p ∂(blockMeasure d) := by
          refine lintegral_mono fun p => ?_
          have h := hfA p
          by_cases hp : p ∈ A
          · rw [indicator_of_mem hp] at h ⊢
            gcongr
          · rw [indicator_of_notMem hp] at h ⊢
            simp [nonpos_iff_eq_zero.1 h]
      _ = H ^ 2 * blockMeasure d A := lintegral_indicator_const hA _
  have hfin : ∫⁻ p, ‖f p‖ₑ ∂(blockMeasure d) < ⊤ :=
    hI1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hAfin)
  have hB : ∀ p, ‖f p‖ ≤ (H : ℝ) := by
    intro p
    have h : ‖f p‖ₑ ≤ H := (hfA p).trans (indicator_le_self' (fun _ _ => zero_le) p)
    rw [enorm_le_coe] at h
    exact_mod_cast h
  constructor
  · rw [eLpNorm_one_eq_lintegral_enorm hmeas]
    calc ∫⁻ z, ‖blockOp e k f z‖ₑ ≤ M * (H * blockMeasure d A) :=
          (lintegral_blockOp_le he hk hM hf).trans (by gcongr)
      _ ≤ ((K : ℝ≥0∞) + 1) * M * H * blockMeasure d A := by
          rw [← mul_assoc]
          gcongr
          exact le_mul_of_one_le_left zero_le le_add_self
      _ = _ := by rw [hK1]
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
    have h2 : ∫⁻ z, ‖blockOp e k f z‖ₑ ^ (2 : ℝ≥0∞).toReal ≤
        (((K : ℝ≥0∞) + 1) * M * H) ^ (2 : ℝ) * blockMeasure d A := by
      calc ∫⁻ z, ‖blockOp e k f z‖ₑ ^ (2 : ℝ≥0∞).toReal
          = ∫⁻ z, ‖blockOp e k f z‖ₑ ^ 2 := by simp
        _ ≤ K * M ^ 2 * (H ^ 2 * blockMeasure d A) :=
            (lintegral_blockOp_sq_le he hk hki hM hK hf hB hfin).trans (by gcongr)
        _ ≤ ((K : ℝ≥0∞) + 1) ^ 2 * M ^ 2 * (H ^ 2 * blockMeasure d A) := by
            gcongr
            calc (K : ℝ≥0∞) ≤ K + 1 := le_self_add
              _ ≤ (K + 1) ^ 2 := le_self_pow₀ le_add_self (by norm_num)
        _ = _ := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
            ring
    calc (∫⁻ z, ‖blockOp e k f z‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ ((((K : ℝ≥0∞) + 1) * M * H) ^ (2 : ℝ) * blockMeasure d A) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          gcongr
      _ = ((K : ℝ≥0∞) + 1) * M * H * blockMeasure d A ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
          norm_num
      _ = _ := by rw [hK1]

/-- Splitting a bounded sequence of functions along disjoint sets. -/
theorem enorm_blockOp_le_tsum (hki : ∀ i, Integrable (k i)) (hf : Measurable f) {B : ℝ}
    (hB : ∀ p, ‖f p‖ ≤ B) (S : ℤ → Set (ℕ × (Space d × ℝ))) (hS : ∀ j, MeasurableSet (S j))
    (hd : Pairwise (Function.onFun Disjoint S))
    (hcov : ∀ᵐ p ∂(blockMeasure d), f p ≠ 0 → p ∈ ⋃ j, S j) :
    ∀ᵐ z : Space d × ℝ, ‖blockOp e k f z‖ₑ ≤ ∑' j, ‖blockOp e k ((S j).indicator f) z‖ₑ := by
  set N : Set (ℕ × (Space d × ℝ)) := {p | f p ≠ 0} \ ⋃ j, S j with hN
  have hNm : MeasurableSet N :=
    (hf (measurableSet_singleton (0 : ℂ)).compl).diff (MeasurableSet.iUnion hS)
  have hN0 : blockMeasure d N = 0 := by
    refine measure_mono_null (fun p hp => ?_) hcov
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
    exact ⟨hp.1, hp.2⟩
  have hNn : ∀ n : ℕ, volume {z : Space d × ℝ | (n, z) ∈ N} = 0 := by
    intro n
    have h := (Measure.measure_prod_null hNm).1 hN0
    have h' := (ae_iff_of_countable).1 h n (by simp)
    exact h'
  have hshift : ∀ n : ℕ, ∀ᵐ z : Space d × ℝ, ∀ᵐ y : Space d, (n, (z.1 - y, z.2)) ∉ N := fun n =>
    ae_ae_shift_notMem (V := {z : Space d × ℝ | (n, z) ∈ N}) (measurable_prodMk_left hNm) (hNn n)
  have hall : ∀ᵐ z : Space d × ℝ, ∀ i, ∀ᵐ y : Space d, (e i, (z.1 - y, z.2)) ∉ N :=
    ae_all_iff.2 fun i => hshift (e i)
  filter_upwards [hall] with z hz
  have hsum : HasSum (fun j => blockOp e k ((S j).indicator f) z) (blockOp e k f z) := by
    refine hasSum_sum fun i _ => ?_
    have hmi : Measurable fun y : Space d => ((e i, (z.1 - y, z.2)) : ℕ × (Space d × ℝ)) := by
      fun_prop
    set R : ℤ → Set (Space d) := fun j => {y | (e i, (z.1 - y, z.2)) ∈ S j} with hR
    have hRm : ∀ j, MeasurableSet (R j) := fun j => hmi (hS j)
    have hint : Integrable fun y => k i y * f (e i, (z.1 - y, z.2)) :=
      (hki i).mul_bdd (c := B) (hf.comp hmi).aestronglyMeasurable
        (Eventually.of_forall fun y => hB _)
    have hRd : Pairwise (Function.onFun Disjoint R) := by
      intro j l hjl
      exact Disjoint.preimage _ (hd hjl)
    have h1 := hasSum_integral_iUnion (μ := volume) hRm hRd hint.integrableOn
    have h2 : ∫ y in ⋃ j, R j, k i y * f (e i, (z.1 - y, z.2)) =
        ∫ y, k i y * f (e i, (z.1 - y, z.2)) := by
      rw [← integral_indicator (MeasurableSet.iUnion hRm)]
      apply integral_congr_ae
      filter_upwards [hz i] with y hy
      by_cases hyR : y ∈ ⋃ j, R j
      · rw [indicator_of_mem hyR]
      · rw [indicator_of_notMem hyR]
        have h0 : f (e i, (z.1 - y, z.2)) = 0 := by
          by_contra hne
          refine hy ⟨hne, fun hmem => hyR ?_⟩
          simpa [hR] using hmem
        rw [h0, mul_zero]
    rw [h2] at h1
    refine h1.congr_fun ?_
    intro j
    rw [← integral_indicator (hRm j)]
    congr 1
    ext y
    by_cases hy : y ∈ R j
    · have hy' : (e i, (z.1 - y, z.2)) ∈ S j := hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
    · have hy' : (e i, (z.1 - y, z.2)) ∉ S j := hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy', mul_zero]
  rw [← hsum.tsum_eq]
  exact enorm_tsum_le_tsum_enorm

end

end ReverseSquareKnapp
