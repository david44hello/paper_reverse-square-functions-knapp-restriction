-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Plates

/-!
# Vector bounds for convolutions with kernels dominated by plates

If every kernel `k j` is dominated by a geometrically weighted series of normalized indicators of
dilated plates about `θ j`, with one common thickness, then `(f j) ↦ (k j ⋆ f j)` is bounded on
`L²(ℓ²)`, and on `L^p(ℓ²)`, `p = 2n/(n-1)`, up to the root of the logarithm of the maximal bound.
-/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-! ### Dilated plates -/

/-- The plate about `θ` dilated by the factor `r`. -/
def dilatedPlate {n : ℕ} (θ : Space n) (δ r : ℝ) : Set (Space n) :=
  {y | r⁻¹ • y ∈ plate θ δ}

lemma measurableSet_plate {n : ℕ} (θ : Space n) (δ : ℝ) : MeasurableSet (plate θ δ) := by
  have h1 : MeasurableSet {x : Space n | ‖x‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  have h2 : MeasurableSet {x : Space n | |⟪x, θ⟫| ≤ δ} := by
    refine measurableSet_le (Continuous.measurable ?_) measurable_const
    fun_prop
  exact h1.inter h2

lemma measurableSet_dilatedPlate {n : ℕ} (θ : Space n) (δ r : ℝ) :
    MeasurableSet (dilatedPlate θ δ r) :=
  (measurableSet_plate θ δ).preimage (measurable_const_smul r⁻¹)

lemma lintegral_comp_smul_space {n : ℕ} (F : Space n → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, F (r • x) = ENNReal.ofReal |(r ^ n)⁻¹| * ∫⁻ x, F x := by
  have h := lintegral_map_equiv (μ := (volume : Measure (Space n))) F
    (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
  have h2 := Measure.map_addHaar_smul (volume : Measure (Space n)) hr
  rw [finrank_euclideanSpace_fin] at h2
  change ∫⁻ x, F x ∂(Measure.map (r • ·) volume) = ∫⁻ x, F (r • x) at h
  rw [← h, h2, lintegral_smul_measure, smul_eq_mul]

/-- The average over a dilated plate. -/
noncomputable def dilatedAverage {n : ℕ} (θ : Space n) (δ r : ℝ) (G : Space n → ℝ≥0∞)
    (z : Space n) : ℝ≥0∞ :=
  (volume (dilatedPlate θ δ r))⁻¹ * ∫⁻ y in dilatedPlate θ δ r, G (z + y)

lemma dilatedAverage_eq {n : ℕ} (θ : Space n) (δ : ℝ) {r : ℝ} (hr : 0 < r) (G : Space n → ℝ≥0∞)
    (z : Space n) :
    dilatedAverage θ δ r G z = plateAverage θ δ (fun w => G ((-r) • w)) ((-r⁻¹) • z) := by
  have hc0 : ENNReal.ofReal |(r ^ n)⁻¹| ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hmem : ∀ u : Space n, r • u ∈ dilatedPlate θ δ r ↔ u ∈ plate θ δ := fun u => by
    simp [dilatedPlate, smul_smul, inv_mul_cancel₀ hr.ne']
  have hP := measurableSet_plate θ δ
  have hD := measurableSet_dilatedPlate θ δ r
  have h1 : volume (plate θ δ) = ENNReal.ofReal |(r ^ n)⁻¹| * volume (dilatedPlate θ δ r) := by
    rw [← lintegral_indicator_one hP, ← lintegral_indicator_one hD,
      ← lintegral_comp_smul_space _ hr.ne']
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ plate θ δ
    · simp [hu, (hmem u).2 hu]
    · simp [hu, mt (hmem u).1 hu]
  have h2 : ∫⁻ u in plate θ δ, G (z + r • u) =
      ENNReal.ofReal |(r ^ n)⁻¹| * ∫⁻ y in dilatedPlate θ δ r, G (z + y) := by
    rw [← lintegral_indicator hP, ← lintegral_indicator hD, ← lintegral_comp_smul_space _ hr.ne']
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ plate θ δ
    · simp [hu, (hmem u).2 hu]
    · simp [hu, mt (hmem u).1 hu]
  have h3 : ∀ u : Space n, (-r) • ((-r⁻¹) • z - u) = z + r • u := fun u => by
    rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ hr.ne', one_smul, neg_smul,
      sub_neg_eq_add]
  simp only [dilatedAverage, plateAverage, h3]
  rw [h1, h2, ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

lemma measurable_plateAverage {n : ℕ} (θ : Space n) (δ : ℝ) {F : Space n → ℝ≥0∞}
    (hF : Measurable F) : Measurable (plateAverage θ δ F) := by
  refine Measurable.const_mul ?_ _
  exact Measurable.lintegral_prod_right' (f := fun q : Space n × Space n => F (q.1 - q.2))
    (by fun_prop)

lemma measurable_dilatedAverage {n : ℕ} (θ : Space n) (δ r : ℝ) {G : Space n → ℝ≥0∞}
    (hG : Measurable G) : Measurable (dilatedAverage θ δ r G) := by
  refine Measurable.const_mul ?_ _
  exact Measurable.lintegral_prod_right' (f := fun q : Space n × Space n => G (q.1 + q.2))
    (by fun_prop)

/-- The maximal bound for dilated plates, from the one for plates of radius one. -/
lemma dilated_maximal {n m : ℕ} {θ : Fin m → Space n} {δ : ℝ} {L : ℝ≥0∞}
    (hmax : ∀ F : Space n → ℝ≥0∞, Measurable F →
      ∫⁻ x, (⨆ j, plateAverage (θ j) δ F x) ^ (n : ℝ) ≤ L * ∫⁻ x, F x ^ (n : ℝ))
    {r : ℝ} (hr : 0 < r) {G : Space n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, (⨆ j, dilatedAverage (θ j) δ r G z) ^ (n : ℝ) ≤ L * ∫⁻ z, G z ^ (n : ℝ) := by
  have hr1 : -r ≠ 0 := neg_ne_zero.2 hr.ne'
  have hr2 : -r⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hr.ne')
  have hcc : ENNReal.ofReal |((-r⁻¹) ^ n)⁻¹| * ENNReal.ofReal |((-r) ^ n)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← mul_inv, ← mul_pow, neg_mul_neg,
      inv_mul_cancel₀ hr.ne']
    simp
  simp only [dilatedAverage_eq _ δ hr]
  rw [lintegral_comp_smul_space (fun x => (⨆ j, plateAverage (θ j) δ (fun w => G ((-r) • w)) x) ^
    (n : ℝ)) hr2]
  calc _ ≤ ENNReal.ofReal |((-r⁻¹) ^ n)⁻¹| * (L * ∫⁻ x, G ((-r) • x) ^ (n : ℝ)) := by
        gcongr
        exact hmax _ (hG.comp (measurable_const_smul _))
    _ = (ENNReal.ofReal |((-r⁻¹) ^ n)⁻¹| * ENNReal.ofReal |((-r) ^ n)⁻¹|) *
          (L * ∫⁻ x, G x ^ (n : ℝ)) := by
        rw [lintegral_comp_smul_space (fun x => G x ^ (n : ℝ)) hr1]
        ring
    _ = _ := by rw [hcc, one_mul]

/-! ### Convolution with a Schwartz kernel -/

/-- Convolution with the Schwartz function `k`. -/
noncomputable def convOp {n : ℕ} (k : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) →L[ℂ] 𝓢(Space n, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k

lemma convOp_apply {n : ℕ} (k f : 𝓢(Space n, ℂ)) (x : Space n) :
    convOp k f x = ∫ y, k y * f (x - y) := by
  rw [convOp, SchwartzMap.convolution_apply]
  rfl

lemma fourier_convOp {n : ℕ} (k f : 𝓢(Space n, ℂ)) (ζ : Space n) :
    𝓕 (convOp k f) ζ = 𝓕 k ζ * 𝓕 f ζ := by
  rw [convOp, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  rfl

lemma enorm_convOp_sq_le {n : ℕ} (k f : 𝓢(Space n, ℂ)) (x : Space n) :
    ‖convOp k f x‖ₑ ^ 2 ≤ (∫⁻ y, ‖k y‖ₑ) * ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ^ 2 := by
  have hk : Measurable fun y => ‖k y‖ₑ := k.continuous.measurable.enorm
  have hf : Measurable fun y => ‖f (x - y)‖ₑ :=
    (f.continuous.comp (continuous_const.sub continuous_id)).measurable.enorm
  have h1 : ‖convOp k f x‖ₑ ≤ ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ := by
    rw [convOp_apply]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    exact lintegral_congr fun y => enorm_mul _ _
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun y => ‖k y‖ₑ ^ (1 / 2 : ℝ)) (g := fun y => ‖k y‖ₑ ^ (1 / 2 : ℝ) * ‖f (x - y)‖ₑ)
    (hk.pow_const _).aemeasurable ((hk.pow_const _).mul hf).aemeasurable
  have e1 : ∀ y, ((fun y => ‖k y‖ₑ ^ (1 / 2 : ℝ)) *
      fun y => ‖k y‖ₑ ^ (1 / 2 : ℝ) * ‖f (x - y)‖ₑ) y = ‖k y‖ₑ * ‖f (x - y)‖ₑ := fun y => by
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ y, (‖k y‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ‖k y‖ₑ := fun y => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ y, (‖k y‖ₑ ^ (1 / 2 : ℝ) * ‖f (x - y)‖ₑ) ^ (2 : ℝ) = ‖k y‖ₑ * ‖f (x - y)‖ₑ ^ 2 :=
    fun y => by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [e1, e2, e3] at h2
  calc ‖convOp k f x‖ₑ ^ 2 ≤ ((∫⁻ y, ‖k y‖ₑ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact h1.trans h2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Moving the convolution to the test function. -/
lemma lintegral_conv_mul {n : ℕ} (k f : 𝓢(Space n, ℂ)) {G : Space n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, (∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ^ 2) * G x =
      ∫⁻ z, ‖f z‖ₑ ^ 2 * ∫⁻ y, ‖k y‖ₑ * G (z + y) := by
  have hk : Measurable fun y => ‖k y‖ₑ := k.continuous.measurable.enorm
  have hf : Measurable fun y => ‖f y‖ₑ := f.continuous.measurable.enorm
  calc _ = ∫⁻ x, ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ^ 2 * G x := by
        refine lintegral_congr fun x => (lintegral_mul_const _ ?_).symm
        exact hk.mul ((hf.comp (measurable_const.sub measurable_id)).pow_const 2)
    _ = ∫⁻ y, ∫⁻ x, ‖k y‖ₑ * ‖f (x - y)‖ₑ ^ 2 * G x := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact ((hk.comp measurable_snd).mul
          ((hf.comp (measurable_fst.sub measurable_snd)).pow_const 2)).mul (hG.comp measurable_fst)
    _ = ∫⁻ y, ∫⁻ z, ‖k y‖ₑ * ‖f z‖ₑ ^ 2 * G (z + y) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_add_right_eq_self (μ := (volume : Measure (Space n))) _ y]
        simp
    _ = ∫⁻ z, ∫⁻ y, ‖k y‖ₑ * ‖f z‖ₑ ^ 2 * G (z + y) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact ((hk.comp measurable_fst).mul ((hf.comp measurable_snd).pow_const 2)).mul
          (hG.comp (measurable_snd.add measurable_fst))
    _ = _ := by
        refine lintegral_congr fun z => ?_
        have hm : Measurable fun y => ‖k y‖ₑ * G (z + y) :=
          hk.mul (hG.comp (measurable_const.add measurable_id))
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun y => by ring

/-! ### Kernels dominated by plates -/

/-- The kernel `k` is dominated by a geometrically weighted series of normalized indicators of the
plates of radii `2^i s` and relative thickness `δ` about `θ`. -/
structure PlateDominated {n : ℕ} (k : 𝓢(Space n, ℂ)) (θ : Space n) (s δ : ℝ) (C : ℝ≥0) :
    Prop where
  l1 : ∫⁻ y, ‖k y‖ₑ ≤ C
  dom : ∀ y, ‖k y‖ₑ ≤ ∑' i : ℕ, C * 2⁻¹ ^ i * ((volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ *
    (dilatedPlate θ δ (2 ^ i * s)).indicator 1 y)

lemma PlateDominated.lintegral_le {n : ℕ} {k : 𝓢(Space n, ℂ)} {θ : Space n} {s δ : ℝ} {C : ℝ≥0}
    (h : PlateDominated k θ s δ C) {G : Space n → ℝ≥0∞} (hG : Measurable G) (z : Space n) :
    ∫⁻ y, ‖k y‖ₑ * G (z + y) ≤
      ∑' i : ℕ, C * 2⁻¹ ^ i * dilatedAverage θ δ (2 ^ i * s) G z := by
  have hGz : Measurable fun y => G (z + y) := hG.comp (measurable_const.add measurable_id)
  have hD := fun i : ℕ => measurableSet_dilatedPlate θ δ (2 ^ i * s)
  calc _ ≤ ∫⁻ y, ∑' i : ℕ, C * 2⁻¹ ^ i * ((volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ *
          (dilatedPlate θ δ (2 ^ i * s)).indicator (fun y => G (z + y)) y) := by
        refine lintegral_mono fun y => ?_
        rw [← tsum_congr (β := ℕ) (f := fun i => C * 2⁻¹ ^ i *
          ((volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ *
            (dilatedPlate θ δ (2 ^ i * s)).indicator 1 y) * G (z + y)), ENNReal.tsum_mul_right]
        · exact mul_le_mul_left (h.dom y) _
        · intro i
          by_cases hy : y ∈ dilatedPlate θ δ (2 ^ i * s)
          · simp [hy, mul_assoc]
          · simp [hy]
    _ = _ := by
        rw [lintegral_tsum fun i => (((hGz.indicator (hD i)).const_mul _).const_mul _).aemeasurable]
        refine tsum_congr fun i => ?_
        rw [lintegral_const_mul _ ((hGz.indicator (hD i)).const_mul _),
          lintegral_const_mul _ (hGz.indicator (hD i)), lintegral_indicator (hD i)]
        rfl

/-- The sum of squares of a family, with values in `[0, ∞]`. -/
noncomputable def sumSq {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (x : Space n) : ℝ≥0∞ :=
  ∑ j, ‖f j x‖ₑ ^ 2

lemma measurable_sumSq {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) : Measurable (sumSq f) :=
  Finset.measurable_sum _ fun j _ => (f j).continuous.measurable.enorm.pow_const 2

lemma lintegral_sumSq_ne_top {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) :
    ∫⁻ x, sumSq f x ≠ ⊤ := by
  simp only [sumSq]
  rw [lintegral_finsetSum _ fun j _ => (f j).continuous.measurable.enorm.pow_const 2]
  refine ENNReal.sum_ne_top.2 fun j _ => ?_
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    ((f j).eLpNorm_lt_top 2 volume)
  simpa using h.ne

lemma lintegral_sumSq_rpow_ne_top {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, sumSq f x ^ q ≠ ⊤ := by
  set B : ℝ≥0∞ := ∑ j, ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 (f j)) ^ 2 with hB
  have hBt : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hle : ∀ x, sumSq f x ≤ B := fun x => by
    refine Finset.sum_le_sum fun j _ => ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ (f j) x)
  refine ne_top_of_le_ne_top (b := B ^ (q - 1) * ∫⁻ x, sumSq f x)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hBt)
      (lintegral_sumSq_ne_top f)) ?_
  rw [← lintegral_const_mul _ (measurable_sumSq f)]
  refine lintegral_mono fun x => ?_
  calc sumSq f x ^ q = sumSq f x ^ (q - 1) * sumSq f x := by
        nth_rewrite 3 [← ENNReal.rpow_one (sumSq f x)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    _ ≤ _ := by
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (hle x) (by linarith)) _

lemma lintegral_sumSq_convOp_mul_le {n m : ℕ} {k : Fin m → 𝓢(Space n, ℂ)} {C : ℝ≥0}
    (hk : ∀ j, ∫⁻ y, ‖k j y‖ₑ ≤ C) (f : Fin m → 𝓢(Space n, ℂ)) {G : Space n → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, sumSq (fun j => convOp (k j) (f j)) x * G x ≤
      C * ∑ j, ∫⁻ z, ‖f j z‖ₑ ^ 2 * ∫⁻ y, ‖k j y‖ₑ * G (z + y) := by
  calc _ ≤ ∫⁻ x, ∑ j, C * ((∫⁻ y, ‖k j y‖ₑ * ‖f j (x - y)‖ₑ ^ 2) * G x) := by
        refine lintegral_mono fun x => ?_
        rw [sumSq, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_left ((enorm_convOp_sq_le (k j) (f j) x).trans
          (mul_le_mul_left (hk j) _)) _
    _ = _ := by
        have hm : ∀ j, Measurable fun x => (∫⁻ y, ‖k j y‖ₑ * ‖f j (x - y)‖ₑ ^ 2) * G x := by
          intro j
          refine Measurable.mul ?_ hG
          refine Measurable.lintegral_prod_right'
            (f := fun q : Space n × Space n => ‖k j q.2‖ₑ * ‖f j (q.1 - q.2)‖ₑ ^ 2) ?_
          exact ((k j).continuous.measurable.enorm.comp measurable_snd).mul
            (((f j).continuous.measurable.enorm.comp
              (measurable_fst.sub measurable_snd)).pow_const 2)
        rw [lintegral_finsetSum _ fun j _ => (hm j).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_const_mul _ (hm j), lintegral_conv_mul _ _ hG]

/-- The bound on `L²(ℓ²)`. -/
lemma lintegral_sumSq_convOp_le {n m : ℕ} {k : Fin m → 𝓢(Space n, ℂ)} {C : ℝ≥0}
    (hk : ∀ j, ∫⁻ y, ‖k j y‖ₑ ≤ C) (f : Fin m → 𝓢(Space n, ℂ)) :
    ∫⁻ x, sumSq (fun j => convOp (k j) (f j)) x ≤ C ^ 2 * ∫⁻ x, sumSq f x := by
  have h := lintegral_sumSq_convOp_mul_le hk f (G := fun _ => 1) measurable_const
  simp only [mul_one] at h
  refine h.trans ?_
  have hf : ∀ j, Measurable fun x => ‖f j x‖ₑ ^ 2 := fun j =>
    (f j).continuous.measurable.enorm.pow_const 2
  calc (C : ℝ≥0∞) * ∑ j, ∫⁻ z, ‖f j z‖ₑ ^ 2 * ∫⁻ y, ‖k j y‖ₑ
      ≤ C * ∑ j, ∫⁻ z, ‖f j z‖ₑ ^ 2 * C := by
        gcongr with j _ z
        exact hk j
    _ = _ := by
        simp only [sumSq]
        rw [lintegral_finsetSum _ fun j _ => hf j, pow_two, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_mul_const _ (hf j), mul_comm]

lemma tsum_two_inv_pow : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i = 2 := by
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- The bound on `L^p(ℓ²)`, `p = 2n/(n-1)`, by duality with the maximal function on `Lⁿ`. -/
lemma lintegral_sumSq_convOp_rpow_le {n m : ℕ} (hn : 2 ≤ n) {k : Fin m → 𝓢(Space n, ℂ)}
    {θ : Fin m → Space n} {s δ : ℝ} (hs : 0 < s) {C : ℝ≥0}
    (hk : ∀ j, PlateDominated (k j) (θ j) s δ C) {L : ℝ≥0∞}
    (hmax : ∀ F : Space n → ℝ≥0∞, Measurable F →
      ∫⁻ x, (⨆ j, plateAverage (θ j) δ F x) ^ (n : ℝ) ≤ L ^ (n : ℝ) * ∫⁻ x, F x ^ (n : ℝ))
    (f : Fin m → 𝓢(Space n, ℂ)) :
    ∫⁻ x, sumSq (fun j => convOp (k j) (f j)) x ^ ((n : ℝ) / (n - 1)) ≤
      (2 * C ^ 2 * L) ^ ((n : ℝ) / (n - 1)) * ∫⁻ x, sumSq f x ^ ((n : ℝ) / (n - 1)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : (0 : ℝ) < n - 1 := by linarith
  set q : ℝ := (n : ℝ) / (n - 1) with hq
  have hq0 : 0 < q := by positivity
  have hconj : q.HolderConjugate n := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [hq, lt_div_iff₀ hd]; linarith, ?_⟩
    rw [hq]; field_simp; ring
  set H := sumSq (fun j => convOp (k j) (f j)) with hH
  have hHm : Measurable H := measurable_sumSq _
  set G : Space n → ℝ≥0∞ := fun x => H x ^ (1 / ((n : ℝ) - 1)) with hGdef
  have hGm : Measurable G := hHm.pow_const _
  have hHG : ∀ x, H x * G x = H x ^ q := fun x => by
    have : q = 1 + 1 / ((n : ℝ) - 1) := by rw [hq]; field_simp; ring
    rw [this, ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity), ENNReal.rpow_one]
  have hGn : ∀ x, G x ^ (n : ℝ) = H x ^ q := fun x => by
    rw [hGdef, ← ENNReal.rpow_mul]
    congr 1
    rw [hq]; field_simp
  set M : ℕ → Space n → ℝ≥0∞ := fun i z => ⨆ j, dilatedAverage (θ j) δ (2 ^ i * s) G z with hM
  have hMm : ∀ i, Measurable (M i) := fun i =>
    Measurable.iSup fun j => measurable_dilatedAverage _ _ _ hGm
  set I := ∫⁻ x, H x ^ q with hI
  set J := ∫⁻ x, sumSq f x ^ q with hJ
  have hMi : ∀ i, ∫⁻ z, sumSq f z * M i z ≤ J ^ (1 / q) * (L * I ^ (1 / (n : ℝ))) := by
    intro i
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (measurable_sumSq f).aemeasurable
      (hMm i).aemeasurable).trans (mul_le_mul_right ?_ _)
    have h := dilated_maximal hmax (r := 2 ^ i * s) (by positivity) hGm
    simp only [hGn] at h
    calc _ ≤ (L ^ (n : ℝ) * I) ^ (1 / (n : ℝ)) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hn0.ne', ENNReal.rpow_one]
  have hmain : I ≤ 2 * C ^ 2 * L * J ^ (1 / q) * I ^ (1 / (n : ℝ)) := by
    calc I = ∫⁻ x, H x * G x := lintegral_congr fun x => (hHG x).symm
      _ ≤ C * ∑ j, ∫⁻ z, ‖f j z‖ₑ ^ 2 * ∫⁻ y, ‖k j y‖ₑ * G (z + y) :=
          lintegral_sumSq_convOp_mul_le (fun j => (hk j).l1) f hGm
      _ ≤ C * ∑ j, ∫⁻ z, ‖f j z‖ₑ ^ 2 * ∑' i : ℕ, C * 2⁻¹ ^ i * M i z := by
          gcongr with j _ z
          refine ((hk j).lintegral_le hGm z).trans (ENNReal.tsum_le_tsum fun i => ?_)
          gcongr
          exact le_iSup (fun j => dilatedAverage (θ j) δ (2 ^ i * s) G z) j
      _ = C * ∫⁻ z, ∑' i : ℕ, C * 2⁻¹ ^ i * (sumSq f z * M i z) := by
          have hm : ∀ j, Measurable fun z => ‖f j z‖ₑ ^ 2 * ∑' i : ℕ, C * 2⁻¹ ^ i * M i z :=
            fun j => ((f j).continuous.measurable.enorm.pow_const 2).mul
              (Measurable.tsum fun i => (hMm i).const_mul _)
          rw [← lintegral_finsetSum _ fun j _ => hm j]
          congr 1
          refine lintegral_congr fun z => ?_
          rw [← Finset.sum_mul, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun i => by rw [sumSq]; ring
      _ = C * ∑' i : ℕ, C * 2⁻¹ ^ i * ∫⁻ z, sumSq f z * M i z := by
          have hm : ∀ i, Measurable fun z => sumSq f z * M i z := fun i =>
            (measurable_sumSq f).mul (hMm i)
          rw [lintegral_tsum fun i => ((hm i).const_mul _).aemeasurable]
          congr 1
          exact tsum_congr fun i => lintegral_const_mul _ (hm i)
      _ ≤ C * ∑' i : ℕ, C * 2⁻¹ ^ i * (J ^ (1 / q) * (L * I ^ (1 / (n : ℝ)))) := by
          gcongr with i
          exact hMi i
      _ = _ := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_two_inv_pow]
          ring
  have hIfin : I ≠ ⊤ := lintegral_sumSq_rpow_ne_top _ hconj.lt.le
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0]; exact zero_le
  have hsplit : I = I ^ (1 / q) * I ^ (1 / (n : ℝ)) := by
    rw [← ENNReal.rpow_add _ _ h0 hIfin]
    have := hconj.inv_add_inv_eq_one
    rw [one_div, one_div, this, ENNReal.rpow_one]
  have hc0 : I ^ (1 / (n : ℝ)) ≠ 0 := by simp [h0, hIfin]
  have hct : I ^ (1 / (n : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin
  have h1 : I ^ (1 / q) ≤ 2 * C ^ 2 * L * J ^ (1 / q) := by
    nth_rewrite 1 [hsplit] at hmain
    exact (ENNReal.mul_le_mul_iff_left hc0 hct).1 hmain
  calc I = (I ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (2 * C ^ 2 * L * J ^ (1 / q)) ^ q := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul (x := J),
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

end ReverseSquareKnapp.Intermediate
