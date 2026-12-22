-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Intermediate.Dilate

/-!
# Kernels for the spatial caps

For every angular patch `K` there is a larger one `K'`, and for every direction `θ ∈ K` a Schwartz
kernel whose transform is one on the cap about `θ` over `K`, vanishes off a larger cap over `K'`,
and which is dominated by plates about `θ`.
-/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-! ### The scaling maps -/

/-- The linear map that scales by `a` orthogonally to `θ` and by `b` along `θ`, followed by the
isometry `O`. -/
noncomputable def capScale {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (θ : Space n) (a b : ℝ) :
    Space n →ₗ[ℝ] Space n :=
  O.toLinearEquiv.toLinearMap ∘ₗ
    (a • LinearMap.id + (b - a) • ((LinearMap.toSpanSingleton ℝ (Space n) θ) ∘ₗ innerₛₗ ℝ θ))

lemma capScale_apply {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (θ : Space n) (a b : ℝ) (ξ : Space n) :
    capScale O θ a b ξ = O (a • ξ + ((b - a) * ⟪ξ, θ⟫) • θ) := by
  simp [capScale, smul_smul, real_inner_comm]

lemma inner_capScale {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {θ : Space n} (hθ : ‖θ‖ = 1)
    (a b a' b' : ℝ) (ξ X : Space n) :
    ⟪capScale O θ a b ξ, capScale O θ a' b' X⟫ =
      a * a' * (⟪ξ, X⟫ - ⟪ξ, θ⟫ * ⟪X, θ⟫) + b * b' * (⟪ξ, θ⟫ * ⟪X, θ⟫) := by
  have h1 : ⟪θ, θ⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  rw [capScale_apply, capScale_apply, O.inner_map_map]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1,
    real_inner_comm X θ]
  ring

lemma inner_capScale_inv {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ξ X : Space n) :
    ⟪capScale O θ a b ξ, capScale O θ a⁻¹ b⁻¹ X⟫ = ⟪ξ, X⟫ := by
  rw [inner_capScale O hθ, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
  ring

lemma norm_sq_capScale {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {θ : Space n} (hθ : ‖θ‖ = 1)
    (a b : ℝ) (ξ : Space n) :
    ‖capScale O θ a b ξ‖ ^ 2 = a ^ 2 * (‖ξ‖ ^ 2 - ⟪ξ, θ⟫ ^ 2) + b ^ 2 * ⟪ξ, θ⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_capScale O hθ, real_inner_self_eq_norm_sq]
  ring

lemma inner_capScale_axis {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {θ : Space n} (hθ : ‖θ‖ = 1)
    (a b : ℝ) (ξ : Space n) : ⟪capScale O θ a b ξ, O θ⟫ = b * ⟪ξ, θ⟫ := by
  have h1 : ⟪θ, θ⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  rw [capScale_apply, O.inner_map_map, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    h1]
  ring

lemma exists_isometry_apply {n : ℕ} {θ e : Space n} (hθ : ‖θ‖ = 1) (he : ‖e‖ = 1) :
    ∃ O : Space n ≃ₗᵢ[ℝ] Space n, O θ = e :=
  ⟨(ℝ ∙ (θ - e))ᗮ.reflection, Submodule.reflection_sub (hθ.trans he.symm)⟩

/-! ### Elementary geometry of caps -/

lemma abs_inner_unit_le {n : ℕ} {θ : Space n} (hθ : ‖θ‖ = 1) (ξ : Space n) : |⟪ξ, θ⟫| ≤ ‖ξ‖ := by
  simpa [hθ] using abs_real_inner_le_norm ξ θ

lemma norm_direction_sub_sq {n : ℕ} {θ ξ : Space n} (hθ : ‖θ‖ = 1) (hξ : 0 < ‖ξ‖) :
    ‖‖ξ‖⁻¹ • ξ - θ‖ ^ 2 = 2 - 2 * (⟪ξ, θ⟫ / ‖ξ‖) := by
  have h1 : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ.ne']
  rw [norm_sub_sq_real, h1, hθ, real_inner_smul_left]
  field_simp
  ring

/-- The scaled cap lies in a fixed compact set. -/
lemma cap_forward {n : ℕ} {K : Set (Space n)} {h c₁ C₁ C₀ : ℝ} {θ ξ : Space n} (hθ : ‖θ‖ = 1)
    (hc₁ : 0 < c₁) (hh : 0 < h) (hC₀ : C₀ ^ 2 * h ≤ 1)
    (hξ : ξ ∈ spatialCap K h c₁ C₁ (C₀ * √h) θ) :
    c₁ / 2 ≤ h * ⟪ξ, θ⟫ ∧
      h * (‖ξ‖ ^ 2 - ⟪ξ, θ⟫ ^ 2) + h ^ 2 * ⟪ξ, θ⟫ ^ 2 ≤ (|C₁| * (1 + |C₀|)) ^ 2 := by
  obtain ⟨h1, h2, -, h4⟩ := hξ
  have hr : 0 < ‖ξ‖ := pos_of_mul_pos_right (hc₁.trans_le h1) hh.le
  have hu := norm_direction_sub_sq hθ hr
  set u := ‖‖ξ‖⁻¹ • ξ - θ‖ ^ 2 with hudef
  set r := ‖ξ‖ with hrdef
  set x := ⟪ξ, θ⟫ with hxdef
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ C₀ ^ 2 * h := by
    calc u ≤ (C₀ * √h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hh.le]
  have hx : x = r * (1 - u / 2) := by rw [hu]; field_simp; ring
  have hxr : x ^ 2 ≤ r ^ 2 := by
    rw [sq_le_sq, abs_of_pos hr]; exact abs_inner_unit_le hθ ξ
  have hC₁ : 0 ≤ C₁ := (hc₁.le.trans h1).trans h2
  have hr2 : (h * r) ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  constructor
  · rw [hx]
    have : h * (r * (1 - u / 2)) = h * r * (1 - u / 2) := by ring
    rw [this]
    nlinarith [mul_pos hh hr]
  · have e1 : r ^ 2 - x ^ 2 ≤ r ^ 2 * (C₀ ^ 2 * h) := by
      have : r ^ 2 - x ^ 2 = r ^ 2 * (u - u ^ 2 / 4) := by rw [hx]; ring
      rw [this]
      gcongr
      nlinarith [sq_nonneg u]
    calc h * (r ^ 2 - x ^ 2) + h ^ 2 * x ^ 2 ≤ h * (r ^ 2 * (C₀ ^ 2 * h)) + h ^ 2 * r ^ 2 := by
          gcongr
      _ = (h * r) ^ 2 * (1 + C₀ ^ 2) := by ring
      _ ≤ C₁ ^ 2 * (1 + C₀ ^ 2) := by gcongr
      _ ≤ (|C₁| * (1 + |C₀|)) ^ 2 := by
          rw [mul_pow, sq_abs]
          gcongr
          nlinarith [abs_nonneg C₀, sq_abs C₀]

/-- A point whose scaling lies in a fixed bounded set away from the hyperplane lies in a cap. -/
lemma cap_backward {n : ℕ} {h a T : ℝ} {θ ξ : Space n} (hθ : ‖θ‖ = 1) (ha : 0 < a) (hT : 0 < T)
    (hh : 0 < h) (hh1 : h ≤ 1) (h1 : a < h * ⟪ξ, θ⟫)
    (h2 : h * (‖ξ‖ ^ 2 - ⟪ξ, θ⟫ ^ 2) + h ^ 2 * ⟪ξ, θ⟫ ^ 2 < T ^ 2) :
    a ≤ h * ‖ξ‖ ∧ h * ‖ξ‖ ≤ T ∧ ‖‖ξ‖⁻¹ • ξ - θ‖ ≤ 2 * T / a * √h := by
  have hx0 : 0 < ⟪ξ, θ⟫ := pos_of_mul_pos_right (ha.trans h1) hh.le
  have hxr : ⟪ξ, θ⟫ ≤ ‖ξ‖ := (le_abs_self _).trans (abs_inner_unit_le hθ ξ)
  have hr : 0 < ‖ξ‖ := hx0.trans_le hxr
  have hu := norm_direction_sub_sq hθ hr
  have hu0 : 0 ≤ ‖‖ξ‖⁻¹ • ξ - θ‖ := norm_nonneg _
  set u := ‖‖ξ‖⁻¹ • ξ - θ‖ with hudef
  set r := ‖ξ‖ with hrdef
  set x := ⟪ξ, θ⟫ with hxdef
  have hxx : x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hx0.le hxr 2
  have hD : 0 ≤ r ^ 2 - x ^ 2 := by linarith
  refine ⟨h1.le.trans (by gcongr), ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ hT.le
    nlinarith [mul_nonneg (mul_nonneg hh.le (sub_nonneg.2 hh1)) hD]
  · refine le_of_sq_le_sq ?_ (by positivity)
    have hahr : a ≤ h * r := h1.le.trans (by gcongr)
    have hDT : h * (r ^ 2 - x ^ 2) ≤ T ^ 2 := by nlinarith [sq_nonneg (h * x)]
    have e1 : u ^ 2 * r ^ 2 ≤ 2 * (r ^ 2 - x ^ 2) := by
      have : u ^ 2 * r ^ 2 = 2 * r ^ 2 - 2 * x * r := by rw [hu]; field_simp
      rw [this]
      nlinarith
    have e2 : u ^ 2 * a ^ 2 ≤ 2 * T ^ 2 * h := by
      calc u ^ 2 * a ^ 2 ≤ u ^ 2 * (h * r) ^ 2 := by gcongr
        _ = h ^ 2 * (u ^ 2 * r ^ 2) := by ring
        _ ≤ h ^ 2 * (2 * (r ^ 2 - x ^ 2)) := by gcongr
        _ = 2 * h * (h * (r ^ 2 - x ^ 2)) := by ring
        _ ≤ 2 * h * T ^ 2 := by gcongr
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hh.le, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg T) hh.le]

lemma spatialCap_mono {n : ℕ} {K : Set (Space n)} {h c₁ C₁ ϱ c₁' C₁' ϱ' : ℝ} {θ : Space n}
    (h1 : c₁' ≤ c₁) (h2 : C₁ ≤ C₁') (h3 : ϱ ≤ ϱ') :
    spatialCap K h c₁ C₁ ϱ θ ⊆ spatialCap K h c₁' C₁' ϱ' θ :=
  fun _ hξ => ⟨h1.trans hξ.1, hξ.2.1.trans h2, hξ.2.2.1, hξ.2.2.2.trans h3⟩

/-! ### Cutoffs -/

/-- A Schwartz function that is one on `t` and vanishes off the bounded open set `s`, both in the
frequency variable `2πζ`. -/
lemma exists_symbol {n : ℕ} {s t : Set (Space n)} (hs : IsOpen s) (hb : Bornology.IsBounded s)
    (ht : IsClosed t) (hts : t ⊆ s) :
    ∃ m : 𝓢(Space n, ℂ), (∀ ζ, m ζ ≠ 0 → (2 * Real.pi) • ζ ∈ s) ∧
      ∀ ζ, (2 * Real.pi) • ζ ∈ t → m ζ = 1 := by
  obtain ⟨g, hg, -, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hs ht hts
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hzero : ∀ ζ : Space n, (2 * Real.pi) • ζ ∉ s → g ((2 * Real.pi) • ζ) = 0 := fun ζ hζ => by
    rw [← hsupp] at hζ
    exact Function.notMem_support.1 hζ
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hcs : HasCompactSupport fun ζ : Space n => (g ((2 * Real.pi) • ζ) : ℂ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (R / (2 * Real.pi)))
      fun ζ hζ => ?_
    rw [hzero ζ fun hmem => hζ ?_, ofReal_zero]
    have := hR hmem
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hπ.le] at this
    rw [mem_closedBall_zero_iff, le_div_iff₀ hπ, mul_comm]
    exact this
  refine ⟨hcs.toSchwartzMap (ofRealCLM.contDiff.comp (hg.comp (contDiff_const_smul _))),
    fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · by_contra hmem
    refine hζ ?_
    change (g ((2 * Real.pi) • ζ) : ℂ) = 0
    rw [hzero ζ hmem, ofReal_zero]
  · change (g ((2 * Real.pi) • ζ) : ℂ) = 1
    rw [(hone _).1 hζ, ofReal_one]

/-! ### The kernels -/

/-- For every direction in `K` there is a kernel dominated by plates, with transform one on the cap
over `K` and vanishing off the cap over `K'`. -/
def HasCapKernels {n : ℕ} (K K' : Set (Space n)) (h c₁ C₁ ϱ c₁' C₁' ϱ' s δ : ℝ) (C : ℝ≥0) : Prop :=
  ∀ θ ∈ K, ∃ k : 𝓢(Space n, ℂ), PlateDominated k θ s δ C ∧
    (∀ ζ, 𝓕 k ζ ≠ 0 → (2 * Real.pi) • ζ ∈ spatialCap K' h c₁' C₁' ϱ' θ) ∧
    ∀ ζ, (2 * Real.pi) • ζ ∈ spatialCap K h c₁ C₁ ϱ θ → 𝓕 k ζ = 1

lemma capKernels_small {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)} (hK : ∀ θ ∈ K, ‖θ‖ = 1) {ε : ℝ}
    (hε : 0 < ε) {c₁ : ℝ} (C₁ C₀ : ℝ) (hc₁ : 0 < c₁) :
    ∃ h₀ c₁' C₁' C₀' : ℝ, ∃ C : ℝ≥0, 0 < h₀ ∧ 0 < c₁' ∧ ∀ h, 0 < h → h < 1 → h < h₀ →
      HasCapKernels K (Metric.cthickening ε K ∩ Metric.sphere 0 1) h c₁ C₁ (C₀ * √h) c₁' C₁'
        (C₀' * √h) (√h) (√h) C := by
  set e : Space n := EuclideanSpace.single ⟨0, by omega⟩ 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  set a : ℝ := c₁ / 4 with ha
  have ha0 : 0 < a := by positivity
  set R : ℝ := |C₁| * (1 + |C₀|) with hR
  have hR0 : 0 ≤ R := by positivity
  have hcontin : Continuous fun η : Space n => ⟪η, e⟫ := by fun_prop
  obtain ⟨m, hm0, hm1⟩ := exists_symbol (n := n) (s := {η | a < ⟪η, e⟫ ∧ ‖η‖ < R + 1})
    (t := {η | c₁ / 2 ≤ ⟪η, e⟫ ∧ ‖η‖ ≤ R})
    ((isOpen_lt continuous_const hcontin).inter (isOpen_lt continuous_norm continuous_const))
    ((Metric.isBounded_ball (x := (0 : Space n)) (r := R + 1)).subset fun η hη => by
      simpa using hη.2)
    ((isClosed_le continuous_const hcontin).inter (isClosed_le continuous_norm continuous_const))
    (fun η hη => ⟨by linarith [hη.1], by linarith [hη.2]⟩)
  obtain ⟨C, hC⟩ := exists_plateDominated m
  have hT : 0 < R + 1 := by linarith
  refine ⟨min (1 / (C₀ ^ 2 + 1)) ((ε * a / (2 * (R + 1))) ^ 2), a, R + 1, 2 * (R + 1) / a, C,
    by positivity, ha0, fun h hh hh1 hh0 θ hθK => ?_⟩
  have hθ := hK θ hθK
  obtain ⟨O, hO⟩ := exists_isometry_apply hθ he1
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1.le
  have hss : √h ^ 2 = h := Real.sq_sqrt hh.le
  have hAB := inner_capScale_inv O hθ hs.ne' hh.ne'
  have hA : LinearMap.det (capScale O θ (√h) h) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (det_mul_det_of_inner hAB)
  have hC₀h : C₀ ^ 2 * h ≤ 1 := by
    have : h ≤ 1 / (C₀ ^ 2 + 1) := hh0.le.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hεh : 2 * (R + 1) / a * √h ≤ ε := by
    have : √h ≤ ε * a / (2 * (R + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hh0.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ ha0]
    linarith
  have hFk : ∀ ζ, 𝓕 (𝓕⁻ (compLinear m hA)) ζ = m (capScale O θ (√h) h ζ) := fun ζ => by
    rw [FourierTransform.fourier_fourierInv_eq, compLinear_apply]
  have hinner : ∀ ξ, ⟪capScale O θ (√h) h ξ, e⟫ = h * ⟪ξ, θ⟫ := fun ξ => by
    rw [← hO, inner_capScale_axis O hθ]
  have hnorm : ∀ ξ, ‖capScale O θ (√h) h ξ‖ ^ 2 =
      h * (‖ξ‖ ^ 2 - ⟪ξ, θ⟫ ^ 2) + h ^ 2 * ⟪ξ, θ⟫ ^ 2 := fun ξ => by
    rw [norm_sq_capScale O hθ, hss]
  refine ⟨𝓕⁻ (compLinear m hA), hC _ _ hA hAB θ (√h) (√h) hs ?_ ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · intro X hX
    have hX2 : ‖capScale O θ (√h)⁻¹ h⁻¹ X‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hX
    rw [norm_sq_capScale O hθ, inv_pow, inv_pow, hss] at hX2
    have hxX : ⟪X, θ⟫ ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [sq_le_sq, abs_norm]; exact abs_inner_unit_le hθ X
    have h3 : h * (‖X‖ ^ 2 - ⟪X, θ⟫ ^ 2) + ⟪X, θ⟫ ^ 2 ≤ h ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX2 (sq_nonneg h)
      calc _ = h ^ 2 * (h⁻¹ * (‖X‖ ^ 2 - ⟪X, θ⟫ ^ 2) + (h ^ 2)⁻¹ * ⟪X, θ⟫ ^ 2) := by field_simp
        _ ≤ _ := by simpa using this
    have h4 : ⟪X, θ⟫ ^ 2 ≤ h ^ 2 := by nlinarith
    have h5 : ‖X‖ ^ 2 ≤ h := by nlinarith
    constructor
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one]
      exact Real.le_sqrt_of_sq_le h5
    · rw [real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs,
        Real.mul_self_sqrt hh.le]
      exact abs_le_of_sq_le_sq h4 hh.le
  · rintro X ⟨h3, h4⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one] at h3
    rw [real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs,
      Real.mul_self_sqrt hh.le] at h4
    have h5 : ‖X‖ ^ 2 ≤ h := by
      rw [← hss]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h6 : ⟪X, θ⟫ ^ 2 ≤ h ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    refine le_of_sq_le_sq ?_ zero_le_two
    rw [norm_sq_capScale O hθ, inv_pow, inv_pow, hss]
    have e1 : h⁻¹ * (‖X‖ ^ 2 - ⟪X, θ⟫ ^ 2) ≤ 1 := by
      rw [inv_mul_le_iff₀ hh, mul_one]; nlinarith [sq_nonneg ⟪X, θ⟫]
    have e2 : (h ^ 2)⁻¹ * ⟪X, θ⟫ ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact h6
    linarith
  · rw [hFk] at hζ
    have hmem := hm0 _ hζ
    rw [← map_smul] at hmem
    obtain ⟨h3, h4⟩ := hmem
    rw [hinner] at h3
    have h5 := pow_lt_pow_left₀ h4 (norm_nonneg _) two_ne_zero
    rw [hnorm] at h5
    obtain ⟨b1, b2, b3⟩ := cap_backward hθ ha0 hT hh hh1.le h3 h5
    have hpos : 0 < ‖(2 * Real.pi) • ζ‖ := pos_of_mul_pos_right (ha0.trans_le b1) hh.le
    refine ⟨b1, b2, ⟨?_, ?_⟩, b3⟩
    · refine Metric.mem_cthickening_of_dist_le _ θ ε K hθK ?_
      rw [dist_eq_norm]
      exact b3.trans hεh
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rw [hFk]
    refine hm1 _ ?_
    rw [← map_smul]
    obtain ⟨b1, b2⟩ := cap_forward hθ hc₁ hh hC₀h hζ
    refine ⟨by rw [hinner]; exact b1, le_of_sq_le_sq ?_ hR0⟩
    rw [hnorm]
    exact b2

lemma continuousOn_direction {n : ℕ} :
    ContinuousOn (fun ξ : Space n => ‖ξ‖⁻¹ • ξ) {ξ | ξ ≠ 0} :=
  (continuous_norm.continuousOn.inv₀ fun _ hξ => norm_ne_zero_iff.2 hξ).smul continuousOn_id

lemma capKernels_large {n : ℕ} {K : Set (Space n)} (hKc : IsCompact K) (hK : ∀ θ ∈ K, ‖θ‖ = 1)
    {ε : ℝ} (hε : 0 < ε) {c₁ : ℝ} (C₁ C₀ : ℝ) (hc₁ : 0 < c₁) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ c₁' C₁' C₀' : ℝ, ∃ C : ℝ≥0, 0 < c₁' ∧ ∀ h, 0 < h → h < 1 → h₀ ≤ h →
      HasCapKernels K (Metric.cthickening ε K ∩ Metric.sphere 0 1) h c₁ C₁ (C₀ * √h) c₁' C₁'
        (C₀' * √h) 1 1 C := by
  set R : ℝ := |C₁| / h₀ with hR
  have hR0 : 0 ≤ R := by positivity
  set t : Set (Space n) := (fun q : ℝ × Space n => q.1 • q.2) '' (Icc c₁ R ×ˢ K) with ht
  set s : Set (Space n) := {ξ | ξ ≠ 0} ∩ (fun ξ : Space n => ‖ξ‖⁻¹ • ξ) ⁻¹'
    (Metric.thickening ε K) ∩ {ξ | c₁ / 2 < ‖ξ‖ ∧ ‖ξ‖ < R + 1} with hs
  have htc : IsClosed t :=
    ((isCompact_Icc.prod hKc).image (continuous_fst.smul continuous_snd)).isClosed
  have hso : IsOpen s :=
    (continuousOn_direction.isOpen_inter_preimage isOpen_ne Metric.isOpen_thickening).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hts : t ⊆ s := by
    rintro _ ⟨⟨r, w⟩, ⟨⟨hr1, hr2⟩, hw⟩, rfl⟩
    have hr : 0 < r := hc₁.trans_le hr1
    have hnorm : ‖r • w‖ = r := by rw [norm_smul, hK w hw, mul_one, Real.norm_of_nonneg hr.le]
    have hne : r • w ≠ 0 := norm_pos_iff.1 (by rw [hnorm]; exact hr)
    refine ⟨⟨hne, ?_⟩, ?_, ?_⟩
    · change ‖r • w‖⁻¹ • (r • w) ∈ Metric.thickening ε K
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      exact Metric.self_subset_thickening hε K hw
    · change c₁ / 2 < ‖r • w‖
      rw [hnorm]
      have : c₁ ≤ r := hr1
      linarith
    · change ‖r • w‖ < R + 1
      rw [hnorm]
      have : r ≤ R := hr2
      linarith
  obtain ⟨m, hm0, hm1⟩ := exists_symbol hso
    ((Metric.isBounded_ball (x := (0 : Space n)) (r := R + 1)).subset fun η hη => by
      simpa using hη.2.2) htc hts
  obtain ⟨C, hC⟩ := exists_plateDominated m
  refine ⟨h₀ * (c₁ / 2), R + 1, 2 / √h₀, C, by positivity, fun h hh hh1 hh0 θ hθK => ?_⟩
  have hθ := hK θ hθK
  have hA : LinearMap.det (LinearMap.id : Space n →ₗ[ℝ] Space n) ≠ 0 := by simp
  have hFk : ∀ ζ, 𝓕 (𝓕⁻ (compLinear m hA)) ζ = m ζ := fun ζ => by
    rw [FourierTransform.fourier_fourierInv_eq, compLinear_apply, LinearMap.id_apply]
  refine ⟨𝓕⁻ (compLinear m hA), hC _ LinearMap.id hA (fun _ _ => rfl) θ 1 1 one_pos ?_ ?_,
    fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · intro X hX
    rw [inv_one, one_smul]
    exact ⟨hX, (abs_inner_unit_le hθ X).trans hX⟩
  · rintro X ⟨h3, -⟩
    rw [inv_one, one_smul] at h3
    exact h3.trans one_le_two
  · rw [hFk] at hζ
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm0 _ hζ
    have hpos : 0 < ‖(2 * Real.pi) • ζ‖ := norm_pos_iff.2 h1
    have hunit : ‖‖(2 * Real.pi) • ζ‖⁻¹ • (2 * Real.pi) • ζ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    refine ⟨?_, ?_, ⟨Metric.thickening_subset_cthickening ε K h2, ?_⟩, ?_⟩
    · exact mul_le_mul hh0 h3.le (by positivity) hh.le
    · nlinarith
    · rw [mem_sphere_zero_iff_norm, hunit]
    · calc _ ≤ ‖‖(2 * Real.pi) • ζ‖⁻¹ • (2 * Real.pi) • ζ‖ + ‖θ‖ := norm_sub_le _ _
        _ = 2 := by rw [hunit, hθ]; norm_num
        _ ≤ 2 / √h₀ * √h := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hh₀)]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh0) zero_le_two
  · rw [hFk]
    refine hm1 _ ?_
    obtain ⟨h1, h2, h3, -⟩ := hζ
    have hpos : 0 < ‖(2 * Real.pi) • ζ‖ := pos_of_mul_pos_right (hc₁.trans_le h1) hh.le
    refine ⟨(‖(2 * Real.pi) • ζ‖, ‖(2 * Real.pi) • ζ‖⁻¹ • (2 * Real.pi) • ζ), ⟨⟨?_, ?_⟩, h3⟩, ?_⟩
    · change c₁ ≤ ‖(2 * Real.pi) • ζ‖
      nlinarith
    · change ‖(2 * Real.pi) • ζ‖ ≤ R
      rw [hR, le_div_iff₀ hh₀]
      calc _ ≤ ‖(2 * Real.pi) • ζ‖ * h := by gcongr
        _ = h * ‖(2 * Real.pi) • ζ‖ := mul_comm _ _
        _ ≤ C₁ := h2
        _ ≤ |C₁| := le_abs_self _
    · change ‖(2 * Real.pi) • ζ‖ • ‖(2 * Real.pi) • ζ‖⁻¹ • (2 * Real.pi) • ζ = (2 * Real.pi) • ζ
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The larger angular patch, and the kernels at all scales. -/
theorem exists_capKernels {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) :
    ∃ K' : Set (Space n), IsAngularPatch K' Ω ∧ K ⊆ K' ∧ ∀ c₁ C₁ C₀ : ℝ, 0 < c₁ →
      ∃ c₁' C₁' C₀' : ℝ, ∃ C : ℝ≥0, 0 < c₁' ∧ ∀ h, 0 < h → h < 1 →
        ∃ s δ : ℝ, 0 < s ∧ √h ≤ δ ∧ δ ≤ 1 ∧
          HasCapKernels K K' h c₁ C₁ (C₀ * √h) c₁' C₁' (C₀' * √h) s δ C := by
  obtain ⟨ε, hε, hsub⟩ := hK.isCompact.exists_cthickening_subset_open hφ.isOpen hK.subset
  refine ⟨Metric.cthickening ε K ∩ Metric.sphere 0 1,
    ⟨hK.isCompact.cthickening.inter_right Metric.isClosed_sphere,
      inter_subset_left.trans hsub, fun θ hθ => mem_sphere_zero_iff_norm.1 hθ.2⟩,
    fun θ hθ => ⟨Metric.self_subset_cthickening K hθ, mem_sphere_zero_iff_norm.2 (hK.unit θ hθ)⟩,
    fun c₁ C₁ C₀ hc₁ => ?_⟩
  obtain ⟨h₀, a₁, A₁, A₀, Ca, hh₀, ha₁, hsmall⟩ := capKernels_small hn hK.unit hε C₁ C₀ hc₁
  obtain ⟨b₁, B₁, B₀, Cb, hb₁, hlarge⟩ :=
    capKernels_large hK.isCompact hK.unit hε C₁ C₀ hc₁ hh₀
  refine ⟨min a₁ b₁, max A₁ B₁, max A₀ B₀, max Ca Cb, lt_min ha₁ hb₁, fun h hh hh1 => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1.le
  have hdom : ∀ {k : 𝓢(Space n, ℂ)} {θ : Space n} {s δ : ℝ} {c C : ℝ≥0}, c ≤ C →
      PlateDominated k θ s δ c → PlateDominated k θ s δ C := fun hc hk =>
    ⟨hk.l1.trans (by exact_mod_cast hc), fun y => (hk.dom y).trans
      (ENNReal.tsum_le_tsum fun i => by gcongr)⟩
  rcases lt_or_ge h h₀ with hlt | hge
  · refine ⟨√h, √h, hs, le_rfl, hs1, fun θ hθ => ?_⟩
    obtain ⟨k, h1, h2, h3⟩ := hsmall h hh hh1 hlt θ hθ
    refine ⟨k, hdom (le_max_left _ _) h1, fun ζ hζ => ?_, h3⟩
    exact spatialCap_mono (min_le_left _ _) (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) (h2 ζ hζ)
  · refine ⟨1, 1, one_pos, hs1, le_rfl, fun θ hθ => ?_⟩
    obtain ⟨k, h1, h2, h3⟩ := hlarge h hh hh1 hge θ hθ
    refine ⟨k, hdom (le_max_right _ _) h1, fun ζ hζ => ?_, h3⟩
    exact spatialCap_mono (min_le_right _ _) (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (h2 ζ hζ)

end ReverseSquareKnapp.Intermediate
