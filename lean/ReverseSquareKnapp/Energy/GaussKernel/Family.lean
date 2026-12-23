-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.GaussKernel.Outer
public import ReverseSquareKnapp.Energy.GaussKernel.Operator

/-!
# Kernels of exponential multipliers, uniformly in a family

The symbol is a power of the height times the exponential of a phase, localized to a slope ball of
radius comparable to `t`.
-/

@[expose] public section

namespace ReverseSquareKnapp.GaussKer

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ}

/-! ### Height and slope -/

theorem height_smul_gauss (h : ℝ) (ξ : Space (d + 1)) : height (h • ξ) = h * height ξ := by
  simp [height]

theorem slope_smul_gauss {h : ℝ} (hh : h ≠ 0) (ξ : Space (d + 1)) : slope (h • ξ) = slope ξ := by
  ext j
  simp [slope, mul_div_mul_left _ _ hh]

theorem contDiff_height : ContDiff ℝ ∞ (height (d := d)) :=
  (EuclideanSpace.proj (Fin.last d) : Space (d + 1) →L[ℝ] ℝ).contDiff

/-- The open set of positive heights. -/
def posHeight (d : ℕ) : Set (Space (d + 1)) := {η | 0 < height η}

theorem isOpen_posHeight : IsOpen (posHeight d) :=
  isOpen_lt continuous_const contDiff_height.continuous

theorem contDiffOn_slope : ContDiffOn ℝ ∞ (slope (d := d)) (posHeight d) := by
  rw [contDiffOn_euclidean]
  intro j
  exact ((EuclideanSpace.proj j.castSucc : Space (d + 1) →L[ℝ] ℝ).contDiff.contDiffOn).div
    contDiff_height.contDiffOn fun η hη => ne_of_gt hη

/-- The closed box in height and slope. -/
def slopeBox (d : ℕ) (a b r : ℝ) : Set (Space (d + 1)) :=
  {η | a ≤ height η ∧ height η ≤ b ∧ ‖slope η‖ ≤ r}

/-- The open box in height and slope. -/
def slopeBall (d : ℕ) (a b r : ℝ) : Set (Space (d + 1)) :=
  {η | a < height η ∧ height η < b ∧ ‖slope η‖ < r}

theorem isOpen_slopeBall {a : ℝ} (ha : 0 ≤ a) (b r : ℝ) : IsOpen (slopeBall d a b r) := by
  have h1 := contDiffOn_slope.continuousOn.isOpen_inter_preimage isOpen_posHeight
    (Metric.isOpen_ball (x := (0 : Space d)) (ε := r))
  have h2 : IsOpen {η : Space (d + 1) | a < height η ∧ height η < b} :=
    (isOpen_lt continuous_const contDiff_height.continuous).inter
      (isOpen_lt contDiff_height.continuous continuous_const)
  convert h1.inter h2 using 1
  ext η
  simp only [slopeBall, posHeight, mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right,
    mem_ofPred_eq]
  constructor
  · rintro ⟨h3, h4, h5⟩
    exact ⟨⟨ha.trans_lt h3, h5⟩, h3, h4⟩
  · rintro ⟨⟨_, h5⟩, h3, h4⟩
    exact ⟨h3, h4, h5⟩

theorem height_ofSlope (κ : ℝ) (v : Space d) : height (ofSlope κ v) = κ := by
  simp [height, ofSlope]

theorem slope_ofSlope {κ : ℝ} (hκ : κ ≠ 0) (v : Space d) : slope (ofSlope κ v) = v := by
  ext j
  simp [slope, ofSlope, mul_div_cancel_left₀ _ hκ]

theorem ofSlope_height_slope {η : Space (d + 1)} (hη : height η ≠ 0) :
    ofSlope (height η) (slope η) = η := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [height, ofSlope]
  · simp only [ofSlope, Fin.snoc_castSucc, slope]
    exact mul_div_cancel₀ _ hη

theorem isCompact_slopeBox {a : ℝ} (ha : 0 < a) (b r : ℝ) : IsCompact (slopeBox d a b r) := by
  have hc : Continuous fun p : ℝ × Space d => ofSlope p.1 p.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      exact continuous_fst
    · simp only [Fin.snoc_castSucc]
      fun_prop
  convert (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : Space d) r) |>.image hc using 1
  ext η
  simp only [slopeBox, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Metric.mem_closedBall,
    dist_zero_right, Prod.exists]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨height η, slope η, ⟨⟨h1, h2⟩, h3⟩, ofSlope_height_slope (ha.trans_le h1).ne'⟩
  · rintro ⟨κ, v, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rw [height_ofSlope, slope_ofSlope (ha.trans_le h1).ne']
    exact ⟨h1, h2, h3⟩

theorem slopeBox_subset {a : ℝ} (ha : 0 < a) (b r : ℝ) : slopeBox d a b r ⊆ posHeight d :=
  fun _ h => ha.trans_le h.1

theorem slopeBall_subset_box (a b r : ℝ) : slopeBall d a b r ⊆ slopeBox d a b r :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem slopeBall_mono {a b r r' : ℝ} (h : r ≤ r') : slopeBall d a b r ⊆ slopeBall d a b r' :=
  fun _ hη => ⟨hη.1, hη.2.1, hη.2.2.trans_le h⟩

/-- A function smooth at positive heights has bounded derivatives on a slope ball. -/
theorem ubound_slopeBall {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Space (d + 1) → V} (hg : ContDiffOn ℝ ∞ g (posHeight d)) {a : ℝ} (ha : 0 < a) (b r : ℝ) :
    UBound (fun _ : ι => slopeBall d a b r) (fun _ => 1) (fun _ => g) :=
  ubound_of_compact isOpen_posHeight hg (isCompact_slopeBox ha b r) (slopeBox_subset ha b r)
    fun _ => slopeBall_subset_box a b r

/-! ### The kernel theorem -/

/-- The kernels of `(h κ)^e exp(c φ_i(hξ))` near the slope ball of radius `A t_i`, uniformly. -/
theorem exists_family_kernel (d : ℕ) {κ₁ κ₂ r₀ A : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hA : 0 < A)
    (e : ℝ) (c : ℂ) (B₀ : ℝ) {ι : Type*} (t Λ : ι → ℝ) (φ : ι → Space (d + 1) → ℝ)
    (ht : ∀ i, 0 < t i) (htr : ∀ i, 3 * A * t i ≤ r₀) (hΛ : ∀ i, 1 ≤ Λ i)
    (htΛ : ∀ i, (t i)⁻¹ ≤ Λ i)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (slopeBall d (κ₁ / 4) (κ₂ + κ₁) (3 * A * t i)))
    (hφb : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ i, ∀ x ∈ slopeBall d (κ₁ / 4) (κ₂ + κ₁) (3 * A * t i),
      ‖iteratedFDeriv ℝ j (φ i) x‖ ≤ C * Λ i ^ j)
    (hB : ∀ i, ∀ x ∈ slopeBall d (κ₁ / 4) (κ₂ + κ₁) (3 * A * t i), c.re * φ i x ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ i (h : ℝ), 0 < h → ∃ k : Space (d + 1) → ℂ, Continuous k ∧
      (∀ x, ‖k x‖ ≤ C * Λ i ^ (2 * d + 6) * bump (d + 1) h x) ∧
      ∀ ξ, κ₁ ≤ h * height ξ → h * height ξ ≤ κ₂ → ‖slope ξ‖ ≤ A * t i →
        ∫ x, k x * cexp (-(I * (⟪x, ξ⟫ : ℝ))) =
          (((h * height ξ) ^ e : ℝ) : ℂ) * cexp (c * φ i (h • ξ)) := by
  have hΛ₀ : ∀ i, 0 ≤ Λ i := fun i => zero_le_one.trans (hΛ i)
  set U : ι → Set (Space (d + 1)) :=
    fun i => slopeBall d (κ₁ / 4) (κ₂ + κ₁) (3 * A * t i) with hUdef
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_slopeBall (by positivity) _ _
  have hκ4 : 0 < κ₁ / 4 := by positivity
  let b₁ : ContDiffBump ((κ₁ + κ₂) / 2) :=
    ⟨(κ₂ - κ₁) / 2 + κ₁ / 4, (κ₂ - κ₁) / 2 + κ₁ / 2, by linarith, by linarith⟩
  let b₂ : ContDiffBump (0 : Space d) := ⟨A, 2 * A, hA, by linarith⟩
  -- the three factors
  have hF1 : UBound U Λ (fun _ η => ((b₁ (height η) * height η ^ e : ℝ) : ℂ)) := by
    have h1 : ContDiffOn ℝ ∞ (fun η : Space (d + 1) => ((b₁ (height η) * height η ^ e : ℝ) : ℂ))
        (posHeight d) := by
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
      refine (b₁.contDiff.comp contDiff_height).contDiffOn.mul ?_
      exact contDiff_height.contDiffOn.rpow_const_of_ne fun η hη => ne_of_gt hη
    exact (ubound_slopeBall (ι := ι) h1 hκ4 (κ₂ + κ₁) r₀).mono
      (fun i => slopeBall_mono (htr i)) (fun _ => zero_le_one) hΛ
  have hF2 : UBound U Λ (fun i η => ((b₂ ((t i)⁻¹ • slope η) : ℝ) : ℂ)) := by
    have h1 : UBound U (fun _ => 1) (fun _ : ι => slope (d := d)) :=
      (ubound_slopeBall (ι := ι) contDiffOn_slope hκ4 (κ₂ + κ₁) r₀).mono
        (fun i => slopeBall_mono (htr i)) (fun _ => zero_le_one) fun _ => le_rfl
    obtain ⟨h2, h3⟩ := h1.smul_large hU hΛ (q := fun i => (t i)⁻¹) zero_le_one fun i => by
      rw [abs_of_pos (inv_pos.2 (ht i)), one_mul]; exact htΛ i
    have h4 : ContDiff ℝ ∞ fun v : Space d => ((b₂ v : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp b₂.contDiff
    refine UBound.comp (O := fun _ => univ) (g := fun _ (v : Space d) => ((b₂ v : ℝ) : ℂ))
      (F := fun i η => (t i)⁻¹ • slope η) hU hΛ₀
      (fun _ => isOpen_univ) (fun _ => h4.contDiffOn) h2 (fun _ _ _ => mem_univ _) (fun j => ?_) h3
    obtain ⟨C, hC⟩ := exists_bound_of_compact isOpen_univ h4.contDiffOn
      (isCompact_closedBall (0 : Space d) (3 * A)) (subset_univ _) j
    refine ⟨C, fun i x hx => hC _ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (ht i)), inv_mul_le_iff₀ (ht i), mul_comm (t i)]
    exact hx.2.2.le
  have hF3 := ubound_cexp hU hΛ₀ hφ hφb c hB
  have hF := (hF1.mul hU hΛ₀ hF2).mul hU hΛ₀ hF3
  -- extension by zero
  set S : ι → Set (Space (d + 1)) :=
    fun i => slopeBox d (κ₁ / 2) (κ₂ + κ₁ / 2) (2 * A * t i) with hSdef
  have hSK : ∀ i, S i ⊆ slopeBox d (κ₁ / 4) (κ₂ + κ₁) r₀ := fun i η hη =>
    ⟨by linarith [hη.1], by linarith [hη.2.1],
      hη.2.2.trans (by nlinarith [htr i, mul_pos hA (ht i)])⟩
  have hz : ∀ i, ∀ η, η ∉ S i → ((b₁ (height η) * height η ^ e : ℝ) : ℂ) *
      ((b₂ ((t i)⁻¹ • slope η) : ℝ) : ℂ) * cexp (c * φ i η) = 0 := fun i η hη => by
    by_cases h1 : κ₁ / 2 ≤ height η
    · by_cases h2 : height η ≤ κ₂ + κ₁ / 2
      · have h3 : 2 * A * t i < ‖slope η‖ := by
          by_contra h4
          exact hη ⟨h1, h2, not_lt.1 h4⟩
        have h5 : b₂ ((t i)⁻¹ • slope η) = 0 := by
          refine b₂.zero_of_le_dist ?_
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (ht i)),
            le_inv_mul_iff₀ (ht i), mul_comm (t i)]
          exact h3.le
        simp [h5]
      · have h5 : b₁ (height η) = 0 := by
          refine b₁.zero_of_le_dist ?_
          change (κ₂ - κ₁) / 2 + κ₁ / 2 ≤ dist _ _
          rw [Real.dist_eq]
          refine le_trans ?_ (le_abs_self _)
          linarith [not_le.1 h2]
        simp [h5]
    · have h5 : b₁ (height η) = 0 := by
        refine b₁.zero_of_le_dist ?_
        change (κ₂ - κ₁) / 2 + κ₁ / 2 ≤ dist _ _
        rw [Real.dist_eq]
        refine le_trans ?_ (neg_le_abs _)
        linarith [not_le.1 h1]
      simp [h5]
  have hG := hF.global hU (S := S) (fun i => (isCompact_slopeBox (by positivity) _ _).isClosed)
    (fun i η hη => ⟨by linarith [hη.1], by linarith [hη.2.1],
      hη.2.2.trans_lt (by nlinarith [mul_pos hA (ht i)])⟩) hΛ₀ hz
  -- constants
  obtain ⟨R₁, hR₁⟩ := (isCompact_slopeBox (d := d) hκ4 (κ₂ + κ₁) r₀).isBounded.exists_norm_le
  obtain ⟨Ck, hCk, hker⟩ := exists_kernel (d + 1) R₁
  choose D hD using hG.bound
  obtain ⟨D', hD'1, hD'⟩ := exists_common D (2 * (d + 1) + 4)
  refine ⟨Ck * D', by positivity, fun i h hh => ?_⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := hker _ (D' * Λ i ^ (2 * d + 6)) h
    (contDiffOn_univ.1 (hG.smooth i))
    (fun x hx => hR₁ x (hSK i (by_contra fun hxS => hx (hz i x hxS)))) hh
    (fun j hj x => by
      refine (hD j i x (mem_univ _)).trans ?_
      have h1 : Λ i ^ j ≤ Λ i ^ (2 * d + 6) := pow_le_pow_right₀ (hΛ i) (by omega)
      have h2 : 0 ≤ Λ i ^ j := pow_nonneg (hΛ₀ i) j
      calc D j * Λ i ^ j ≤ D' * Λ i ^ j := mul_le_mul_of_nonneg_right (hD' j hj) h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith))
  refine ⟨k, hk1, fun x => by simpa only [mul_assoc] using hk2 x, fun ξ hξ1 hξ2 hξ3 => ?_⟩
  rw [hk3 ξ]
  have h1 : b₁ (h * height ξ) = 1 := by
    refine b₁.one_of_mem_closedBall ?_
    change dist _ _ ≤ (κ₂ - κ₁) / 2 + κ₁ / 4
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have h2 : b₂ ((t i)⁻¹ • slope ξ) = 1 := by
    refine b₂.one_of_mem_closedBall ?_
    change dist _ _ ≤ A
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (ht i)),
      inv_mul_le_iff₀ (ht i), mul_comm (t i)]
    exact hξ3
  simp only [height_smul_gauss, slope_smul_gauss hh.ne', h1, h2, one_mul, Complex.ofReal_one,
    mul_one]

end ReverseSquareKnapp.GaussKer
