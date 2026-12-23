-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.RelError.Algebra
public import ReverseSquareKnapp.Energy.RelError.Kernel
public import ReverseSquareKnapp.Energy.Averaging

/-! # The averaged double sums are small relative to the averaged density -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace RelErrorAux

open CurrentAux BoundsAux

/-! ### Double sums -/

lemma norm_pairSum_le (Λ : Finset (Space (d + 1))) (K : Space (d + 1) → Space (d + 1) → ℝ)
    (b : Space (d + 1) → ℂ) :
    ‖pairSum Λ K b‖ ≤ ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, |K ξ ξ'| * (‖b ξ‖ * ‖b ξ'‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ξ' _ => ?_))
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]

lemma pairSum_sub (Λ : Finset (Space (d + 1))) (K T : Space (d + 1) → Space (d + 1) → ℝ)
    (b : Space (d + 1) → ℂ) :
    pairSum Λ K b = pairSum Λ T b + pairSum Λ (fun ξ ξ' => K ξ ξ' - T ξ ξ') b := by
  simp only [pairSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
  push_cast
  ring

lemma continuous_twist (b : Space (d + 1) → ℂ) (ξ : Space (d + 1)) :
    Continuous fun q : Space (d + 1) × Space d => twist q b ξ :=
  continuous_const.mul (continuous_twistPhase ξ)

lemma integrable_pairSum (Λ : Finset (Space (d + 1))) (K : Space (d + 1) → Space (d + 1) → ℝ)
    (b : Space (d + 1) → ℂ) (ν : Measure (Space (d + 1) × Space d)) [IsFiniteMeasure ν] :
    Integrable (fun q => ‖pairSum Λ K (twist q b)‖) ν := by
  refine Integrable.of_bound (C := ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, |K ξ ξ'| * (‖b ξ‖ * ‖b ξ'‖)) ?_
    (Eventually.of_forall fun q => ?_)
  · refine (Continuous.norm ?_).aestronglyMeasurable
    unfold pairSum
    refine continuous_finsetSum _ fun ξ _ => continuous_finsetSum _ fun ξ' _ => ?_
    exact continuous_const.mul ((continuous_twist b ξ).star.mul (continuous_twist b ξ'))
  · rw [norm_norm]
    refine (norm_pairSum_le Λ K _).trans (le_of_eq ?_)
    simp only [norm_twist_bounds]

lemma integrable_normSq_sum (Λ : Finset (Space (d + 1))) (b : Space (d + 1) → ℂ)
    (ν : Measure (Space (d + 1) × Space d)) [IsFiniteMeasure ν] :
    Integrable (fun q => ‖∑ ξ ∈ Λ, twist q b ξ‖ ^ 2) ν := by
  refine Integrable.of_bound (C := (∑ ξ ∈ Λ, ‖b ξ‖) ^ 2) ?_ (Eventually.of_forall fun q => ?_)
  · exact ((continuous_finsetSum _ fun ξ _ => continuous_twist b ξ).norm.pow 2).aestronglyMeasurable
  · rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    simp only [norm_twist_bounds]

/-! ### Kernels that are symbols up to negligible errors -/

/-- The kernel `K` agrees, up to an error `h^N` relative to the weights, with a kernel for which the
averaged bound holds with the factor `θ`. -/
def Approx (S : Setup d) (x : Slot (d + 2)) (K : Space (d + 1) → Space (d + 1) → ℝ) (θ : ℝ)
    (N : ℕ) : Prop :=
  ∃ T : Space (d + 1) → Space (d + 1) → ℝ,
    (∀ b : Space (d + 1) → ℂ, ∫ q, ‖pairSum S.Λ T (twist q b)‖ ∂(avgMeasure d S.h S.ρ) ≤
      θ * ∫ q, ‖∑ ξ ∈ S.Λ, twist q b ξ‖ ^ 2 ∂(avgMeasure d S.h S.ρ)) ∧
    ∀ ξ ∈ S.Λ, ∀ ξ' ∈ S.Λ, |K ξ ξ' - T ξ ξ'| * (gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ *
      gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ') ≤ S.h ^ N

lemma sum_integral_pairSum_le {P : Params} (hP : P.Valid) {S : Setup d} (hS : S.Meets P 1)
    [IsFiniteMeasure (avgMeasure d S.h S.ρ)] {x : Slot (d + 2)}
    {K : Space (d + 1) → Space (d + 1) → ℝ} {θ : ℝ} {N : ℕ} (happ : Approx S x K θ N) {C₂ C₃ : ℝ}
    (hC₃ : 0 ≤ C₃) (h2 : ∑ j, (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 ≤ C₂)
    (h3 : (avgMeasure d S.h S.ρ).real univ ≤ C₃) :
    ∑ j, ∫ q, ‖pairSum S.Λ K (modeB S.f (twist q (S.c j)) x)‖ ∂(avgMeasure d S.h S.ρ) ≤
      θ * S.avgDensity x + C₃ * (S.h ^ N * C₂) := by
  obtain ⟨T, hT1, hT2⟩ := happ
  have hh := hS.h_pos
  have hmode : ∀ q j, modeB S.f (twist q (S.c j)) x = twist q (modeB S.f (S.c j) x) := fun q j =>
    funext fun ξ => modeB_twist S.f q (S.c j) x ξ
  have hdens : S.avgDensity x = ∑ j, ∫ q, ‖∑ ξ ∈ S.Λ, twist q (modeB S.f (S.c j) x) ξ‖ ^ 2
      ∂(avgMeasure d S.h S.ρ) := by
    rw [Setup.avgDensity, ← integral_finsetSum _ fun j _ => integrable_normSq_sum S.Λ _ _]
    simp only [hmode]
  have hpt : ∀ j q, ‖pairSum S.Λ K (twist q (modeB S.f (S.c j) x))‖ ≤
      ‖pairSum S.Λ T (twist q (modeB S.f (S.c j) x))‖ +
        S.h ^ N * (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 := by
    intro j q
    rw [pairSum_sub S.Λ K T]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_pairSum_le _ _ _).trans ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ' hξ' => ?_
    rw [norm_twist_bounds, norm_twist_bounds,
      norm_modeB_bounds _ _ _ (height_pos_of_meets hP hS hξ).le,
      norm_modeB_bounds _ _ _ (height_pos_of_meets hP hS hξ').le]
    calc _ = |K ξ ξ' - T ξ ξ'| * (gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ *
          gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ') * (‖S.c j ξ‖ * ‖S.c j ξ'‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hT2 ξ hξ ξ' hξ') (by positivity)
  have hint : ∀ j, ∫ q, ‖pairSum S.Λ K (modeB S.f (twist q (S.c j)) x)‖ ∂(avgMeasure d S.h S.ρ) ≤
      θ * ∫ q, ‖∑ ξ ∈ S.Λ, twist q (modeB S.f (S.c j) x) ξ‖ ^ 2 ∂(avgMeasure d S.h S.ρ) +
        C₃ * (S.h ^ N * (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2) := by
    intro j
    simp only [hmode]
    refine (integral_mono (integrable_pairSum S.Λ K _ _)
      ((integrable_pairSum S.Λ T _ _).add (integrable_const _)) (hpt j)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_pairSum S.Λ T _ _) (integrable_const _), integral_const,
      smul_eq_mul]
    refine add_le_add (hT1 _) (mul_le_mul_of_nonneg_right h3 (by positivity))
  calc _ ≤ ∑ j, (θ * ∫ q, ‖∑ ξ ∈ S.Λ, twist q (modeB S.f (S.c j) x) ξ‖ ^ 2
          ∂(avgMeasure d S.h S.ρ) + C₃ * (S.h ^ N * (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2)) :=
        Finset.sum_le_sum fun j _ => hint j
    _ = θ * S.avgDensity x + C₃ * (S.h ^ N * ∑ j, (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2) := by
        rw [Finset.sum_add_distrib, hdens, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by gcongr

/-! ### Existence of the approximations -/

lemma error_le {h : ℝ} (hh : 0 < h) (h2 : 2 ≤ h⁻¹) {N : ℕ} {k t g g' : ℝ}
    (hk : |k| ≤ h⁻¹ ^ 3) (ht : |t| ≤ h⁻¹ ^ 3) (hg0 : 0 ≤ g) (hg0' : 0 ≤ g')
    (hg : g ≤ h⁻¹ ^ (3 * d)) (hg' : g' ≤ h⁻¹ ^ (3 * d))
    (hcase : k = t ∨ g ≤ h ^ (N + 3 * d + 4) ∨ g' ≤ h ^ (N + 3 * d + 4)) :
    |k - t| * (g * g') ≤ h ^ N := by
  have e0 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh.ne'
  have key : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → p ≤ h ^ (N + 3 * d + 4) → q ≤ h⁻¹ ^ (3 * d) →
      |k - t| * (p * q) ≤ h ^ N := by
    intro p q hp0 hq0 hp hq
    have e1 : |k - t| ≤ h⁻¹ ^ 4 := by
      refine (abs_sub _ _).trans ?_
      calc |k| + |t| ≤ h⁻¹ ^ 3 + h⁻¹ ^ 3 := add_le_add hk ht
        _ = 2 * h⁻¹ ^ 3 := by ring
        _ ≤ h⁻¹ * h⁻¹ ^ 3 := by gcongr
        _ = h⁻¹ ^ 4 := by ring
    calc |k - t| * (p * q) ≤ h⁻¹ ^ 4 * (h ^ (N + 3 * d + 4) * h⁻¹ ^ (3 * d)) := by gcongr
      _ = (h⁻¹ * h) ^ (4 + 3 * d) * h ^ N := by ring
      _ = h ^ N := by rw [e0, one_pow, one_mul]
  rcases hcase with h3 | h3 | h3
  · rw [h3, sub_self, abs_zero, zero_mul]
    positivity
  · exact key hg0 hg0' h3 hg'
  · rw [mul_comm g]
    exact key hg0' hg0 h3 hg

/-- The factor of the averaged bound at the scale `δ = (h/s)^{1/2}`. -/
lemma factor_le {h s ε ρ C C' σ : ℝ} {k : ℕ} (hh : 0 < h) (hs : h ^ (1 - ε) ≤ s) (hs0 : 0 < s)
    (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hCC : 0 ≤ C' * C) (hR : 0 ≤ Real.log h⁻¹)
    (hsmall : C' * C * (h ^ (ε * ρ / 4) * Real.log h⁻¹ ^ (6 + 2 * k)) ≤ 1) :
    C' * (C * σ * √(h / s) * Real.log h⁻¹ ^ 6) * Real.log h⁻¹ ^ (2 * k) *
      √(h / s) ^ (-(1 - ρ)) ≤ σ * h ^ (ε * ρ / 4) := by
  have hδ : 0 < √(h / s) := Real.sqrt_pos.2 (div_pos hh hs0)
  have h1 : √(h / s) * √(h / s) ^ (-(1 - ρ)) = √(h / s) ^ ρ := by
    conv_lhs => rw [← Real.rpow_one (√(h / s)), ← Real.rpow_mul hδ.le, one_mul,
      ← Real.rpow_add hδ]
    congr 1
    ring
  have h2 : √(h / s) ^ ρ ≤ h ^ (ε * ρ / 4) * h ^ (ε * ρ / 4) := by
    refine (Real.rpow_le_rpow hδ.le (sqrt_div_le hh hs) hρ.le).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    congr 1
    ring
  calc C' * (C * σ * √(h / s) * Real.log h⁻¹ ^ 6) * Real.log h⁻¹ ^ (2 * k) *
        √(h / s) ^ (-(1 - ρ))
      = σ * (C' * C * Real.log h⁻¹ ^ (6 + 2 * k)) * (√(h / s) * √(h / s) ^ (-(1 - ρ))) := by ring
    _ ≤ σ * (C' * C * Real.log h⁻¹ ^ (6 + 2 * k)) * (h ^ (ε * ρ / 4) * h ^ (ε * ρ / 4)) := by
        rw [h1]
        gcongr
    _ = (C' * C * (h ^ (ε * ρ / 4) * Real.log h⁻¹ ^ (6 + 2 * k))) * (σ * h ^ (ε * ρ / 4)) := by
        ring
    _ ≤ 1 * (σ * h ^ (ε * ρ / 4)) := by gcongr
    _ = _ := one_mul _

lemma sq_le_sqrt_div {h s : ℝ} (hh : 0 < h) (hs0 : 0 < s) (hs : s ≤ 3) (h3 : 3 ≤ h⁻¹) :
    h ^ 2 ≤ √(h / s) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hs0]
  have h4 : h * 3 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h3 hh.le
    rwa [mul_inv_cancel₀ hh.ne'] at this
  have h5 : h ≤ 1 := by linarith
  calc (h ^ 2) ^ 2 * s ≤ (h ^ 2) ^ 2 * 3 := by gcongr
    _ = h * (h ^ 2 * (h * 3)) := by ring
    _ ≤ h * (1 ^ 2 * 1) := by gcongr
    _ = h := by ring

theorem exists_approx (hd : 1 ≤ d) {P : Params} (hP : P.Valid) (N : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ x ∈ regionBody S.times S.wall,
      Approx S x (fun ξ ξ' => (pairSym S.f S.L ξ ξ' (slopeVar x)).re)
        (‖tauOf x‖⁻¹ * S.h ^ (P.ε * P.ρ / 4)) N ∧
      Approx S x (fun ξ ξ' => (pairSym S.f S.L ξ ξ' (slopeVar x)).im)
        (‖tauOf x‖⁻¹ * S.h ^ (P.ε * P.ρ / 4)) N ∧
      Approx S x (fun ξ ξ' => pairSymTwo S.f S.L ‖tauOf x‖ ξ ξ' (slopeVar x))
        (‖tauOf x‖⁻¹ ^ 2 * S.h ^ (P.ε * P.ρ / 4)) N := by
  obtain ⟨C', J, hC', HA⟩ := exists_averaging hd hP.κ₁_pos hP.ρ_pos hP.ρ_lt (κ₂ := P.κ₂)
  obtain ⟨C, h₁, hC, hh₁, -, HS⟩ := exists_symbols hd hP J
  obtain ⟨h₂, hh₂, -, HT⟩ := exists_gauss_tail_aux (d := d) hP (N + 3 * d + 4)
  obtain ⟨C₄, hC₄, HK⟩ := exists_kernel_bound (d := d) hP
  have hερ : 0 < P.ε * P.ρ / 4 := by
    have := hP.ε_pos
    have := hP.ρ_pos
    positivity
  obtain ⟨h₀, h0, h01, H⟩ := exists_threshold (((eventually_lt_small hh₁).and
    (eventually_lt_small hh₂)).and (((eventually_le_inv 3).and (eventually_le_inv C₄)).and
    (((eventually_le_inv C).and (eventually_le_inv P.κ₂)).and
    (((eventually_le_log_inv 1).and (eventually_mul_rpow_le hP.ε_pos P.Cv hP.r₀_pos)).and
    ((eventually_rpow_mul_log_pow_le hερ (6 + 2 * d) (C' * C) one_pos).and
    (eventually_rpow_mul_log_pow_le (half_pos hP.ε_pos) 6 1 one_pos))))))
  refine ⟨h₀, h0, h01, fun S hS x hx => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩, e9, e10⟩ := H S.h hS.h_pos hS.h_lt
  rw [one_mul] at e10
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans h01
  have hi1 : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  obtain ⟨b1, b2, b3, b4⟩ := body_facts hP hS hx
  obtain ⟨v₀, hv₀, hW⟩ := exists_center hS.chart b3
  set s := ‖tauOf x‖ with hs
  set W := slopeVar x with hWdef
  have hs0 : 0 < s := norm_pos_iff.2 b4.1
  have hhs : S.h ≤ s := (le_rpow_one_sub hh hh1.le hP.ε_pos.le).trans b1.le
  have hsi : s⁻¹ ≤ S.h⁻¹ := inv_anti₀ hh hhs
  have hsi0 : 0 ≤ s⁻¹ := (inv_pos.2 hs0).le
  have hslope : ∀ ξ ∈ S.Λ, ‖slope ξ‖ ≤ P.r₀ := fun ξ hξ => (hS.slope_le ξ hξ).trans e8
  have hheight : ∀ ξ ∈ S.Λ, 0 < height ξ := fun ξ hξ => height_pos_of_meets hP hS hξ
  have hg0 : ∀ ξ ∈ S.Λ, 0 ≤ gaussWeight S.f s W ξ := fun ξ hξ =>
    gaussWeight_nonneg hs0.le _ (hheight ξ hξ).le
  have hg1 : ∀ ξ ∈ S.Λ, gaussWeight S.f s W ξ ≤ S.h⁻¹ ^ (3 * d) := fun ξ hξ =>
    (gaussWeight_le_prefactor hP hS.chart hs0 _ (hheight ξ hξ) (hslope ξ hξ)).trans
      (prefactor_le hh hh1.le (hheight ξ hξ) hhs (hS.height_mem ξ hξ).2 e6)
  have hK : ∀ ξ ∈ S.Λ, ∀ ξ' ∈ S.Λ, |(pairSym S.f S.L ξ ξ' W).re| ≤ S.h⁻¹ ^ 3 ∧
      |(pairSym S.f S.L ξ ξ' W).im| ≤ S.h⁻¹ ^ 3 ∧
        |pairSymTwo S.f S.L s ξ ξ' W| ≤ S.h⁻¹ ^ 3 := by
    intro ξ hξ ξ' hξ'
    have h4 : C₄ * S.h⁻¹ ^ 2 ≤ S.h⁻¹ ^ 3 := by
      calc C₄ * S.h⁻¹ ^ 2 ≤ S.h⁻¹ * S.h⁻¹ ^ 2 := by gcongr
        _ = S.h⁻¹ ^ 3 := by ring
    obtain ⟨k1, k2, k3⟩ := HK S.f S.L hS.chart S.h s W ξ ξ' hh hh1.le hhs b4.2 (hslope ξ hξ)
      (hslope ξ' hξ') (hheight ξ hξ) (hheight ξ' hξ') (hS.height_mem ξ hξ).2
      (hS.height_mem ξ' hξ').2
    exact ⟨k1.trans h4, k2.trans h4, k3.trans h4⟩
  have htail : ∀ ξ ∈ S.Λ, (√(S.h / s) * Real.log S.h⁻¹ < ‖slope ξ - v₀‖ ∨
      ∃ j, √(S.h / s) * Real.log S.h⁻¹ < |(W j).im|) →
      gaussWeight S.f s W ξ ≤ S.h ^ (N + 3 * d + 4) := fun ξ hξ h5 =>
    HT S.f S.L hS.chart S.h s W v₀ ξ hh e2 b1.le hv₀ hW (hS.height_mem ξ hξ).1
      (hS.height_mem ξ hξ).2 (hslope ξ hξ) h5
  have h2i : 2 ≤ S.h⁻¹ := by linarith
  by_cases him : ∀ j, |(W j).im| ≤ √(S.h / s) * Real.log S.h⁻¹
  · obtain ⟨T₁, T₂, T₃, s1, s2, s3, hT⟩ := HS S.f S.L hS.chart S.h s (√(S.h / s))
      (Real.log S.h⁻¹) W v₀ hh e1 b1.le b2.le rfl rfl b3 hv₀ hW him
    have hδ1 : √(S.h / s) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact (div_le_one hs0).2 hhs
    have hδR : √(S.h / s) * Real.log S.h⁻¹ ^ 6 ≤ 1 := by
      refine le_trans ?_ e10
      have := sqrt_div_le hh b1.le
      gcongr
    have hR0 : 0 ≤ Real.log S.h⁻¹ := zero_le_one.trans e7
    -- the common construction
    have build : ∀ (T : PairVar d → ℝ) (σ : ℝ) (K : Space (d + 1) → Space (d + 1) → ℝ), 0 ≤ σ →
        σ ≤ S.h⁻¹ ^ 2 →
        IsSymbol P.κ₁ P.κ₂ (Real.log S.h⁻¹) (C * σ * √(S.h / s) * Real.log S.h⁻¹ ^ 6) J T →
        (∀ ξ ∈ S.Λ, ∀ ξ' ∈ S.Λ, |K ξ ξ'| ≤ S.h⁻¹ ^ 3) →
        (∀ ξ ∈ S.Λ, ∀ ξ' ∈ S.Λ, ‖slope ξ - v₀‖ ≤ √(S.h / s) * Real.log S.h⁻¹ →
          ‖slope ξ' - v₀‖ ≤ √(S.h / s) * Real.log S.h⁻¹ →
          T (pairVar S.h (√(S.h / s)) v₀ ξ ξ') = K ξ ξ') →
        Approx S x K (σ * S.h ^ (P.ε * P.ρ / 4)) N := by
      intro T σ K hσ hσ2 hsym hKb hTK
      refine ⟨fun ξ ξ' => T (pairVar S.h (√(S.h / s)) v₀ ξ ξ'), fun b => ?_,
        fun ξ hξ ξ' hξ' => ?_⟩
      · have h5 := HA S.h (√(S.h / s)) (Real.log S.h⁻¹) _ T v₀ S.Λ b hh hh1
          (sq_le_sqrt_div hh hs0 b2.le e3) hδ1 e7 (by positivity) hsym hS.height_mem
        rw [← hS.ρ_eq] at h5
        refine h5.trans (mul_le_mul_of_nonneg_right ?_
          (integral_nonneg fun q => by positivity))
        rw [hS.ρ_eq]
        exact factor_le hh b1.le hs0 hP.ρ_pos hσ (by positivity) hR0 e9
      · refine error_le hh h2i (hKb ξ hξ ξ' hξ') ?_ (hg0 ξ hξ) (hg0 ξ' hξ') (hg1 ξ hξ)
          (hg1 ξ' hξ') ?_
        · have h5 := hsym.bound 0 (Nat.zero_le _) (pairVar S.h (√(S.h / s)) v₀ ξ ξ')
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h5
          refine h5.trans ?_
          calc C * σ * √(S.h / s) * Real.log S.h⁻¹ ^ 6
              = C * σ * (√(S.h / s) * Real.log S.h⁻¹ ^ 6) := by ring
            _ ≤ S.h⁻¹ * S.h⁻¹ ^ 2 * 1 := by gcongr
            _ = S.h⁻¹ ^ 3 := by ring
        · by_cases h6 : ‖slope ξ - v₀‖ ≤ √(S.h / s) * Real.log S.h⁻¹
          · by_cases h7 : ‖slope ξ' - v₀‖ ≤ √(S.h / s) * Real.log S.h⁻¹
            · exact Or.inl (hTK ξ hξ ξ' hξ' h6 h7).symm
            · exact Or.inr (Or.inr (htail ξ' hξ' (Or.inl (not_le.1 h7))))
          · exact Or.inr (Or.inl (htail ξ hξ (Or.inl (not_le.1 h6))))
    have hσ1 : s⁻¹ ≤ S.h⁻¹ ^ 2 := hsi.trans (le_self_pow₀ hi1 two_ne_zero)
    have hσ2 : s⁻¹ ^ 2 ≤ S.h⁻¹ ^ 2 := pow_le_pow_left₀ hsi0 hsi 2
    have hTT := fun ξ (hξ : ξ ∈ S.Λ) ξ' (hξ' : ξ' ∈ S.Λ) h6 h7 => hT ξ ξ' (hS.height_mem ξ hξ).1
      (hS.height_mem ξ hξ).2 (hS.height_mem ξ' hξ').1 (hS.height_mem ξ' hξ').2 h6 h7
    exact ⟨build T₁ _ _ hsi0 hσ1 s1 (fun ξ hξ ξ' hξ' => (hK ξ hξ ξ' hξ').1)
        (fun ξ hξ ξ' hξ' h6 h7 => (hTT ξ hξ ξ' hξ' h6 h7).1),
      build T₂ _ _ hsi0 hσ1 s2 (fun ξ hξ ξ' hξ' => (hK ξ hξ ξ' hξ').2.1)
        (fun ξ hξ ξ' hξ' h6 h7 => (hTT ξ hξ ξ' hξ' h6 h7).2.1),
      build T₃ _ _ (pow_nonneg hsi0 2) hσ2 s3 (fun ξ hξ ξ' hξ' => (hK ξ hξ ξ' hξ').2.2)
        (fun ξ hξ ξ' hξ' h6 h7 => (hTT ξ hξ ξ' hξ' h6 h7).2.2)⟩
  · push Not at him
    have build : ∀ (θ : ℝ) (K : Space (d + 1) → Space (d + 1) → ℝ), 0 ≤ θ →
        (∀ ξ ∈ S.Λ, ∀ ξ' ∈ S.Λ, |K ξ ξ'| ≤ S.h⁻¹ ^ 3) → Approx S x K θ N := by
      intro θ K hθ hKb
      refine ⟨fun _ _ => 0, fun b => ?_, fun ξ hξ ξ' hξ' => ?_⟩
      · have h5 : ∀ q : Space (d + 1) × Space d, ‖pairSum S.Λ (fun _ _ => 0) (twist q b)‖ = 0 := by
          intro q
          simp [pairSum]
        simp only [h5, integral_zero]
        exact mul_nonneg hθ (integral_nonneg fun q => by positivity)
      · refine error_le hh h2i (hKb ξ hξ ξ' hξ') ?_ (hg0 ξ hξ) (hg0 ξ' hξ') (hg1 ξ hξ)
          (hg1 ξ' hξ') (Or.inr (Or.inl (htail ξ hξ (Or.inr him))))
        rw [abs_zero]
        positivity
    exact ⟨build _ _ (by positivity) fun ξ hξ ξ' hξ' => (hK ξ hξ ξ' hξ').1,
      build _ _ (by positivity) fun ξ hξ ξ' hξ' => (hK ξ hξ ξ' hξ').2.1,
      build _ _ (by positivity) fun ξ hξ ξ' hξ' => (hK ξ hξ ξ' hξ').2.2⟩

end RelErrorAux

end ReverseSquareKnapp
