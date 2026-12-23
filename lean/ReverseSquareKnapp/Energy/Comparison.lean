-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.MooreMore

/-! # The comparison principle for the Moore determinant -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

theorem QPosDef.smul_pos {m : ℕ} {A : QMat m} (hA : QPosDef A) {t : ℝ} (ht : 0 < t) :
    QPosDef (t • A) := by
  refine ⟨isHermitian_smul t hA.1, fun x hx => ?_⟩
  rw [qForm_smul]
  exact mul_pos ht (hA.2 x hx)

theorem qPosDef_one {m : ℕ} : QPosDef (1 : QMat m) :=
  ⟨Matrix.isHermitian_one, fun x hx => by rw [qForm_one]; exact qNormSq_pos hx⟩

theorem hessQ_const {m : ℕ} (c : ℝ) (x : Slot m) : hessQ (fun _ => c) x = 0 := by
  have h : ∀ ν β, (slotDeriv ν β fun _ : Slot m => c) = fun _ => 0 := by
    intro ν β
    ext1 y
    simp [slotDeriv]
  ext1 μ ν
  simp only [hessQ, h]
  simp [slotDeriv]

/-- Let `K` be closed with interior part `G`, and let all functions take their values on `K` already on
a compact subset `K₀` (`K₀ = K` for a ball, a compact fundamental piece in the periodic case). If
`H(B + u₁) > 0`, `det H(B + u₂) ≤ det H(B + u₁)` in `G`, and `u₁ ≤ u₂` on `K \ G`, then `u₁ ≤ u₂`. The
function `q` with positive Hessian serves as a perturbation. -/
theorem moore_comparison {m : ℕ} (hm : 0 < m) {K G K₀ : Set (Slot m)} {B u₁ u₂ q : Slot m → ℝ}
    (hG : IsOpen G) (hGK : G ⊆ K) (hK₀ : IsCompact K₀) (hK₀K : K₀ ⊆ K)
    (hper : ∀ y ∈ K, ∃ y' ∈ K₀, u₁ y' = u₁ y ∧ u₂ y' = u₂ y ∧ q y' = q y)
    (hBG : ContDiffOn ℝ 2 B G) (hu₁G : ContDiffOn ℝ 2 u₁ G) (hu₂G : ContDiffOn ℝ 2 u₂ G)
    (hqG : ContDiffOn ℝ 2 q G) (hu₁ : ContinuousOn u₁ K) (hu₂ : ContinuousOn u₂ K)
    (hq : ContinuousOn q K) (hqpos : ∀ y ∈ G, QPosDef (hessQ q y))
    (hpos : ∀ y ∈ G, QPosDef (hessQ (fun x => B x + u₁ x) y))
    (hdet : ∀ y ∈ G, QPos (hessQ (fun x => B x + u₂ x) y) →
      mooreDet m (hessQ (fun x => B x + u₂ x) y) ≤ mooreDet m (hessQ (fun x => B x + u₁ x) y))
    (hbd : ∀ y ∈ K, y ∉ G → u₁ y ≤ u₂ y) : ∀ y ∈ K, u₁ y ≤ u₂ y := by
  by_contra! hcon
  obtain ⟨y, hyK, hy⟩ := hcon
  obtain ⟨y', hy', -⟩ := hper y hyK
  obtain ⟨Q, hQ⟩ := hK₀.exists_bound_of_continuousOn (hq.mono hK₀K)
  have hQ' : ∀ x ∈ K, |q x| ≤ Q := by
    intro x hx
    obtain ⟨x', hx', -, -, h3⟩ := hper x hx
    rw [← h3]
    exact hQ x' hx'
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ' y hyK)
  set gap : ℝ := u₁ y - u₂ y with hgap
  have hgap0 : 0 < gap := sub_pos.2 hy
  set t : ℝ := gap / (2 * Q + 1) with ht
  have ht0 : 0 < t := by positivity
  have htQ : 2 * (t * Q) < gap := by
    have h1 : t * (2 * Q + 1) = gap := by rw [ht]; field_simp
    nlinarith
  set w : Slot m → ℝ := fun x => u₁ x - u₂ x + t * q x with hw
  have hwc : ContinuousOn w K₀ :=
    ((hu₁.sub hu₂).add (continuousOn_const.mul hq)).mono hK₀K
  obtain ⟨y₀, hy₀, hmax⟩ := hK₀.exists_isMaxOn ⟨y', hy'⟩ hwc
  have hmax' : ∀ x ∈ K, w x ≤ w y₀ := by
    intro x hx
    obtain ⟨x', hx', h1, h2, h3⟩ := hper x hx
    have h4 : w x = w x' := by simp only [hw, h1, h2, h3]
    rw [h4]
    exact hmax hx'
  have hy₀K := hK₀K hy₀
  have hy₀G : y₀ ∈ G := by
    by_contra hn
    have h1 := hbd y₀ hy₀K hn
    have h2 := hmax' y hyK
    have h3 := (abs_le.1 (hQ' y hyK)).1
    have h4 := (abs_le.1 (hQ' y₀ hy₀K)).2
    have h5 : t * q y₀ ≤ t * Q := mul_le_mul_of_nonneg_left h4 ht0.le
    have h6 : t * -Q ≤ t * q y := mul_le_mul_of_nonneg_left h3 ht0.le
    simp only [hw] at h2
    linarith
  have hnhds := hG.mem_nhds hy₀G
  have hB := hBG.contDiffAt hnhds
  have h1 := hu₁G.contDiffAt hnhds
  have h2 := hu₂G.contDiffAt hnhds
  have h3 := hqG.contDiffAt hnhds
  set H₁ := hessQ (fun x => B x + u₁ x) y₀ with hH₁
  set H₂ := hessQ (fun x => B x + u₂ x) y₀ with hH₂
  have hmin : IsLocalMin (fun x => (B x + u₂ x) + ((-1) * (B x + u₁ x) + (-t) * q x)) y₀ := by
    filter_upwards [hnhds] with x hx
    have h4 := hmax' x (hGK hx)
    simp only [hw] at h4
    linarith
  have hP := hessQ_pos_of_isLocalMin ((hB.add h2).add
    ((contDiffAt_const.mul (hB.add h1)).add (contDiffAt_const.mul h3))) hmin
  rw [hessQ_add (hB.add h2) ((contDiffAt_const.mul (hB.add h1)).add (contDiffAt_const.mul h3)),
    hessQ_add (contDiffAt_const.mul (hB.add h1)) (contDiffAt_const.mul h3),
    hessQ_const_mul _ (hB.add h1), hessQ_const_mul _ h3, ← hH₁, ← hH₂] at hP
  have hR : QPosDef (t • hessQ q y₀) := (hqpos y₀ hy₀G).smul_pos ht0
  have hP₁ : QPosDef H₁ := hpos y₀ hy₀G
  have hdiff : H₂ - (H₁ + t • hessQ q y₀) = H₂ + ((-1 : ℝ) • H₁ + (-t) • hessQ q y₀) := by
    rw [neg_smul, neg_smul, one_smul]
    abel
  have hP₂ : QPos H₂ := by
    have h4 : H₂ = (H₂ - (H₁ + t • hessQ q y₀)) + (H₁ + t • hessQ q y₀) := (sub_add_cancel _ _).symm
    rw [h4, hdiff]
    exact hP.add (hP₁.pos.add hR.pos)
  have h5 := mooreDet_lt_add hm hP₁ hR
  have h6 := mooreDet_mono (hP₁.pos.add hR.pos) (by rw [hdiff]; exact hP)
  exact absurd (hdet y₀ hy₀G hP₂) (not_le.2 (h5.trans_le h6))

/-- Comparison with a quadratic on a ball: if `det H(B + u) ≥ g₀` on the ball of radius `ϱ` about
`Y₀`, `u ≤ 0`, and the matrices `H(B) + 6c` have determinant at most `g₀`, then `u(Y₀) ≤ -c ϱ²`. -/
theorem le_neg_of_det_ball {m : ℕ} (hm : 0 < m) {B u : Slot m → ℝ} {Y₀ : Slot m} {ϱ c g₀ : ℝ}
    (hϱ : 0 < ϱ) (hc : 0 ≤ c) (hB : ContDiffOn ℝ 2 B (Metric.ball Y₀ ϱ))
    (hu : ContDiffOn ℝ 2 u (Metric.ball Y₀ ϱ)) (huc : ContinuousOn u (Metric.closedBall Y₀ ϱ))
    (hu0 : ∀ y ∈ Metric.closedBall Y₀ ϱ, u y ≤ 0)
    (hpos : ∀ y ∈ Metric.ball Y₀ ϱ, QPosDef (hessQ (fun x => B x + u x) y))
    (hlow : ∀ y ∈ Metric.ball Y₀ ϱ, g₀ ≤ mooreDet m (hessQ (fun x => B x + u x) y))
    (hquad : ∀ y ∈ Metric.ball Y₀ ϱ,
      mooreDet m (hessQ B y + (6 * c) • (1 : QMat m)) ≤ g₀) : u Y₀ ≤ -(c * ϱ ^ 2) := by
  have hsq : ContDiff ℝ 2 fun y : Slot m => ‖y - Y₀‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hv : ContDiff ℝ 2 fun y : Slot m => c * ‖y - Y₀‖ ^ 2 + -(c * ϱ ^ 2) :=
    (contDiff_const.mul hsq).add contDiff_const
  have hHv : ∀ y ∈ Metric.ball Y₀ ϱ,
      hessQ (fun x => B x + (c * ‖x - Y₀‖ ^ 2 + -(c * ϱ ^ 2))) y =
        hessQ B y + (6 * c) • (1 : QMat m) := by
    intro y hy
    rw [hessQ_add (hB.contDiffAt (Metric.isOpen_ball.mem_nhds hy)) hv.contDiffAt,
      hessQ_add (contDiff_const.mul hsq).contDiffAt contDiffAt_const, hessQ_const, add_zero,
      hessQ_const_mul _ hsq.contDiffAt, hessQ_norm_sq, smul_smul, mul_comm c]
  have key := moore_comparison hm (K := Metric.closedBall Y₀ ϱ) (G := Metric.ball Y₀ ϱ)
    (K₀ := Metric.closedBall Y₀ ϱ) (B := B) (u₁ := u)
    (u₂ := fun y => c * ‖y - Y₀‖ ^ 2 + -(c * ϱ ^ 2)) (q := fun y => ‖y - Y₀‖ ^ 2)
    Metric.isOpen_ball Metric.ball_subset_closedBall (isCompact_closedBall _ _) subset_rfl
    (fun y hy => ⟨y, hy, rfl, rfl, rfl⟩) hB hu hv.contDiffOn hsq.contDiffOn huc
    hv.continuous.continuousOn hsq.continuous.continuousOn
    (fun y _ => by rw [hessQ_norm_sq]; exact qPosDef_one.smul_pos (by norm_num)) hpos
    (fun y hy _ => by rw [hHv y hy]; exact (hquad y hy).trans (hlow y hy))
    (fun y hy hn => by
      have h1 : ‖y - Y₀‖ = ϱ := by
        rw [← dist_eq_norm]
        exact le_antisymm hy (not_lt.1 hn)
      simp only [h1, add_neg_cancel]
      exact hu0 y hy) Y₀ (Metric.mem_closedBall_self hϱ.le)
  simpa using key

end ReverseSquareKnapp
