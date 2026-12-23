-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds.Mass

/-! # The size of the current and the Gaussians on the wall -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace BoundsAux

open CurrentAux

lemma qPos_one_flux {m : ℕ} : QPos (1 : QMat m) :=
  ⟨Matrix.isHermitian_one, fun x => by rw [qForm_one]; exact qNormSq_nonneg x⟩

lemma sum_sq_modeB_le {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (_hx : x ∈ Setup.domain P) (q : Space (d + 1) × Space d) {m D : ℝ}
    (hm : ∀ ξ ∈ S.Λ, gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ ≤ m)
    (hD : ∑ j, (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 ≤ D) :
    ∑ j, (∑ ξ ∈ S.Λ, ‖modeB S.f (twist q (S.c j)) x ξ‖) ^ 2 ≤ m ^ 2 * D := by
  refine sum_sq_weight_le (fun _ _ _ => norm_nonneg _) (fun j ξ hξ => ?_) hD
  rw [norm_modeB_bounds _ _ _ (height_pos_of_meets hP hS hξ).le, norm_twist_bounds]
  exact mul_le_mul_of_nonneg_right (hm ξ hξ) (norm_nonneg _)

lemma norm_toC_bounds (u : Space d) : ‖toC u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [toC_apply]

lemma norm_embK_bounds (w : ℂ) : ‖embK w‖ = ‖w‖ := by
  have h := normSq_embK_current w
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_iotaE {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) : ‖iotaE e w‖ = ‖w‖ := by
  have h := normSq_iotaE he w
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- A bound of the entries of the columns `V_v`. -/
noncomputable def liftBound (P : Params) : ℝ := 1 + P.ϱ + P.C 0 + P.C 1 * P.ϱ

lemma norm_fderiv_chart_le_bounds {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L)
    {W : CSpace d} (hW : ‖W‖ < P.ϱ) : ‖fderiv ℂ L W‖ ≤ P.C 1 := by
  have h1 := hf.bound_L 1 W hW
  have h2 : DifferentiableAt ℂ L W :=
    (hf.holomorphic.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hW))).differentiableAt
      (by simp)
  rw [norm_iteratedFDeriv_one, h2.fderiv_restrictScalars ℝ] at h1
  simpa using h1

lemma norm_liftCol_le {P : Params} (hP : P.Valid) {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) {v : Space d} (hv : ‖v‖ ≤ P.r₀) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (μ : Fin (d + 2)) : ‖liftCol f L v x μ‖ ≤ liftBound P := by
  have hW : ‖slopeVar x‖ < P.ϱ := hx.2
  have h0 : 0 ≤ P.C 0 := C_nonneg hP hf 0
  have h1 : 0 ≤ P.C 1 := C_nonneg hP hf 1
  have hϱ : 0 < P.ϱ := (norm_nonneg _).trans_lt hW
  have hu := (hf.gradient_mem v hv).le
  have h2 : 0 ≤ P.C 1 * P.ϱ := mul_nonneg h1 hϱ.le
  unfold liftCol liftBound
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [Fin.cons_zero, norm_one]
    linarith
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.cons_succ, Fin.snoc_last]
      have h3 : ‖L (slopeVar x)‖ ≤ P.C 0 := by
        have h4 := hf.bound_L 0 _ hW
        rwa [norm_iteratedFDeriv_zero] at h4
      have h5 : ‖fderiv ℂ L (slopeVar x) (toC (gradient f v) - slopeVar x)‖ ≤
          P.C 1 * (P.ϱ + P.ϱ) := by
        refine ((fderiv ℂ L (slopeVar x)).le_opNorm _).trans ?_
        refine mul_le_mul (norm_fderiv_chart_le_bounds hf hW) ?_ (norm_nonneg _) h1
        refine (norm_sub_le _ _).trans (add_le_add ?_ hW.le)
        rwa [norm_toC_bounds]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [h6]
      linarith
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      have h3 : ‖slopeVar x j‖ ≤ P.ϱ := (PiLp.norm_apply_le _ j).trans hW.le
      have h4 : ‖(gradient f v j : ℂ)‖ ≤ P.ϱ := by
        rw [Complex.norm_real]
        exact (PiLp.norm_apply_le _ j).trans hu
      rw [norm_div]
      have h6 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h6, div_le_iff₀ two_pos]
      have h7 := norm_add_le (slopeVar x j) (gradient f v j : ℂ)
      linarith

lemma qForm_qOuter {m : ℕ} (v y : Fin m → ℍ[ℝ]) : qForm (qOuter v) y = ‖star v ⬝ᵥ y‖ ^ 2 := by
  have h : star y ⬝ᵥ (fun i => v i * (star v ⬝ᵥ y)) = star (star v ⬝ᵥ y) * (star v ⬝ᵥ y) := by
    rw [← star_dotProduct_eq_star]
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  rw [qForm, qOuter_mulVec, h, Quaternion.star_mul_self, Quaternion.re_coe,
    Quaternion.normSq_eq_norm_mul_self, sq]

lemma qForm_qOuter_le {m : ℕ} (v y : Fin m → ℍ[ℝ]) :
    qForm (qOuter v) y ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  rw [qForm_qOuter]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, Pi.star_apply, Quaternion.norm_star]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma norm_waveCol_le {P : Params} (hP : P.Valid) {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) {Λ : Finset (Space (d + 1))} (hΛ : ∀ ξ ∈ Λ, ‖slope ξ‖ ≤ P.r₀)
    (a : Space (d + 1) → ℂ) {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) (μ : Fin (d + 2)) :
    ‖waveCol f L Λ a x μ‖ ≤ liftBound P * ∑ ξ ∈ Λ, ‖modeB f a x ξ‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
  rw [norm_mul, norm_embK_bounds, norm_iotaE (norm_unitOf hx.1), norm_star]
  exact mul_le_mul_of_nonneg_right (norm_liftCol_le hP hf (hΛ ξ hξ) hx μ) (norm_nonneg _)

lemma qForm_waveMat_le {P : Params} (hP : P.Valid) {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) {Λ : Finset (Space (d + 1))} (hΛ : ∀ ξ ∈ Λ, ‖slope ξ‖ ≤ P.r₀)
    (a : Space (d + 1) → ℂ) {x : Slot (d + 2)} (hx : x ∈ Setup.domain P)
    (y : Fin (d + 2) → ℍ[ℝ]) :
    qForm (waveMat f L Λ a x) y ≤
      ((d + 2) * liftBound P ^ 2 * (∑ ξ ∈ Λ, ‖modeB f a x ξ‖) ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  refine (qForm_qOuter_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ μ, ‖waveCol f L Λ a x μ‖ ^ 2
      ≤ ∑ _μ : Fin (d + 2), (liftBound P * ∑ ξ ∈ Λ, ‖modeB f a x ξ‖) ^ 2 :=
        Finset.sum_le_sum fun μ _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_waveCol_le hP hf hΛ a hx μ) 2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The scale `(h/s)^{1/2}` is small. -/
lemma sqrt_div_le {h s ε : ℝ} (hh : 0 < h) (hs : h ^ (1 - ε) ≤ s) : √(h / s) ≤ h ^ (ε / 2) := by
  have hpos : 0 < h ^ (1 - ε) := Real.rpow_pos_of_pos hh _
  have h2 : h / s ≤ h ^ ε := by
    rw [div_le_iff₀ (hpos.trans_le hs)]
    calc h = h ^ ε * h ^ (1 - ε) := by
          rw [← Real.rpow_add hh]
          simp
      _ ≤ h ^ ε * s := by gcongr
  calc √(h / s) ≤ √(h ^ ε) := Real.sqrt_le_sqrt h2
    _ = h ^ (ε / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; ring_nf

lemma sqrt_mul_log_le {h s ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hs : h ^ (1 - ε) ≤ s) :
    √(h / s) * Real.log h⁻¹ ≤ h ^ (ε / 2) * Real.log h⁻¹ :=
  mul_le_mul_of_nonneg_right (sqrt_div_le hh hs) (Real.log_nonneg ((one_le_inv₀ hh).2 hh1))

lemma exists_center {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    {W : CSpace d} (hW : ‖W‖ ≤ P.w₀) :
    ∃ v₀ : Space d, ‖v₀‖ ≤ P.r₀ / 2 ∧ ∀ j, (W j).re = gradient f v₀ j := by
  have h1 : ‖(WithLp.toLp 2 fun j => (W j).re : Space d)‖ ≤ ‖W‖ := norm_le_of_re fun j => rfl
  obtain ⟨v₀, h2, h3⟩ := hf.surjective (WithLp.toLp 2 fun j => (W j).re) (h1.trans hW)
  exact ⟨v₀, h2, fun j => by rw [h3]⟩

lemma norm_sq_le_re_im {W : CSpace d} {u : Space d} (hu : ∀ j, (W j).re = u j) {e : ℝ}
    (he : ∀ j, |(W j).im| ≤ e) : ‖W‖ ^ 2 ≤ ‖u‖ ^ 2 + d * e ^ 2 := by
  have h1 : ‖W‖ ^ 2 = ‖u‖ ^ 2 + ∑ j, (W j).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, ← hu j, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1]
  gcongr
  calc ∑ j, (W j).im ^ 2 ≤ ∑ _j : Fin d, e ^ 2 :=
        Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.1 (he j)).1 (abs_le.1 (he j)).2
    _ = d * e ^ 2 := by simp

lemma wall_cut_slope {S : Setup d} (hw : 0 < S.w₀) {x : Slot (d + 2)} (h0 : S.wall x = 0)
    (hcut : S.cut x ≠ 0) : 3 / 4 * S.w₀ ^ 2 < ‖slopeVar x‖ ^ 2 := by
  have h1 : ‖S.qVar x‖ ^ 2 < 1 / 400 := by
    by_contra h2
    push Not at h2
    refine hcut (Real.smoothTransition.zero_of_nonpos ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  have h3 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖S.qVar x‖ ^ 2 - 1 = 0 := h0
  have h4 : 3 / 4 < ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 := by linarith
  rwa [lt_div_iff₀ (pow_pos hw 2)] at h4

/-- On the wall, where the cutoff is nonzero, all Gaussians are smaller than every power of `h`. -/
lemma exists_wall_tail {P : Params} (hP : P.Valid) (N : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ x ∈ regionBody S.times S.wall, S.wall x = 0 → S.cut x ≠ 0 → ∀ ξ ∈ S.Λ,
        gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ ≤ S.h ^ N := by
  obtain ⟨h₁, hh₁, -, H₁⟩ := exists_gauss_tail_aux (d := d) hP N
  set A : ℝ := 1 + |P.C 2| + d with hA
  have hA1 : 1 ≤ A := by
    have := abs_nonneg (P.C 2)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set η : ℝ := P.w₀ / (4 * A) with hη
  have hη0 : 0 < η := div_pos hP.w₀_pos (by positivity)
  obtain ⟨h₀, h0, h01, H⟩ := exists_threshold ((eventually_lt_small hh₁).and
    ((eventually_mul_rpow_le hP.ε_pos P.Cv hP.r₀_pos).and
    ((eventually_mul_rpow_le hP.ε_pos P.Cv hη0).and
    (eventually_rpow_mul_log_pow_le (half_pos hP.ε_pos) 1 1 hη0))))
  refine ⟨h₀, h0, h01, fun S hS x hx hwall hcut ξ hξ => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := H S.h hS.h_pos hS.h_lt
  rw [one_mul, pow_one] at e4
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans h01
  obtain ⟨b1, b2, b3, b4⟩ := body_facts hP hS hx
  obtain ⟨v₀, hv₀, hW⟩ := exists_center hS.chart b3
  have hr := (hS.slope_le ξ hξ).trans e2
  refine H₁ S.f S.L hS.chart S.h ‖tauOf x‖ (slopeVar x) v₀ ξ hh e1 b1.le hv₀ hW
    (hS.height_mem ξ hξ).1 (hS.height_mem ξ hξ).2 hr ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hδ := (sqrt_mul_log_le hh hh1.le b1.le).trans e4
  have c3 : ‖v₀‖ ≤ 2 * η := by
    have c4 : ‖v₀‖ ≤ ‖slope ξ‖ + ‖slope ξ - v₀‖ := by
      have c5 := norm_sub_le (slope ξ) (slope ξ - v₀)
      rwa [sub_sub_cancel] at c5
    linarith [(hS.slope_le ξ hξ).trans e3]
  have c6 : ‖gradient S.f v₀‖ ≤ (A - d) * (2 * η) := by
    refine (norm_gradient_le hP hS.chart (hv₀.trans (by linarith [hP.r₀_pos]))).trans ?_
    refine mul_le_mul ?_ c3 (norm_nonneg _) ?_
    · rw [hA]
      linarith [le_abs_self (P.C 2)]
    · rw [hA]
      linarith [abs_nonneg (P.C 2)]
  have c7 := norm_sq_le_re_im hW fun j => (c2 j).trans hδ
  have c8 := wall_cut_slope (hS.w₀_eq ▸ hP.w₀_pos) hwall hcut
  rw [hS.w₀_eq] at c8
  have c9 : ‖gradient S.f v₀‖ ^ 2 ≤ ((A - d) * (2 * η)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) c6 2
  have c10 : A * η = P.w₀ / 4 := by
    rw [hη]
    field_simp
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have c11 : ((A - d) * (2 * η)) ^ 2 + d * η ^ 2 ≤ 4 * (A * η) ^ 2 + (A * η) ^ 2 := by
    have c12 : (A - d) ^ 2 ≤ A ^ 2 := by
      refine pow_le_pow_left₀ ?_ (by linarith) 2
      rw [hA]
      linarith [abs_nonneg (P.C 2)]
    have c13 : (d : ℝ) ≤ A ^ 2 := by
      have c14 : (d : ℝ) ≤ A := by
        rw [hA]
        linarith [abs_nonneg (P.C 2)]
      nlinarith
    have c15 : 0 ≤ η ^ 2 := sq_nonneg _
    calc ((A - d) * (2 * η)) ^ 2 + d * η ^ 2 = 4 * ((A - d) ^ 2 * η ^ 2) + d * η ^ 2 := by ring
      _ ≤ 4 * (A ^ 2 * η ^ 2) + A ^ 2 * η ^ 2 := by gcongr
      _ = _ := by ring
  rw [c10] at c11
  have c16 : 0 < P.w₀ ^ 2 := pow_pos hP.w₀_pos 2
  nlinarith

end BoundsAux

end ReverseSquareKnapp
