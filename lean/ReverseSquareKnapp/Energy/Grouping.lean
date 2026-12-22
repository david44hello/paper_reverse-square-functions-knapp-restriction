-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Local

/-! # Section 2: grouping of the caps into angular balls of radius `h^{η/4}` -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- A maximal `ϱ`-separated subfamily of a finite family, and the assignment of each point to a
point of the subfamily at distance at most `ϱ`. -/
theorem exists_group_centers {n m : ℕ} (θ : Fin m → Space n) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ (s : Finset (Fin m)) (g : Fin m → Fin m), (∀ j, g j ∈ s) ∧ (∀ j, ‖θ j - θ (g j)‖ ≤ ϱ) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ϱ ≤ ‖θ i - θ j‖ := by
  classical
  set T : Finset (Finset (Fin m)) := Finset.univ.filter fun s =>
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ϱ ≤ ‖θ i - θ j‖ with hT
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image Finset.card ⟨∅, by simp [hT]⟩
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ϱ ≤ ‖θ i - θ j‖ := (Finset.mem_filter.1 hs).2
  have hcov : ∀ j, ∃ i ∈ s, ‖θ j - θ i‖ ≤ ϱ := by
    intro j
    by_contra hc
    push Not at hc
    have hj : j ∉ s := fun hj => by
      have := hc j hj
      rw [sub_self, norm_zero] at this
      linarith
    have hins : insert j s ∈ T := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi k hk hik => ?_⟩
      rcases Finset.mem_insert.1 hi with hi' | hi' <;>
        rcases Finset.mem_insert.1 hk with hk' | hk'
      · exact absurd (hi'.trans hk'.symm) hik
      · rw [hi']
        exact (hc k hk').le
      · rw [hk', norm_sub_rev]
        exact (hc i hi').le
      · exact hsep i hi' k hk' hik
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  choose g hg hg' using hcov
  exact ⟨s, g, hg, hg', hsep⟩

/-- The number of the groups. -/
theorem exists_card_groups_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (θ : Fin m → Space n),
    (∀ j, ‖θ j‖ = 1) → ∀ (s : Finset (Fin m)) (ϱ : ℝ), 0 < ϱ → ϱ ≤ 1 →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ϱ ≤ ‖θ i - θ j‖) → (s.card : ℝ) ≤ C * ϱ⁻¹ ^ n := by
  obtain ⟨C, hC, H⟩ := exists_card_caps_le n
  refine ⟨C * 2 ^ n, by positivity, fun {m} θ hθ s ϱ hϱ hϱ1 hs => ?_⟩
  have h1 := H (K := {x | ‖x‖ = 1}) (fun _ h => h) s.card
    (fun i => θ (s.equivFin.symm i : Fin m)) ϱ hϱ
    ⟨fun i => hθ _, fun i j hij => hs _ (s.equivFin.symm i).2 _ (s.equivFin.symm j).2 fun h =>
      hij (s.equivFin.symm.injective (Subtype.ext h))⟩
  refine h1.trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  have h2 : 1 ≤ ϱ⁻¹ := (one_le_inv₀ hϱ).2 hϱ1
  rw [one_div]
  linarith

/-- The frequencies of one group: the other caps are empty. -/
noncomputable def groupFreq {n m : ℕ} (g : Fin m → Fin m) (Λ : Fin m → Finset (Space n))
    (i j : Fin m) : Finset (Space n) :=
  if g j = i then Λ j else ∅

theorem periodicWave_groupFreq {n m : ℕ} (φ : Space n → ℝ) (g : Fin m → Fin m)
    (Λ : Fin m → Finset (Space n)) (a : Space n → ℂ) (i j : Fin m) (t : ℝ) (x : Space n) :
    periodicWave φ (groupFreq g Λ i j) a t x =
      if g j = i then periodicWave φ (Λ j) a t x else 0 := by
  rw [groupFreq]
  split_ifs <;> simp [periodicWave]

theorem sum_groupFreq {n m : ℕ} (φ : Space n → ℝ) {g : Fin m → Fin m} {s : Finset (Fin m)}
    (hg : ∀ j, g j ∈ s) (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ) (t : ℝ)
    (x : Space n) : ∑ i ∈ s, ∑ j, periodicWave φ (groupFreq g Λ i j) (a j) t x =
      ∑ j, periodicWave φ (Λ j) (a j) t x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [periodicWave_groupFreq]
  rw [Finset.sum_ite_eq, ite_eq_left (hg j)]

theorem squareFunction_groupFreq_le {n m : ℕ} (φ : Space n → ℝ) (g : Fin m → Fin m)
    (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ) (i : Fin m) (x : Space n) :
    squareFunction (fun j => periodicWave φ (groupFreq g Λ i j) (a j) 0) x ≤
      squareFunction (fun j => periodicWave φ (Λ j) (a j) 0) x := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  simp only [periodicWave_groupFreq]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]
    positivity

/-- Smallness of `h` for the grouping: the caps are smaller than the groups. -/
theorem exists_small_grouping {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) (C₀ : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ h, 0 < h → h < t → C₀ * h ^ (1 / 2 - η) ≤ h ^ (η / 4) := by
  obtain ⟨t, ht0, -, Ht⟩ := exists_rpow_lt (e := 1 / 2 - η - η / 4) (t := 1 / (|C₀| + 1))
    (by linarith) (by positivity)
  refine ⟨t, ht0, fun h hh hht => ?_⟩
  have h1 := (Ht h hh hht).le
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : h ^ (1 / 2 - η) = h ^ (1 / 2 - η - η / 4) * h ^ (η / 4) := by
    rw [← Real.rpow_add hh]
    ring_nf
  have h3 : 0 < h ^ (1 / 2 - η - η / 4) := Real.rpow_pos_of_pos hh _
  have h4 : C₀ * h ^ (1 / 2 - η - η / 4) ≤ 1 := by nlinarith [le_abs_self C₀]
  rw [h2, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) h4

/-- The caps are divided into `O(h^{-nη/4})` groups, and the estimates of the groups are added. For `h`
bounded away from zero the estimate is elementary. -/
theorem periodicEstimate_of_local {n : ℕ} (hn : 2 ≤ n) {Cn : ℝ} (hCn : 0 ≤ Cn)
    (H : LocalEstimate n Cn) : PeriodicEstimate n (Cn + n) := by
  intro φ Ω K hφ hK c c₁ C₁ C₀ η L hc hc₁ hη hη' hL
  obtain ⟨A₁, h₀, hh₀, hh₀1, H₁⟩ := H φ Ω K hφ hK c c₁ C₁ C₀ η L hc hc₁ hη hη' hL
  obtain ⟨t, ht0, Ht⟩ := exists_small_grouping hη hη' C₀
  obtain ⟨A₂, H₂⟩ := exists_large_h hn φ hK.unit (C₁ := C₁) hc hL (lt_min hh₀ ht0)
  obtain ⟨C, hC, hcard⟩ := exists_card_groups_le n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨max A₂ (C.toNNReal * A₁), ?_⟩
  intro h hh hh1 O m θ Λ a hθ hΛ
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * n / (n - 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_two.trans (two_le_critical hn))
  set Q : ℝ≥0∞ := eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
    (ENNReal.ofReal (2 * n / (n - 1))) (volume.restrict (torusCell O L)) with hQ
  rcases le_or_gt (min h₀ t) h with hlarge | hsmall
  · refine (H₂ h hlarge hh1 O m θ Λ a hθ fun j ξ hξ => ⟨(hΛ j ξ hξ).1.2.1, (hΛ j ξ hξ).2⟩).trans ?_
    gcongr
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (h ^ (-((Cn + n) * η))) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le ?_)
      have : 0 ≤ (Cn + n) * η := by positivity
      linarith
    calc (A₂ : ℝ≥0∞) ≤ (max A₂ (C.toNNReal * A₁) : ℝ≥0) := by
          exact_mod_cast le_max_left _ _
      _ ≤ _ := le_mul_of_one_le_right' h1
  · have hϱ : 0 < h ^ (η / 4) := Real.rpow_pos_of_pos hh _
    have hϱ1 : h ^ (η / 4) ≤ 1 := Real.rpow_le_one hh.le hh1.le (by positivity)
    obtain ⟨s, g, hg, hg', hsep⟩ := exists_group_centers θ hϱ
    have hs := hcard θ (fun j => hK.unit _ (hθ.mem j)) s _ hϱ hϱ1 hsep
    have hsplit : (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1) =
        ∑ i ∈ s, fun z : Space n × ℝ => ∑ j, periodicWave φ (groupFreq g Λ i j) (a j) z.2 z.1 := by
      funext z
      rw [Finset.sum_apply]
      exact (sum_groupFreq φ hg Λ a z.2 z.1).symm
    have hgroup : ∀ i ∈ s, eLpNorm (fun z : Space n × ℝ =>
        ∑ j, periodicWave φ (groupFreq g Λ i j) (a j) z.2 z.1) (ENNReal.ofReal (2 * n / (n - 1)))
          ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1))) ≤
        A₁ * ENNReal.ofReal (h ^ (-(Cn * η))) * Q := by
      intro i _
      refine (H₁ h hh (hsmall.trans_le (min_le_left _ _)) O m θ (groupFreq g Λ i) a (θ i)
        (hθ.mem i) hθ fun j ξ hξ => ?_).trans ?_
      · rw [groupFreq] at hξ
        split_ifs at hξ with hji
        · obtain ⟨h1, h2⟩ := hΛ j ξ hξ
          refine ⟨h1, h2, ?_⟩
          have h3 := norm_sub_le_norm_sub_add_norm_sub (‖ξ‖⁻¹ • ξ) (θ j) (θ i)
          have h4 := hg' j
          rw [hji] at h4
          have h5 := h1.2.2.2
          have h6 := Ht h hh (hsmall.trans_le (min_le_right _ _))
          linarith
        · simp at hξ
      · gcongr
        refine eLpNorm_mono_real
          (continuous_squareFunction_periodicWave φ _ a).aestronglyMeasurable fun x => ?_
        rw [Real.norm_of_nonneg (squareFunction_nonneg_local _ _)]
        exact squareFunction_groupFreq_le φ g Λ a i x
    rw [hsplit]
    refine (eLpNorm_sum_le hp1).trans ((Finset.sum_le_sum hgroup).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ Q
    have hexp : (h ^ (η / 4))⁻¹ ^ n * h ^ (-(Cn * η)) ≤ h ^ (-((Cn + n) * η)) := by
      rw [← Real.rpow_neg hh.le, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
      refine Real.rpow_le_rpow_of_exponent_ge hh hh1.le ?_
      have : 0 ≤ (n : ℝ) * η := by positivity
      nlinarith
    calc (s.card : ℝ≥0∞) * (A₁ * ENNReal.ofReal (h ^ (-(Cn * η))))
        ≤ ENNReal.ofReal (C * (h ^ (η / 4))⁻¹ ^ n) * (A₁ * ENNReal.ofReal (h ^ (-(Cn * η)))) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hs
      _ = ENNReal.ofReal C * A₁ *
            ENNReal.ofReal ((h ^ (η / 4))⁻¹ ^ n * h ^ (-(Cn * η))) := by
          rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ (max A₂ (C.toNNReal * A₁) : ℝ≥0) * ENNReal.ofReal (h ^ (-((Cn + n) * η))) := by
          gcongr
          have h7 : ENNReal.ofReal C * A₁ = ((C.toNNReal * A₁ : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_mul]
            rfl
          rw [h7]
          exact_mod_cast le_max_right _ _

end ReverseSquareKnapp
