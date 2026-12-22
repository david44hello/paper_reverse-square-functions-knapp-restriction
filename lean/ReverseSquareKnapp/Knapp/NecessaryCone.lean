-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Necessary
public import ReverseSquareKnapp.Knapp.NecessaryCone.Boxes
public import ReverseSquareKnapp.Knapp.NecessaryCone.CapSum

/-! # Necessity of `u ≤ w` on the entire cone -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The measure of the part of the cone over `A` with radii in `(1, 2)`. -/
theorem coneMeasure_slab_le {n : ℕ} {S : Set (Space n)} [IsFiniteMeasure (areaMeasure S)]
    (A : Set (Space n)) :
    coneMeasure S (Ioo (1 : ℝ) 2 ×ˢ A) ≤ ((2 ^ (n - 2) : ℝ≥0) : ℝ≥0∞) * areaMeasure S A := by
  rw [coneMeasure, Measure.prod_prod, withDensity_apply _ measurableSet_Ioo]
  refine mul_le_mul_left ?_ _
  calc ∫⁻ s in Ioo (1 : ℝ) 2, ENNReal.ofReal (s ^ (n - 2)) ∂(volume.restrict (Ioi 0))
      ≤ ∫⁻ _ in Ioo (1 : ℝ) 2, ((2 ^ (n - 2) : ℝ≥0) : ℝ≥0∞) ∂(volume.restrict (Ioi 0)) := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        have h1 : s ^ (n - 2) ≤ 2 ^ (n - 2) :=
          pow_le_pow_left₀ (by linarith [hs.1]) hs.2.le _
        refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_pow (by norm_num)]
        simp
    _ ≤ ((2 ^ (n - 2) : ℝ≥0) : ℝ≥0∞) * volume (Ioo (1 : ℝ) 2) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
    _ = _ := by
        rw [Real.volume_Ioo]
        norm_num

theorem cone_necessary {d : ℕ} (hd : 1 ≤ d) {M S : Set (Space (d + 1))}
    (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S) {q a : ℝ}
    (hqa : IsKnappPair (d + 1) q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) (C : ℝ≥0)
    (hbound : ∀ g : ℝ × Space (d + 1) → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∀ y, g y ≠ 0 → 1 < y.1 ∧ y.1 < 2) →
      eLorentzNorm (coneExtension S g) q w volume ≤ C * eLorentzNorm g a u (coneMeasure S)) :
    u ≤ w := by
  obtain ⟨O, ξ₀, ψ, δ, η, hψ, hη, hηδ, hΓS⟩ := exists_chart_in_patch hS hint
  obtain ⟨hq1, ha1, hα, hβ, hαβ⟩ := knapp_exponents hd hqa
  have hfin : IsFiniteMeasure (areaMeasure S) := ⟨areaMeasure_lt_top (Nat.le_add_left 1 d) hS⟩
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ₀ hψ.smooth hη hηδ
  obtain ⟨k, hkm, hk0, hk1, hk⟩ := exists_area_weight O ξ₀ hψ.smooth hη hηδ
  obtain ⟨χ, hχ, hχ0, hχ1, hχs, hχz, hX⟩ := exists_radial_bump
  obtain ⟨c, hc, hlow⟩ := exists_coneBox_lower_bound hψ hη hηδ hχ.continuous hχ0 hχs hχz
  obtain ⟨p, r, hr, hpr, hdisj, hgα, hgβ⟩ := exists_caps hd hη hα hβ
  choose b hbs hb0 hb1 hbone hbout hbsupp using fun j => exists_cap_bump (p j) (hr j)
  have hψD : ContinuousOn ψ (Metric.closedBall 0 η) :=
    hψ.smooth.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  have hprc : ∀ j, Metric.closedBall (p j) (r j) ⊆ Metric.closedBall 0 η := fun j =>
    (hpr j).trans Metric.ball_subset_closedBall
  have hbt : ∀ j, tsupport (fun v => (b j v : ℂ)) ⊆ Metric.ball 0 η := fun j =>
    (hbsupp j).trans (hpr j)
  set vd : ℝ := volume.real (Metric.ball (0 : Space d) 1) with hvd
  have hvd0 : 0 < vd := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  set c₂ : ℝ := vd / 2 ^ (d + 1) * (∫ s, χ s) / 2 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set A : ℝ := c ^ (d + 1) * vd with hA
  have hA0 : 0 < A := by positivity
  set P : ℝ≥0 := 2 ^ (d + 1 - 2) * L with hP
  have hKt : (P : ℝ≥0∞) * volume (Metric.ball (0 : Space d) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
  obtain ⟨C₁, hC₁⟩ := eLorentzNorm_levels_le (μ := coneMeasure S) ha1 hu
    ((P : ℝ≥0∞) * volume (Metric.ball (0 : Space d) 1)).toNNReal
  obtain ⟨c₁, hc₁, hlower⟩ := le_eLorentzNorm_levels
    (μ := (volume : Measure (Space (d + 1) × ℝ)))
    hq1 hw (κ := (c₂ ^ q * A).toNNReal) (Real.toNNReal_pos.2 (by positivity))
  refine index_le_of_growth hu hw hc₁ (C * C₁) fun J hJ => ?_
  -- the outputs, and the translations that separate them
  set h : Fin J → ℝ := fun j => r j ^ (-((d : ℝ) / a)) with hh
  have hh0 : ∀ j, 0 ≤ h j := fun j => Real.rpow_nonneg (hr j).le _
  set F : Fin J → (Space d × ℝ) × ℝ → ℂ := fun j y => (h j : ℂ) *
    coneGraph ψ (Metric.closedBall 0 η) χ (b j) y with hF
  have hF0 : ∀ j, Tendsto (F j) (cocompact ((Space d × ℝ) × ℝ)) (𝓝 0) := fun j => by
    have h1 := coneGraph_tendsto_zero hd hψ hη hηδ (b := fun v => (b j v : ℂ))
      (χ := fun s => (χ s : ℂ)) (Complex.ofRealCLM.contDiff.comp (hbs j)) (hbt j)
      (Complex.ofRealCLM.contDiff.comp hχ) hχs
    have h2 := h1.const_mul (h j : ℂ)
    rw [mul_zero] at h2
    exact h2
  have hne : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j : Fin J => c₂ * r j ^ (((d : ℝ) + 2) / q)
  obtain ⟨τ, hτ⟩ := exists_separating_translations F hF0
    (fun j => coneBox (gradient ψ (p j)) (p j) (ψ (p j)) c (r j))
    (fun j => isBounded_coneBox _ _ _ _ _)
    (c₂ * r j₀ ^ (((d : ℝ) + 2) / q)) (mul_pos hc₂0 (Real.rpow_pos_of_pos (hr _) _))
  -- the input
  set g : ℝ × Space (d + 1) → ℂ := coneData O ξ₀ ψ η k χ τ h fun j : Fin J => b j with hg
  have hgm : Measurable g :=
    measurable_coneData O ξ₀ hψD hkm hχ.continuous τ h fun j => (hbs j).continuous
  have hgle : ∀ y, ‖g y‖ ≤ ‖coneCapSum ψ τ h (fun j : Fin J => b j) y.1 (chartProj O ξ₀ y.2)‖ :=
    norm_coneData_le O ξ₀ hk0 hk1 hχ0 hχ1 hχz τ h fun j : Fin J => b j
  have hgB : ∃ B : ℝ, ∀ y, ‖g y‖ ≤ B := ⟨∑ j, h j, fun y =>
    (hgle y).trans (norm_coneCapSum_le ψ τ hh0 (fun j => hb0 j) (fun j => hb1 j) _ _)⟩
  have hg12 : ∀ y, g y ≠ 0 → 1 < y.1 ∧ y.1 < 2 := fun y hy =>
    fst_mem_of_coneData_ne_zero O ξ₀ hχz hy
  have hdisj' : ∀ i j : ℕ, i ≠ j →
      Disjoint (Metric.closedBall (p i) (r i)) (Metric.closedBall (p j) (r j)) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hdisj i j h1
    · exact (hdisj j i h1).symm
  -- its Lorentz norm
  have hup : eLorentzNorm g a u (coneMeasure S) ≤
      C₁ * (J : ℝ≥0∞) ^ (if u = ⊤ then 0 else 1 / u.toReal) := by
    refine hC₁ J hJ
      (fun j => Ioo (1 : ℝ) 2 ×ˢ (graphPoint O ξ₀ ψ '' Metric.closedBall (p j) (r j)))
      (fun j => (h j).toNNReal) g (fun j => ?_) (fun i j hij => ?_) (fun j y hy => ?_)
      (fun y hy => ?_) (fun j => ?_) (fun i j hij => ?_)
    · exact measurableSet_Ioo.prod
        (measurableSet_graph_image O ξ₀ (isCompact_closedBall _ _) (hψD.mono (hprc j)))
    · exact Set.disjoint_prod.2 (Or.inr ((disjoint_image_iff (graphPoint_injective O ξ₀ ψ)).2
        (hdisj' i j fun h1 => hij (Fin.ext h1))))
    · obtain ⟨-, v, hv, hvy⟩ := hy
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hgle _).trans ?_)
      rw [← hvy, chartProj_graphPoint]
      refine norm_coneCapSum_le_of_mem ψ τ hh0 (fun j => hb0 j) (fun j => hb1 j) _ fun i hij => ?_
      exact hbout i v fun h1 =>
        Set.disjoint_left.1 (hdisj' i j fun h2 => hij (Fin.ext h2)) h1 hv
    · by_contra h0
      have h1 := fst_mem_of_coneData_ne_zero O ξ₀ hχz h0
      obtain ⟨v, hv, hvy⟩ := snd_mem_of_coneData_ne_zero O ξ₀ h0
      refine h0 (norm_le_zero_iff.1 ((hgle _).trans (le_of_eq ?_)))
      rw [← hvy, chartProj_graphPoint, norm_eq_zero]
      refine coneCapSum_eq_zero ψ τ h _ fun i => hbout i v fun h2 => hy ?_
      exact mem_iUnion.2 ⟨i, h1, v, h2, hvy⟩
    · rw [ENNReal.coe_toNNReal hKt, ← cap_mass_le ha1 (hr j) P (p j)]
      gcongr
      refine (coneMeasure_slab_le _).trans ?_
      rw [hP, ENNReal.coe_mul, mul_assoc]
      gcongr
      exact (Measure.restrict_apply_le _ _).trans (hL _ (hprc j)).2
    · exact two_mul_toNNReal_le (hh0 i) (hgα i j hij)
  -- the Lorentz norm of the output
  have hdown : c₁ * (J : ℝ≥0∞) ^ (if w = ⊤ then 0 else 1 / w.toReal) ≤
      eLorentzNorm (coneExtension S g) q w volume := by
    refine hlower J hJ
      (fun j => coneCoord O ξ₀ ⁻¹' ((fun y => y + -τ j.rev) ⁻¹'
        coneBox (gradient ψ (p j.rev)) (p j.rev) (ψ (p j.rev)) c (r j.rev)))
      (fun j => (c₂ * r j.rev ^ (((d : ℝ) + 2) / q)).toNNReal) (coneExtension S g)
      (fun j => Real.toNNReal_pos.2 (mul_pos hc₂0 (Real.rpow_pos_of_pos (hr _) _)))
      (fun j z hz => ?_) (fun j => ?_) (fun i j hij => ?_)
    · generalize j.rev = j at hz ⊢
      rw [mem_preimage, mem_preimage, ← sub_eq_add_neg] at hz
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hg, coneExtension_coneData O ξ₀ hψ hη hηδ hΓS hkm hk0 hk1 hk hχ.continuous hχ0 hχ1 hχs
        hχz τ hh0 (fun j => hbs j) (fun j => hb0 j) (fun j => hb1 j) (fun j => hbt j) z,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      refine le_trans ?_ (norm_sub_le_norm_add _ _)
      have h1 : 2 * (c₂ * r j ^ (((d : ℝ) + 2) / q)) ≤
          ‖(h j : ℂ) * coneGraph ψ (Metric.closedBall 0 η) χ (b j) (coneCoord O ξ₀ z - τ j)‖ := by
        have h2 := hlow (p j) (r j) (b j) (hr j) (hprc j) (hbs j) (hbt j) (hb0 j) (hbone j)
          (hbout j) _ hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh0 j)]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (hh0 j))
        rw [← hαβ, Real.rpow_add (hr j), Real.rpow_natCast, hc₂]
        ring
      have h3 : ‖∑ i ∈ Finset.univ.erase j, (h i : ℂ) *
          coneGraph ψ (Metric.closedBall 0 η) χ (b i) (coneCoord O ξ₀ z - τ i)‖ ≤
            c₂ * r j₀ ^ (((d : ℝ) + 2) / q) := by
        refine (norm_sum_le _ _).trans
          (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hτ j _ hz))
        rw [sub_add_cancel]
      linarith [hj₀ j]
    · have hbm : MeasurableSet
          (coneBox (gradient ψ (p j.rev)) (p j.rev) (ψ (p j.rev)) c (r j.rev)) :=
        (isClosed_coneBox _ _ _ _ _).measurableSet
      have hinv : (volume : Measure ((Space d × ℝ) × ℝ)).IsAddRightInvariant := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        infer_instance
      rw [(measurePreserving_coneCoord O ξ₀).measure_preimage
          (hbm.preimage (measurable_add_const _)).nullMeasurableSet,
        measure_preimage_add_right, volume_coneBox _ _ _ hc (hr _),
        box_mass_eq hq1 (hr _) hc₂0 hA0]
    · refine two_mul_toNNReal_le (mul_nonneg hc₂0.le (Real.rpow_nonneg (hr _).le _)) ?_
      have h1 := hgβ j.rev i.rev (Fin.lt_def.1 (Fin.rev_lt_rev.2 hij))
      nlinarith
  refine hdown.trans ((hbound g hgm hgB hg12).trans ?_)
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr

end ReverseSquareKnapp
