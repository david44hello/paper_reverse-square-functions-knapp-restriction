-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Diagonal extension bounds under affine changes of the parameter -/

@[expose] public section

namespace ReverseSquareKnapp.Gluing

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- Extension bound from `L^s(K)` to `L^s` with constant `C` for the graph of `Φ` over `K`. -/
def GraphBound {d : ℕ} (Φ : Space d → ℝ) (K : Set (Space d)) (s : ℝ) (C : ℝ≥0) : Prop :=
  ∀ g : Space d → ℂ, MemLp g (ENNReal.ofReal s) (volume.restrict K) →
    eLpNorm (graphExtension Φ K g) (ENNReal.ofReal s) volume
      ≤ C * eLpNorm g (ENNReal.ofReal s) (volume.restrict K)

theorem GraphBound.mono {d : ℕ} {Φ : Space d → ℝ} {K : Set (Space d)} {s : ℝ} {C C' : ℝ≥0}
    (h : GraphBound Φ K s C) (hC : C ≤ C') : GraphBound Φ K s C' := fun g hg =>
  (h g hg).trans (by gcongr)

theorem GraphBound.congr {d : ℕ} {Φ Φ' : Space d → ℝ} {K : Set (Space d)} {s : ℝ} {C : ℝ≥0}
    (hK : MeasurableSet K) (h : GraphBound Φ K s C) (hΦ : ∀ v ∈ K, Φ v = Φ' v) :
    GraphBound Φ' K s C := by
  intro g hg
  have : graphExtension Φ' K g = graphExtension Φ K g := by
    funext x
    refine setIntegral_congr_fun hK fun v hv => ?_
    simp only [hΦ v hv]
  rw [this]
  exact h g hg

/-- The change of space-time variables belonging to an affine change of the parameter. -/
noncomputable def spaceTimeMap {d : ℕ} (ρ : ℝ) (hρ : ρ ≠ 0) (L : Space d) :
    Space d × ℝ ≃ₜ Space d × ℝ where
  toFun z := (ρ • z.1 + z.2 • L, ρ ^ 2 * z.2)
  invFun y := (ρ⁻¹ • (y.1 - ((ρ ^ 2)⁻¹ * y.2) • L), (ρ ^ 2)⁻¹ * y.2)
  left_inv z := by
    ext1
    · simp [smul_smul, hρ]
    · simp [hρ]
  right_inv y := by
    ext1
    · simp [smul_smul, hρ]
    · simp [hρ]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem volume_le_map_spaceTimeMap {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Space d) :
    (volume : Measure (Space d × ℝ)) ≤ Measure.map (spaceTimeMap ρ hρ.ne' L) volume := by
  set c₁ : ℝ≥0∞ := ENNReal.ofReal |((ρ ^ 2) ^ 1)⁻¹|
  set c₂ : ℝ≥0∞ := ENNReal.ofReal |(ρ ^ d)⁻¹|
  have h1 : MeasurePreserving (fun t : ℝ => ρ ^ 2 * t) volume (c₁ • volume) := by
    refine ⟨by fun_prop, ?_⟩
    have := Measure.map_addHaar_smul (volume : Measure ℝ) (r := ρ ^ 2) (by positivity)
    simpa [c₁, smul_eq_mul] using this
  have h2 : ∀ t : ℝ, Measure.map (fun x : Space d => ρ • x + t • L) volume = c₂ • volume := by
    intro t
    have h3 := Measure.map_addHaar_smul (volume : Measure (Space d)) (r := ρ) hρ.ne'
    have h4 : (fun x : Space d => ρ • x + t • L) = (fun x => x + t • L) ∘ (fun x => ρ • x) := rfl
    rw [h4, ← Measure.map_map (by fun_prop) (by fun_prop), h3, Measure.map_smul _ (by fun_prop),
      map_add_right_eq_self]
    simp [c₂]
  have h5 := h1.skew_product (μc := (volume : Measure (Space d))) (μd := c₂ • volume)
    (g := fun t x => ρ • x + t • L) (by fun_prop) (Eventually.of_forall h2)
  have h6 := (Measure.measurePreserving_swap.comp h5).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (Space d))) (ν := (volume : Measure ℝ)))
  have h7 := h6.map_eq
  have h8 : Measure.map (spaceTimeMap ρ hρ.ne' L) volume
      = (c₂ • (volume : Measure (Space d))).prod (c₁ • (volume : Measure ℝ)) := by
    rw [← h7]; rfl
  have one_le : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal |(ρ ^ k)⁻¹| := by
    intro k
    rw [ENNReal.one_le_ofReal, abs_of_pos (by positivity)]
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hρ.le hρ1)
  have le_smul : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0∞), 1 ≤ c →
      μ ≤ c • μ := by
    intro α _ μ c hc
    refine Measure.le_iff.2 fun S _ => ?_
    simpa using mul_le_mul_left hc (μ S)
  have hc₁ : 1 ≤ c₁ := by simpa [c₁] using one_le 2
  have : SFinite (c₁ • (volume : Measure ℝ)) := by infer_instance
  rw [h8, Measure.volume_eq_prod]
  exact Measure.prod_mono (le_smul _ _ (one_le d)) (le_smul _ _ hc₁)

/-- Data on `D` moved to `p + ρ D`. -/
noncomputable def movedData {d : ℕ} (D : Set (Space d)) (p : Space d) (ρ : ℝ) (g : Space d → ℂ)
    (w : Space d) : ℂ :=
  D.indicator g (ρ⁻¹ • (w - p))

theorem graphExtension_movedData {d : ℕ} {Ψ Φ : Space d → ℝ} {K D : Set (Space d)}
    (hK : MeasurableSet K) (hD : MeasurableSet D) {p : Space d} {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ}
    {L : Space d} (hmaps : ∀ v ∈ D, p + ρ • v ∈ K)
    (hΨ : ∀ v ∈ D, Ψ (p + ρ • v) = c + ⟪L, v⟫ + ρ ^ 2 * Φ v) (g : Space d → ℂ) (z : Space d × ℝ) :
    graphExtension Ψ K (movedData D p ρ g) z = (ρ ^ d : ℝ) * (cexp (I * (⟪z.1, p⟫ + z.2 * c : ℝ)) *
      graphExtension Φ D g (spaceTimeMap ρ hρ.ne' L z)) := by
  set F : Space d → ℂ := fun w =>
    K.indicator (fun w => cexp (I * (⟪z.1, w⟫ + z.2 * Ψ w : ℝ)) * movedData D p ρ g w) w with hF
  have h1 : graphExtension Ψ K (movedData D p ρ g) z = ∫ w, F w := by
    rw [graphExtension, ← integral_indicator hK]
  have h2 : ∫ v, F (p + ρ • v) = (ρ ^ d)⁻¹ • ∫ w, F w := by
    have h3 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space d))
      (fun v => F (p + v)) ρ (hR := hρ.le)
    rw [integral_add_left_eq_self] at h3
    simpa using h3
  have h4 : ∀ v, F (p + ρ • v) = D.indicator (fun v => cexp (I * (⟪z.1, p⟫ + z.2 * c : ℝ)) *
      (cexp (I * (⟪(spaceTimeMap ρ hρ.ne' L z).1, v⟫ + (spaceTimeMap ρ hρ.ne' L z).2 * Φ v : ℝ))
        * g v)) v := by
    intro v
    have h5 : movedData D p ρ g (p + ρ • v) = D.indicator g v := by
      simp [movedData, smul_smul, hρ.ne']
    by_cases hv : v ∈ D
    · simp only [hF, indicator_of_mem (hmaps v hv), h5, indicator_of_mem hv]
      rw [← mul_assoc, ← Complex.exp_add, hΨ v hv]
      congr 2
      rw [← mul_add, ← Complex.ofReal_add]
      congr 2
      simp only [spaceTimeMap, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right]
      ring
    · rw [indicator_of_notMem hv]
      simp only [hF, indicator, h5, hv, ite_false, mul_zero, ite_self]
  rw [h1]
  have h6 : ∫ w, F w = (ρ ^ d : ℝ) • ∫ v, F (p + ρ • v) := by
    rw [h2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [h6, integral_congr_ae (Eventually.of_forall h4), integral_indicator hD,
    integral_const_mul]
  rw [Complex.real_smul]
  rfl

theorem eLpNorm_movedData_le {d : ℕ} {D : Set (Space d)} (hD : MeasurableSet D) (p : Space d)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (g : Space d → ℂ) (q : ℝ≥0∞) (K : Set (Space d)) :
    eLpNorm (movedData D p ρ g) q (volume.restrict K) ≤ eLpNorm g q (volume.restrict D) := by
  set e : Space d ≃ₜ Space d :=
    (Homeomorph.subRight p).trans (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne')) with he
  have h1 : movedData D p ρ g = D.indicator g ∘ e := by
    funext w; simp [movedData, he, sub_eq_add_neg]
  have h2 : Measure.map e volume = ENNReal.ofReal (ρ ^ d) • (volume : Measure (Space d)) := by
    have h3 := Measure.map_addHaar_smul (volume : Measure (Space d)) (r := ρ⁻¹)
      (inv_ne_zero hρ.ne')
    have h4 : (e : Space d → Space d) = (fun x => ρ⁻¹ • x) ∘ (fun x => x - p) := rfl
    rw [h4, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_sub_right volume p).map_eq, h3]
    simp [abs_of_pos hρ]
  have h5 : Measure.map e volume ≤ (volume : Measure (Space d)) := by
    rw [h2]
    refine Measure.le_iff.2 fun S _ => ?_
    have : ENNReal.ofReal (ρ ^ d) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]; exact pow_le_one₀ hρ.le hρ1
    simpa using mul_le_mul_left this (volume S)
  calc eLpNorm (movedData D p ρ g) q (volume.restrict K)
      ≤ eLpNorm (D.indicator g ∘ e) q volume := by
        rw [h1]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (D.indicator g) q (Measure.map e volume) :=
        (e.measurableEmbedding.eLpNorm_map_measure).symm
    _ ≤ eLpNorm (D.indicator g) q volume := eLpNorm_mono_measure _ h5
    _ = eLpNorm g q (volume.restrict D) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet

/-- If a phase contains, up to an affine function, a scaled copy of `Φ` on `p + ρ D`, then a bound
for it gives one for `Φ`. -/
theorem GraphBound.rescale {d : ℕ} {Ψ Φ : Space d → ℝ} {K D : Set (Space d)} {s : ℝ} {C : ℝ≥0}
    (h : GraphBound Ψ K s C) (hK : MeasurableSet K) (hD : MeasurableSet D) {p : Space d} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {c : ℝ} (ℓ : Space d →L[ℝ] ℝ) (hmaps : ∀ v ∈ D, p + ρ • v ∈ K)
    (hΨ : ∀ v ∈ D, Ψ (p + ρ • v) = c + ℓ v + ρ ^ 2 * Φ v) :
    GraphBound Φ D s ((ρ⁻¹ ^ d).toNNReal * C) := by
  intro g hg
  set L : Space d := (InnerProductSpace.toDual ℝ (Space d)).symm ℓ with hL
  have hΨ' : ∀ v ∈ D, Ψ (p + ρ • v) = c + ⟪L, v⟫ + ρ ^ 2 * Φ v := by
    intro v hv; rw [hΨ v hv, hL, InnerProductSpace.toDual_symm_apply]
  set T := spaceTimeMap ρ hρ.ne' L
  set G := graphExtension Φ D g
  set E := graphExtension Ψ K (movedData D p ρ g)
  have h1 := eLpNorm_movedData_le hD p hρ hρ1 g (ENNReal.ofReal s) K
  have h2 : eLpNorm E (ENNReal.ofReal s) volume
      ≤ C * eLpNorm g (ENNReal.ofReal s) (volume.restrict D) :=
    (h _ (h1.trans_lt hg)).trans (by gcongr)
  have hE : AEStronglyMeasurable E volume := by
    by_contra hne
    rw [eLpNorm_of_not_aestronglyMeasurable hne, top_le_iff] at h2
    exact (ENNReal.mul_lt_top ENNReal.coe_lt_top hg).ne h2
  have h3 : ∀ z, (G ∘ T) z = (ρ⁻¹ ^ d : ℝ) * (cexp (-(I * (⟪z.1, p⟫ + z.2 * c : ℝ))) * E z) := by
    intro z
    have h4 := graphExtension_movedData hK hD hρ hmaps hΨ' g z
    simp only [E, h4]
    rw [mul_left_comm (cexp _), ← mul_assoc (cexp _) (cexp _), ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
      inv_mul_cancel₀ hρ.ne']
    simp [G, T]
  have h5 : AEStronglyMeasurable (G ∘ T) volume := by
    have : G ∘ T = fun z => (ρ⁻¹ ^ d : ℝ) *
        (cexp (-(I * (⟪z.1, p⟫ + z.2 * c : ℝ))) * E z) := funext h3
    rw [this]
    refine AEStronglyMeasurable.const_mul (AEStronglyMeasurable.mul ?_ hE) _
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have h6 : eLpNorm (G ∘ T) (ENNReal.ofReal s) volume
      ≤ ENNReal.ofReal (ρ⁻¹ ^ d) * eLpNorm E (ENNReal.ofReal s) volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul h5 (Eventually.of_forall fun z => ?_) _
    rw [h3 z, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖cexp (-(I * (⟪z.1, p⟫ + z.2 * c : ℝ)))‖ = 1 := by
      rw [← mul_neg, ← Complex.ofReal_neg, mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [this, one_mul]
  calc eLpNorm G (ENNReal.ofReal s) volume
      ≤ eLpNorm G (ENNReal.ofReal s) (Measure.map T volume) :=
        eLpNorm_mono_measure _ (volume_le_map_spaceTimeMap hρ hρ1 L)
    _ = eLpNorm (G ∘ T) (ENNReal.ofReal s) volume := T.measurableEmbedding.eLpNorm_map_measure
    _ ≤ ENNReal.ofReal (ρ⁻¹ ^ d) * eLpNorm E (ENNReal.ofReal s) volume := h6
    _ ≤ ENNReal.ofReal (ρ⁻¹ ^ d) * (C * eLpNorm g (ENNReal.ofReal s) (volume.restrict D)) := by
        gcongr
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]; rfl

end ReverseSquareKnapp.Gluing
