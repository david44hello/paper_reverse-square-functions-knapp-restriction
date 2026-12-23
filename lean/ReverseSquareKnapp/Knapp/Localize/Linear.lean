-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Charts

/-! # Linear changes of variables in graph extensions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- A positive definite Hessian at the origin becomes the identity after a linear change of
variables. -/
theorem exists_linearEquiv_hessian {d : ℕ} (ψ : Space d → ℝ)
    (hpos : ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 ψ 0 ![w, w]) :
    ∃ T : Space d ≃L[ℝ] Space d, ∀ w, iteratedFDeriv ℝ 2 ψ 0 ![T w, T w] = ‖w‖ ^ 2 := by
  let B : LinearMap.BilinForm ℝ (Space d) :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ ψ) 0).toLinearMap
  have hB : ∀ w, B.toQuadraticMap w = iteratedFDeriv ℝ 2 ψ 0 ![w, w] := by
    intro w
    rw [iteratedFDeriv_two_apply, LinearMap.BilinMap.toQuadraticMap_apply]
    simp [B]
  have han : B.toQuadraticMap.Anisotropic := by
    intro w hw
    by_contra hne
    exact (hpos w hne).ne' ((hB w).symm.trans hw)
  obtain ⟨w, hw, ⟨e⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared
    B.toQuadraticMap (QuadraticMap.separatingLeft_of_anisotropic _ han)
  have hfr : Module.finrank ℝ (Space d) = d := by simp
  have hw1 : ∀ i, w i = 1 := by
    intro i
    rcases hw i with h | h
    · exfalso
      have h1 : 0 < B.toQuadraticMap (e.symm (Pi.single i 1)) := by
        rw [hB]
        apply hpos
        intro h0
        have := congrArg e h0
        rw [QuadraticMap.IsometryEquiv.apply_symm_apply] at this
        have h2 := congrFun this i
        simp at h2
      rw [QuadraticMap.IsometryEquiv.map_app, QuadraticMap.weightedSumSquares_apply] at h1
      simp [Pi.single_apply, h] at h1
      norm_num at h1
    · exact h
  let r : Space d ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Space d)) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfr))
  refine ⟨(r.trans e.toLinearEquiv.symm).toContinuousLinearEquiv, fun v => ?_⟩
  rw [← hB]
  change B.toQuadraticMap (e.symm (r v)) = _
  rw [QuadraticMap.IsometryEquiv.map_app, QuadraticMap.weightedSumSquares_apply]
  simp only [hw1, one_smul]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← pow_two]
  exact Fintype.sum_equiv (finCongr hfr) _ _ fun i => rfl

/-- The second derivative of the composition with a linear equivalence. -/
theorem iteratedFDeriv_two_comp {d : ℕ} (ψ : Space d → ℝ) (T : Space d ≃L[ℝ] Space d)
    (v w : Space d) :
    iteratedFDeriv ℝ 2 (ψ ∘ T) v ![w, w] = iteratedFDeriv ℝ 2 ψ (T v) ![T w, T w] := by
  have h := T.iteratedFDerivWithin_comp_right ψ uniqueDiffOn_univ (mem_univ (T v)) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

/-- Composition with a linear map keeps a phase convex on a smaller ball. -/
theorem IsConvexPhase.comp_linear {d : ℕ} {ψ : Space d → ℝ} {δ : ℝ} (hψ : IsConvexPhase ψ δ)
    (T : Space d ≃L[ℝ] Space d) {δ' : ℝ} (hδ' : 0 < δ')
    (hT : ∀ v ∈ Metric.ball (0 : Space d) δ', T v ∈ Metric.ball (0 : Space d) δ) :
    IsConvexPhase (ψ ∘ T) δ' := by
  refine ⟨hδ', hψ.smooth.comp T.contDiff.contDiffOn hT, fun v hv w hw => ?_⟩
  have := hψ.hessian (T v) (hT v hv) (T w) (by simpa using hw)
  simpa only [iteratedFDeriv_two_comp] using this

/-- An invertible linear change of variables changes `L^p` norms by at most a constant factor. -/
theorem exists_eLpNorm_comp_equiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (Φ : E ≃L[ℝ] E) (p : ℝ≥0∞) :
    ∃ c : ℝ≥0, ∀ F : E → ℂ, eLpNorm (F ∘ Φ) p μ ≤ c * eLpNorm F p μ := by
  have hdet : LinearMap.det (Φ : E →ₗ[ℝ] E) ≠ 0 := Φ.toLinearEquiv.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hc : ENNReal.ofReal |(LinearMap.det (Φ : E →ₗ[ℝ] E))⁻¹| ≠ 0 := by
    simpa using hdet
  refine ⟨(ENNReal.ofReal |(LinearMap.det (Φ : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal).toNNReal,
    fun F => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top)]
  have h1 := Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure
    (g := F) (p := p) (μ := μ)
  change eLpNorm F p (Measure.map (Φ : E →ₗ[ℝ] E) μ) = eLpNorm (F ∘ Φ) p μ at h1
  rw [← h1, hmap, eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul]

/-- Integration after an invertible linear change of variables. -/
theorem integral_eq_det_mul_integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (Φ : E ≃L[ℝ] E) (f : E → ℂ) :
    ∫ v, f v ∂μ = (|LinearMap.det (Φ : E →ₗ[ℝ] E)| : ℝ) * ∫ w, f (Φ w) ∂μ := by
  have hdet : LinearMap.det (Φ : E →ₗ[ℝ] E) ≠ 0 := Φ.toLinearEquiv.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have h1 := Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map (μ := μ) f
  change ∫ y, f y ∂(Measure.map (Φ : E →ₗ[ℝ] E) μ) = ∫ x, f (Φ x) ∂μ at h1
  rw [← h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, ← abs_mul, mul_inv_cancel₀ hdet]
  simp

/-- The transpose of a linear equivalence. -/
noncomputable def transposeEquiv {d : ℕ} (T : Space d ≃L[ℝ] Space d) : Space d ≃L[ℝ] Space d :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint (T : Space d →L[ℝ] Space d))
    (ContinuousLinearMap.adjoint (T.symm : Space d →L[ℝ] Space d))
    (fun x => by
      refine ext_inner_left ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp)
    (fun x => by
      refine ext_inner_left ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp)

theorem inner_transposeEquiv {d : ℕ} (T : Space d ≃L[ℝ] Space d) (x v : Space d) :
    ⟪transposeEquiv T x, v⟫ = ⟪x, T v⟫ :=
  ContinuousLinearMap.adjoint_inner_left (T : Space d →L[ℝ] Space d) v x

/-- The integral defining a graph extension runs over the support of the data. -/
theorem graphExtension_eq_integral {d : ℕ} (ψ : Space d → ℝ) {D A : Set (Space d)}
    {g : Space d → ℂ} (hA : A ⊆ D) (hg : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v)
    (x : Space d × ℝ) :
    graphExtension ψ D g x = ∫ v, cexp (I * (⟪x.1, v⟫ + x.2 * ψ v : ℝ)) * g v := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
  have := hg v
  rw [indicator_of_notMem (fun h => hv (hA h))] at this
  rw [norm_le_zero_iff.mp this, mul_zero]

/-- A linear change of variables in a graph extension. -/
theorem graphExtension_comp_linear {d : ℕ} (ψ : Space d → ℝ) (T : Space d ≃L[ℝ] Space d)
    {D D' A : Set (Space d)} {g : Space d → ℂ} (hA : A ⊆ D) (hA' : T ⁻¹' A ⊆ D')
    (hg : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) (x : Space d × ℝ) :
    graphExtension ψ D g x = (|LinearMap.det (T : Space d →ₗ[ℝ] Space d)| : ℝ) *
      graphExtension (ψ ∘ T) D' (g ∘ T) (transposeEquiv T x.1, x.2) := by
  rw [graphExtension_eq_integral ψ hA hg, graphExtension_eq_integral (ψ ∘ T) hA' (g := g ∘ T)
    (fun v => hg (T v)), integral_eq_det_mul_integral_comp volume T]
  simp only [inner_transposeEquiv, Function.comp_apply]

/-- Transfer of a restricted graph bound under a linear change of variables. -/
theorem GraphRestrictedOn.of_comp_linear {d : ℕ} {ψ : Space d → ℝ} (T : Space d ≃L[ℝ] Space d)
    {η η' q a : ℝ} (ha : 1 ≤ a)
    (hη : ∀ v, T v ∈ Metric.closedBall (0 : Space d) η → v ∈ Metric.closedBall (0 : Space d) η')
    (h : GraphRestrictedOn (ψ ∘ T) η' q a) : GraphRestrictedOn ψ η q a := by
  obtain ⟨C, hC⟩ := h
  have ha' : 0 ≤ 1 / a := by positivity
  have hdet : LinearMap.det (T : Space d →ₗ[ℝ] Space d) ≠ 0 :=
    T.toLinearEquiv.isUnit_det'.ne_zero
  have : (volume : Measure (Space d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨c, hc⟩ := exists_eLpNorm_comp_equiv_le (volume : Measure (Space d × ℝ))
    ((transposeEquiv T).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ENNReal.ofReal q)
  set J : ℝ := |LinearMap.det (T : Space d →ₗ[ℝ] Space d)| with hJ
  set K : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (T : Space d →ₗ[ℝ] Space d))⁻¹| with hK
  refine ⟨‖(J : ℂ)‖₊ * (c * (C * (K ^ (1 / a)).toNNReal)), fun A g hAm hA hgm hg => ?_⟩
  have hA' : T ⁻¹' A ⊆ Metric.closedBall 0 η' := fun v hv => hη v (hA hv)
  have hfun : graphExtension ψ (Metric.closedBall 0 η) g = (J : ℂ) •
      (graphExtension (ψ ∘ T) (Metric.closedBall 0 η') (g ∘ T) ∘
        ((transposeEquiv T).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))) := by
    funext x
    exact graphExtension_comp_linear ψ T hA hA' hg x
  have hvol : volume (T ⁻¹' A) = K * volume A :=
    Measure.addHaar_preimage_linearMap volume hdet A
  rw [hfun, eLpNorm_const_smul]
  have hbd := hC (T ⁻¹' A) (g ∘ T) (T.continuous.measurable hAm) hA'
    (hgm.comp T.continuous.measurable) (fun v => hg (T v))
  rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ ha'] at hbd
  push_cast
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg ha' ENNReal.ofReal_ne_top)]
  calc _ ≤ ‖(J : ℂ)‖ₑ * (c * (C * (K ^ (1 / a) * volume A ^ (1 / a)))) :=
        mul_le_mul_right ((hc _).trans (mul_le_mul_right hbd _)) _
    _ = _ := by rw [enorm_eq_nnnorm]; ring

/-- A linear change of variables reduces to phases with Hessian the identity at the origin. -/
theorem graphRestricted_of_normalized_aux {d : ℕ} {q a : ℝ} (ha : 1 ≤ a)
    (h : GraphRestrictedNormalized d q a) : GraphRestricted d q a := by
  intro ψ δ hψ
  obtain ⟨T, hT⟩ := exists_linearEquiv_hessian ψ (hψ.hessian 0 (Metric.mem_ball_self hψ.pos))
  have hδ := hψ.pos
  set N : ℝ := ‖(T : Space d →L[ℝ] Space d)‖ with hN
  set N' : ℝ := ‖(T.symm : Space d →L[ℝ] Space d)‖ with hN'
  have hN0 : 0 ≤ N := norm_nonneg _
  have hN0' : 0 ≤ N' := norm_nonneg _
  have hδ' : 0 < δ / (N + 1) := by positivity
  have hmaps : ∀ v ∈ Metric.ball (0 : Space d) (δ / (N + 1)),
      T v ∈ Metric.ball (0 : Space d) δ := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    have h1 : ‖T v‖ ≤ N * ‖v‖ := (T : Space d →L[ℝ] Space d).le_opNorm v
    have h2 : ‖v‖ * (N + 1) < δ := (lt_div_iff₀ (by positivity)).mp hv
    nlinarith [norm_nonneg v]
  obtain ⟨η', hη'0, hη'δ, hgr⟩ := h (ψ ∘ T) _ (hψ.comp_linear T hδ' hmaps) (fun w => by
    rw [iteratedFDeriv_two_comp, map_zero, hT])
  refine ⟨min (η' / (N' + 1)) (δ / 2), by positivity, (min_le_right _ _).trans_lt (by linarith),
    hgr.of_comp_linear T ha fun v hv => ?_⟩
  rw [mem_closedBall_zero_iff] at hv ⊢
  have h1 : ‖T.symm (T v)‖ ≤ N' * ‖T v‖ := (T.symm : Space d →L[ℝ] Space d).le_opNorm (T v)
  rw [T.symm_apply_apply] at h1
  have h2 : ‖T v‖ * (N' + 1) ≤ η' :=
    (le_div_iff₀ (by positivity)).mp (hv.trans (min_le_left _ _))
  nlinarith [norm_nonneg (T v)]

end ReverseSquareKnapp
