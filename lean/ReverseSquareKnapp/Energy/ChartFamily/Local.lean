-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart

/-! # The holomorphic Legendre transform of a family of phases, locally in the parameter -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ContDiff RealInnerProductSpace

namespace ChartFam

section slices

variable {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of a slice are the joint derivatives in the directions of the slice. -/
theorem iteratedFDeriv_slice {H : P × E → G} {U : Set (P × E)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) (k : ℕ) {c : P} {v : E} (hcvU : (c, v) ∈ U) :
    iteratedFDeriv ℝ k (fun w => H (c, w)) v = (iteratedFDeriv ℝ k H (c, v)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set T : P × E → P × E := fun p => p + (c, 0) with hT
  have hTc : Continuous T := by fun_prop
  have hU' : IsOpen (T ⁻¹' U) := hU.preimage hTc
  have hTs : ContDiff ℝ ∞ T := by fun_prop
  have hH' : ContDiffOn ℝ ∞ (H ∘ T) (T ⁻¹' U) := hH.comp hTs.contDiffOn (fun _ h => h)
  have hgv : T (ContinuousLinearMap.inr ℝ P E v) = (c, v) := by simp [hT]
  have hmem : ContinuousLinearMap.inr ℝ P E v ∈ T ⁻¹' U := by
    rw [mem_preimage, hgv]; exact hcvU
  have hV : IsOpen ((ContinuousLinearMap.inr ℝ P E) ⁻¹' (T ⁻¹' U)) :=
    hU'.preimage (ContinuousLinearMap.inr ℝ P E).continuous
  have heq : (fun w => H (c, w)) = (H ∘ T) ∘ (ContinuousLinearMap.inr ℝ P E) := by
    funext w; simp [hT]
  have h1 := (ContinuousLinearMap.inr ℝ P E).iteratedFDerivWithin_comp_right hH'
    hU'.uniqueDiffOn hV.uniqueDiffOn hmem hk
  rw [iteratedFDerivWithin_of_isOpen k hV hmem, iteratedFDerivWithin_of_isOpen k hU' hmem] at h1
  have h2 : iteratedFDeriv ℝ k (H ∘ T) (ContinuousLinearMap.inr ℝ P E v)
      = iteratedFDeriv ℝ k H (c, v) := by
    rw [← hgv]
    exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := H) k (c, 0) (ContinuousLinearMap.inr ℝ P E v)
  rw [heq, h1, h2]

/-- Bounds for the derivatives of the slices of a jointly smooth function, uniform on compact sets. -/
theorem exists_slice_bound {H : P × E → G} {U S : Set (P × E)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) (hS : IsCompact S) (hSU : S ⊆ U) (k : ℕ) :
    ∃ C : ℝ, ∀ c v, (c, v) ∈ S → ‖iteratedFDeriv ℝ k (fun w => H (c, w)) v‖ ≤ C := by
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hcont := (hH.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).mono hSU
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hcont
  refine ⟨B, fun c v hcv => ?_⟩
  have hcvU := hSU hcv
  rw [iteratedFDeriv_slice hU hH k hcvU]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h3 : ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ P E‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ P E)
  have h4 := hB _ hcv
  rw [iteratedFDerivWithin_of_isOpen k hU hcvU] at h4
  calc _ ≤ ‖iteratedFDeriv ℝ k H (c, v)‖ * 1 := by gcongr
    _ ≤ B := by simpa using h4

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
/-- A continuous function that vanishes on `𝒦 × {0}` is small near it, uniformly for compact `𝒦`. -/
theorem exists_uniform_radius {𝒦 : Set P} (h𝒦 : IsCompact 𝒦) {g : P × E → ℝ} (hg : Continuous g)
    (h0 : ∀ c ∈ 𝒦, g (c, 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ 𝒦, ∀ v, ‖v‖ ≤ r → g (c, v) < ε := by
  have hn : IsOpen {p : P × E | g p < ε} := isOpen_lt hg continuous_const
  have hp : 𝒦 ×ˢ ({0} : Set E) ⊆ {p : P × E | g p < ε} := by
    rintro ⟨c, v⟩ ⟨hc, hv⟩
    obtain rfl : v = 0 := hv
    change g (c, 0) < ε
    rw [h0 c hc]; exact hε
  obtain ⟨u, w, _, hw, hu, h0w, huw⟩ := generalized_tube_lemma h𝒦 isCompact_singleton hn hp
  obtain ⟨r, hr, hrw⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (h0w rfl))
  exact ⟨r, hr, fun c hc v hv => huw ⟨hu hc, hrw (by simpa using hv)⟩⟩

end slices

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- The gradient of `F (c, ·)`. -/
noncomputable def gradC (F : P × CSpace d → ℂ) (p : P × CSpace d) : CSpace d :=
  WithLp.toLp 2 fun j => fderiv ℂ F p (0, EuclideanSpace.single j 1)

theorem bdot_gradC (F : P × CSpace d → ℂ) (p : P × CSpace d) (w : CSpace d) :
    bdot (gradC F p) w = fderiv ℂ F p (0, w) := by
  have hw : w = ∑ j, w j • (EuclideanSpace.single j (1 : ℂ) : CSpace d) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : fderiv ℂ F p (0, w) = (fderiv ℂ F p ∘L ContinuousLinearMap.inr ℂ P (CSpace d)) w := by
    simp
  rw [h1]
  conv_rhs => rw [hw]
  rw [map_sum]
  simp only [map_smul, bdot, gradC]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

theorem contDiff_gradC {F : P × CSpace d → ℂ} (hF : ContDiff ℂ ω F) : ContDiff ℂ ω (gradC F) := by
  have h1 : ContDiff ℂ ω (fderiv ℂ F) := hF.fderiv_right (by simp)
  rw [contDiff_euclidean]
  intro j
  simp only [gradC]
  exact h1.clm_apply contDiff_const

theorem bdot_comm_cf (v w : CSpace d) : bdot v w = bdot w v := by
  simp [bdot, mul_comm]

theorem hasFDerivAt_bdot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : E → CSpace d}
    {q' r' : E →L[ℂ] CSpace d} {x : E} (hq : HasFDerivAt q q' x) (hr : HasFDerivAt r r' x) :
    ∃ D : E →L[ℂ] ℂ, HasFDerivAt (fun y => bdot (q y) (r y)) D x ∧
      ∀ w, D w = bdot (q x) (r' w) + bdot (q' w) (r x) := by
  have h1 : ∀ j, HasFDerivAt (fun y => q y j) ((EuclideanSpace.proj j : CSpace d →L[ℂ] ℂ) ∘L q') x :=
    fun j => (EuclideanSpace.proj j : CSpace d →L[ℂ] ℂ).hasFDerivAt.comp x hq
  have h2 : ∀ j, HasFDerivAt (fun y => r y j) ((EuclideanSpace.proj j : CSpace d →L[ℂ] ℂ) ∘L r') x :=
    fun j => (EuclideanSpace.proj j : CSpace d →L[ℂ] ℂ).hasFDerivAt.comp x hr
  refine ⟨_, HasFDerivAt.fun_sum fun j _ => (h1 j).mul (h2 j), fun w => ?_⟩
  simp [bdot, Finset.sum_add_distrib, mul_comm]

/-- The Legendre relations on the real or complex slope ball of radius `r`, for one phase. -/
structure LegendreAt (F : P × CSpace d → ℂ) (ϱ r : ℝ) (C : ℕ → ℝ) (c : P) (L : CSpace d → ℂ) :
    Prop where
  holo : ContDiffOn ℂ ∞ L (Metric.ball 0 ϱ)
  bound : ∀ k W, ‖W‖ < ϱ → ‖iteratedFDeriv ℝ k L W‖ ≤ C k
  value : ∀ v, ‖v‖ ≤ r → ‖gradC F (c, v)‖ < ϱ →
    L (gradC F (c, v)) = F (c, v) - bdot v (gradC F (c, v))
  deriv : ∀ v, ‖v‖ ≤ r → ‖gradC F (c, v)‖ < ϱ → ∀ w,
    fderiv ℂ L (gradC F (c, v)) w = -bdot v w

/-- The map `(c, v) ↦ (c, ∇F_c(v))` has an invertible derivative. -/
theorem exists_equiv_gradMap [FiniteDimensional ℂ P] {F : P × CSpace d → ℂ}
    (hF : ContDiff ℂ ω F) (c₀ : P)
    (hinj : ∀ v, fderiv ℂ (fun v => gradC F (c₀, v)) 0 v = 0 → v = 0) :
    ∃ e : (P × CSpace d) ≃L[ℂ] (P × CSpace d),
      HasFDerivAt (fun p : P × CSpace d => (p.1, gradC F p))
        (e : (P × CSpace d) →L[ℂ] (P × CSpace d)) (c₀, 0) := by
  have hG := contDiff_gradC hF
  have hGd : HasFDerivAt (gradC F) (fderiv ℂ (gradC F) (c₀, 0)) (c₀, 0) :=
    (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hsl : HasFDerivAt (fun v => gradC F (c₀, v))
      (fderiv ℂ (gradC F) (c₀, 0) ∘L ContinuousLinearMap.inr ℂ P (CSpace d)) 0 :=
    HasFDerivAt.comp (0 : CSpace d) (g := gradC F) (f := fun v => (c₀, v)) hGd
      (hasFDerivAt_prodMk_right c₀ 0)
  set A : (P × CSpace d) →L[ℂ] (P × CSpace d) :=
    (ContinuousLinearMap.fst ℂ P (CSpace d)).prod (fderiv ℂ (gradC F) (c₀, 0)) with hA
  have hAd : HasFDerivAt (fun p : P × CSpace d => (p.1, gradC F p)) A (c₀, 0) :=
    hasFDerivAt_fst.prodMk hGd
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, v⟩ h
    have h1 : c = 0 := congrArg Prod.fst h
    have h2 : fderiv ℂ (gradC F) (c₀, 0) (c, v) = 0 := congrArg Prod.snd h
    subst h1
    have h3 : v = 0 := hinj v (by rw [hsl.fderiv]; simpa using h2)
    simp [h3]
  let e := (LinearEquiv.ofInjectiveEndo (A : (P × CSpace d) →ₗ[ℂ] (P × CSpace d))
    hAinj).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  have : (e : (P × CSpace d) →L[ℂ] (P × CSpace d)) = A := by
    ext x <;> rfl
  rw [this]
  exact hAd

/-- Near a parameter where the Hessian at the origin is invertible, the Legendre transform exists with
uniform radii and bounds. -/
theorem exists_legendre_local [FiniteDimensional ℂ P] {F : P × CSpace d → ℂ}
    (hF : ContDiff ℂ ω F) (c₀ : P) (h0 : gradC F (c₀, 0) = 0)
    (hinj : ∀ v, fderiv ℂ (fun v => gradC F (c₀, v)) 0 v = 0 → v = 0) :
    ∃ (δ ϱ r : ℝ) (C : ℕ → ℝ), 0 < δ ∧ 0 < ϱ ∧ 0 < r ∧
      ∀ c ∈ Metric.ball c₀ δ, ∃ L, LegendreAt F ϱ r C c L := by
  obtain ⟨e, he⟩ := exists_equiv_gradMap hF c₀ hinj
  have hG := contDiff_gradC hF
  have hΨ : ContDiff ℂ ω (fun p : P × CSpace d => (p.1, gradC F p)) := contDiff_fst.prodMk hG
  have hcomplete : CompleteSpace (P × CSpace d) := FiniteDimensional.complete ℂ _
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set Φ := hΨ.contDiffAt.toOpenPartialHomeomorph _ he hω with hΦ
  have hΦc : ∀ p, Φ p = (p.1, gradC F p) := fun p => rfl
  have hs : (c₀, (0 : CSpace d)) ∈ Φ.source :=
    hΨ.contDiffAt.mem_toOpenPartialHomeomorph_source he hω
  have ht : (c₀, (0 : CSpace d)) ∈ Φ.target := by
    have := Φ.map_source hs
    rwa [hΦc, h0] at this
  have hsymm0 : Φ.symm (c₀, 0) = (c₀, 0) := by
    have := Φ.left_inv hs
    rwa [hΦc, h0] at this
  have hsm : ContDiffAt ℂ ω Φ.symm (c₀, 0) :=
    Φ.contDiffAt_symm ht (by rw [hsymm0]; exact he) (by rw [hsymm0]; exact hΨ.contDiffAt)
  have hev : ∀ᶠ p in 𝓝 (c₀, (0 : CSpace d)), ContDiffAt ℂ ω Φ.symm p ∧ p ∈ Φ.target :=
    (hsm.eventually (by simp)).and (Φ.open_target.mem_nhds ht)
  obtain ⟨T, hTsub, hTo, hTm⟩ := eventually_nhds_iff.1 hev
  -- the first component of the inverse
  have hfst : ∀ p ∈ Φ.target, (Φ.symm p).1 = p.1 := fun p hp => by
    have := Φ.right_inv hp
    rw [hΦc] at this
    exact (congrArg Prod.fst this :)
  have hsnd : ∀ p ∈ Φ.target, gradC F (Φ.symm p) = p.2 := fun p hp => by
    have := Φ.right_inv hp
    rw [hΦc] at this
    exact (congrArg Prod.snd this :)
  set Lt : P × CSpace d → ℂ := fun p => F (Φ.symm p) - bdot p.2 (Φ.symm p).2 with hLt
  have hLts : ∀ p ∈ T, ContDiffAt ℂ ω Lt p := by
    intro p hp
    have h1 := (hTsub p hp).1
    have h2 : ContDiffAt ℂ ω (fun p => (Φ.symm p).2) p := contDiff_snd.contDiffAt.comp p h1
    have h3 : ContDiffAt ℂ ω (fun p : P × CSpace d => p.2) p := contDiff_snd.contDiffAt
    refine (hF.contDiffAt.comp p h1).sub ?_
    unfold bdot
    exact ContDiffAt.sum fun j _ =>
      ((contDiffAt_euclidean.1 h3) j).mul ((contDiffAt_euclidean.1 h2) j)
  obtain ⟨δ₁, hδ₁, hδ₁T⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hTo.mem_nhds hTm)
  obtain ⟨δ₂, hδ₂, hδ₂S⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Φ.open_source.mem_nhds hs)
  have : ProperSpace (P × CSpace d) := FiniteDimensional.proper ℂ _
  have hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ c v, (c, v) ∈ Metric.closedBall (c₀, (0 : CSpace d)) δ₁ →
      ‖iteratedFDeriv ℝ k (fun w => Lt (c, w)) v‖ ≤ C := fun k => by
    refine exists_slice_bound hTo (H := Lt) ?_ (isCompact_closedBall _ _) hδ₁T k
    intro p hp
    exact (((hLts p hp).restrict_scalars ℝ).of_le le_top).contDiffWithinAt
  choose C hC using hbd
  have hmem : ∀ (δ : ℝ) (c : P) (v : CSpace d), dist c c₀ ≤ δ → ‖v‖ ≤ δ →
      (c, v) ∈ Metric.closedBall (c₀, (0 : CSpace d)) δ := by
    intro δ c v hc hv
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le hc (by simpa using hv)
  refine ⟨min δ₁ δ₂, δ₁, δ₂, C, lt_min hδ₁ hδ₂, hδ₁, hδ₂, fun c hc => ⟨fun w => Lt (c, w), ?_⟩⟩
  have hc1 : dist c c₀ ≤ δ₁ := (Metric.mem_ball.1 hc).le.trans (min_le_left _ _)
  have hc2 : dist c c₀ ≤ δ₂ := (Metric.mem_ball.1 hc).le.trans (min_le_right _ _)
  have hinv : ∀ v, ‖v‖ ≤ δ₂ → Φ.symm (c, gradC F (c, v)) = (c, v) := fun v hv => by
    have := Φ.left_inv (hδ₂S (hmem δ₂ c v hc2 hv))
    rwa [hΦc] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    have hw' : (c, w) ∈ T := hδ₁T (hmem δ₁ c w hc1 (by simpa using (Metric.mem_ball.1 hw).le))
    have h1 : ContDiffAt ℂ ω (fun w : CSpace d => (c, w)) w := contDiffAt_const.prodMk contDiffAt_id
    exact ((ContDiffAt.comp w (hLts _ hw') h1).of_le le_top).contDiffWithinAt
  · intro k W hW
    exact hC k c W (hmem δ₁ c W hc1 hW.le)
  · intro v hv _
    simp only [hLt, hinv v hv]
    rw [bdot_comm_cf]
  · intro v hv hG' w
    set W := gradC F (c, v) with hW
    have hWT : (c, W) ∈ T := hδ₁T (hmem δ₁ c W hc1 hG'.le)
    have hWs := (hTsub _ hWT).1
    have h1 : ContDiffAt ℂ ω (fun w : CSpace d => (c, w)) W := contDiffAt_const.prodMk contDiffAt_id
    have hQ : DifferentiableAt ℂ (fun w => (Φ.symm (c, w)).2) W :=
      ((contDiff_snd.contDiffAt.comp W (hWs.comp W h1)) :
        ContDiffAt ℂ ω (fun w => (Φ.symm (c, w)).2) W).differentiableAt (by simp)
    have hQW : (Φ.symm (c, W)).2 = v := by rw [hinv v hv]
    obtain ⟨D, hD, hDw⟩ := hasFDerivAt_bdot (hasFDerivAt_id W) hQ.hasFDerivAt
    have hFd : HasFDerivAt (fun w => F (c, (Φ.symm (c, w)).2))
        ((fderiv ℂ F (c, v) ∘L ContinuousLinearMap.inr ℂ P (CSpace d)) ∘L
          fderiv ℂ (fun w => (Φ.symm (c, w)).2) W) W := by
      have h2 : HasFDerivAt F (fderiv ℂ F (c, v)) (c, v) :=
        (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 : HasFDerivAt (fun v => F (c, v))
          (fderiv ℂ F (c, v) ∘L ContinuousLinearMap.inr ℂ P (CSpace d)) v :=
        HasFDerivAt.comp v (g := F) (f := fun v => (c, v)) h2 (hasFDerivAt_prodMk_right c v)
      rw [← hQW] at h3
      have h4 := HasFDerivAt.comp W h3 hQ.hasFDerivAt
      rw [hQW] at h4
      exact h4
    have heq : (fun w => Lt (c, w)) =ᶠ[𝓝 W]
        fun w => F (c, (Φ.symm (c, w)).2) - bdot (id w) (Φ.symm (c, w)).2 := by
      have hT' : ∀ᶠ w in 𝓝 W, (c, w) ∈ T :=
        (Continuous.prodMk_right c).continuousAt.eventually (hTo.mem_nhds hWT)
      filter_upwards [hT'] with w hw
      have h5 := hfst _ (hTsub _ hw).2
      have h6 : Φ.symm (c, w) = (c, (Φ.symm (c, w)).2) := Prod.ext h5 rfl
      simp only [hLt, id]
      rw [← h6]
    have hfin := (hFd.sub hD).congr_of_eventuallyEq heq
    rw [hfin.fderiv, _root_.sub_apply, hDw]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, id,
      ContinuousLinearMap.id_apply]
    rw [← bdot_gradC, ← hW, hQW, bdot_comm_cf w v]
    ring

theorem LegendreAt.mono {F : P × CSpace d → ℂ} {ϱ r ϱ' r' : ℝ} {C C' : ℕ → ℝ} {c : P}
    {L : CSpace d → ℂ} (h : LegendreAt F ϱ r C c L) (hϱ : ϱ' ≤ ϱ) (hr : r' ≤ r)
    (hC : ∀ k, C k ≤ C' k) : LegendreAt F ϱ' r' C' c L where
  holo := h.holo.mono (Metric.ball_subset_ball hϱ)
  bound k W hW := (h.bound k W (hW.trans_le hϱ)).trans (hC k)
  value v hv hG := h.value v (hv.trans hr) (hG.trans_le hϱ)
  deriv v hv hG := h.deriv v (hv.trans hr) (hG.trans_le hϱ)

/-- The Legendre transforms with common radii and bounds for a compact set of parameters. -/
theorem exists_legendre_compact [FiniteDimensional ℂ P] {F : P × CSpace d → ℂ}
    (hF : ContDiff ℂ ω F) {𝒦 : Set P} (h𝒦 : IsCompact 𝒦) (h0 : ∀ c ∈ 𝒦, gradC F (c, 0) = 0)
    (hinj : ∀ c ∈ 𝒦, ∀ v, fderiv ℂ (fun v => gradC F (c, v)) 0 v = 0 → v = 0) :
    ∃ (ϱ r : ℝ) (C : ℕ → ℝ), 0 < ϱ ∧ 0 < r ∧ ∀ c ∈ 𝒦, ∃ L, LegendreAt F ϱ r C c L := by
  refine h𝒦.induction_on (p := fun s => ∃ (ϱ r : ℝ) (C : ℕ → ℝ), 0 < ϱ ∧ 0 < r ∧
    ∀ c ∈ s, ∃ L, LegendreAt F ϱ r C c L) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, 0, one_pos, one_pos, fun c hc => absurd hc (notMem_empty c)⟩
  · rintro s t hst ⟨ϱ, r, C, hϱ, hr, h⟩
    exact ⟨ϱ, r, C, hϱ, hr, fun c hc => h c (hst hc)⟩
  · rintro s t ⟨ϱ, r, C, hϱ, hr, h⟩ ⟨ϱ', r', C', hϱ', hr', h'⟩
    refine ⟨min ϱ ϱ', min r r', fun k => max (C k) (C' k), lt_min hϱ hϱ', lt_min hr hr', ?_⟩
    rintro c (hc | hc)
    · obtain ⟨L, hL⟩ := h c hc
      exact ⟨L, hL.mono (min_le_left _ _) (min_le_left _ _) fun k => le_max_left _ _⟩
    · obtain ⟨L, hL⟩ := h' c hc
      exact ⟨L, hL.mono (min_le_right _ _) (min_le_right _ _) fun k => le_max_right _ _⟩
  · intro c hc
    obtain ⟨δ, ϱ, r, C, hδ, hϱ, hr, h⟩ := exists_legendre_local hF c (h0 c hc) (hinj c hc)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hδ), ϱ, r, C, hϱ, hr, h⟩

end ChartFam

end ReverseSquareKnapp
