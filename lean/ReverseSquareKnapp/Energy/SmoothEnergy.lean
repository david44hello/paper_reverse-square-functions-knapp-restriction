-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Potential

/-! # The energy is a smooth function of the time variables -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion Manifold

/-- An integral over a bounded set of a function that is jointly smooth near the closure depends
smoothly on the parameters. -/
theorem contDiffOn_integral_of_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [IsFiniteMeasureOnCompacts μ]
    {U : Set E} {K S : Set F} {D : Set (E × F)} {g : E × F → ℝ} (hU : IsOpen U) (hK : IsCompact K)
    (hS : MeasurableSet S) (hSK : S ⊆ K) (hD : IsOpen D) (hUK : U ×ˢ K ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) : ContDiffOn ℝ ∞ (fun x => ∫ y in S, g (x, y) ∂μ) U := by
  intro x₀ hx₀
  refine ContDiffAt.contDiffWithinAt ?_
  -- a product neighborhood of `{x₀} × K`, and a cutoff in the second variable
  obtain ⟨V, W, hVo, hWo, hxV, hKW, hVW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x₀)) hK hD
    (fun p hp => hUK ⟨by rw [mem_singleton_iff.1 hp.1]; exact hx₀, hp.2⟩)
  obtain ⟨K', hK'c, hKK', hK'W⟩ := exists_compact_between hK hWo hKW
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, F)
    hK.isClosed hKK'
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχK : ∀ y ∈ K, χ y = 1 := fun y hy => hχ1.self_of_nhdsSet y hy
  -- the function in the form of a convolution at the origin
  set G : E → F → ℝ := fun x y => χ (-y) * g (x, -y) with hG
  have hGs : ContDiffOn ℝ ∞ (Function.uncurry G) (V ×ˢ univ) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have hneg : ContDiff ℝ ∞ fun q : E × F => (q.1, -q.2) := contDiff_fst.prodMk contDiff_snd.neg
    by_cases h : -p.2 ∈ W
    · have h1 : ContDiffAt ℝ ∞ g (p.1, -p.2) := hg.contDiffAt (hD.mem_nhds (hVW ⟨hp.1, h⟩))
      exact (hχs.comp contDiff_snd.neg).contDiffAt.mul
        (ContDiffAt.comp p h1 hneg.contDiffAt)
    · have h1 : ∀ᶠ q : E × F in 𝓝 p, -q.2 ∉ K' :=
        (continuous_snd.neg.tendsto p).eventually
          (hK'c.isClosed.isOpen_compl.mem_nhds fun h2 => h (hK'W h2))
      refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h1] with q hq
      simp [Function.uncurry, hG, hχ0 _ hq]
  have hf : LocallyIntegrable (S.indicator fun _ => (1 : ℝ)) μ :=
    ((integrableOn_const (hK.measure_lt_top.ne)).mono_set hSK |>.integrable_indicator
      hS).locallyIntegrable
  have key := contDiffOn_convolution_right_with_param_comp (μ := μ) (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : E => (0 : F)) (g := G) (k := Neg.neg '' K')
    contDiffOn_const hVo (hK'c.image continuous_neg) (fun p y _ hy => by
      have h1 : -y ∉ K' := fun h => hy ⟨-y, h, neg_neg y⟩
      simp [hG, hχ0 _ h1]) hf hGs
  refine (key.contDiffAt (hVo.mem_nhds (hxV rfl))).congr_of_eventuallyEq (.of_forall fun x => ?_)
  change ∫ y in S, g (x, y) ∂μ = ∫ t, ContinuousLinearMap.mul ℝ ℝ
    (S.indicator (fun _ => (1 : ℝ)) t) (G x (0 - t)) ∂μ
  rw [← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ S
  · simp [hy, hG, hχK y (hSK hy)]
  · simp [hy]

/-! ### The reference set -/

theorem continuous_posPart_smoothEnergy {n : ℕ} : Continuous (posPart : Slot n → Space n) := by
  unfold posPart
  fun_prop

theorem norm_sq_eq_parts_smoothEnergy {n : ℕ} (Y : Slot n) :
    ‖Y‖ ^ 2 = ∑ i, (posPart Y i ^ 2 + ‖auxPart Y i‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [posPart, auxPart]
  ring

/-- The closed reference domain over a ball of positions is compact. -/
theorem isCompact_refDomain {d : ℕ} {w₀ : ℝ} (hw : 0 < w₀) (R : ℝ) :
    IsCompact {Y : Slot (d + 1) | ‖posPart Y‖ ≤ R ∧ refWall w₀ Y ≤ 0} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_posPart_smoothEnergy.norm continuous_const).inter
      (isClosed_le (contDiff_refWall w₀).continuous continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Slot (d + 1)))
      (r := √(∑ _i : Fin (d + 1), (R ^ 2 + (max w₀ 1) ^ 2)))).subset fun Y hY => ?_
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_eq_parts_smoothEnergy]
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    · have h1 : |posPart Y i| ≤ R := (PiLp.norm_apply_le (posPart Y) i).trans hY.1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_auxPart_le_of_refWall_refChart hw hY.2 i) 2

/-- The determinant of the Hessian, averaged over the segment from the background to the
solution. -/
theorem contDiffOn_integral_mooreDet_smoothEnergy {n : ℕ} {D : Set (Slot (n + 1))}
    {B u : Slot (n + 1) → ℝ}
    (hD : IsOpen D) (hB : ContDiffOn ℝ ∞ B D) (hu : ContDiffOn ℝ ∞ u D) :
    ContDiffOn ℝ ∞ (fun x => ∫ θ in (0 : ℝ)..1,
      mooreDet n (fiberHess (fun y => B y + θ * u y) x)) D := by
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  set g : Slot (n + 1) × ℝ → ℝ := fun q =>
    mooreDet n (fun i j => fiberHess B q.1 i j + q.2 • fiberHess u q.1 i j) with hg
  have hgs : ContDiffOn ℝ ∞ g (D ×ˢ univ) := by
    refine contDiffOn_mooreDet fun i j => ?_
    have h1 := (contDiffOn_hessQ hD hB i.succ j.succ).comp (contDiff_fst (E := Slot (n + 1))
      (F := ℝ)).contDiffOn (s := D ×ˢ univ) fun q hq => hq.1
    have h2 := (contDiffOn_hessQ hD hu i.succ j.succ).comp (contDiff_fst (E := Slot (n + 1))
      (F := ℝ)).contDiffOn (s := D ×ˢ univ) fun q hq => hq.1
    exact h1.add (contDiff_snd.contDiffOn.smul h2)
  have h3 := contDiffOn_integral_of_compact (μ := volume) hD (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    measurableSet_Ioc Ioc_subset_Icc_self (hD.prod isOpen_univ)
    (prod_mono_right (subset_univ _)) hgs
  refine h3.congr fun x hx => ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have hB2 : ContDiffAt ℝ 2 B x := (hB.contDiffAt (hD.mem_nhds hx)).of_le h2le
  have hu2 : ContDiffAt ℝ 2 u x := (hu.contDiffAt (hD.mem_nhds hx)).of_le h2le
  have h4 : fiberHess (fun y => B y + θ * u y) x =
      fun i j => fiberHess B x i j + θ • fiberHess u x i j := by
    refine funext fun i => funext fun j => ?_
    have h5 : hessQ (fun y => B y + θ * u y) x = hessQ B x + θ • hessQ u x := by
      rw [hessQ_add hB2 (contDiffAt_const.mul hu2), hessQ_const_mul _ hu2]
    exact congrFun (congrFun h5 i.succ) j.succ
  simp only [hg, h4]

namespace Setup

section

variable {d : ℕ}

theorem refSet_eq_smoothEnergy (S : Setup d) :
    S.refSet = {Y | posPart Y ∈ torusCell S.O S.ℓ ∧ refWall S.w₀ Y < 0} := by
  ext Y
  rw [refSet, mem_ofPred_eq, mem_ofPred_eq, refWall, EuclideanSpace.norm_sq_eq]
  rfl

theorem measurableSet_refSet_smoothEnergy (S : Setup d) : MeasurableSet S.refSet := by
  rw [refSet_eq_smoothEnergy]
  exact (continuous_posPart_smoothEnergy.measurable (measurableSet_torusCell _ _)).inter
    (isOpen_lt (contDiff_refWall _).continuous continuous_const).measurableSet

/-- The integral over the fibers of a function that is smooth near the closed total domain is a
smooth function of the time variables. -/
theorem contDiffOn_integral_fiberSet_smoothEnergy {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d}
    (hS : S.Meets P h₀) {D : Set (Slot (d + 2))} (hD : IsOpen D)
    (hDb : regionBody S.times S.wall ⊆ D) {G : Slot (d + 2) → ℝ} (hG : ContDiffOn ℝ ∞ G D) :
    ContDiffOn ℝ ∞ (fun z => ∫ Y in fiberSet S.O S.ℓ S.wall z, G (joinSlot z Y)) S.times := by
  have hb := b_pos_of_meets_potentialExists hS
  have hw : 0 < S.w₀ := by rw [hS.w₀_eq]; exact hP.w₀_pos
  have hwϱ : S.w₀ < P.ϱ := by
    rw [hS.w₀_eq]
    linarith [hP.w₀_pos, hP.w₀_ϱ]
  have hℓ : 0 ≤ S.ℓ := by rw [hS.ℓ_eq]; exact hP.ℓ_pos.le
  set A : Set (Space 3 × Slot (d + 1)) := {q | ‖refSlope q.2‖ < P.ϱ} with hA
  have hAo : IsOpen A :=
    isOpen_lt (contDiff_refSlope.continuous.comp continuous_snd).norm continuous_const
  have hψ : ContDiffOn ℝ ∞ (fun q : Space 3 × Slot (d + 1) =>
      joinSlot q.1 (S.fiberMap q.1 q.2)) A :=
    contDiff_joinSlot_refChart.comp_contDiffOn
      (contDiff_fst.contDiffOn.prodMk (contDiffOn_fiberMap_refChart S hS.chart.holomorphic))
  have hDo := hψ.continuousOn.isOpen_inter_preimage hAo hD
  have h1 := contDiffOn_integral_of_compact (μ := volume) (isOpen_times_potentialExists S)
    (isCompact_refDomain (d := d) hw (√(d + 1 : ℕ) * S.ℓ)) S.measurableSet_refSet_smoothEnergy
    (fun Y hY => by
      rw [refSet_eq_smoothEnergy] at hY
      exact ⟨norm_le_of_mem_torusCell hℓ hY.1, le_of_lt hY.2⟩) hDo
    (fun q hq => by
      refine ⟨(norm_refSlope_le hw hq.2.2).trans_lt hwϱ, hDb ⟨?_, ?_⟩⟩
      · rw [timePart_joinSlot]
        exact hq.1
      · exact (wall_fiberMap_refChart S hb.ne' (tau_ne_of_mem_times_potentialExists hb hq.1)
          q.2).trans_le hq.2.2)
    (hG.comp (hψ.mono inter_subset_left) fun q hq => hq.2)
  have h2 : ContDiff ℝ ∞ fun z : Space 3 => (z 1 ^ 2 + z 2 ^ 2) ^ d * S.b ^ 2 :=
    ((((contDiff_coord_refChart (1 : Fin 3)).pow 2).add
      ((contDiff_coord_refChart (2 : Fin 3)).pow 2)).pow d).mul contDiff_const
  refine (h2.contDiffOn.mul h1).congr fun z hz => ?_
  rw [setIntegral_fiber hP hS hz fun Y => G (joinSlot z Y), pow_mul, axisDist,
    Real.sq_sqrt (by positivity)]
  rfl

end

theorem exists_energy_smooth {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u →
      ContDiffOn ℝ ∞ (S.energy u) S.times := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun S hS u hu => ?_⟩
  obtain ⟨D, hDo, hDP, hDb, huD, -⟩ := hu.smooth
  obtain ⟨-, hBs, -, -⟩ := smooth_wall_back hS
  obtain ⟨-, hμs, -, -, -⟩ := current_basic hd hP (by norm_num) hS
  have h1 := contDiffOn_integral_fiberSet_smoothEnergy hP hS hDo hDb (huD.neg.mul (hμs.mono hDP))
  have h2 := contDiffOn_integral_fiberSet_smoothEnergy hP hS hDo hDb
    (huD.mul (contDiffOn_integral_mooreDet_smoothEnergy hDo (hBs.mono hDP) huD))
  exact h1.add (contDiffOn_const.mul h2)

end Setup

end ReverseSquareKnapp
