-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Parts
public import ReverseSquareKnapp.Energy.CofactorDivergence
public import ReverseSquareKnapp.Energy.RegionComparison

/-! # The energy inequality: the adjoint form of the balance law -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The potential equation on the fibers of a region: background `B₀` with `H(B₀) ≥ 0` of rank at most
one in the total space, and `det H_Y(B₀ + u) = λ μ`, `H_Y(B₀ + u) > 0`. The null field `N` spans the
common null line of `H(r)` and `H(B₀)`, orthogonal to `G(r)`. -/
structure IsFiberSolution {n : ℕ} (U : Set (Space 3)) (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ)
    (D : Set (Slot (n + 1))) (r B₀ μ : Slot (n + 1) → ℝ) (lam : ℝ) (u : Slot (n + 1) → ℝ)
    (N : Slot (n + 1) → Fin (n + 1) → ℍ[ℝ]) : Prop where
  lam_pos : 0 < lam
  smooth_back : ContDiffOn ℝ ∞ B₀ D
  periodic_back : PeriodicOn O ℓ D B₀
  smooth_density : ContDiffOn ℝ ∞ μ D
  periodic_density : PeriodicOn O ℓ D μ
  density_pos : ∀ x ∈ regionBody U r, 0 < μ x
  back_pos : ∀ x ∈ regionBody U r, QPos (hessQ B₀ x)
  back_fiber : ∀ x ∈ regionBody U r, ∃ v : Fin n → ℍ[ℝ], fiberHess B₀ x = qOuter v
  null_ne : ∀ x ∈ regionBody U r, N x ≠ 0
  null_back : ∀ x ∈ regionBody U r, hessQ B₀ x *ᵥ N x = 0
  null_hess : ∀ x ∈ regionBody U r, hessQ r x *ᵥ N x = 0
  null_grad : ∀ x ∈ regionBody U r, star (gradQ r x) ⬝ᵥ N x = 0
  posDef : ∀ x ∈ regionBody U r, QPosDef (fiberHess (fun y => B₀ y + u y) x)
  det_eq : ∀ x ∈ regionBody U r, mooreDet n (fiberHess (fun y => B₀ y + u y) x) = lam * μ x

section Calculus

variable {m : ℕ} {D : Set (Slot m)}

lemma contDiffOn_slotDeriv_balance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hD : IsOpen D) {f : Slot m → F} (hf : ContDiffOn ℝ ∞ f D) (μ : Fin m) (α : Fin 3) :
    ContDiffOn ℝ ∞ (slotDeriv μ α f) D :=
  (hf.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma contDiffOn_colDiv_balance (hD : IsOpen D) {A : Slot m → QMat m}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) D) (ν : Fin m) :
    ContDiffOn ℝ ∞ (fun x => colDiv A x ν) D :=
  ContDiffOn.sum fun μ _ => ContDiffOn.sum fun α _ =>
    contDiffOn_const.mul (contDiffOn_slotDeriv_balance hD (hA μ ν) μ α)

lemma contDiffOn_divDiv_balance (hD : IsOpen D) {A : Slot m → QMat m}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) D) : ContDiffOn ℝ ∞ (divDiv A) D :=
  ContDiffOn.sum fun ν _ => ContDiffOn.sum fun β _ => contDiffOn_slotDeriv_balance hD
    (qReL.contDiff.comp_contDiffOn ((contDiffOn_colDiv_balance hD hA ν).mul contDiffOn_const)) ν β

lemma contDiffOn_timeDiv_balance {k : ℕ} {D : Set (Slot (k + 1))} (hD : IsOpen D)
    {A : Slot (k + 1) → QMat (k + 1)} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) D)
    (β : Fin 3) : ContDiffOn ℝ ∞ (fun x => timeDiv A x β) D :=
  qReL.contDiff.comp_contDiffOn ((contDiffOn_colDiv_balance hD hA 0).mul contDiffOn_const)

lemma hessQ_add_smul_balance {B u : Slot m → ℝ} {x : Slot m} (hB : ContDiffAt ℝ 2 B x)
    (hu : ContDiffAt ℝ 2 u x) (θ : ℝ) :
    hessQ (fun y => B y + θ * u y) x = hessQ B x + θ • hessQ u x := by
  rw [hessQ_add hB (contDiffAt_const.mul hu), hessQ_const_mul _ hu]

end Calculus

lemma periodicOn_hessQ_balance {n : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    {D : Set (Slot (n + 1))} (hD : IsOpen D) {f : Slot (n + 1) → ℝ} (hf : PeriodicOn O ℓ D f) :
    PeriodicOn O ℓ D (hessQ f) := by
  refine fun x hx k => ⟨(hf x hx k).1, ?_⟩
  ext1 μ ν
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => congrArg (· • _)
    ((pdParts_periodicOn hD (pdParts_periodicOn hD hf (ν, β)) (μ, α)) x hx k).2

/-- The matrix step: the pairing with a positive matrix dominates the Schur complement. -/
lemma qPair_ge_schur {n : ℕ} {A M : QMat (n + 1)} {μ lam : ℝ} (hA : QPos A)
    (hA0 : A 0 0 = ((μ : ℝ) : ℍ[ℝ])) (hM : M.IsHermitian)
    (hD : QPosDef (fun i j : Fin n => M i.succ j.succ)) (hlam : 0 < lam)
    (hdet : mooreDet n (fun i j : Fin n => M i.succ j.succ) = lam * μ) :
    lam⁻¹ * mooreDet (n + 1) M ≤ qPair A M := by
  obtain ⟨σ, h1, h2⟩ := exists_schur hM hD
  have h3 := qPair_nonneg hA h2
  have h4 : qPair A (Matrix.single 0 0 (σ : ℍ[ℝ])) = σ * μ := by
    rw [qPair_eq_sum, Finset.sum_eq_single 0 (fun i _ hi => ?_) (by simp),
      Finset.sum_eq_single 0 (fun j _ hj => ?_) (by simp)]
    · rw [hA0, Matrix.single_apply_same, ← Quaternion.coe_mul, Quaternion.re_coe, mul_comm]
    · rw [Matrix.single_apply_of_row_ne hj.symm, mul_zero, Quaternion.re_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.single_apply_of_col_ne _ _ hi.symm, mul_zero, Quaternion.re_zero]
  have h5 : qPair A M = qPair A (M - Matrix.single 0 0 (σ : ℍ[ℝ])) +
      qPair A (Matrix.single 0 0 (σ : ℍ[ℝ])) := by
    rw [← qPair_add_right_parts, sub_add_cancel]
  rw [h1, hdet, h5, h4]
  have h6 : lam⁻¹ * (lam * μ * σ) = σ * μ := by field_simp
  rw [h6]
  linarith

section Region

variable {n : ℕ} {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {D : Set (Slot (n + 1))}
  {r B₀ μ u : Slot (n + 1) → ℝ} {lam V P : ℝ} {N : Slot (n + 1) → Fin (n + 1) → ℍ[ℝ]}

lemma IsRegion.integrableOn_regionCell_cont {Z : Set (Space 3)} (hR : IsRegion U O ℓ D r V)
    (hZ : IsCompact Z) (hZU : Z ⊆ U) {f : Slot (n + 1) → ℝ} (hf : ContinuousOn f D) :
    IntegrableOn f (regionCell Z O ℓ r) :=
  ((hf.mono ((regionK_subset_body hZU).trans hR.subset)).integrableOn_compact
    (hR.isCompact_regionK hZ hZU)).mono_set regionCell_subset

/-- The cofactor of the interpolated Hessian. -/
noncomputable def cofPath (B₀ u : Slot (n + 1) → ℝ) (θ : ℝ) (x : Slot (n + 1)) : QMat (n + 1) :=
  mooreCof (hessQ (fun y => B₀ y + θ * u y) x)

/-- The cofactor has no flux through the wall. -/
lemma cofPath_flux (hreg : IsRegion U O ℓ D r V) (hw : IsWallFunction U O ℓ D r P u)
    (hsol : IsFiberSolution U O ℓ D r B₀ μ lam u N) (θ : ℝ) {x : Slot (n + 1)}
    (hx : x ∈ regionBody U r) (h0 : r x = 0) : qForm (cofPath B₀ u θ x) (gradQ r x) = 0 := by
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hat : ∀ {f : Slot (n + 1) → ℝ}, ContDiffOn ℝ ∞ f D → ContDiffAt ℝ 2 f x := fun hf =>
    (hf.contDiffAt (hreg.isOpen.mem_nhds (hreg.subset hx))).of_le h2le
  have hg : gradQ r x ≠ 0 := fun h => hreg.fiberGrad_ne x hx.1 h0 (funext fun i => congrFun h i.succ)
  have hev : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0 := by
    have h1 : ∀ᶠ y in 𝓝 x, timePart y ∈ U :=
      ((timePartL_stokes n).continuous.continuousAt.eventually_mem
        (hreg.isOpen_time.mem_nhds hx.1))
    filter_upwards [h1] with y hy hry
    exact ⟨hw.lower y ⟨hy, hry⟩, hw.nonpos y ⟨hy, hry⟩⟩
  obtain ⟨c, hc⟩ := wall_hessian (hat hreg.smooth) (hat hw.smooth) h0 hg hev (hsol.null_hess x hx)
    (hsol.null_grad x hx)
  have hh := hessQ_add_smul_balance (hat hsol.smooth_back) (hat hw.smooth) θ
  refine qForm_mooreCof_eq_zero (hessQ_isHermitian ((hat hsol.smooth_back).add
    (contDiffAt_const.mul (hat hw.smooth)))) (hsol.null_ne x hx) (hsol.null_grad x hx)
    ⟨θ • c, ?_⟩
  rw [hh, Matrix.add_mulVec, hsol.null_back x hx, zero_add, Matrix.smul_mulVec, hc]
  ext1 i
  simp

/-- The fiber determinant along the path, as an explicit polynomial. -/
lemma det_path {k : ℕ} {U : Set (Space 3)} {O : Space (k + 1) ≃ₗᵢ[ℝ] Space (k + 1)}
    {D : Set (Slot (k + 2))} {r B₀ μ u : Slot (k + 2) → ℝ}
    {N : Slot (k + 2) → Fin (k + 2) → ℍ[ℝ]} (hreg : IsRegion U O ℓ D r V)
    (hw : IsWallFunction U O ℓ D r P u) (hsol : IsFiberSolution U O ℓ D r B₀ μ lam u N) (θ : ℝ)
    {x : Slot (k + 2)} (hx : x ∈ regionBody U r) :
    mooreDet (k + 1) (fiberHess (fun y => B₀ y + θ * u y) x) =
      θ ^ (k + 1) * mooreDet (k + 1) (fiberHess (fun y => B₀ y + u y) x) + (1 - θ) * θ ^ k *
        qPair (mooreCof (fiberHess (fun y => B₀ y + u y) x)) (fiberHess B₀ x) := by
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hat : ∀ {f : Slot (k + 2) → ℝ}, ContDiffOn ℝ ∞ f D → ContDiffAt ℝ 2 f x := fun hf =>
    (hf.contDiffAt (hreg.isOpen.mem_nhds (hreg.subset hx))).of_le h2le
  obtain ⟨v, hv⟩ := hsol.back_fiber x hx
  have h1 : fiberHess (fun y => B₀ y + θ * u y) x =
      θ • fiberHess (fun y => B₀ y + u y) x + (1 - θ) • qOuter v := by
    rw [← hv]
    have e1 := hessQ_add_smul_balance (hat hsol.smooth_back) (hat hw.smooth) θ
    have e2 := hessQ_add (hat hsol.smooth_back) (hat hw.smooth)
    ext1 i j
    simp only [fiberHess, Matrix.add_apply, Matrix.smul_apply, e1, e2]
    module
  rw [h1, mooreDet_segment v (hsol.posDef x hx).1, hv, qPair_qOuter]

end Region

/-- The energy inequality. The current `A ≥ 0` has time component `μ` and annihilates the background;
`κ` bounds its flux `G(r)* A G(r)` on the wall. -/
theorem exists_balance_constant : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n : ℕ} {U : Set (Space 3)}
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {D : Set (Slot (n + 1))} {r B₀ μ u : Slot (n + 1) → ℝ}
    {lam V P κ : ℝ} {N : Slot (n + 1) → Fin (n + 1) → ℍ[ℝ]} {A : Slot (n + 1) → QMat (n + 1)},
    2 ≤ n → IsRegion U O ℓ D r V → 0 ≤ V → 0 ≤ P → IsWallFunction U O ℓ D r P u →
    IsFiberSolution U O ℓ D r B₀ μ lam u N →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) D) → (∀ x ∈ D, QPos (A x)) →
    PeriodicOn O ℓ D A → (∀ x ∈ D, A x 0 0 = ((μ x : ℝ) : ℍ[ℝ])) →
    (∀ x ∈ regionBody U r, qPair (A x) (hessQ B₀ x) = 0) →
    (∀ x ∈ regionBody U r, r x = 0 → |qForm (A x) (gradQ r x)| ≤ κ) → 0 ≤ κ →
    ∀ η : Space 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∀ z, 0 ≤ η z) → tsupport η ⊆ U →
    ∫ z, regionEnergy O ℓ r B₀ μ lam u z * laplacianThree η z ≤
      (∫ z, ∫ Y in fiberSet O ℓ r z, -u (joinSlot z Y) *
        (2 * ∑ β, |timeDiv A (joinSlot z Y) β| * ‖fderiv ℝ η z‖ +
          η z * |divDiv A (joinSlot z Y)|)) + C₀ * V * P * κ * ∫ z, η z := by
  obtain ⟨C₀, hC₀, HP⟩ := exists_parts_constant
  refine ⟨C₀, hC₀, ?_⟩
  intro n U O ℓ D r B₀ μ u lam V P κ N A hn hreg hV hP hw hsol hA hApos hAper hA0 hAB hflux hκ η hη
    hηc hη0 hηU
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hDo := hreg.isOpen
  have hat : ∀ {f : Slot (k + 2) → ℝ}, ContDiffOn ℝ ∞ f D → ∀ x ∈ D, ContDiffAt ℝ 2 f x :=
    fun hf x hx => (hf.contDiffAt (hDo.mem_nhds hx)).of_le h2le
  set Z := tsupport η with hZdef
  have hZ : IsCompact Z := hηc
  set Ω := regionCell Z O ℓ r with hΩ
  have hΩm : MeasurableSet Ω := hreg.measurableSet_regionCell hZ hηU
  have hΩb : ∀ x ∈ Ω, x ∈ regionBody U r := fun x hx => ⟨hηU hx.1, hx.2.2.le⟩
  have hΩD : ∀ x ∈ Ω, x ∈ D := fun x hx => hreg.subset (hΩb x hx)
  have hI : ∀ {f : Slot (k + 2) → ℝ}, ContinuousOn f D → IntegrableOn f Ω := fun hf =>
    hreg.integrableOn_regionCell_cont hZ hηU hf
  have hmul : ∀ {f g : Slot (k + 2) → ℝ}, ContinuousOn f D → ContinuousOn g D →
      ContinuousOn (fun x => f x * g x) D := fun hf hg => hf.mul hg
  have hadd : ∀ {f g : Slot (k + 2) → ℝ}, ContinuousOn f D → ContinuousOn g D →
      ContinuousOn (fun x => f x + g x) D := fun hf hg => hf.add hg
  have hneg : ∀ {f : Slot (k + 2) → ℝ}, ContinuousOn f D → ContinuousOn (fun x => -f x) D :=
    fun hf => hf.neg
  have hcst : ∀ s : ℝ, ContinuousOn (fun _ : Slot (k + 2) => s) D := fun s => continuousOn_const
  have htime : Continuous (timePart : Slot (k + 2) → Space 3) := (timePartL_stokes (k + 1)).continuous
  -- the test function and its derivatives
  have hηz : ∀ z ∉ Z, η z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hdηz : ∀ z ∉ Z, fderiv ℝ η z = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have hLz : ∀ z ∉ Z, laplacianThree η z = 0 := fun z hz => by
    have h1 : iteratedFDeriv ℝ 2 η z = 0 := by
      rw [((eventuallyEq_zero_of_notMem_tsupport hz).iteratedFDeriv ℝ 2).self_of_nhds]
      simp
    simp [laplacianThree, h1]
  have hηcont : ContinuousOn (fun x : Slot (k + 2) => η (timePart x)) D :=
    (hη.continuous.comp htime).continuousOn
  have hLc : Continuous (laplacianThree η) := by
    unfold laplacianThree
    exact continuous_finset_sum _ fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 3) ℝ _).continuous.comp
        (hη.continuous_iteratedFDeriv (m := 2) (by exact_mod_cast h2le))
  have hLcont : ContinuousOn (fun x : Slot (k + 2) => laplacianThree η (timePart x)) D :=
    (hLc.comp htime).continuousOn
  have hdc : ∀ e : Space 3, ContinuousOn (fun x : Slot (k + 2) => fderiv ℝ η (timePart x) e) D :=
    fun e => (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).comp htime).continuousOn
  have hdn : ContinuousOn (fun x : Slot (k + 2) => ‖fderiv ℝ η (timePart x)‖) D :=
    ((hη.continuous_fderiv (by simp)).norm.comp htime).continuousOn
  -- smooth fields
  have huc := hw.smooth.continuousOn
  have hμc := hsol.smooth_density.continuousOn
  have hHu := contDiffOn_hessQ hDo hw.smooth
  have hHB := contDiffOn_hessQ hDo hsol.smooth_back
  have hψ : ContDiffOn ℝ ∞ (fun y => B₀ y + u y) D := hsol.smooth_back.add hw.smooth
  have hHψ := contDiffOn_hessQ hDo hψ
  have htd := fun β => (contDiffOn_timeDiv_balance hDo hA β).continuousOn
  have hdd := (contDiffOn_divDiv_balance hDo hA).continuousOn
  have hAu : ContinuousOn (fun x => qPair (A x) (hessQ u x)) D :=
    (contDiffOn_qPair_parts hA hHu).continuousOn
  have hdetM : ContinuousOn (fun x => mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x)) D :=
    (contDiffOn_mooreDet hHψ).continuousOn
  set a : Slot (k + 2) → ℝ := fun x => mooreDet (k + 1) (fiberHess (fun y => B₀ y + u y) x) with ha
  set b : Slot (k + 2) → ℝ := fun x =>
    qPair (mooreCof (fiberHess (fun y => B₀ y + u y) x)) (fiberHess B₀ x) with hb
  have hac : ContinuousOn a D :=
    (contDiffOn_mooreDet (A := fun x => fiberHess (fun y => B₀ y + u y) x)
      fun i j => hHψ i.succ j.succ).continuousOn
  have hbc : ContinuousOn b D :=
    (contDiffOn_qPair_parts (A := fun x => mooreCof (fiberHess (fun y => B₀ y + u y) x))
      (B := fun x => fiberHess B₀ x) (contDiffOn_mooreCof fun i j => hHψ i.succ j.succ)
      fun i j => hHB i.succ j.succ).continuousOn
  set c₁ : ℝ := ∫ θ in (0 : ℝ)..1, θ ^ (k + 1) with hc₁
  set c₂ : ℝ := ∫ θ in (0 : ℝ)..1, (1 - θ) * θ ^ k with hc₂
  have hpoly : ∀ p q : ℝ, ∫ θ in (0 : ℝ)..1, (θ ^ (k + 1) * p + (1 - θ) * θ ^ k * q) =
      c₁ * p + c₂ * q := by
    intro p q
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
  -- the energy as one integral
  have hF : ∫ z, regionEnergy O ℓ r B₀ μ lam u z * laplacianThree η z =
      ∫ x in Ω, (-u x * μ x + lam⁻¹ * (u x * (c₁ * a x + c₂ * b x))) *
        laplacianThree η (timePart x) := by
    have hG1 : ContinuousOn (fun x => (-u x * μ x + lam⁻¹ * (u x * (c₁ * a x + c₂ * b x))) *
        laplacianThree η (timePart x)) D :=
      ((huc.neg.mul hμc).add (continuousOn_const.mul
        (huc.mul ((continuousOn_const.mul hac).add (continuousOn_const.mul hbc))))).mul hLcont
    rw [← hreg.integral_fiberSet_eq hZ hηU (hI hG1) fun x hx => by rw [hLz _ hx, mul_zero]]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Z
    · have hzU := hηU hz
      have hfm := hreg.measurableSet_fiberSet hzU
      have i1 := hreg.integrableOn_fiberSet hzU (g := fun x => -u x * μ x) (huc.neg.mul hμc)
      have i2 := hreg.integrableOn_fiberSet hzU (g := fun x => u x * (c₁ * a x + c₂ * b x))
        (huc.mul ((continuousOn_const.mul hac).add (continuousOn_const.mul hbc)))
      have h1 : regionEnergy O ℓ r B₀ μ lam u z = ∫ Y in fiberSet O ℓ r z,
          (-u (joinSlot z Y) * μ (joinSlot z Y) + lam⁻¹ * (u (joinSlot z Y) *
            (c₁ * a (joinSlot z Y) + c₂ * b (joinSlot z Y)))) := by
        rw [integral_add i1 (i2.const_mul _), integral_const_mul]
        unfold regionEnergy regionDepth
        congr 2
        refine setIntegral_congr_fun hfm fun Y hY => ?_
        have hx : joinSlot z Y ∈ regionBody U r :=
          ⟨by rw [timePart_joinSlot]; exact hzU, hY.2.le⟩
        change u (joinSlot z Y) * _ = u (joinSlot z Y) * _
        congr 1
        rw [← hpoly]
        exact intervalIntegral.integral_congr fun θ _ => det_path hreg hw hsol θ hx
      change regionEnergy O ℓ r B₀ μ lam u z * laplacianThree η z = _
      rw [h1, ← integral_mul_const]
      simp only [timePart_joinSlot]
    · change regionEnergy O ℓ r B₀ μ lam u z * laplacianThree η z = _
      rw [hLz z hz, mul_zero]
      simp only [timePart_joinSlot, hLz z hz, mul_zero, integral_zero]
  -- the identity for the current
  have hEA := HP hreg hV hP hw hA (fun x hx => (hApos x hx).1) hAper hflux hκ η hη hηc hη0 hηU
  set W : Slot (k + 2) → ℝ := fun x =>
    2 * ∑ β, timeDiv A x β * fderiv ℝ η (timePart x) (EuclideanSpace.single β 1) +
      η (timePart x) * divDiv A x with hW
  have hWc : ContinuousOn W D :=
    (continuousOn_const.mul (continuousOn_finset_sum _ fun β _ => (htd β).mul (hdc _))).add
      (hηcont.mul hdd)
  have hIA : (∫ z, η z * ∫ Y in fiberSet O ℓ r z,
      qPair (A (joinSlot z Y)) (hessQ u (joinSlot z Y))) =
      ∫ x in Ω, η (timePart x) * qPair (A x) (hessQ u x) := by
    rw [← hreg.integral_fiberSet_eq hZ hηU (hI (hmul hηcont hAu)) fun x hx => by
      rw [hηz _ hx, zero_mul]]
    simp only [timePart_joinSlot, integral_const_mul]
  have hRA : (∫ z, ∫ Y in fiberSet O ℓ r z, u (joinSlot z Y) *
      ((A (joinSlot z Y) 0 0).re * laplacianThree η z +
        2 * ∑ β, timeDiv A (joinSlot z Y) β * fderiv ℝ η z (EuclideanSpace.single β 1) +
        η z * divDiv A (joinSlot z Y))) =
      ∫ x in Ω, u x * ((A x 0 0).re * laplacianThree η (timePart x) + W x) := by
    have hA00 : ContinuousOn (fun x => (A x 0 0).re) D :=
      (qReL.contDiff.comp_contDiffOn (hA 0 0)).continuousOn
    rw [← hreg.integral_fiberSet_eq hZ hηU (hI (hmul huc (hadd (hmul hA00 hLcont) hWc)))
      fun x hx => by simp only [hW, hLz _ hx, hηz _ hx, hdηz _ hx, mul_zero, zero_mul, add_zero,
        ContinuousLinearMap.zero_apply, Finset.sum_const_zero]]
    simp only [timePart_joinSlot, hW, add_assoc]
  rw [hIA, hRA] at hEA
  have hRA' : ∫ x in Ω, u x * ((A x 0 0).re * laplacianThree η (timePart x) + W x) =
      (∫ x in Ω, u x * μ x * laplacianThree η (timePart x)) + ∫ x in Ω, u x * W x := by
    rw [← integral_add (hI (hmul (hmul huc hμc) hLcont)) (hI (hmul huc hWc))]
    refine setIntegral_congr_fun hΩm fun x hx => ?_
    have h1 : (A x 0 0).re = μ x := by rw [hA0 x (hΩD x hx), Quaternion.re_coe]
    change u x * ((A x 0 0).re * _ + W x) = u x * μ x * _ + u x * W x
    rw [h1]
    ring
  rw [hRA'] at hEA
  -- the identity for the cofactors
  have hcof : ∀ θ : ℝ, ∫ x in Ω, η (timePart x) * qPair (cofPath B₀ u θ x) (hessQ u x) =
      θ ^ (k + 1) * (∫ x in Ω, u x * a x * laplacianThree η (timePart x)) +
        (1 - θ) * θ ^ k * ∫ x in Ω, u x * b x * laplacianThree η (timePart x) := by
    intro θ
    have hsm : ContDiffOn ℝ ∞ (fun y => B₀ y + θ * u y) D :=
      hsol.smooth_back.add (contDiffOn_const.mul hw.smooth)
    have hHθ := contDiffOn_hessQ hDo hsm
    have hC : ∀ i j, ContDiffOn ℝ ∞ (fun x => cofPath B₀ u θ x i j) D := contDiffOn_mooreCof hHθ
    have hherm : ∀ x ∈ D, (hessQ (fun y => B₀ y + θ * u y) x).IsHermitian := fun x hx =>
      hessQ_isHermitian (hat hsm x hx)
    have hper : PeriodicOn O ℓ D fun y => B₀ y + θ * u y := fun x hx j =>
      ⟨(hw.periodic x hx j).1, by
        change B₀ _ + θ * u _ = B₀ x + θ * u x
        rw [(hsol.periodic_back x hx j).2, (hw.periodic x hx j).2]⟩
    have hCper : PeriodicOn O ℓ D (cofPath B₀ u θ) := fun x hx j =>
      ⟨(hw.periodic x hx j).1, congrArg mooreCof (periodicOn_hessQ_balance hDo hper x hx j).2⟩
    have h1 := HP (κ := 0) hreg hV hP hw hC (fun x hx => mooreCof_isHermitian _ (hherm x hx)) hCper
      (fun x hx h0 => by rw [cofPath_flux hreg hw hsol θ hx h0, abs_zero]) le_rfl η hη hηc hη0 hηU
    rw [mul_zero, zero_mul] at h1
    have h2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
    have hcu : ContinuousOn (fun x => qPair (cofPath B₀ u θ x) (hessQ u x)) D :=
      (contDiffOn_qPair_parts hC hHu).continuousOn
    have h3 : (∫ z, η z * ∫ Y in fiberSet O ℓ r z,
        qPair (cofPath B₀ u θ (joinSlot z Y)) (hessQ u (joinSlot z Y))) =
        ∫ x in Ω, η (timePart x) * qPair (cofPath B₀ u θ x) (hessQ u x) := by
      rw [← hreg.integral_fiberSet_eq hZ hηU (hI (hmul hηcont hcu)) fun x hx => by
        rw [hηz _ hx, zero_mul]]
      simp only [timePart_joinSlot, integral_const_mul]
    rw [← h3, h2]
    have hdiv : ∀ x ∈ D, colDiv (cofPath B₀ u θ) x = 0 := colDiv_mooreCof_hessQ hDo hsm
    have htd0 : ∀ x ∈ D, ∀ β, timeDiv (cofPath B₀ u θ) x β = 0 := fun x hx β => by
      rw [timeDiv, hdiv x hx]
      simp
    have hdd0 : ∀ x ∈ D, divDiv (cofPath B₀ u θ) x = 0 := fun x hx => by
      refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun β _ => ?_
      have h4 : (fun y => (colDiv (cofPath B₀ u θ) y ν * slotUnit β).re) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hDo.mem_nhds hx] with y hy
        rw [hdiv y hy]
        simp
      rw [slotDeriv, h4.fderiv_eq]
      simp
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hI (hmul (hmul huc hac) hLcont)).const_mul _) ((hI (hmul (hmul huc hbc) hLcont)).const_mul _),
      ← hreg.integral_fiberSet_eq hZ hηU (hI (hadd
        (hmul (hcst (θ ^ (k + 1))) (hmul (hmul huc hac) hLcont))
        (hmul (hcst ((1 - θ) * θ ^ k)) (hmul (hmul huc hbc) hLcont)))) fun x hx => by
        simp only [hLz _ hx, mul_zero, add_zero]]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Z
    · have hzU := hηU hz
      refine setIntegral_congr_fun (hreg.measurableSet_fiberSet hzU) fun Y hY => ?_
      have hx : joinSlot z Y ∈ regionBody U r :=
        ⟨by rw [timePart_joinSlot]; exact hzU, hY.2.le⟩
      have hxD := hreg.subset hx
      have h5 : (cofPath B₀ u θ (joinSlot z Y) 0 0).re =
          θ ^ (k + 1) * a (joinSlot z Y) + (1 - θ) * θ ^ k * b (joinSlot z Y) := by
        rw [cofPath, mooreCof_zero_zero (hherm _ hxD), Quaternion.re_coe]
        exact det_path hreg hw hsol θ hx
      simp only [htd0 _ hxD, hdd0 _ hxD, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, h5,
        timePart_joinSlot]
      ring
    · simp only [hLz z hz, hηz z hz, hdηz z hz, ContinuousLinearMap.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, integral_zero, timePart_joinSlot]
  -- integration over the path
  have hdetint : ∫ x in Ω, η (timePart x) * mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x) =
      ∫ x in Ω, u x * (c₁ * a x + c₂ * b x) * laplacianThree η (timePart x) := by
    have hJ : ContinuousOn (Function.uncurry fun (θ : ℝ) (x : Slot (k + 2)) =>
        η (timePart x) * qPair (cofPath B₀ u θ x) (hessQ u x)) (univ ×ˢ D) := by
      have h1 : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × Slot (k + 2) =>
          (hessQ B₀ p.2 + p.1 • hessQ u p.2) i j) (univ ×ˢ D) := fun i j =>
        ((hHB i j).comp contDiffOn_snd fun p hp => hp.2).add
          (contDiffOn_fst.smul ((hHu i j).comp contDiffOn_snd fun p hp => hp.2))
      have h2 := contDiffOn_qPair_parts (contDiffOn_mooreCof h1)
        (B := fun p : ℝ × Slot (k + 2) => hessQ u p.2)
        fun i j => (hHu i j).comp contDiffOn_snd fun p hp => hp.2
      refine ((hηcont.comp continuousOn_snd fun p hp => hp.2).mul h2.continuousOn).congr ?_
      rintro ⟨θ, x⟩ ⟨-, hx⟩
      change η (timePart x) * qPair (cofPath B₀ u θ x) (hessQ u x) = _
      rw [cofPath, hessQ_add_smul_balance (hat hsol.smooth_back x hx) (hat hw.smooth x hx)]
      rfl
    have hint : Integrable (Function.uncurry fun (θ : ℝ) (x : Slot (k + 2)) =>
        η (timePart x) * qPair (cofPath B₀ u θ x) (hessQ u x))
        ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict Ω)) := by
      rw [Measure.prod_restrict]
      refine IntegrableOn.mono_set (t := Icc (0 : ℝ) 1 ×ˢ regionK Z O ℓ r) ?_ ?_
      · exact (hJ.mono (prod_mono (subset_univ _) ((regionK_subset_body hηU).trans
          hreg.subset))).integrableOn_compact (isCompact_Icc.prod (hreg.isCompact_regionK hZ hηU))
      · refine prod_mono ?_ regionCell_subset
        rw [uIoc_of_le zero_le_one]
        exact Ioc_subset_Icc_self
    have h3 := intervalIntegral_integral_swap hint
    simp only [hcof, hpoly] at h3
    have h4 : ∀ x ∈ Ω, ∫ θ in (0 : ℝ)..1, η (timePart x) * qPair (cofPath B₀ u θ x) (hessQ u x) =
        η (timePart x) * mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x) := by
      intro x hx
      have hxD := hΩD x hx
      have hxb := hΩb x hx
      have hHBh := hessQ_isHermitian (hat hsol.smooth_back x hxD)
      have hHuh := hessQ_isHermitian (hat hw.smooth x hxD)
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have h5 : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => mooreDet (k + 2) (hessQ B₀ x + s • hessQ u x))
          (qPair (cofPath B₀ u θ x) (hessQ u x)) θ := by
        intro θ
        rw [cofPath, hessQ_add_smul_balance (hat hsol.smooth_back x hxD) (hat hw.smooth x hxD)]
        exact hasDerivAt_mooreDet_add_smul hHBh hHuh θ
      have h6 : Continuous fun θ : ℝ => qPair (cofPath B₀ u θ x) (hessQ u x) := by
        have h7 : ∀ i j, ContDiffOn ℝ ∞ (fun θ : ℝ => (hessQ B₀ x + θ • hessQ u x) i j) univ :=
          fun i j => contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
        have h8 := contDiffOn_qPair_parts (contDiffOn_mooreCof h7) (B := fun _ : ℝ => hessQ u x)
          fun i j => contDiffOn_const
        refine (continuousOn_univ.1 h8.continuousOn).congr fun θ => ?_
        rw [cofPath, hessQ_add_smul_balance (hat hsol.smooth_back x hxD) (hat hw.smooth x hxD)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h5 θ)
        (h6.intervalIntegrable _ _), one_smul, zero_smul, add_zero,
        mooreDet_eq_zero_of_mulVec hHBh (hsol.null_ne x hxb) (hsol.null_back x hxb), sub_zero,
        hessQ_add (hat hsol.smooth_back x hxD) (hat hw.smooth x hxD)]
    rw [← setIntegral_congr_fun hΩm h4, ← h3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI (hmul (hmul huc hac) hLcont)).const_mul _)
        ((hI (hmul (hmul huc hbc) hLcont)).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change c₁ * (u x * a x * _) + c₂ * (u x * b x * _) = _
    ring
  -- the pointwise inequality
  have hpoint : (∫ x in Ω, lam⁻¹ * (η (timePart x) *
      mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x))) ≤
      ∫ x in Ω, η (timePart x) * qPair (A x) (hessQ u x) := by
    refine setIntegral_mono_on (hI (hmul (hcst lam⁻¹) (hmul hηcont hdetM)))
      (hI (hmul hηcont hAu)) hΩm fun x hx => ?_
    have hxD := hΩD x hx
    have hxb := hΩb x hx
    have h1 := qPair_ge_schur (M := hessQ (fun y => B₀ y + u y) x) (hApos x hxD) (hA0 x hxD)
      (hessQ_isHermitian (hat hψ x hxD)) (hsol.posDef x hxb) hsol.lam_pos (hsol.det_eq x hxb)
    have h2 : qPair (A x) (hessQ (fun y => B₀ y + u y) x) = qPair (A x) (hessQ u x) := by
      rw [hessQ_add (hat hsol.smooth_back x hxD) (hat hw.smooth x hxD), qPair_add_right_parts,
        hAB x hxb, zero_add]
    rw [h2] at h1
    calc lam⁻¹ * (η (timePart x) * mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x))
        = η (timePart x) * (lam⁻¹ * mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hη0 _)
  -- the divergence terms
  have hlast : (∫ x in Ω, u x * W x) ≤ ∫ z, ∫ Y in fiberSet O ℓ r z, -u (joinSlot z Y) *
      (2 * ∑ β, |timeDiv A (joinSlot z Y) β| * ‖fderiv ℝ η z‖ +
        η z * |divDiv A (joinSlot z Y)|) := by
    have hG : ContinuousOn (fun x => -u x * (2 * ∑ β, |timeDiv A x β| * ‖fderiv ℝ η (timePart x)‖ +
        η (timePart x) * |divDiv A x|)) D :=
      huc.neg.mul ((continuousOn_const.mul (continuousOn_finset_sum _ fun β _ =>
        (htd β).abs.mul hdn)).add (hηcont.mul hdd.abs))
    have h1 := hreg.integral_fiberSet_eq hZ hηU (hI hG) fun x hx => by
      simp only [hηz _ hx, hdηz _ hx, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [timePart_joinSlot] at h1
    rw [h1]
    refine setIntegral_mono_on (hI (hmul huc hWc)) (hI hG) hΩm fun x hx => ?_
    have hu0 := hw.nonpos x (hΩb x hx)
    have hη0' := hη0 (timePart x)
    have h2 : |W x| ≤ 2 * ∑ β, |timeDiv A x β| * ‖fderiv ℝ η (timePart x)‖ +
        η (timePart x) * |divDiv A x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_two]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun β _ => ?_)) zero_le_two
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h3 := (fderiv ℝ η (timePart x)).le_opNorm (EuclideanSpace.single β 1)
        have h9 : ‖(EuclideanSpace.single β 1 : Space 3)‖ = 1 := by simp
        rwa [h9, mul_one, Real.norm_eq_abs] at h3
      · rw [abs_mul, abs_of_nonneg hη0']
    have h4 : u x * W x ≤ -u x * |W x| := by
      have h5 := neg_abs_le (W x)
      nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  -- conclusion
  have hsplit : ∫ x in Ω, (-u x * μ x + lam⁻¹ * (u x * (c₁ * a x + c₂ * b x))) *
      laplacianThree η (timePart x) = -(∫ x in Ω, u x * μ x * laplacianThree η (timePart x)) +
        ∫ x in Ω, lam⁻¹ * (η (timePart x) *
          mooreDet (k + 2) (hessQ (fun y => B₀ y + u y) x)) := by
    rw [integral_const_mul, hdetint, ← integral_const_mul, ← integral_neg, ← integral_add
      (hI (hneg (hmul (hmul huc hμc) hLcont))) (hI (hmul (hcst lam⁻¹) (hmul (hmul huc
        (hadd (hmul (hcst c₁) hac) (hmul (hcst c₂) hbc))) hLcont)))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (-u x * μ x + lam⁻¹ * (u x * (c₁ * a x + c₂ * b x))) * _ =
      -(u x * μ x * _) + lam⁻¹ * (u x * (c₁ * a x + c₂ * b x) * _)
    ring
  rw [hF, hsplit]
  have h6 := (abs_le.1 hEA).2
  linarith

end ReverseSquareKnapp
