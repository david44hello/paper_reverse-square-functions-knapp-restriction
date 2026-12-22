-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Wall
public import ReverseSquareKnapp.Energy.Parts.Deriv

/-! # The cutoff at the wall and the Hessian of the truncated function -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff Quaternion

/-- A smooth cutoff that is `0` on `[-1, ∞)` and `1` on `(-∞, -2]`. -/
lemma exists_wallCutoff : ∃ (χ : ℝ → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ χ ∧
    (∀ t, -1 ≤ t → χ t = 0) ∧ (∀ t, t ≤ -2 → χ t = 1) ∧ (∀ t, |χ t| ≤ 1) ∧
    (∀ t, |deriv χ t| ≤ c) ∧ (∀ t, |deriv (deriv χ) t| ≤ c) ∧
    ∀ t, t < -2 → deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (-1 - t) with hχ
  have hsm : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h0 : ∀ t, -1 ≤ t → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ t, t ≤ -2 → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hsm).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.1 hd).2
  have hloc : ∀ {f : ℝ → ℝ} {t a : ℝ}, f =ᶠ[𝓝 t] (fun _ => a) →
      deriv f t = 0 ∧ deriv (deriv f) t = 0 := by
    intro f t a h
    have h2 : deriv f =ᶠ[𝓝 t] fun _ => 0 := by
      have := h.deriv
      simpa using this
    exact ⟨h2.self_of_nhds, by rw [h2.deriv_eq]; simp⟩
  have hleft : ∀ t, t < -2 → deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := fun t ht =>
    hloc (a := 1) (by filter_upwards [Iio_mem_nhds ht] with s hs using h1 s (le_of_lt hs))
  have hright : ∀ t, -1 < t → deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := fun t ht =>
    hloc (a := 0) (by filter_upwards [Ioi_mem_nhds ht] with s hs using h0 s (le_of_lt hs))
  obtain ⟨c₁, hc₁⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := -1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨c₂, hc₂⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := -1)).exists_bound_of_continuousOn
    hdd.continuous.continuousOn
  have hbd : ∀ t, |deriv χ t| ≤ |c₁| + |c₂| + 1 ∧ |deriv (deriv χ) t| ≤ |c₁| + |c₂| + 1 := by
    intro t
    have hp : 0 ≤ |c₁| + |c₂| + 1 := by positivity
    by_cases ht : t ∈ Icc (-2 : ℝ) (-1)
    · have e1 := hc₁ t ht
      have e2 := hc₂ t ht
      rw [Real.norm_eq_abs] at e1 e2
      constructor <;>
        linarith [le_abs_self c₁, le_abs_self c₂, abs_nonneg c₁, abs_nonneg c₂]
    · have h2 : deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := by
        rcases lt_or_ge t (-2) with h | h
        · exact hleft t h
        · exact hright t (not_le.1 fun h' => ht ⟨h, h'⟩)
      rw [h2.1, h2.2, abs_zero]
      exact ⟨hp, hp⟩
  refine ⟨χ, |c₁| + |c₂| + 1, by positivity, hsm, h0, h1, fun t => ?_, fun t => (hbd t).1,
    fun t => (hbd t).2, hleft⟩
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma deriv_scaled_parts (χ : ℝ → ℝ) (a : ℝ) :
    deriv (fun t => χ (a * t)) = fun t => a * deriv χ (a * t) := by
  funext t
  rw [deriv_comp_mul_left, smul_eq_mul]

lemma deriv_deriv_scaled_parts (χ : ℝ → ℝ) (a t : ℝ) :
    deriv (deriv fun t => χ (a * t)) t = a ^ 2 * deriv (deriv χ) (a * t) := by
  rw [deriv_scaled_parts, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  ring

variable {m : ℕ}

lemma qPair_add_right_parts (A B C : QMat m) : qPair A (B + C) = qPair A B + qPair A C := by
  rw [qPair, mul_add, trace_add, Quaternion.re_add]; rfl

lemma qPair_smul_right_parts (A B : QMat m) (t : ℝ) : qPair A (t • B) = t * qPair A B := by
  rw [qPair, mul_smul_comm, trace_smul, Quaternion.re_smul]; rfl

lemma gradQ_comp_parts {φ : ℝ → ℝ} {u : Slot m → ℝ} {x : Slot m} (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) : gradQ (fun y => φ (u y)) x = deriv φ (u x) • gradQ u x := by
  funext μ
  have h : HasFDerivAt (fun y => φ (u y)) (deriv φ (u x) • fderiv ℝ u x) x :=
    hφ.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt
  simp only [gradQ, slotDeriv, h.fderiv, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rfl

/-- The symmetrized pairing of two columns. -/
noncomputable def crossPair_parts (A : QMat m) (v w : Fin m → ℍ[ℝ]) : ℝ :=
  qPair A (vecMulVec v (star w)) + qPair A (vecMulVec w (star v))

/-- The Hessian of the truncated function, tested against a matrix. -/
lemma qPair_hessQ_cutoff (A : QMat m) {φ : ℝ → ℝ} {r u : Slot m → ℝ} {x : Slot m}
    (hφ : ContDiff ℝ ∞ φ) (hr : ContDiffAt ℝ 2 r x) (hu : ContDiffAt ℝ 2 u x) :
    qPair A (hessQ (fun y => φ (r y) * u y) x) = φ (r x) * qPair A (hessQ u x) +
      (u x * (deriv φ (r x) * qPair A (hessQ r x)) +
        u x * (deriv (deriv φ) (r x) * qForm A (gradQ r x)) +
        deriv φ (r x) * crossPair_parts A (gradQ r x) (gradQ u x)) := by
  have hφ2 : ContDiffAt ℝ 2 φ (r x) := (hφ.of_le (by simp)).contDiffAt
  rw [hessQ_mul (u := fun y => φ (r y)) (hφ2.comp x hr) hu, hessQ_comp hφ2 hr,
    gradQ_comp_parts (hφ2.differentiableAt (by simp)) (hr.differentiableAt (by simp))]
  have h1 : star (deriv φ (r x) • gradQ r x) = deriv φ (r x) • star (gradQ r x) := by
    funext i; simp
  rw [h1, smul_vecMulVec, vecMulVec_smul]
  simp only [qPair_add_right_parts, qPair_smul_right_parts, qPair_qOuter, crossPair_parts]
  ring

lemma crossPair_smul_parts (A : QMat m) (v : Fin m → ℍ[ℝ]) (c : ℝ) :
    crossPair_parts A v (c • v) = 2 * c * qForm A v := by
  have h1 : star (c • v) = c • star v := by funext i; simp
  rw [crossPair_parts, h1, smul_vecMulVec, vecMulVec_smul, qPair_smul_right_parts]
  change c * qPair A (qOuter v) + c * qPair A (qOuter v) = _
  rw [qPair_qOuter]
  ring

lemma contDiffOn_qPair_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    {A B : E → QMat m} (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D)
    (hB : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => B x μ ν) D) :
    ContDiffOn ℝ ∞ (fun x => qPair (A x) (B x)) D := by
  simp only [qPair_eq_sum]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    qReL.contDiff.comp_contDiffOn ((hA i j).mul (hB j i))

lemma contDiffOn_vecMulVec_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    {v w : E → Fin m → ℍ[ℝ]} (hv : ∀ μ, ContDiffOn ℝ ∞ (fun x => v x μ) D)
    (hw : ∀ μ, ContDiffOn ℝ ∞ (fun x => w x μ) D) (μ ν : Fin m) :
    ContDiffOn ℝ ∞ (fun x => vecMulVec (v x) (star (w x)) μ ν) D :=
  (hv μ).mul (qStarL.contDiff.comp_contDiffOn (hw ν))

lemma contDiffOn_crossPair_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    {A : E → QMat m} {v w : E → Fin m → ℍ[ℝ]} (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D)
    (hv : ∀ μ, ContDiffOn ℝ ∞ (fun x => v x μ) D) (hw : ∀ μ, ContDiffOn ℝ ∞ (fun x => w x μ) D) :
    ContDiffOn ℝ ∞ (fun x => crossPair_parts (A x) (v x) (w x)) D :=
  (contDiffOn_qPair_parts hA (contDiffOn_vecMulVec_parts hv hw)).add
    (contDiffOn_qPair_parts hA (contDiffOn_vecMulVec_parts hw hv))

lemma contDiffOn_qForm_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    {A : E → QMat m} {v : E → Fin m → ℍ[ℝ]} (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D)
    (hv : ∀ μ, ContDiffOn ℝ ∞ (fun x => v x μ) D) :
    ContDiffOn ℝ ∞ (fun x => qForm (A x) (v x)) D := by
  simp only [← qPair_qOuter]
  exact contDiffOn_qPair_parts hA (contDiffOn_vecMulVec_parts hv hv)

/-- A continuous function that is at most `κ` on the wall is at most `κ + δ` near the wall. -/
lemma exists_layer_bound_parts {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} (hK : IsCompact K)
    {r h : X → ℝ} (hr : ContinuousOn r K) (hh : ContinuousOn h K) (hrK : ∀ x ∈ K, r x ≤ 0) {κ δ : ℝ}
    (hw : ∀ x ∈ K, r x = 0 → |h x| ≤ κ) (hδ : 0 < δ) :
    ∃ t > 0, ∀ x ∈ K, -t ≤ r x → |h x| ≤ κ + δ := by
  have hcl : IsClosed (K ∩ (fun x => |h x|) ⁻¹' Ici (κ + δ)) :=
    hh.abs.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hK' : IsCompact (K ∩ (fun x => |h x|) ⁻¹' Ici (κ + δ)) :=
    hK.of_isClosed_subset hcl inter_subset_left
  rcases (K ∩ (fun x => |h x|) ⁻¹' Ici (κ + δ)).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hcon
    have : x ∈ K ∩ (fun x => |h x|) ⁻¹' Ici (κ + δ) := ⟨hx, (not_le.1 hcon).le⟩
    rw [he] at this
    exact this
  · obtain ⟨x₀, hx₀, hmax⟩ := hK'.exists_isMaxOn hne (hr.mono inter_subset_left)
    have hneg : r x₀ < 0 := by
      refine lt_of_le_of_ne (hrK x₀ hx₀.1) fun h0 => ?_
      have h1 := hw x₀ hx₀.1 h0
      have h2 : κ + δ ≤ |h x₀| := hx₀.2
      linarith
    refine ⟨-r x₀ / 2, by linarith, fun x hx hxt => ?_⟩
    by_contra hcon
    have h1 : r x ≤ r x₀ := hmax (show x ∈ K ∩ (fun x => |h x|) ⁻¹' Ici (κ + δ) from
      ⟨hx, (not_le.1 hcon).le⟩)
    linarith

end ReverseSquareKnapp
