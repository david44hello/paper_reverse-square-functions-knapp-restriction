-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.MooreMore

/-! # Cutoffs along the level sets of a tangent function -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {m : ℕ}

/-- The real part of a two-sided quaternionic multiple, as a continuous linear functional. -/
noncomputable def reMulCLM_cutoff (p q : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (p * a * q).re
      map_add' := fun a b => by rw [mul_add, add_mul, Quaternion.re_add]
      map_smul' := fun c a => by
        rw [mul_smul_comm, smul_mul_assoc, Quaternion.re_smul, RingHom.id_apply] }

lemma reMulCLM_apply_cutoff (p q a : ℍ[ℝ]) : reMulCLM_cutoff p q a = (p * a * q).re := rfl

lemma gradQ_comp_cutoff {φ : ℝ → ℝ} {v : Slot m → ℝ} {x : Slot m} (hφ : DifferentiableAt ℝ φ (v x))
    (hv : DifferentiableAt ℝ v x) :
    gradQ (fun y => φ (v y)) x = deriv φ (v x) • gradQ v x := by
  ext1 μ
  simp only [gradQ, slotDeriv_comp_slots hφ hv, Pi.smul_apply, Finset.smul_sum, smul_smul]

/-- The real tensor applied to a real gradient. -/
lemma sum_re_mul_slotDeriv_cutoff (M : QMat m) (g : Slot m → ℝ) (x : Slot m) (μ : Fin m)
    (α : Fin 3) :
    ∑ ν, ∑ β, (star (slotUnit α) * M μ ν * slotUnit β).re * slotDeriv ν β g x =
      (star (slotUnit α) * (M *ᵥ gradQ g x) μ).re := by
  simp only [Matrix.mulVec, dotProduct, gradQ, Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun β _ => ?_
  rw [mul_smul_comm, mul_smul_comm, Quaternion.re_smul, smul_eq_mul, mul_comm, mul_assoc]

/-- The column divergence of a scalar multiple. -/
lemma colDiv_smul_cutoff {A : Slot m → QMat m} {g : Slot m → ℝ} {x : Slot m}
    (hA : ∀ μ ν, DifferentiableAt ℝ (fun y => A y μ ν) x) (hg : DifferentiableAt ℝ g x)
    (ν : Fin m) :
    colDiv (fun y => g y • A y) x ν =
      g x • colDiv A x ν + ∑ μ, star (gradQ g x μ) * A x μ ν := by
  simp only [colDiv, gradQ, star_sum, Quaternion.star_smul, Finset.smul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  have h : slotDeriv μ α (fun y => (g y • A y) μ ν) x =
      g x • slotDeriv μ α (fun y => A y μ ν) x + slotDeriv μ α g x • A x μ ν :=
    slotDeriv_smul_slots hg (hA μ ν) μ α
  rw [h, mul_add, mul_smul_comm, mul_smul_comm, smul_mul_assoc]

lemma colDiv_smul_of_tangent_cutoff {A : Slot m → QMat m} {g : Slot m → ℝ} {x : Slot m}
    (hA : ∀ μ ν, DifferentiableAt ℝ (fun y => A y μ ν) x) (hg : DifferentiableAt ℝ g x)
    (hAh : (A x).IsHermitian) (h0 : A x *ᵥ gradQ g x = 0) (ν : Fin m) :
    colDiv (fun y => g y • A y) x ν = g x • colDiv A x ν := by
  rw [colDiv_smul_cutoff hA hg]
  have h : ∑ μ, star (gradQ g x μ) * A x μ ν = star ((A x *ᵥ gradQ g x) ν) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, hAh.apply]
  rw [h, h0]
  simp

lemma sum_slot_comm_cutoff (f : Fin m → Fin 3 → Fin m → Fin 3 → ℝ) :
    ∑ ν, ∑ β, ∑ μ, ∑ α, f μ α ν β = ∑ μ, ∑ α, ∑ ν, ∑ β, f μ α ν β := by
  have h : ∑ q : Fin m × Fin 3, ∑ p : Fin m × Fin 3, f p.1 p.2 q.1 q.2 =
      ∑ p : Fin m × Fin 3, ∑ q : Fin m × Fin 3, f p.1 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- The divergence of the real tensor contracted with a gradient, when the tensor annihilates the
gradient and the Hessian. -/
lemma sum_colDiv_mul_slotDeriv_cutoff {A : Slot m → QMat m} {g : Slot m → ℝ} {x : Slot m}
    (hA : ∀ μ ν, DifferentiableAt ℝ (fun y => A y μ ν) x) (hg : ContDiffAt ℝ 2 g x)
    (h0 : ∀ᶠ y in 𝓝 x, A y *ᵥ gradQ g y = 0) (hh : qPair (A x) (hessQ g x) = 0) :
    ∑ ν, ∑ β, slotDeriv ν β g x * (colDiv A x ν * slotUnit β).re = 0 := by
  have hT : ∀ μ α ν β, DifferentiableAt ℝ
      (fun y => (star (slotUnit α) * A y μ ν * slotUnit β).re) x := fun μ α ν β =>
    (reMulCLM_cutoff (star (slotUnit α)) (slotUnit β)).differentiableAt.comp x (hA μ ν)
  have hT' : ∀ μ α ν β, slotDeriv μ α (fun y => (star (slotUnit α) * A y μ ν * slotUnit β).re) x =
      (star (slotUnit α) * slotDeriv μ α (fun y => A y μ ν) x * slotUnit β).re :=
    fun μ α ν β =>
      slotDeriv_clm_slots (reMulCLM_cutoff (star (slotUnit α)) (slotUnit β)) (hA μ ν) μ α
  have key : ∀ μ α, ∑ ν, ∑ β,
      ((star (slotUnit α) * A x μ ν * slotUnit β).re * slotDeriv ν β (slotDeriv μ α g) x +
        (star (slotUnit α) * slotDeriv μ α (fun y => A y μ ν) x * slotUnit β).re *
          slotDeriv ν β g x) = 0 := by
    intro μ α
    have h1 : (fun y => ∑ ν, ∑ β, (star (slotUnit α) * A y μ ν * slotUnit β).re *
        slotDeriv ν β g y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h0] with y hy
      rw [sum_re_mul_slotDeriv_cutoff, hy]
      simp
    have h2 := slotDeriv_congr_slots h1 μ α
    have h3 : ∀ ν β, DifferentiableAt ℝ (fun y => (star (slotUnit α) * A y μ ν * slotUnit β).re *
        slotDeriv ν β g y) x := fun ν β =>
      (hT μ α ν β).mul (differentiableAt_slotDeriv_slots hg ν β)
    rw [slotDeriv_const_slots,
      slotDeriv_sum_slots _ fun ν _ => DifferentiableAt.fun_sum fun β _ => h3 ν β] at h2
    refine Eq.trans ?_ h2
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [slotDeriv_sum_slots _ fun β _ => h3 ν β]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [slotDeriv_mul_slots (hT μ α ν β) (differentiableAt_slotDeriv_slots hg ν β), hT',
      slotDeriv_comm_slots hg]
  have h4 : ∑ μ, ∑ α, ∑ ν, ∑ β,
      (star (slotUnit α) * A x μ ν * slotUnit β).re * slotDeriv ν β (slotDeriv μ α g) x = 0 := by
    refine Eq.trans ?_ ((qPair_hessQ (A x) g x).symm.trans hh)
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  have h5 : ∑ μ, ∑ α, ∑ ν, ∑ β,
      (star (slotUnit α) * slotDeriv μ α (fun y => A y μ ν) x * slotUnit β).re *
        slotDeriv ν β g x = 0 := by
    have h6 := Finset.sum_eq_zero fun μ (_ : μ ∈ Finset.univ) =>
      Finset.sum_eq_zero fun α (_ : α ∈ Finset.univ) => key μ α
    simp only [Finset.sum_add_distrib] at h6
    rwa [h4, zero_add] at h6
  refine Eq.trans ?_ h5
  rw [← sum_slot_comm_cutoff]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [colDiv, Finset.sum_mul, re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => mul_comm _ _

/-- Exact tangency: a cutoff `φ(v)` whose level sets contain the image of a Hermitian field `A`
factors out of both divergences. -/
theorem div_cutoff {A : Slot m → QMat m} {φ : ℝ → ℝ} {v : Slot m → ℝ} {D : Set (Slot m)}
    (hD : IsOpen D) (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D)
    (hAh : ∀ x ∈ D, (A x).IsHermitian) (hφ : ContDiff ℝ ∞ φ) (hv : ContDiffOn ℝ ∞ v D)
    (hg : ∀ x ∈ D, A x *ᵥ gradQ v x = 0) (hh : ∀ x ∈ D, qPair (A x) (hessQ v x) = 0) :
    ∀ x ∈ D, colDiv (fun y => φ (v y) • A y) x = (fun ν => φ (v x) • colDiv A x ν) ∧
      divDiv (fun y => φ (v y) • A y) x = φ (v x) * divDiv A x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hv2 : ∀ x ∈ D, ContDiffAt ℝ 2 v x := fun x hx =>
    (hv.contDiffAt (hD.mem_nhds hx)).of_le (by simp)
  have hgd : ∀ x ∈ D, ContDiffAt ℝ 2 (fun y => φ (v y)) x := fun x hx =>
    hφ2.contDiffAt.comp x (hv2 x hx)
  have hAd : ∀ x ∈ D, ∀ μ ν, DifferentiableAt ℝ (fun y => A y μ ν) x := fun x hx μ ν =>
    ((hA μ ν).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
  have hφd : ∀ t, DifferentiableAt ℝ φ t := fun t => hφ2.contDiffAt.differentiableAt (by simp)
  have hgrad : ∀ x ∈ D, A x *ᵥ gradQ (fun y => φ (v y)) x = 0 := fun x hx => by
    rw [gradQ_comp_cutoff (hφd _) ((hv2 x hx).differentiableAt (by simp)), Matrix.mulVec_smul,
      hg x hx,
      smul_zero]
  have hhess : ∀ x ∈ D, qPair (A x) (hessQ (fun y => φ (v y)) x) = 0 := fun x hx => by
    have h1 : qPair (A x) (qOuter (gradQ v x)) = 0 := by
      rw [qPair_qOuter, qForm, hg x hx]
      simp
    rw [qPair] at h1
    have h2 := hh x hx
    rw [qPair] at h2
    rw [hessQ_comp hφ2.contDiffAt (hv2 x hx), qPair, mul_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Quaternion.re_add,
      Quaternion.re_smul, Quaternion.re_smul, h1, h2]
    simp
  have hcol : ∀ x ∈ D, ∀ ν, colDiv (fun y => φ (v y) • A y) x ν = φ (v x) • colDiv A x ν :=
    fun x hx ν => colDiv_smul_of_tangent_cutoff (hAd x hx) ((hgd x hx).differentiableAt (by simp))
      (hAh x hx) (hgrad x hx) ν
  intro x hx
  refine ⟨funext (hcol x hx), ?_⟩
  have hcd : ∀ ν β, DifferentiableAt ℝ (fun y => (colDiv A y ν * slotUnit β).re) x := by
    intro ν β
    have h1 : DifferentiableAt ℝ (fun y => colDiv A y ν) x := by
      refine DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun α _ => ?_
      exact (differentiableAt_const _).mul (differentiableAt_slotDeriv_slots
        (((hA μ ν).contDiffAt (hD.mem_nhds hx)).of_le (by simp)) μ α)
    have h2 := (reMulCLM_cutoff 1 (slotUnit β)).differentiableAt.comp x h1
    simpa [Function.comp_def, reMulCLM_apply_cutoff] using h2
  have h1 : ∀ ν β, slotDeriv ν β
      (fun y => (colDiv (fun y => φ (v y) • A y) y ν * slotUnit β).re) x =
        φ (v x) * slotDeriv ν β (fun y => (colDiv A y ν * slotUnit β).re) x +
          slotDeriv ν β (fun y => φ (v y)) x * (colDiv A x ν * slotUnit β).re := by
    intro ν β
    have h2 : (fun y => (colDiv (fun y => φ (v y) • A y) y ν * slotUnit β).re) =ᶠ[𝓝 x]
        fun y => φ (v y) * (colDiv A y ν * slotUnit β).re := by
      filter_upwards [hD.mem_nhds hx] with y hy
      rw [hcol y hy, smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]
    rw [slotDeriv_congr_slots h2, slotDeriv_mul_slots ((hgd x hx).differentiableAt (by simp))
      (hcd ν β)]
  have h3 := sum_colDiv_mul_slotDeriv_cutoff (hAd x hx) (hgd x hx)
    (Filter.mem_of_superset (hD.mem_nhds hx) hgrad) (hhess x hx)
  simp only [divDiv, h1, Finset.sum_add_distrib, h3, add_zero, Finset.mul_sum]

end ReverseSquareKnapp
