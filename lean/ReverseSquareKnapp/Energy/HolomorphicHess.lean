-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots

/-! # The Hessian of the squared modulus of a holomorphic function -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {m : ℕ}

/-- The auxiliary coordinates as a real linear map. -/
noncomputable def auxPartL_holo (m : ℕ) : Slot m →L[ℝ] (Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := auxPart
      map_add' := fun Y Y' => by
        ext1 i
        apply Complex.ext <;> simp [auxPart]
      map_smul' := fun c Y => by
        ext1 i
        apply Complex.ext <;> simp [auxPart] }

lemma auxPartL_apply_holo (Y : Slot m) : auxPartL_holo m Y = auxPart Y := rfl

/-- The complex directions of the three slots. -/
noncomputable def auxUnit_holo : Fin 3 → ℂ := ![0, 1, I]

lemma auxPartL_single_holo (μ : Fin m) (α : Fin 3) :
    auxPartL_holo m (EuclideanSpace.single (μ, α) 1) = auxUnit_holo α • Pi.single μ (1 : ℂ) := by
  ext1 i
  rcases eq_or_ne i μ with rfl | h
  · fin_cases α <;> apply Complex.ext <;> simp [auxPartL_apply_holo, auxPart, auxUnit_holo]
  · fin_cases α <;> apply Complex.ext <;> simp [auxPartL_apply_holo, auxPart, auxUnit_holo, h]

lemma hasFDerivAt_comp_auxPart_holo {H : (Fin m → ℂ) → ℂ} {x : Slot m}
    (hH : DifferentiableAt ℂ H (auxPart x)) :
    HasFDerivAt (fun y => H (auxPart y))
      (((fderiv ℂ H (auxPart x)).restrictScalars ℝ).comp (auxPartL_holo m)) x :=
  (hH.hasFDerivAt.restrictScalars ℝ).comp x (auxPartL_holo m).hasFDerivAt

lemma slotDeriv_comp_auxPart_holo {H : (Fin m → ℂ) → ℂ} {x : Slot m}
    (hH : DifferentiableAt ℂ H (auxPart x)) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => H (auxPart y)) x = auxUnit_holo α * cderiv H (auxPart x) μ := by
  rw [slotDeriv, (hasFDerivAt_comp_auxPart_holo hH).fderiv, ContinuousLinearMap.comp_apply,
    auxPartL_single_holo, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  rfl

/-- The product rule for the real part of `conj f * g`. -/
lemma slotDeriv_re_conj_mul_holo {f g : Slot m → ℂ} {x : Slot m} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => (star (f y) * g y).re) x =
      (star (slotDeriv μ α f x) * g x + star (f x) * slotDeriv μ α g x).re := by
  have h : (fun y => (star (f y) * g y).re) =
      fun y => reCLM (f y) * reCLM (g y) + imCLM (f y) * imCLM (g y) := by
    funext y
    simp
  have fr : DifferentiableAt ℝ (fun y => reCLM (f y)) x := reCLM.differentiableAt.comp x hf
  have fi : DifferentiableAt ℝ (fun y => imCLM (f y)) x := imCLM.differentiableAt.comp x hf
  have gr : DifferentiableAt ℝ (fun y => reCLM (g y)) x := reCLM.differentiableAt.comp x hg
  have gi : DifferentiableAt ℝ (fun y => imCLM (g y)) x := imCLM.differentiableAt.comp x hg
  rw [h, slotDeriv_add_slots (fr.fun_mul gr) (fi.fun_mul gi), slotDeriv_mul_slots fr gr,
    slotDeriv_mul_slots fi gi,
    slotDeriv_clm_slots _ hf, slotDeriv_clm_slots _ hf,
    slotDeriv_clm_slots _ hg, slotDeriv_clm_slots _ hg]
  simp
  ring

lemma norm_sq_eq_re_star_mul_holo (w : ℂ) : ‖w‖ ^ 2 = (star w * w).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp

lemma slotDeriv_norm_sq_comp_auxPart_holo {G : (Fin m → ℂ) → ℂ} {x : Slot m}
    (hG : DifferentiableAt ℂ G (auxPart x)) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => ‖G (auxPart y)‖ ^ 2) x =
      2 * (star (G (auxPart x)) * (auxUnit_holo α * cderiv G (auxPart x) μ)).re := by
  have hd := (hasFDerivAt_comp_auxPart_holo hG).differentiableAt
  simp only [norm_sq_eq_re_star_mul_holo]
  rw [slotDeriv_re_conj_mul_holo hd hd, slotDeriv_comp_auxPart_holo hG]
  generalize auxUnit_holo α * cderiv G (auxPart x) μ = p
  simp
  ring

lemma slotDeriv_slotDeriv_norm_sq_comp_auxPart_holo {G : (Fin m → ℂ) → ℂ} {x : Slot m}
    (hG : ContDiffAt ℂ 2 G (auxPart x)) (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β fun y => ‖G (auxPart y)‖ ^ 2) x =
      2 * (star (auxUnit_holo α * cderiv G (auxPart x) μ) *
        (auxUnit_holo β * cderiv G (auxPart x) ν) +
        star (G (auxPart x)) * (auxUnit_holo β *
          (auxUnit_holo α * cderiv (fun w => cderiv G w ν) (auxPart x) μ))).re := by
  have h1 : ∀ᶠ w in 𝓝 (auxPart x), DifferentiableAt ℂ G w :=
    (hG.eventually (by simp)).mono fun _ hw => hw.differentiableAt (by norm_num)
  have h2 : slotDeriv ν β (fun y => ‖G (auxPart y)‖ ^ 2) =ᶠ[𝓝 x]
      fun y => (star (G (auxPart y)) * ((2 * auxUnit_holo β) * cderiv G (auxPart y) ν)).re := by
    filter_upwards [(auxPartL_holo m).continuous.continuousAt.eventually h1] with y hy
    rw [slotDeriv_norm_sq_comp_auxPart_holo hy, mul_assoc 2, mul_left_comm _ (2 : ℂ)]
    simp
  have h3 : DifferentiableAt ℂ (fun w => cderiv G w ν) (auxPart x) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have h4 : DifferentiableAt ℂ (fun w => (2 * auxUnit_holo β) * cderiv G w ν) (auxPart x) :=
    h3.const_mul _
  have h5 : cderiv (fun w => (2 * auxUnit_holo β) * cderiv G w ν) (auxPart x) μ =
      (2 * auxUnit_holo β) * cderiv (fun w => cderiv G w ν) (auxPart x) μ := by
    rw [cderiv, (h3.hasFDerivAt.const_mul (2 * auxUnit_holo β)).fderiv]
    rfl
  have hGd := hG.differentiableAt (by norm_num)
  rw [slotDeriv_congr_slots h2,
    slotDeriv_re_conj_mul_holo (hasFDerivAt_comp_auxPart_holo hGd).differentiableAt
    (hasFDerivAt_comp_auxPart_holo h4).differentiableAt, slotDeriv_comp_auxPart_holo hGd,
    slotDeriv_comp_auxPart_holo h4, h5]
  have h6 : ∀ p q b c d e : ℂ, (p * (2 * b * c) + q * (e * (2 * b * d))).re =
      2 * (p * (b * c) + q * (b * (e * d))).re := by
    intro p q b c d e
    rw [show p * (2 * b * c) + q * (e * (2 * b * d)) =
      ((2 : ℝ) : ℂ) * (p * (b * c) + q * (b * (e * d))) by push_cast; ring, Complex.re_ofReal_mul]
  exact h6 _ _ _ _ _ _

/-- The gradient of the squared modulus of a holomorphic function of the auxiliary variables. -/
theorem gradQ_norm_sq_holomorphic {G : (Fin m → ℂ) → ℂ} {x : Slot m}
    (hG : ContDiffAt ℂ 1 G (auxPart x)) :
    gradQ (fun y => ‖G (auxPart y)‖ ^ 2) x = fun μ =>
      (2 : ℝ) • (star (embK (cderiv G (auxPart x) μ)) * embK (G (auxPart x)) * qUnit 1) := by
  ext1 μ
  simp only [gradQ, slotDeriv_norm_sq_comp_auxPart_holo (hG.differentiableAt (by norm_num)),
    Fin.sum_univ_three]
  generalize cderiv G (auxPart x) μ = a
  generalize G (auxPart x) = b
  ext <;> simp [slotUnit, qUnit, auxUnit_holo, embK] <;> ring

/-- The Hessian of the squared modulus of a holomorphic function of the auxiliary variables. -/
theorem hessQ_norm_sq_holomorphic {G : (Fin m → ℂ) → ℂ} {x : Slot m}
    (hG : ContDiffAt ℂ 2 G (auxPart x)) :
    hessQ (fun y => ‖G (auxPart y)‖ ^ 2) x = fun μ ν =>
      (4 : ℝ) • (star (embK (cderiv G (auxPart x) μ)) * embK (cderiv G (auxPart x) ν)) := by
  ext1 μ ν
  simp only [hessQ, slotDeriv_slotDeriv_norm_sq_comp_auxPart_holo hG, Fin.sum_univ_three]
  generalize cderiv (fun w => cderiv G w ν) (auxPart x) μ = c
  generalize cderiv G (auxPart x) μ = a
  generalize cderiv G (auxPart x) ν = b
  generalize G (auxPart x) = d
  ext <;> simp [slotUnit, qUnit, auxUnit_holo, embK] <;> ring

end ReverseSquareKnapp
