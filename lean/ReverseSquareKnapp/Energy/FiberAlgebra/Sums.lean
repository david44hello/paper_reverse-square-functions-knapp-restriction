-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup
public import ReverseSquareKnapp.Energy.HolomorphicHess

/-! # Sums of squared moduli of holomorphic functions: gradient and Hessian as `J* F` and `J* J` -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace FiberAlg

variable {k m : ℕ}

/-! ### The plane `ℝ + kℝ` -/

/-- The inclusion of the plane `ℝ + kℝ` as a ring homomorphism. -/
def embKHom : ℂ →+* ℍ[ℝ] where
  toFun := embK
  map_one' := by ext <;> simp [embK]
  map_mul' z w := by ext <;> simp [embK]
  map_zero' := by ext <;> simp [embK]
  map_add' z w := by ext <;> simp [embK]

lemma embKHom_apply (w : ℂ) : embKHom w = embK w := rfl

lemma embK_mul (z w : ℂ) : embK (z * w) = embK z * embK w := map_mul embKHom z w

lemma embK_add (z w : ℂ) : embK (z + w) = embK z + embK w := map_add embKHom z w

lemma embK_zero : embK 0 = 0 := map_zero embKHom

lemma embK_one : embK 1 = 1 := map_one embKHom

lemma embK_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    embK (∑ i ∈ s, f i) = ∑ i ∈ s, embK (f i) := map_sum embKHom f s

lemma normSq_embK (w : ℂ) : Quaternion.normSq (embK w) = Complex.normSq w := by
  rw [Quaternion.normSq_def', Complex.normSq_apply]
  simp [embK, sq]

lemma norm_embK (w : ℂ) : ‖embK w‖ = ‖w‖ := by
  have h : ‖embK w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, normSq_embK, Complex.normSq_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma embK_injective : Function.Injective embK := embKHom.injective

lemma embK_eq_zero {w : ℂ} : embK w = 0 ↔ w = 0 := map_eq_zero embKHom

lemma embK_real_mul (r : ℝ) (w : ℂ) : embK ((r : ℂ) * w) = r • embK w := by
  ext <;> simp [embK]

lemma star_embK (w : ℂ) : star (embK w) = embK (star w) := by
  ext <;> simp [embK]

lemma norm_qUnit_one : ‖qUnit 1‖ = 1 := by
  have h : ‖qUnit 1‖ ^ 2 = 1 ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [qUnit]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

lemma qUnit_one_ne_zero : qUnit 1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_qUnit_one]
  exact one_ne_zero

/-! ### Smoothness in the auxiliary variables -/

lemma auxPart_apply_eq (Y : Slot m) (i : Fin m) :
    auxPart Y i = (Y (i, 1) : ℂ) + (Y (i, 2) : ℂ) * I := by
  apply Complex.ext <;> simp [auxPart]

lemma contDiff_auxPart : ContDiff ℝ ∞ (auxPart : Slot m → Fin m → ℂ) := by
  rw [contDiff_pi]
  intro i
  simp only [auxPart_apply_eq]
  have h : ∀ p : Fin m × Fin 3, ContDiff ℝ ∞ fun Y : Slot m => ((Y p : ℝ) : ℂ) := fun p =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff
  exact (h _).add ((h _).mul contDiff_const)

lemma continuous_auxPart_fiberAlgebra : Continuous (auxPart : Slot m → Fin m → ℂ) :=
  contDiff_auxPart.continuous

lemma contDiffAt_norm_sq {G : (Fin m → ℂ) → ℂ} {x : Slot m} {N : ℕ∞}
    (hG : ContDiffAt ℂ N G (auxPart x)) : ContDiffAt ℝ N (fun y => ‖G (auxPart y)‖ ^ 2) x := by
  refine ContDiffAt.norm_sq ℝ ?_
  exact (hG.restrict_scalars ℝ).comp x
    ((contDiff_auxPart.of_le (by exact_mod_cast le_top)).contDiffAt)

/-! ### Gradient and Hessian of a finite sum -/

lemma gradQ_add_const {u : Slot m → ℝ} {x : Slot m} (c : ℝ) :
    gradQ (fun y => u y + c) x = gradQ u x := by
  funext μ
  simp only [gradQ, slotDeriv, fderiv_add_const]

lemma gradQ_sum {ι : Type*} (s : Finset ι) {u : ι → Slot m → ℝ} {x : Slot m}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    gradQ (fun y => ∑ i ∈ s, u i y) x = fun μ => ∑ i ∈ s, gradQ (u i) x μ := by
  funext μ
  simp only [gradQ, slotDeriv]
  rw [fderiv_fun_sum hu, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [_root_.sum_apply, Finset.sum_smul]

lemma hessQ_add_const {u : Slot m → ℝ} {x : Slot m} (c : ℝ) :
    hessQ (fun y => u y + c) x = hessQ u x := by
  have h : ∀ ν β, slotDeriv ν β (fun y => u y + c) = slotDeriv ν β u := by
    intro ν β
    funext y
    simp only [slotDeriv, fderiv_add_const]
  funext μ ν
  simp only [hessQ, h]

lemma hessQ_zero_fun (x : Slot m) : hessQ (fun _ => (0 : ℝ)) x = 0 := by
  have h : ∀ ν β, slotDeriv ν β (fun _ : Slot m => (0 : ℝ)) = fun _ => 0 := by
    intro ν β
    funext y
    simp [slotDeriv]
  funext μ ν
  simp only [hessQ, h]
  simp

lemma hessQ_sum {ι : Type*} (s : Finset ι) {u : ι → Slot m → ℝ} {x : Slot m}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) :
    hessQ (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, hessQ (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hessQ_zero_fun x
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [hessQ_add (hu i (Finset.mem_insert_self i s)) (ContDiffAt.sum fun j hj =>
      hu j (Finset.mem_insert_of_mem hj)), ih fun j hj => hu j (Finset.mem_insert_of_mem hj)]

/-- The Jacobian of a family of holomorphic functions as a quaternionic matrix. -/
noncomputable def jacQ (G : Fin k → (Fin m → ℂ) → ℂ) (w : Fin m → ℂ) :
    Matrix (Fin k) (Fin m) ℍ[ℝ] := fun ν μ => embK (cderiv (G ν) w μ)

/-- The gradient of `∑ |G_ν|² + c` is `2 J* G i`. -/
theorem gradQ_sum_norm_sq {G : Fin k → (Fin m → ℂ) → ℂ} {x : Slot m}
    (hG : ∀ ν, ContDiffAt ℂ 1 (G ν) (auxPart x)) (c : ℝ) :
    gradQ (fun y => ∑ ν, ‖G ν (auxPart y)‖ ^ 2 + c) x =
      (2 : ℝ) • ((jacQ G (auxPart x))ᴴ *ᵥ fun ν => embK (G ν (auxPart x)) * qUnit 1) := by
  rw [gradQ_add_const, gradQ_sum _ fun ν _ =>
    (contDiffAt_norm_sq (N := 1) (hG ν)).differentiableAt (by simp)]
  funext μ
  simp only [gradQ_norm_sq_holomorphic (hG _), Pi.smul_apply, Matrix.mulVec, dotProduct,
    Finset.smul_sum, Matrix.conjTranspose_apply, jacQ, mul_assoc]

/-- The Hessian of `∑ |G_ν|² + c` is `4 J* J`. -/
theorem hessQ_sum_norm_sq {G : Fin k → (Fin m → ℂ) → ℂ} {x : Slot m}
    (hG : ∀ ν, ContDiffAt ℂ 2 (G ν) (auxPart x)) (c : ℝ) :
    hessQ (fun y => ∑ ν, ‖G ν (auxPart y)‖ ^ 2 + c) x =
      (4 : ℝ) • ((jacQ G (auxPart x))ᴴ * jacQ G (auxPart x)) := by
  rw [hessQ_add_const, hessQ_sum _ fun ν _ => contDiffAt_norm_sq (N := 2) (hG ν)]
  funext μ μ'
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum]
  simp only [hessQ_norm_sq_holomorphic (hG _), Matrix.conjTranspose_apply, jacQ]

/-! ### Quaternionic algebra -/

lemma star_smul_real (r : ℝ) (q : ℍ[ℝ]) : star (r • q) = r • star q := by
  ext <;> simp

lemma star_smul_vec (r : ℝ) (v : Fin m → ℍ[ℝ]) : star (r • v) = r • star v :=
  funext fun _ => star_smul_real _ _

/-- The form of `J* J` is the squared norm of `J y`. -/
lemma qForm_conjTranspose_mul_self (J : Matrix (Fin k) (Fin m) ℍ[ℝ]) (y : Fin m → ℍ[ℝ]) :
    qForm (Jᴴ * J) y = ∑ ν, ‖(J *ᵥ y) ν‖ ^ 2 := by
  have h : star y ⬝ᵥ (Jᴴ * J) *ᵥ y = star (J *ᵥ y) ⬝ᵥ (J *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rw [qForm, h, star_dotProduct_self_eq, Quaternion.re_coe, qNormSq_eq_sum_norm]

lemma eq_zero_of_conjTranspose_mul_self {J : Matrix (Fin k) (Fin m) ℍ[ℝ]} (h : Jᴴ * J = 0) :
    J = 0 := by
  ext1 ν μ
  have h1 := congrFun (congrFun h μ) μ
  rw [Matrix.mul_apply] at h1
  have h2 : star (fun ν => J ν μ) ⬝ᵥ (fun ν => J ν μ) = 0 := h1
  rw [star_dotProduct_self_eq] at h2
  have h3 : qNormSq (fun ν => J ν μ) = 0 := Quaternion.coe_injective (by simpa using h2)
  exact congrFun (qNormSq_eq_zero.1 h3) ν

/-- If `C` is Hermitian and `C J* J = 0`, then `C J* = 0`. -/
lemma mul_conjTranspose_eq_zero {C : QMat m} (hC : C.IsHermitian)
    {J : Matrix (Fin k) (Fin m) ℍ[ℝ]} (h : C * (Jᴴ * J) = 0) : C * Jᴴ = 0 := by
  have h1 : (J * C)ᴴ * (J * C) = 0 := by
    rw [Matrix.conjTranspose_mul, hC.eq, ← Matrix.mul_assoc, Matrix.mul_assoc C, h, Matrix.zero_mul]
  have h2 := congrArg Matrix.conjTranspose (eq_zero_of_conjTranspose_mul_self h1)
  rwa [Matrix.conjTranspose_mul, hC.eq, Matrix.conjTranspose_zero] at h2

end FiberAlg

end ReverseSquareKnapp
