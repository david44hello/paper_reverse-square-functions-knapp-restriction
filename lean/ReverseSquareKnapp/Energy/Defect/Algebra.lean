-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup

/-! # Algebra of the two embeddings of the complex plane in the quaternions -/
@[expose] public section

namespace ReverseSquareKnapp.Defect

open Matrix Complex
open scoped Quaternion

lemma embK_mul_defect (z w : ℂ) : embK (z * w) = embK z * embK w := by
  ext <;> simp [embK]

lemma embK_add_defect (z w : ℂ) : embK (z + w) = embK z + embK w := by
  ext <;> simp [embK]

lemma embK_star_defect (z : ℂ) : embK (star z) = star (embK z) := by
  ext <;> simp [embK]

/-- `embK` as a real-linear map. -/
noncomputable def embKLin : ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := embK
      map_add' := embK_add_defect
      map_smul' := fun c z => by ext <;> simp [embK] }

@[simp] lemma embKLin_apply (z : ℂ) : embKLin z = embK z := rfl

lemma embK_sum_defect {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    embK (∑ i ∈ S, z i) = ∑ i ∈ S, embK (z i) :=
  map_sum embKLin z S

lemma embK_sub_defect (z w : ℂ) : embK (z - w) = embK z - embK w := map_sub embKLin z w

lemma embK_smul_defect (c : ℝ) (z : ℂ) : embK (c • z) = c • embK z := map_smul embKLin c z

lemma iotaE_mul_defect {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (z w : ℂ) :
    iotaE e (z * w) = iotaE e z * iotaE e w := by
  ext <;> simp [iotaE]
  · linear_combination (z.im * w.im) * he
  · ring
  · ring
  · ring

lemma iotaE_star_defect (e z : ℂ) : iotaE e (star z) = star (iotaE e z) := by
  ext <;> simp [iotaE]

/-- `ι_e(w) = Re w + Im w e i`. -/
lemma iotaE_eq_defect (e w : ℂ) :
    iotaE e w = w.re • (1 : ℍ[ℝ]) + w.im • (embK e * qUnit 1) := by
  ext <;> simp [iotaE, embK, qUnit]

lemma iotaE_real_defect (e : ℂ) (r : ℝ) (w : ℂ) : iotaE e (r • w) = r • iotaE e w := by
  ext <;> simp [iotaE, mul_assoc]

/-- The real part of a product `c₁ ι_e(w) conj c₂` with `c₁, c₂` in the auxiliary plane. -/
lemma re_embK_iotaE_embK (e w z₁ z₂ : ℂ) :
    (embK z₁ * iotaE e w * star (embK z₂)).re = w.re * (z₁ * star z₂).re := by
  simp [iotaE, embK]
  ring

/-- The derivative of `ι_e(g) conj K` along a line of the auxiliary variables, on which `τ` moves
with the logarithmic rate `ζ`. -/
noncomputable def lineVal (e g K K' R : ℂ) (d κ s : ℝ) (ζ : ℂ) : ℍ[ℝ] :=
  (iotaE e ((-d * ζ.re - κ / 2 * s * (ζ * star R).re : ℝ) • g) +
      g.im • (embK (e * (I * ζ.im)) * qUnit 1)) * star (embK K) +
    iotaE e g * star (embK (ζ / 2 * K'))

lemma iotaE_I_defect (e : ℂ) : iotaE e I = embK e * qUnit 1 := by
  simp [iotaE_eq_defect]

lemma qUnit_one_mul_embK (z : ℂ) : qUnit 1 * embK z = embK (star z) * qUnit 1 := by
  ext <;> simp [embK, qUnit]

/-- The weights in a combination. -/
lemma lineVal_weight {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (g R : ℂ) (d κ : ℝ) {s : ℝ}
    (hs : s ≠ 0) :
    -(qUnit 1) * (iotaE e ((-d * (s⁻¹ • star e).re -
          κ / 2 * s * ((s⁻¹ • star e) * star R).re : ℝ) • g) -
        embK I * iotaE e ((-d * (I * (s⁻¹ • star e)).re -
          κ / 2 * s * (I * (s⁻¹ • star e) * star R).re : ℝ) • g)) =
      (d / s) • (qUnit 1 * embK (star e) * iotaE e g) +
        (κ / 2) • (embK R * iotaE e (I * g)) := by
  have h1 : ∀ z : ℂ, (z.re : ℝ) • (1 : ℍ[ℝ]) - (I * z).re • embK I = embK z := fun z => by
    ext <;> simp [embK]
  have h2 : embK R * iotaE e (I * g) = qUnit 1 * embK (star e * star R) * iotaE e g := by
    rw [iotaE_mul_defect he, iotaE_I_defect, qUnit_one_mul_embK, star_mul', star_star, star_star,
      mul_comm e R, embK_mul_defect]
    simp only [mul_assoc]
  have h3 : (d / s) • embK (star e) + (κ / 2) • embK (star e * star R) =
      -((-d * (s⁻¹ • star e).re - κ / 2 * s * ((s⁻¹ • star e) * star R).re : ℝ) • (1 : ℍ[ℝ]) -
        (-d * (I * (s⁻¹ • star e)).re - κ / 2 * s * (I * (s⁻¹ • star e) * star R).re : ℝ) •
          embK I) := by
    ext <;> simp [embK] <;> field_simp <;> ring
  rw [h2, iotaE_real_defect, iotaE_real_defect]
  have h4 : ∀ a b : ℝ, -(qUnit 1) * (a • iotaE e g - embK I * (b • iotaE e g)) =
      qUnit 1 * (-(a • (1 : ℍ[ℝ]) - b • embK I)) * iotaE e g := fun a b => by
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      mul_assoc, smul_neg]
    abel
  rw [h4, ← h3]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- The turning of the unit `e` in a combination. -/
lemma lineVal_unit {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (s : ℝ) :
    -(qUnit 1) * (embK (e * (I * (s⁻¹ • star e).im)) * qUnit 1 -
        embK I * (embK (e * (I * (I * (s⁻¹ • star e)).im)) * qUnit 1)) = s⁻¹ • (1 : ℍ[ℝ]) := by
  ext <;> simp [embK, qUnit]
  · linear_combination s⁻¹ * he
  · ring

/-- The holomorphic factor in a combination. -/
lemma lineVal_factor {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (g K' : ℂ) (s : ℝ) :
    -(qUnit 1) * (iotaE e g * star (embK ((s⁻¹ • star e) / 2 * K')) -
        embK I * (iotaE e g * star (embK (I * (s⁻¹ • star e) / 2 * K')))) =
      (g.im / s) • star (embK K') := by
  have h1 : ∀ z : ℂ, -(qUnit 1) * (iotaE e g * star (embK z) -
      embK I * (iotaE e g * star (embK (I * z)))) =
      (2 * g.im) • (embK (star e) * star (embK z)) := fun z => by
    ext <;> simp [embK, qUnit, iotaE] <;> ring
  have h2 : I * (s⁻¹ • star e) / 2 * K' = I * ((s⁻¹ • star e) / 2 * K') := by ring
  rw [h2, h1]
  ext <;> simp [embK]
  · linear_combination (g.im * s⁻¹ * K'.re) * he
  · linear_combination (-g.im * s⁻¹ * K'.im) * he

/-- The combination of the derivatives along the two real directions of a complex line. -/
lemma lineVal_combine {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (g K K' R : ℂ) (d κ : ℝ) {s : ℝ}
    (hs : s ≠ 0) :
    -(qUnit 1) * (lineVal e g K K' R d κ s (s⁻¹ • star e) -
        embK I * lineVal e g K K' R d κ s (I * (s⁻¹ • star e))) =
      (d / s) • (qUnit 1 * embK (star e) * iotaE e g * star (embK K)) +
        (κ / 2) • (embK R * iotaE e (I * g) * star (embK K)) +
        (g.im / s) • star (embK (K + K')) := by
  have h1 := congrArg (· * star (embK K)) (lineVal_weight he g R d κ hs)
  have h2 := congrArg (fun q => g.im • (q * star (embK K))) (lineVal_unit he s)
  have h3 := lineVal_factor he g K' s
  have h4 : g.im • (s⁻¹ • (1 : ℍ[ℝ]) * star (embK K)) + (g.im / s) • star (embK K') =
      (g.im / s) • star (embK (K + K')) := by
    rw [embK_add_defect, star_add, smul_add, smul_mul_assoc, one_mul, smul_smul, div_eq_mul_inv]
  beta_reduce at h1 h2
  rw [add_mul, smul_mul_assoc (d / s), smul_mul_assoc (κ / 2)] at h1
  rw [← h4, ← h2, ← h3, ← h1]
  unfold lineVal
  simp only [mul_sub, sub_mul, neg_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, smul_sub, smul_neg]
  abel

end ReverseSquareKnapp.Defect
