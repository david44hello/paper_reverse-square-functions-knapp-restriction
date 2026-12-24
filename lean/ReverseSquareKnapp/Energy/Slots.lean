-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Moore
public import ReverseSquareKnapp.Energy.Drift

/-!
# Three real slots per index: gradient, quaternionic Hessian and divergences

`Slot m` is the space of the variables `(x_a, Re P_a, Im P_a)`, `a : Fin m`. The three slots over an
index carry the units `1, i, j`. The auxiliary plane is `ℂ_k = ℝ + kℝ`, represented by `ℂ`.
-/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The quaternionic column divergence `∑ ē_α ∂_{μα} A_{μν}`. The divergence of the real tensor
`Re(ē_α A_{μν} e_β)` has the components `Re(colDiv A ν * e_β)`. -/
noncomputable def colDiv {m : ℕ} (A : Slot m → QMat m) (x : Slot m) (ν : Fin m) : ℍ[ℝ] :=
  ∑ μ, ∑ α, star (slotUnit α) * slotDeriv μ α (fun y => A y μ ν) x

/-- The double divergence of the real tensor. -/
noncomputable def divDiv {m : ℕ} (A : Slot m → QMat m) (x : Slot m) : ℝ :=
  ∑ ν, ∑ β, slotDeriv ν β (fun y => (colDiv A y ν * slotUnit β).re) x

/-- The three time components of the divergence of the real tensor. -/
noncomputable def timeDiv {m : ℕ} (A : Slot (m + 1) → QMat (m + 1)) (x : Slot (m + 1))
    (β : Fin 3) : ℝ :=
  (colDiv A x 0 * slotUnit β).re

/-! ### Time and fiber variables -/

/-- The point of the total space over the time variables `z = (T, τ)` with fiber coordinate `Y`. -/
def joinSlot {m : ℕ} (z : Space 3) (Y : Slot m) : Slot (m + 1) :=
  WithLp.toLp 2 fun p => Fin.cases (z p.2) (fun i => Y (i, p.2)) p.1

def timePart {m : ℕ} (x : Slot (m + 1)) : Space 3 := WithLp.toLp 2 fun α => x (0, α)

def fiberPart {m : ℕ} (x : Slot (m + 1)) : Slot m := WithLp.toLp 2 fun p => x (p.1.succ, p.2)

/-- The real coordinates of a point. -/
def posPart {m : ℕ} (Y : Slot m) : Space m := WithLp.toLp 2 fun i => Y (i, 0)

/-- A translation in the real spatial slots of the total space. -/
def spaceVec {m : ℕ} (v : Space m) : Slot (m + 1) := joinSlot 0 (realVec v)

/-- The Hessian in the fiber variables. -/
noncomputable def fiberHess {m : ℕ} (u : Slot (m + 1) → ℝ) (x : Slot (m + 1)) : QMat m :=
  fun i j => hessQ u x i.succ j.succ

/-- The gradient in the fiber variables. -/
noncomputable def fiberGrad {m : ℕ} (u : Slot (m + 1) → ℝ) (x : Slot (m + 1)) : Fin m → ℍ[ℝ] :=
  fun i => gradQ u x i.succ

/-- The plane `ℝ + kℝ` in the quaternions. -/
def embK (w : ℂ) : ℍ[ℝ] := ⟨w.re, 0, 0, w.im⟩

/-- The complex partial derivative of a function of the auxiliary variables. -/
noncomputable def cderiv {m : ℕ} (G : (Fin m → ℂ) → ℂ) (w : Fin m → ℂ) (μ : Fin m) : ℂ :=
  fderiv ℂ G w (Pi.single μ 1)

variable {m : ℕ}

/-! ### The slot derivatives -/

section SlotDeriv

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

lemma slotDeriv_congr_slots {f g : Slot m → F} {x : Slot m} (h : f =ᶠ[𝓝 x] g)
    (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α f x = slotDeriv μ α g x := by
  rw [slotDeriv, slotDeriv, h.fderiv_eq]

lemma slotDeriv_add_slots {f g : Slot m → F} {x : Slot m} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => f y + g y) x = slotDeriv μ α f x + slotDeriv μ α g x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [slotDeriv, h.fderiv]
  rfl

lemma slotDeriv_sum_slots {ι : Type*} (s : Finset ι) {f : ι → Slot m → F} {x : Slot m}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, slotDeriv μ α (f i) x := by
  rw [slotDeriv, (HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt).fderiv]
  simp [slotDeriv]

lemma slotDeriv_smul_slots {u : Slot m → ℝ} {f : Slot m → F} {x : Slot m}
    (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => u y • f y) x =
      u x • slotDeriv μ α f x + slotDeriv μ α u x • f x := by
  have h : HasFDerivAt (fun y => u y • f y)
      (u x • fderiv ℝ f x + (fderiv ℝ u x).smulRight (f x)) x := hu.hasFDerivAt.smul hf.hasFDerivAt
  rw [slotDeriv, h.fderiv]
  simp [slotDeriv]

lemma slotDeriv_const_slots (c : F) (x : Slot m) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun _ => c) x = 0 := by
  simp [slotDeriv]

lemma slotDeriv_mul_slots {u v : Slot m → ℝ} {x : Slot m} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => u y * v y) x = u x * slotDeriv μ α v x + slotDeriv μ α u x * v x :=
  slotDeriv_smul_slots hu hv μ α

lemma slotDeriv_clm_slots (L : F →L[ℝ] E) {f : Slot m → F} {x : Slot m}
    (hf : DifferentiableAt ℝ f x)
    (μ : Fin m) (α : Fin 3) : slotDeriv μ α (fun y => L (f y)) x = L (slotDeriv μ α f x) := by
  have h : HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [slotDeriv, h.fderiv]
  rfl

lemma slotDeriv_comp_slots {φ : ℝ → ℝ} {u : Slot m → ℝ} {x : Slot m}
    (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => φ (u y)) x = deriv φ (u x) * slotDeriv μ α u x := by
  have h : HasFDerivAt (fun y => φ (u y)) (deriv φ (u x) • fderiv ℝ u x) x :=
    hφ.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt
  rw [slotDeriv, h.fderiv]
  rfl

lemma differentiableAt_slotDeriv_slots {f : Slot m → F} {x : Slot m} (hf : ContDiffAt ℝ 2 f x)
    (μ : Fin m) (α : Fin 3) : DifferentiableAt ℝ (slotDeriv μ α f) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact h.clm_apply (differentiableAt_const _)

lemma slotDeriv_slotDeriv_slots {f : Slot m → F} {x : Slot m} (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single (μ, α) 1)
        (EuclideanSpace.single (ν, β) 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := h.hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single (ν, β) (1 : ℝ) : Slot m) x)
  change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single (ν, β) 1)) x _ = _
  rw [h2.fderiv]
  simp

lemma slotDeriv_comm_slots {f : Slot m → F} {x : Slot m} (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β f) x = slotDeriv ν β (slotDeriv μ α f) x := by
  rw [slotDeriv_slotDeriv_slots hf, slotDeriv_slotDeriv_slots hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

lemma eventually_differentiableAt_slots {f : Slot m → F} {x : Slot m} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

lemma contDiffOn_slotDeriv_slots {f : Slot m → F} {D : Set (Slot m)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) (μ : Fin m) (α : Fin 3) : ContDiffOn ℝ ∞ (slotDeriv μ α f) D :=
  (hf.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

end SlotDeriv

/-! ### Hessian calculus -/

@[simp] theorem timePart_joinSlot (z : Space 3) (Y : Slot m) : timePart (joinSlot z Y) = z := by
  ext α
  rfl

@[simp] theorem fiberPart_joinSlot (z : Space 3) (Y : Slot m) : fiberPart (joinSlot z Y) = Y := by
  ext p
  rfl

@[simp] theorem joinSlot_parts (x : Slot (m + 1)) : joinSlot (timePart x) (fiberPart x) = x := by
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- The index split of the total space. -/
def slotIndexEquiv_slots (m : ℕ) : Fin 3 ⊕ (Fin m × Fin 3) ≃ Fin (m + 1) × Fin 3 where
  toFun := Sum.elim (fun α => (0, α)) (fun p => (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  left_inv := by rintro (α | ⟨i, α⟩) <;> rfl
  right_inv := by
    rintro ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- The total space is the product of the time space and the fiber space, with product measure. -/
theorem measurePreserving_joinSlot :
    MeasurePreserving (fun q : Space 3 × Slot m => joinSlot q.1 q.2) := by
  have h1 : MeasurePreserving (fun q : Space 3 × Slot m =>
      ((WithLp.ofLp q.1 : Fin 3 → ℝ), (WithLp.ofLp q.2 : Fin m × Fin 3 → ℝ))) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).prod (PiLp.volume_preserving_ofLp (Fin m × Fin 3))
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 3 ⊕ (Fin m × Fin 3) => ℝ)
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) × Fin 3 => ℝ)
    (slotIndexEquiv_slots m)
  have h4 := PiLp.volume_preserving_toLp (Fin (m + 1) × Fin 3)
  convert h4.comp (h3.comp (h2.comp h1)) using 1
  funext q
  have key : ∀ a : Fin 3 ⊕ (Fin m × Fin 3),
      MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) × Fin 3 => ℝ) (slotIndexEquiv_slots m)
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 3 ⊕ (Fin m × Fin 3) => ℝ).symm
          (WithLp.ofLp q.1, WithLp.ofLp q.2)) (slotIndexEquiv_slots m a) =
        Sum.elim (WithLp.ofLp q.1) (WithLp.ofLp q.2) a := by
    intro a
    refine (Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) × Fin 3 => ℝ)
      (slotIndexEquiv_slots m)
      _ a).trans ?_
    rcases a with a | a <;> rfl
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (key (Sum.inl α)).symm
  · exact (key (Sum.inr (i, α))).symm

theorem hessQ_isHermitian {u : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x) :
    (hessQ u x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun μ ν => ?_
  simp only [hessQ, star_sum, Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [slotDeriv_comm_slots hu]

lemma slotDeriv_slotDeriv_add_slots {u v : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β fun y => u y + v y) x =
      slotDeriv μ α (slotDeriv ν β u) x + slotDeriv μ α (slotDeriv ν β v) x := by
  have h : slotDeriv ν β (fun y => u y + v y) =ᶠ[𝓝 x]
      fun y => slotDeriv ν β u y + slotDeriv ν β v y := by
    filter_upwards [eventually_differentiableAt_slots hu,
      eventually_differentiableAt_slots hv] with y h1 h2
    exact slotDeriv_add_slots h1 h2 ν β
  rw [slotDeriv_congr_slots h, slotDeriv_add_slots (differentiableAt_slotDeriv_slots hu ν β)
    (differentiableAt_slotDeriv_slots hv ν β)]

theorem hessQ_add {u v : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) : hessQ (fun y => u y + v y) x = hessQ u x + hessQ v x := by
  ext1 μ ν
  simp only [hessQ, Matrix.add_apply, slotDeriv_slotDeriv_add_slots hu hv, add_smul,
    Finset.sum_add_distrib]

lemma slotDeriv_slotDeriv_mul_slots {u v : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β fun y => u y * v y) x =
      u x * slotDeriv μ α (slotDeriv ν β v) x + v x * slotDeriv μ α (slotDeriv ν β u) x +
        slotDeriv μ α u x * slotDeriv ν β v x + slotDeriv μ α v x * slotDeriv ν β u x := by
  have h : slotDeriv ν β (fun y => u y * v y) =ᶠ[𝓝 x]
      fun y => u y * slotDeriv ν β v y + slotDeriv ν β u y * v y := by
    filter_upwards [eventually_differentiableAt_slots hu,
      eventually_differentiableAt_slots hv] with y h1 h2
    exact slotDeriv_mul_slots h1 h2 ν β
  have du := hu.differentiableAt (by norm_num)
  have dv := hv.differentiableAt (by norm_num)
  have ddu := differentiableAt_slotDeriv_slots hu ν β
  have ddv := differentiableAt_slotDeriv_slots hv ν β
  have h1 : DifferentiableAt ℝ (fun y => u y * slotDeriv ν β v y) x := du.mul ddv
  have h2 : DifferentiableAt ℝ (fun y => slotDeriv ν β u y * v y) x := ddu.mul dv
  rw [slotDeriv_congr_slots h, slotDeriv_add_slots h1 h2, slotDeriv_mul_slots du ddv,
    slotDeriv_mul_slots ddu dv]
  ring

theorem hessQ_const_mul {u : Slot m → ℝ} {x : Slot m} (c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    hessQ (fun y => c * u y) x = c • hessQ u x := by
  ext1 μ ν
  have h : ∀ (ν : Fin m) (β : Fin 3), slotDeriv ν β (fun _ : Slot m => c) = fun _ => 0 :=
    fun ν β => funext fun y => slotDeriv_const_slots c y ν β
  simp only [hessQ, Matrix.smul_apply, slotDeriv_slotDeriv_mul_slots contDiffAt_const hu, h,
    slotDeriv_const_slots, Finset.smul_sum, smul_smul]
  simp

/-- The matrix of the products of the slot components of two gradients. -/
lemma vecMulVec_gradQ_slots (u v : Slot m → ℝ) (x : Slot m) (μ ν : Fin m) :
    vecMulVec (gradQ u x) (star (gradQ v x)) μ ν =
      ∑ α, ∑ β, (slotDeriv μ α u x * slotDeriv ν β v x) • (slotUnit α * star (slotUnit β)) := by
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, gradQ, star_sum, Quaternion.star_smul,
    Finset.sum_mul_sum, smul_mul_smul_comm]

/-- The product rule for the quaternionic Hessian. -/
theorem hessQ_mul {u v : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    hessQ (fun y => u y * v y) x = u x • hessQ v x + v x • hessQ u x +
      vecMulVec (gradQ u x) (star (gradQ v x)) + vecMulVec (gradQ v x) (star (gradQ u x)) := by
  ext1 μ ν
  simp only [Matrix.add_apply, vecMulVec_gradQ_slots, Matrix.smul_apply, hessQ,
    slotDeriv_slotDeriv_mul_slots hu hv, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul]

lemma slotDeriv_slotDeriv_comp_slots {φ : ℝ → ℝ} {u : Slot m → ℝ} {x : Slot m}
    (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContDiffAt ℝ 2 u x) (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β fun y => φ (u y)) x =
      deriv φ (u x) * slotDeriv μ α (slotDeriv ν β u) x +
        deriv (deriv φ) (u x) * (slotDeriv μ α u x * slotDeriv ν β u x) := by
  have h0 : ∀ᶠ t in 𝓝 (u x), DifferentiableAt ℝ φ t :=
    (hφ.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have h : slotDeriv ν β (fun y => φ (u y)) =ᶠ[𝓝 x]
      fun y => deriv φ (u y) * slotDeriv ν β u y := by
    filter_upwards [eventually_differentiableAt_slots hu,
      hu.continuousAt.eventually h0] with y h1 h2
    exact slotDeriv_comp_slots h2 h1 ν β
  have du := hu.differentiableAt (by norm_num)
  have dφ : DifferentiableAt ℝ (deriv φ) (u x) := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) (u x) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have h1 : DifferentiableAt ℝ (fun y => deriv φ (u y)) x := dφ.comp x du
  rw [slotDeriv_congr_slots h, slotDeriv_mul_slots h1 (differentiableAt_slotDeriv_slots hu ν β),
    slotDeriv_comp_slots dφ du]
  ring

/-- The chain rule with a real function of one variable. -/
theorem hessQ_comp {φ : ℝ → ℝ} {u : Slot m → ℝ} {x : Slot m} (hφ : ContDiffAt ℝ 2 φ (u x))
    (hu : ContDiffAt ℝ 2 u x) :
    hessQ (fun y => φ (u y)) x =
      deriv φ (u x) • hessQ u x + deriv (deriv φ) (u x) • qOuter (gradQ u x) := by
  ext1 μ ν
  simp only [Matrix.add_apply, qOuter, vecMulVec_gradQ_slots, Matrix.smul_apply, hessQ,
    slotDeriv_slotDeriv_comp_slots hφ hu, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul]

/-! ### The Hessian at a local minimum -/

lemma slot_eq_sum_slots (w : Slot m) :
    w = ∑ p, w p • (EuclideanSpace.single p (1 : ℝ) : Slot m) := by
  ext q
  simp [Finset.sum_apply, Pi.single_apply]

lemma sum_slotDeriv_eq_slots {u : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x) (w : Slot m) :
    ∑ μ, ∑ α, ∑ ν, ∑ β, slotDeriv μ α (slotDeriv ν β u) x * (w (μ, α) * w (ν, β)) =
      fderiv ℝ (fderiv ℝ u) x w w := by
  have key : ∀ L : Slot m →L[ℝ] Slot m →L[ℝ] ℝ, L w w = ∑ p, ∑ q,
      L (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) * (w p * w q) := by
    intro L
    have h1 : ∀ l : Slot m →L[ℝ] ℝ, l w = ∑ q, w q * l (EuclideanSpace.single q 1) := by
      intro l
      conv_lhs => rw [slot_eq_sum_slots w, map_sum]
      simp only [map_smul, smul_eq_mul]
    have h2 : L w = ∑ p, w p • L (EuclideanSpace.single p 1) := by
      conv_lhs => rw [slot_eq_sum_slots w, map_sum]
      simp only [map_smul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [h2, _root_.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [_root_.smul_apply, smul_eq_mul]
    ring
  rw [key, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, slotDeriv_slotDeriv_slots hu]

/-- The real Hessian is nonnegative at a local minimum. -/
lemma fderiv_fderiv_nonneg_of_isLocalMin_slots {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hx : IsLocalMin u x) (w : E) :
    0 ≤ fderiv ℝ (fderiv ℝ u) x w w := by
  have hL : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hL0 : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    simpa using (hL 0).continuousAt.tendsto
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have h1 : deriv (fun t : ℝ => u (x + t • w)) =ᶠ[𝓝 0] fun t => fderiv ℝ u (x + t • w) w := by
    filter_upwards [hL0.eventually hd] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hL t)).deriv
  have h2 : deriv (deriv fun t : ℝ => u (x + t • w)) 0 = fderiv ℝ (fderiv ℝ u) x w w := by
    rw [h1.deriv_eq]
    have hx0 : x + (0 : ℝ) • w = x := by simp
    have h3 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h4 : HasFDerivAt (fun y => fderiv ℝ u y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x h3
    exact (h4.comp_hasDerivAt_of_eq (0 : ℝ) (hL 0) hx0.symm).deriv
  have hmin : IsLocalMin (fun t : ℝ => u (x + t • w)) 0 := by
    filter_upwards [hL0.eventually hx] with t ht
    simpa using ht
  by_contra hneg
  rw [not_le, ← h2] at hneg
  have hc : ContinuousAt (fun t : ℝ => u (x + t • w)) 0 := by
    refine ContinuousAt.comp (f := fun t : ℝ => x + t • w) ?_ (hL 0).continuousAt
    simpa using hu.continuousAt
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have hconst : (fun t : ℝ => u (x + t • w)) =ᶠ[𝓝 0] fun _ => u (x + (0 : ℝ) • w) := by
    filter_upwards [hmin, hmax] with t h3 h4 using le_antisymm h4 h3
  have h5 : deriv (fun t : ℝ => u (x + t • w)) =ᶠ[𝓝 0] fun _ => 0 := by
    simpa using hconst.deriv
  rw [h5.deriv_eq] at hneg
  simp at hneg

lemma qForm_slotUnits_slots (B : Fin m → Fin 3 → Fin m → Fin 3 → ℝ) (y : Fin m → ℍ[ℝ]) :
    qForm (fun μ ν => ∑ α, ∑ β, B μ α ν β • (slotUnit α * star (slotUnit β))) y =
      ∑ μ, ∑ α, ∑ ν, ∑ β,
        B μ α ν β * ((star (y μ) * slotUnit α) * star (star (y ν) * slotUnit β)).re := by
  simp only [qForm, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
    re_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun β _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, Quaternion.re_smul, smul_eq_mul, star_mul, star_star]
  simp only [mul_assoc]

theorem hessQ_pos_of_isLocalMin {u : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x)
    (hx : IsLocalMin u x) : QPos (hessQ u x) := by
  refine ⟨hessQ_isHermitian hu, fun y => ?_⟩
  have h := fun w : Slot m => (sum_slotDeriv_eq_slots hu w).symm ▸
    fderiv_fderiv_nonneg_of_isLocalMin_slots hu hx w
  have e : qForm (hessQ u x) y = _ :=
    qForm_slotUnits_slots (fun μ α ν β => slotDeriv μ α (slotDeriv ν β u) x) y
  rw [e]
  have h0 := h (WithLp.toLp 2 fun p => (star (y p.1) * slotUnit p.2).re)
  have h1 := h (WithLp.toLp 2 fun p => (star (y p.1) * slotUnit p.2).imI)
  have h2 := h (WithLp.toLp 2 fun p => (star (y p.1) * slotUnit p.2).imJ)
  have h3 := h (WithLp.toLp 2 fun p => (star (y p.1) * slotUnit p.2).imK)
  refine (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3).trans_eq ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun β _ => ?_
  generalize star (y μ) * slotUnit α = p
  generalize star (y ν) * slotUnit β = q
  rw [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-! ### Examples and restrictions -/

lemma slotUnit_mul_star_self_slots (α : Fin 3) : slotUnit α * star (slotUnit α) = 1 := by
  fin_cases α <;> ext <;> simp [slotUnit, qUnit]

lemma slotDeriv_slotDeriv_norm_sq_slots (y₀ x : Slot m) (μ ν : Fin m) (α β : Fin 3) :
    slotDeriv μ α (slotDeriv ν β fun y => ‖y - y₀‖ ^ 2) x =
      if (μ, α) = (ν, β) then 2 else 0 := by
  have h1 : slotDeriv ν β (fun y : Slot m => ‖y - y₀‖ ^ 2) =
      fun y => 2 * (y (ν, β) - y₀ (ν, β)) := by
    funext y
    have h := ((hasFDerivAt_id y).sub_const y₀).norm_sq
    change fderiv ℝ (fun y : Slot m => ‖id y - y₀‖ ^ 2) y _ = _
    rw [h.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have h2 : HasFDerivAt (fun y : Slot m => 2 * (y (ν, β) - y₀ (ν, β)))
      ((2 : ℝ) • (EuclideanSpace.proj (ν, β) : Slot m →L[ℝ] ℝ)) x :=
    ((EuclideanSpace.proj (ν, β) : Slot m →L[ℝ] ℝ).hasFDerivAt.sub_const _).const_mul 2
  rw [h1, slotDeriv, h2.fderiv]
  simp [eq_comm]

theorem hessQ_norm_sq (y₀ x : Slot m) :
    hessQ (fun y => ‖y - y₀‖ ^ 2) x = (6 : ℝ) • (1 : QMat m) := by
  ext1 μ ν
  simp only [hessQ, slotDeriv_slotDeriv_norm_sq_slots, Prod.mk.injEq]
  rcases eq_or_ne μ ν with rfl | h
  · have h6 : ∀ q : ℍ[ℝ], (2 : ℝ) • q + (2 : ℝ) • q + (2 : ℝ) • q = (6 : ℝ) • q := fun q => by
      rw [← add_smul, ← add_smul]
      norm_num
    simp only [Fin.sum_univ_three]
    simp [slotUnit_mul_star_self_slots, h6]
  · simp [h]

/-- The linear part of the embedding of a fiber. -/
noncomputable def joinSlotL_slots (m : ℕ) : Slot m →L[ℝ] Slot (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := joinSlot 0
      map_add' := fun Y Y' => by
        ext ⟨i, α⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · exact (add_zero (0 : ℝ)).symm
        · rfl
      map_smul' := fun c Y => by
        ext ⟨i, α⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · exact (mul_zero c).symm
        · rfl }

lemma joinSlot_eq_add_slots (z : Space 3) (Y : Slot m) :
    joinSlot z Y = joinSlotL_slots m Y + joinSlot z 0 := by
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (zero_add (z α)).symm
  · exact (add_zero (Y (i, α))).symm

lemma joinSlotL_single_slots (i : Fin m) (α : Fin 3) :
    joinSlotL_slots m (EuclideanSpace.single (i, α) 1) = EuclideanSpace.single (i.succ, α) 1 := by
  ext ⟨j, β⟩
  change joinSlot 0 (EuclideanSpace.single (i, α) (1 : ℝ)) (j, β) = _
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [joinSlot, (Fin.succ_ne_zero i).symm]
  · simp [joinSlot]

lemma hasFDerivAt_joinSlot_slots (z : Space 3) (Y : Slot m) :
    HasFDerivAt (fun y : Slot m => joinSlot z y) (joinSlotL_slots m) Y := by
  have h : (fun y : Slot m => joinSlot z y) = fun y => joinSlotL_slots m y + joinSlot z 0 :=
    funext fun y => joinSlot_eq_add_slots z y
  rw [h]
  exact (joinSlotL_slots m).hasFDerivAt.add_const _

lemma slotDeriv_joinSlot_slots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Slot (m + 1) → F} {z : Space 3} {Y : Slot m} (hf : DifferentiableAt ℝ f (joinSlot z Y))
    (i : Fin m) (α : Fin 3) :
    slotDeriv i α (fun y => f (joinSlot z y)) Y = slotDeriv i.succ α f (joinSlot z Y) := by
  have h : HasFDerivAt (fun y => f (joinSlot z y))
      ((fderiv ℝ f (joinSlot z Y)).comp (joinSlotL_slots m)) Y :=
    hf.hasFDerivAt.comp Y (hasFDerivAt_joinSlot_slots z Y)
  rw [slotDeriv, h.fderiv, ContinuousLinearMap.comp_apply, joinSlotL_single_slots]
  rfl

theorem hessQ_joinSlot {u : Slot (m + 1) → ℝ} {z : Space 3} {Y : Slot m}
    (hu : ContDiffAt ℝ 2 u (joinSlot z Y)) :
    hessQ (fun y => u (joinSlot z y)) Y = fiberHess u (joinSlot z Y) := by
  ext1 i j
  simp only [fiberHess, hessQ]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have h : slotDeriv j β (fun y => u (joinSlot z y)) =ᶠ[𝓝 Y]
      fun y => slotDeriv j.succ β u (joinSlot z y) := by
    filter_upwards [(hasFDerivAt_joinSlot_slots z Y).continuousAt.eventually
      (eventually_differentiableAt_slots hu)] with y hy
    exact slotDeriv_joinSlot_slots hy j β
  rw [slotDeriv_congr_slots h,
    slotDeriv_joinSlot_slots (differentiableAt_slotDeriv_slots hu j.succ β)]

theorem gradQ_joinSlot {u : Slot (m + 1) → ℝ} {z : Space 3} {Y : Slot m}
    (hu : ContDiffAt ℝ 1 u (joinSlot z Y)) :
    gradQ (fun y => u (joinSlot z y)) Y = fiberGrad u (joinSlot z Y) := by
  ext1 i
  simp only [fiberGrad, gradQ, slotDeriv_joinSlot_slots (hu.differentiableAt (by norm_num))]

/-- The pairing with a Hessian is the contraction of the real tensor with the real Hessian. -/
theorem qPair_hessQ (A : QMat m) (u : Slot m → ℝ) (x : Slot m) :
    qPair A (hessQ u x) = ∑ μ, ∑ ν, ∑ α, ∑ β,
      (star (slotUnit α) * A μ ν * slotUnit β).re * slotDeriv ν β (slotDeriv μ α u) x := by
  rw [qPair_eq_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  simp only [hessQ, Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [mul_smul_comm, Quaternion.re_smul, smul_eq_mul, mul_comm, ← mul_assoc, re_mul_comm,
    ← mul_assoc]

theorem contDiffOn_hessQ {u : Slot m → ℝ} {D : Set (Slot m)} (hD : IsOpen D)
    (hu : ContDiffOn ℝ ∞ u D) (μ ν : Fin m) : ContDiffOn ℝ ∞ (fun x => hessQ u x μ ν) D :=
  ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (contDiffOn_slotDeriv_slots hD (contDiffOn_slotDeriv_slots hD hu ν β) μ α).smul contDiffOn_const

theorem contDiffOn_gradQ {u : Slot m → ℝ} {D : Set (Slot m)} (hD : IsOpen D)
    (hu : ContDiffOn ℝ ∞ u D) (μ : Fin m) : ContDiffOn ℝ ∞ (fun x => gradQ u x μ) D :=
  ContDiffOn.sum fun α _ => (contDiffOn_slotDeriv_slots hD hu μ α).smul contDiffOn_const

end ReverseSquareKnapp
