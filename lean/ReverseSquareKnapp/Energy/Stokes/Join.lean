-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.Stokes.Cell

/-! # The parts of a slot vector as linear maps, and Fubini for time and fiber variables -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology

variable {m n : ℕ}

/-- `timePart` as a continuous linear map. -/
noncomputable def timePartL_stokes (m : ℕ) : Slot (m + 1) →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := timePart
      map_add' := fun x y => by ext i; simp [timePart]
      map_smul' := fun c x => by ext i; simp [timePart] }

/-- `fiberPart` as a continuous linear map. -/
noncomputable def fiberPartL_stokes (m : ℕ) : Slot (m + 1) →L[ℝ] Slot m :=
  LinearMap.toContinuousLinearMap
    { toFun := fiberPart
      map_add' := fun x y => by ext i; simp [fiberPart]
      map_smul' := fun c x => by ext i; simp [fiberPart] }

/-- `posPart` as a continuous linear map. -/
noncomputable def posPartL_stokes (m : ℕ) : Slot m →L[ℝ] Space m :=
  LinearMap.toContinuousLinearMap
    { toFun := posPart
      map_add' := fun x y => by ext i; simp [posPart]
      map_smul' := fun c x => by ext i; simp [posPart] }

@[simp] lemma timePartL_apply_stokes (x : Slot (m + 1)) : timePartL_stokes m x = timePart x := rfl
@[simp] lemma fiberPartL_apply_stokes (x : Slot (m + 1)) : fiberPartL_stokes m x = fiberPart x := rfl
@[simp] lemma posPartL_apply_stokes (x : Slot m) : posPartL_stokes m x = posPart x := rfl

lemma continuous_timePart_stokes : Continuous (timePart : Slot (m + 1) → Space 3) :=
  (timePartL_stokes m).continuous

lemma continuous_fiberPart_stokes : Continuous (fiberPart : Slot (m + 1) → Slot m) :=
  (fiberPartL_stokes m).continuous

lemma continuous_posPart_stokes : Continuous (posPart : Slot m → Space m) := (posPartL_stokes m).continuous

lemma continuous_joinSlot_uncurried_stokes :
    Continuous fun q : Space 3 × Slot m => joinSlot q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  obtain ⟨μ, α⟩ := p
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [Fin.cases_zero]
    fun_prop
  · simp only [Fin.cases_succ]
    fun_prop

/-- Time and fiber variables as a measurable equivalence. -/
noncomputable def joinEquiv_stokes (m : ℕ) : (Space 3 × Slot m) ≃ᵐ Slot (m + 1) where
  toFun q := joinSlot q.1 q.2
  invFun x := (timePart x, fiberPart x)
  left_inv q := by simp
  right_inv x := by simp
  measurable_toFun := continuous_joinSlot_uncurried_stokes.measurable
  measurable_invFun := (continuous_timePart_stokes.prodMk continuous_fiberPart_stokes).measurable

/-- Fubini in the time and fiber variables. -/
lemma integral_joinSlot_stokes {f : Slot (m + 1) → ℝ} (hf : Integrable f) :
    ∫ z : Space 3, ∫ Y : Slot m, f (joinSlot z Y) = ∫ x, f x := by
  have hmp : MeasurePreserving (joinEquiv_stokes m) := measurePreserving_joinSlot
  have h1 : ∫ q, f (joinEquiv_stokes m q) = ∫ x, f x := hmp.integral_comp' f
  rw [← h1]
  exact (integral_prod (fun q => f (joinEquiv_stokes m q))
    ((hmp.integrable_comp_emb (joinEquiv_stokes m).measurableEmbedding).2 hf)).symm

/-- Fubini over a set, with slices. -/
lemma setIntegral_joinSlot_stokes {f : Slot (m + 1) → ℝ} {S : Set (Slot (m + 1))} (hS : MeasurableSet S)
    (hf : IntegrableOn f S) :
    ∫ z : Space 3, ∫ Y in {Y : Slot m | joinSlot z Y ∈ S}, f (joinSlot z Y) = ∫ x in S, f x := by
  rw [← integral_indicator hS, ← integral_joinSlot_stokes ((integrable_indicator_iff hS).2 hf)]
  congr 1
  funext z
  have hSz : MeasurableSet {Y : Slot m | joinSlot z Y ∈ S} :=
    (joinEquiv_stokes m).measurable.comp measurable_prodMk_left hS
  rw [← integral_indicator hSz]
  rfl

lemma norm_le_of_abs_coord_le_stokes {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} {C : ℝ}
    (hx : ∀ i, |x i| ≤ C) : ‖x‖ ≤ Fintype.card ι * C := by
  classical
  have h1 : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖x‖ = ‖∑ i, x i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← h1]
    _ ≤ ∑ i, ‖x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        simpa using hx i
    _ = Fintype.card ι * C := by simp

end ReverseSquareKnapp
