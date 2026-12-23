-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Region
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Energy.Stokes.Join

/-! # Integrals over one period of partial derivatives vanish -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The coordinates of the real part in the axes of the lattice. -/
noncomputable def cellCoord {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) : Slot n →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y i => O.symm (posPart Y) i
      map_add' := fun x y => by
        funext i
        rw [← posPartL_apply_stokes, map_add, map_add]
        rfl
      map_smul' := fun c x => by
        funext i
        rw [← posPartL_apply_stokes, map_smul, map_smul]
        rfl }

lemma cellCoord_apply {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (Y : Slot n) (i : Fin n) :
    cellCoord O Y i = O.symm (posPart Y) i := rfl

lemma linCell_cellCoord {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    linCell (cellCoord O) ℓ 0 = {Y : Slot n | posPart Y ∈ torusCell O ℓ} := by
  ext Y
  simp only [linCell, sub_zero, cellCoord_apply, mem_ofPred_eq, torusCell]
  constructor
  · intro h
    exact ⟨O.symm (posPart Y), h, by simp⟩
  · rintro ⟨x, hx, hxY⟩
    rw [← hxY]
    simpa using hx

lemma posPart_realVec_stokes {n : ℕ} (v : Space n) : posPart (realVec v) = v := by
  ext i; simp [posPart, realVec]

lemma latticeVec_add_stokes {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (k j : Fin n → ℤ) :
    latticeVec O ℓ (k + j) = latticeVec O ℓ k + latticeVec O ℓ j := by
  rw [latticeVec, latticeVec, latticeVec, ← map_add]
  congr 1
  ext i; simp [mul_add]

lemma realVec_add_stokes {n : ℕ} (v w : Space n) :
    (realVec (v + w) : Slot n) = realVec v + realVec w := by
  ext p
  by_cases hp : p.2 = 0 <;> simp [realVec, hp]

/-- The lattice translations as an additive homomorphism. -/
noncomputable def latticeHom {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    (Fin n → ℤ) →+ Slot n :=
  AddMonoidHom.mk' (fun k => realVec (latticeVec O ℓ k)) fun k j => by
    rw [latticeVec_add_stokes, realVec_add_stokes]

lemma cellCoord_latticeHom {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (k : Fin n → ℤ)
    (i : Fin n) : cellCoord O (latticeHom O ℓ k) i = ℓ * k i := by
  rw [cellCoord_apply]
  change O.symm (posPart (realVec (latticeVec O ℓ k))) i = _
  rw [posPart_realVec_stokes, latticeVec, O.symm_apply_apply]

lemma abs_coord_le_of_cellCoord {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {Y : Slot n} {M R : ℝ}
    (hM : ‖cellCoord O Y‖ ≤ M) (hR : ∀ i, ‖auxPart Y i‖ ≤ R) (p : Fin n × Fin 3) :
    |Y p| ≤ max (n * M) R := by
  obtain ⟨i, α⟩ := p
  have h0 : |Y (i, 0)| ≤ n * M := by
    have h1 : ‖O.symm (posPart Y)‖ ≤ Fintype.card (Fin n) * M := by
      refine norm_le_of_abs_coord_le_stokes fun j => ?_
      exact (norm_le_pi_norm (cellCoord O Y) j).trans hM
    rw [O.symm.norm_map, Fintype.card_fin] at h1
    exact (PiLp.norm_apply_le (posPart Y) i).trans h1
  have h1 : |Y (i, 1)| ≤ R := (Complex.abs_re_le_norm (auxPart Y i)).trans (hR i)
  have h2 : |Y (i, 2)| ≤ R := (Complex.abs_im_le_norm (auxPart Y i)).trans (hR i)
  fin_cases α
  · exact h0.trans (le_max_left _ _)
  · exact h1.trans (le_max_right _ _)
  · exact h2.trans (le_max_right _ _)

lemma measurableSet_posPart_cell_stokes {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    MeasurableSet {Y : Slot n | posPart Y ∈ torusCell O ℓ} := by
  rw [← linCell_cellCoord]
  exact measurableSet_linCell _ _ _

/-- The coordinates of a point of the total space in terms of its parts. -/
lemma norm_le_of_parts_stokes {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {x : Slot (n + 1)} {M R : ℝ}
    (hM : ‖cellCoord O (fiberPart x)‖ ≤ M) (hT : ‖timePart x‖ ≤ R)
    (hR : ∀ i, ‖auxPart (fiberPart x) i‖ ≤ R) :
    ‖x‖ ≤ Fintype.card (Fin (n + 1) × Fin 3) * max (n * M) R := by
  refine norm_le_of_abs_coord_le_stokes fun p => ?_
  obtain ⟨μ, α⟩ := p
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact ((PiLp.norm_apply_le (timePart x) α).trans hT).trans (le_max_right _ _)
  · exact abs_coord_le_of_cellCoord O hM hR (i, α)

lemma spaceVec_eq_add_stokes {n : ℕ} (v w : Space n) :
    (spaceVec (v + w) : Slot (n + 1)) = spaceVec v + spaceVec w := by
  ext p
  obtain ⟨μ, α⟩ := p
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [spaceVec, joinSlot]
  · by_cases hp : α = 0 <;> simp [spaceVec, joinSlot, realVec, hp]

/-- The lattice translations of the total space as an additive homomorphism. -/
noncomputable def latticeHomTotal {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    (Fin n → ℤ) →+ Slot (n + 1) :=
  AddMonoidHom.mk' (fun k => spaceVec (latticeVec O ℓ k)) fun k j => by
    rw [latticeVec_add_stokes, spaceVec_eq_add_stokes]

lemma fiberPart_spaceVec_stokes {n : ℕ} (v : Space n) :
    fiberPart (spaceVec v : Slot (n + 1)) = realVec v := by
  ext p; simp [fiberPart, spaceVec, joinSlot]

lemma timePart_spaceVec_stokes {n : ℕ} (v : Space n) : timePart (spaceVec v : Slot (n + 1)) = 0 := by
  ext p; simp [timePart, spaceVec, joinSlot]

/-- The Stokes identity as one integral over the total space, with integrability. -/
theorem integral_slotDeriv_total {n : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {g : Slot (n + 1) → ℝ} (hg : ContDiff ℝ 1 g) (hper : PeriodicOn O ℓ univ g)
    (hsupp : ∃ R : ℝ, ∀ x, g x ≠ 0 → ‖timePart x‖ ≤ R ∧ ∀ i, ‖auxPart (fiberPart x) i‖ ≤ R)
    (μ : Fin (n + 1)) (α : Fin 3) :
    IntegrableOn (slotDeriv μ α g) {x | posPart (fiberPart x) ∈ torusCell O ℓ} ∧
      ∫ x in {x | posPart (fiberPart x) ∈ torusCell O ℓ}, slotDeriv μ α g x = 0 := by
  obtain ⟨R, hR⟩ := hsupp
  have h := integral_fderiv_linCell volume ((cellCoord O).comp (fiberPartL_stokes n))
    (latticeHomTotal O ℓ) hℓ (fun k i => ?_) hg (fun x k => (hper x (mem_univ x) k).2)
    (fun M => ⟨Fintype.card (Fin (n + 1) × Fin 3) * max (n * M) R, fun x hx hM =>
      norm_le_of_parts_stokes O hM (hR x hx).1 (hR x hx).2⟩) (EuclideanSpace.single (μ, α) 1)
  · have hc : linCell ((cellCoord O).comp (fiberPartL_stokes n)) ℓ 0 =
        {x | posPart (fiberPart x) ∈ torusCell O ℓ} := by
      have h1 := congrArg (fun s => fiberPart ⁻¹' s) (linCell_cellCoord O ℓ)
      rw [← preimage_ofPred_eq (f := fun x : Slot (n + 1) => fiberPart x)
        (p := fun Y => posPart Y ∈ torusCell O ℓ), ← h1]
      ext x
      simp [linCell]
    rw [hc] at h
    exact h
  · change cellCoord O (fiberPart (spaceVec (latticeVec O ℓ k))) i = _
    rw [fiberPart_spaceVec_stokes]
    exact cellCoord_latticeHom O ℓ k i

/-- No boundary terms: the integral over one period of a partial derivative of a periodic function
with compact support in the other variables vanishes. -/
theorem integral_slotDeriv_eq_zero {n : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {g : Slot (n + 1) → ℝ} (hg : ContDiff ℝ 1 g) (hper : PeriodicOn O ℓ univ g)
    (hsupp : ∃ R : ℝ, ∀ x, g x ≠ 0 → ‖timePart x‖ ≤ R ∧ ∀ i, ‖auxPart (fiberPart x) i‖ ≤ R)
    (μ : Fin (n + 1)) (α : Fin 3) :
    ∫ z : Space 3, ∫ Y in {Y : Slot n | posPart Y ∈ torusCell O ℓ},
      slotDeriv μ α g (joinSlot z Y) = 0 := by
  obtain ⟨h1, h2⟩ := integral_slotDeriv_total hℓ hg hper hsupp μ α
  have hS : MeasurableSet {x : Slot (n + 1) | posPart (fiberPart x) ∈ torusCell O ℓ} :=
    continuous_fiberPart_stokes.measurable (measurableSet_posPart_cell_stokes O ℓ)
  have h3 := setIntegral_joinSlot_stokes hS h1
  rw [h2] at h3
  simpa only [mem_ofPred_eq, fiberPart_joinSlot] using h3

/-- The same on a fixed fiber. -/
theorem integral_slotDeriv_fiber_eq_zero {n : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {g : Slot n → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : ∀ Y k, g (Y + realVec (latticeVec O ℓ k)) = g Y)
    (hsupp : ∃ R : ℝ, ∀ Y, g Y ≠ 0 → ∀ i, ‖auxPart Y i‖ ≤ R) (μ : Fin n) (α : Fin 3) :
    ∫ Y in {Y : Slot n | posPart Y ∈ torusCell O ℓ}, slotDeriv μ α g Y = 0 := by
  obtain ⟨R, hR⟩ := hsupp
  have h := integral_fderiv_linCell volume (cellCoord O) (latticeHom O ℓ) hℓ
    (cellCoord_latticeHom O ℓ) hg hper
    (fun M => ⟨Fintype.card (Fin n × Fin 3) * max (n * M) R, fun Y hY hM =>
      norm_le_of_abs_coord_le_stokes (abs_coord_le_of_cellCoord O hM (hR Y hY))⟩)
    (EuclideanSpace.single (μ, α) 1)
  rw [linCell_cellCoord] at h
  exact h.2

end ReverseSquareKnapp
