-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Current.Average
public import ReverseSquareKnapp.Energy.Torus

/-! # Periodicity of the current -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace CurrentAux

lemma add_spaceVec_zero {m : ℕ} (x : Slot (m + 1)) (v : Space m) (α : Fin 3) :
    (x + spaceVec v) (0, α) = x (0, α) := by
  simp [spaceVec, joinSlot]

lemma add_spaceVec_succ {m : ℕ} (x : Slot (m + 1)) (v : Space m) (i : Fin m) (α : Fin 3) :
    (x + spaceVec v) (i.succ, α) = x (i.succ, α) + if α = 0 then v i else 0 := by
  simp [spaceVec, joinSlot, realVec]

lemma auxPart_add_spaceVec_current {m : ℕ} (x : Slot (m + 1)) (v : Space m) :
    auxPart (x + spaceVec v) = auxPart x := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [auxPart, add_spaceVec_zero]
  · simp only [auxPart, add_spaceVec_succ]
    simp

lemma posPart_fiberPart_add_spaceVec {m : ℕ} (x : Slot (m + 1)) (v : Space m) :
    posPart (fiberPart (x + spaceVec v)) = posPart (fiberPart x) + v := by
  ext i
  change (x + spaceVec v) (i.succ, 0) = x (i.succ, 0) + v i
  rw [add_spaceVec_succ, ite_eq_left rfl]

variable (x : Slot (d + 2)) (v : Space (d + 1))

lemma tauOf_add_spaceVec : tauOf (x + spaceVec v) = tauOf x := by
  rw [tauOf, tauOf, auxPart_add_spaceVec_current]

lemma slopeVar_add_spaceVec : slopeVar (x + spaceVec v) = slopeVar x := by
  rw [slopeVar, slopeVar, auxPart_add_spaceVec_current, tauOf_add_spaceVec]

lemma unitOf_add_spaceVec : unitOf (x + spaceVec v) = unitOf x := by
  rw [unitOf, unitOf, tauOf_add_spaceVec]

lemma passiveVar_add_spaceVec (L : CSpace d → ℂ) :
    passiveVar L (x + spaceVec v) = passiveVar L x := by
  rw [passiveVar, passiveVar, auxPart_add_spaceVec_current, tauOf_add_spaceVec,
    slopeVar_add_spaceVec]

lemma qVar_add_spaceVec (S : Setup d) : S.qVar (x + spaceVec v) = S.qVar x := by
  rw [Setup.qVar, Setup.qVar, passiveVar_add_spaceVec]

lemma wall_add_spaceVec (S : Setup d) : S.wall (x + spaceVec v) = S.wall x := by
  rw [Setup.wall, Setup.wall, slopeVar_add_spaceVec, qVar_add_spaceVec]

lemma cut_add_spaceVec (S : Setup d) : S.cut (x + spaceVec v) = S.cut x := by
  rw [Setup.cut, Setup.cut, qVar_add_spaceVec]

lemma liftCol_add_spaceVec (f : Space d → ℝ) (L : CSpace d → ℂ) (w : Space d) :
    liftCol f L w (x + spaceVec v) = liftCol f L w x := by
  rw [liftCol, liftCol, slopeVar_add_spaceVec]

lemma slotDeriv_translate {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Slot m → F} {w : Slot m} (hu : ∀ y, u (y + w) = u y) (μ : Fin m) (α : Fin 3) (y : Slot m) :
    slotDeriv μ α u (y + w) = slotDeriv μ α u y := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := y) w
  rw [slotDeriv, slotDeriv, ← h, funext hu]

lemma hessQ_translate {m : ℕ} {u : Slot m → ℝ} {w : Slot m} (hu : ∀ y, u (y + w) = u y)
    (y : Slot m) : hessQ u (y + w) = hessQ u y := by
  ext1 μ ν
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [slotDeriv_translate (slotDeriv_translate hu ν β)]

lemma modeB_add_latticeVec {O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Space d → ℝ) (a : Space (d + 1) → ℂ) {ξ : Space (d + 1)} (hξ : ξ ∈ torusFrequencies O ℓ)
    (k : Fin (d + 1) → ℤ) :
    modeB f a (x + spaceVec (latticeVec O ℓ k)) ξ = modeB f a x ξ := by
  obtain ⟨N, hN⟩ := inner_latticeVec_torusFrequency hℓ hξ k
  rw [modeB, modeB, tauOf_add_spaceVec, slopeVar_add_spaceVec, posPart_fiberPart_add_spaceVec,
    add_spaceVec_zero, inner_add_left, hN]
  congr 2
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨N, ?_⟩
  push_cast
  ring

lemma waveMat_add_latticeVec {O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Space d → ℝ) (L : CSpace d → ℂ) {Λ : Finset (Space (d + 1))}
    (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ) (a : Space (d + 1) → ℂ) (k : Fin (d + 1) → ℤ) :
    waveMat f L Λ a (x + spaceVec (latticeVec O ℓ k)) = waveMat f L Λ a x := by
  have h : waveCol f L Λ a (x + spaceVec (latticeVec O ℓ k)) = waveCol f L Λ a x := by
    funext μ
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [liftCol_add_spaceVec, unitOf_add_spaceVec, modeB_add_latticeVec x hℓ f a (hΛ ξ hξ)]
  rw [waveMat, waveMat, h]

lemma current_add_latticeVec (S : Setup d) (hℓ : 0 < S.ℓ)
    (hΛ : ∀ ξ ∈ S.Λ, ξ ∈ torusFrequencies S.O S.ℓ) (k : Fin (d + 1) → ℤ) :
    S.current (x + spaceVec (latticeVec S.O S.ℓ k)) = S.current x := by
  rw [Setup.current, Setup.current, cut_add_spaceVec,
    hessQ_translate fun y => wall_add_spaceVec y _ S]
  have h : S.avgMat (x + spaceVec (latticeVec S.O S.ℓ k)) = S.avgMat x := by
    funext μ ν
    simp only [Setup.avgMat, waveMat_add_latticeVec x hℓ S.f S.L hΛ]
  rw [h]

lemma density_add_latticeVec (S : Setup d) (hℓ : 0 < S.ℓ)
    (hΛ : ∀ ξ ∈ S.Λ, ξ ∈ torusFrequencies S.O S.ℓ) (k : Fin (d + 1) → ℤ) :
    S.density (x + spaceVec (latticeVec S.O S.ℓ k)) = S.density x := by
  have h1 : fiberHess S.wall (x + spaceVec (latticeVec S.O S.ℓ k)) = fiberHess S.wall x := by
    unfold fiberHess
    rw [hessQ_translate fun y => wall_add_spaceVec y _ S]
  have h : S.avgDensity (x + spaceVec (latticeVec S.O S.ℓ k)) = S.avgDensity x := by
    unfold Setup.avgDensity
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [Finset.sum_congr rfl fun ξ hξ => modeB_add_latticeVec x hℓ S.f _ (hΛ ξ hξ) k]
  rw [Setup.density, Setup.density, cut_add_spaceVec, h1, h]

end CurrentAux

end ReverseSquareKnapp
