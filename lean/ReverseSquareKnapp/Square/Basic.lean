-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction

/-! # The estimates of Theorems 1.2 and 3.1 as propositions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-- The periodic reverse square function estimate in `ℝⁿ` with exponent `Cn η` of the loss. -/
def PeriodicEstimate (n : ℕ) (Cn : ℝ) : Prop :=
  ∀ (φ : Space n → ℝ) (Ω K : Set (Space n)), IsHomogeneousPhase φ Ω →
    IsAngularPatch K Ω → ∀ c c₁ C₁ C₀ η L : ℝ, 0 < c → 0 < c₁ → 0 < η → η < 1 / 8 → 0 < L →
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (m : ℕ)
      (θ : Fin m → Space n) (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ),
      IsSeparatedFamily K (c * √h) θ →
      (∀ j, ∀ ξ ∈ Λ j, ξ ∈ spatialCap K h c₁ C₁ (C₀ * h ^ (1 / 2 - η)) (θ j) ∧
        ξ ∈ torusFrequencies O L) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1)
          (ENNReal.ofReal (2 * n / (n - 1)))
          ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1)))
        ≤ A * ENNReal.ofReal (h ^ (-(Cn * η))) *
          eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
            (ENNReal.ofReal (2 * n / (n - 1))) (volume.restrict (torusCell O L))

/-- The free wave estimate at the exponent `r` with loss `h^{-γ}`. -/
def FreeEstimate {n : ℕ} (φ : Space n → ℝ) (K : Set (Space n)) (r γ : ℝ) : Prop :=
  ∀ c c₁ C₁ C₀ : ℝ, 0 < c → 0 < c₁ →
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (f j) (spatialCap K h c₁ C₁ (C₀ * √h) (θ j))) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, freeWave φ z.2 (f j) z.1) (ENNReal.ofReal r)
          (volume.prod (volume.restrict (Icc (-1) 1)))
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal r) volume

/-- The space-time sector estimate at the exponent `r` with loss `h^{-γ}`. -/
def SectorEstimate {n : ℕ} (φ : Space n → ℝ) (K : Set (Space n)) (r γ : ℝ) : Prop :=
  ∀ c c₁ C₁ C₀ : ℝ, 0 < c → 0 < c₁ →
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (g : Fin m → 𝓢(WithLp 2 (Space n × ℝ), ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (g j) (sector φ (spatialCap K h c₁ C₁ (C₀ * √h) (θ j)) C₀)) →
      eLpNorm (fun z => ∑ j, g j z) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume

/-- The estimate for caps on a hypersurface at the exponent `r` with loss `h^{-γ}`. -/
def SurfaceEstimate {n : ℕ} (M S : Set (Space n)) (r γ : ℝ) : Prop :=
  ∀ c C₀ : ℝ, 0 < c →
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ ν : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily S (c * √h) θ →
      (∀ j, IsUnitNormal M (θ j) (ν j)) →
      (∀ j, FourierSupportedIn (f j) (surfaceCap (θ j) (ν j) (C₀ * √h) (C₀ * h))) →
      eLpNorm (fun x => ∑ j, f j x) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal r) volume

/-- The estimate for sectors of a general cone at the exponent `r` with loss `h^{-γ}`. -/
def ConeEstimate {n : ℕ} (Γ K : Set (Space (n + 1))) (r γ : ℝ) : Prop :=
  ∀ c c₁ C₁ C₀ : ℝ, 0 < c → 0 < c₁ →
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ ν : Fin m → Space (n + 1))
      (g : Fin m → 𝓢(Space (n + 1), ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, IsUnitNormal Γ (θ j) (ν j)) →
      (∀ j, FourierSupportedIn (g j) (coneSector (θ j) (ν j) h c₁ C₁ C₀)) →
      eLpNorm (fun z => ∑ j, g j z) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume

end ReverseSquareKnapp
