-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic
public import ReverseSquareKnapp.Square.SurfaceFromSector.Cap
public import ReverseSquareKnapp.Square.SurfaceFromSector.Cover

/-! # Hypersurfaces as sections of cones -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

namespace SurfaceSection

theorem direction_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (x : Space n) :
    direction (a • x) = direction x := by
  rw [direction, direction, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

/-- The estimate for caps centered near a point of `M` with definite second fundamental form. -/
theorem exists_local_estimate {n : ℕ} {M : Set (Space n)} {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ (φ : Space n → ℝ) (Ω K : Set (Space n)), IsHomogeneousPhase φ Ω →
      IsAngularPatch K Ω → ∀ γ : ℝ, 0 < γ → SectorEstimate φ K r γ) {γ : ℝ} (hγ : 0 < γ)
    {ω₀ : Space n} (hω₀ : ω₀ ∈ M) (hdef : HasDefiniteSecondForm M ω₀) :
    ∃ V : Set (Space n), IsOpen V ∧ ω₀ ∈ V ∧ SmallScaleEstimate M (M ∩ V) r γ := by
  obtain ⟨ν, φ, Ω, K, V, L, C₁, hν, hφ, hK, hV, hωV, hL, hdirK, hsep, hcap⟩ :=
    exists_local_chart hω₀ hdef
  refine ⟨V, hV, hωV, fun c C₀ hc => ?_⟩
  obtain ⟨h₁, C, hh₁, hcapC⟩ := hcap C₀
  obtain ⟨A, hA⟩ := h φ Ω K hφ hK γ hγ (c / L) (1 / 2) C₁ C (by positivity) (by norm_num)
  refine ⟨h₁, hh₁, A, fun h h0 h1 h2 m θ μ f hθ hμ hf => ?_⟩
  have hr0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨Lf, B, hB0, hBt, hsupp, hsum, hsq⟩ :=
    exists_lift hν h0 hr0 ENNReal.ofReal_ne_top
  have key := hA h h0 h1 m (fun j => direction (conePoint ν (θ j) 1)) (fun j => Lf (f j))
    ⟨fun j => hdirK _ (hθ.mem j), fun i j hij => ?_⟩ fun j ζ hζ => ?_
  · rw [hsum, hsq, mul_left_comm] at key
    exact (ENNReal.mul_le_mul_iff_right hB0 hBt).1 key
  · have h3 := (hθ.separated i j hij).trans (hsep _ (hθ.mem i) _ (hθ.mem j))
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    linarith
  · obtain ⟨x, s, hx, hs, hζ1, hζ2⟩ := hsupp (f j) ζ hζ
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ :=
      hcapC h h0 h2 (θ j) (hθ.mem j) (μ j) (hμ j) x (hf j x hx) s hs
    have e1 : h • ζ.fst = conePoint ν x s := hζ1
    have e2 : ζ.fst = h⁻¹ • conePoint ν x s := by
      rw [← e1, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
    have e3 : h * ‖ζ.fst‖ = ‖conePoint ν x s‖ := by
      rw [← e1, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    have e4 : ‖ζ.fst‖⁻¹ • ζ.fst = direction (conePoint ν x s) := by
      rw [← e1, direction_smul h0]; rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rwa [e3]
    · rwa [e3]
    · rwa [e4]
    · rwa [e4]
    · have e5 : ζ.snd + φ ζ.fst = h⁻¹ * (⟪x, ν⟫ + φ (conePoint ν x s)) := by
        rw [e2, hφ.homogeneous _ (inv_pos.2 h0) _ p1, ← hζ2]
        field_simp
      rw [e5, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_comm h C]
      exact p6

end SurfaceSection

theorem surfaceEstimate_of_sector {n : ℕ} (hn : 2 ≤ n) {M S : Set (Space n)}
    (hS : IsEllipticPatch M S) {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ (φ : Space n → ℝ) (Ω K : Set (Space n)), IsHomogeneousPhase φ Ω →
      IsAngularPatch K Ω → ∀ γ : ℝ, 0 < γ → SectorEstimate φ K r γ) {γ : ℝ} (hγ : 0 < γ) :
    SurfaceEstimate M S r γ := by
  refine SurfaceSection.surfaceEstimate_of_smallScale hS.isCompact hγ ?_
  refine hS.isCompact.induction_on (p := fun T => SurfaceSection.SmallScaleEstimate M T r γ)
    (SurfaceSection.smallScaleEstimate_empty M r γ) (fun s t hst ht => ht.mono hst)
    (fun s t hs ht => hs.union (by linarith) ht) fun ω₀ hω₀ => ?_
  obtain ⟨V, hV, hωV, hest⟩ :=
    SurfaceSection.exists_local_estimate hr h hγ (hS.subset hω₀) (hS.definite ω₀ hω₀)
  exact ⟨S ∩ V, inter_mem_nhdsWithin S (hV.mem_nhds hωV),
    hest.mono (inter_subset_inter_left V hS.subset)⟩

end ReverseSquareKnapp
