-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.SurfaceFromSector.Tensor

/-!
# Gluing estimates for caps over a finite cover, and the range of large `h`
-/

@[expose] public section

namespace ReverseSquareKnapp.SurfaceSection

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

variable {n : ℕ}

/-- The estimate for caps with centers in `T`, for small `h`. -/
def SmallScaleEstimate (M T : Set (Space n)) (r γ : ℝ) : Prop :=
  ∀ c C₀ : ℝ, 0 < c → ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → h < h₁ →
    ∀ (m : ℕ) (θ μ : Fin m → Space n) (f : Fin m → 𝓢(Space n, ℂ)),
      IsSeparatedFamily T (c * √h) θ → (∀ j, IsUnitNormal M (θ j) (μ j)) →
      (∀ j, FourierSupportedIn (f j) (surfaceCap (θ j) (μ j) (C₀ * √h) (C₀ * h))) →
      eLpNorm (fun x => ∑ j, f j x) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal r) volume

theorem smallScaleEstimate_empty (M : Set (Space n)) (r γ : ℝ) : SmallScaleEstimate M ∅ r γ := by
  intro c C₀ _
  refine ⟨1, one_pos, 0, fun h _ _ _ m θ μ f hθ _ _ => ?_⟩
  have : IsEmpty (Fin m) := ⟨fun j => hθ.mem j⟩
  simp

theorem SmallScaleEstimate.mono {M s t : Set (Space n)} {r γ : ℝ} (hst : s ⊆ t)
    (ht : SmallScaleEstimate M t r γ) : SmallScaleEstimate M s r γ := by
  intro c C₀ hc
  obtain ⟨h₁, hh₁, A, hA⟩ := ht c C₀ hc
  exact ⟨h₁, hh₁, A, fun h h0 h1 h2 m θ μ f hθ hμ hf =>
    hA h h0 h1 h2 m θ μ f ⟨fun j => hst (hθ.mem j), hθ.separated⟩ hμ hf⟩

theorem squareFunction_nonneg {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) :
    0 ≤ squareFunction f x := Real.sqrt_nonneg _

/-- The estimate for a subfamily. -/
theorem subfamily_le {m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (J : Finset (Fin m)) {p B : ℝ≥0∞}
    (h : ∀ e : Fin J.card → Fin m, Function.Injective e → (∀ k, e k ∈ J) →
      eLpNorm (fun x => ∑ k, f (e k) x) p volume
        ≤ B * eLpNorm (squareFunction fun k => ⇑(f (e k))) p volume) :
    eLpNorm (fun x => ∑ j ∈ J, f j x) p volume
      ≤ B * eLpNorm (squareFunction fun j => ⇑(f j)) p volume := by
  let e : Fin J.card → Fin m := fun k => (J.equivFin.symm k : Fin m)
  have hsum : ∀ F : Fin m → ℝ, ∑ k, F (e k) = ∑ j ∈ J, F j := fun F => by
    rw [← Finset.sum_coe_sort J F]
    exact J.equivFin.symm.sum_comp (fun j : J => F j)
  have hsumC : ∀ F : Fin m → ℂ, ∑ k, F (e k) = ∑ j ∈ J, F j := fun F => by
    rw [← Finset.sum_coe_sort J F]
    exact J.equivFin.symm.sum_comp (fun j : J => F j)
  have h1 := h e (Subtype.val_injective.comp J.equivFin.symm.injective)
    fun k => (J.equivFin.symm k).2
  have e1 : (fun x => ∑ k, f (e k) x) = fun x => ∑ j ∈ J, f j x :=
    funext fun x => hsumC fun j => f j x
  rw [e1] at h1
  refine h1.trans ?_
  gcongr
  refine eLpNorm_mono_real
    (continuous_squareFunction fun k => (f (e k)).continuous).aestronglyMeasurable fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (squareFunction_nonneg _ _)]
  refine Real.sqrt_le_sqrt ?_
  rw [hsum fun j => ‖f j x‖ ^ 2]
  exact Finset.sum_le_univ_sum_of_nonneg fun j => by positivity

theorem SmallScaleEstimate.union {M s t : Set (Space n)} {r γ : ℝ} (hr : 1 ≤ r)
    (hs : SmallScaleEstimate M s r γ) (ht : SmallScaleEstimate M t r γ) :
    SmallScaleEstimate M (s ∪ t) r γ := by
  classical
  intro c C₀ hc
  obtain ⟨h₁, hh₁, A₁, hA₁⟩ := hs c C₀ hc
  obtain ⟨h₂, hh₂, A₂, hA₂⟩ := ht c C₀ hc
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, A₁ + A₂, fun h h0 h1 h2 m θ μ f hθ hμ hf => ?_⟩
  set J : Finset (Fin m) := Finset.univ.filter fun j => θ j ∈ s with hJ
  have b1 := subfamily_le f J (p := ENNReal.ofReal r) fun e he heJ =>
    hA₁ h h0 h1 (h2.trans_le (min_le_left _ _)) _ (θ ∘ e) (μ ∘ e) (f ∘ e)
      ⟨fun k => (Finset.mem_filter.1 (heJ k)).2, fun i j hij => hθ.separated _ _ (he.ne hij)⟩
      (fun k => hμ _) fun k => hf _
  have b2 := subfamily_le f Jᶜ (p := ENNReal.ofReal r) fun e he heJ =>
    hA₂ h h0 h1 (h2.trans_le (min_le_right _ _)) _ (θ ∘ e) (μ ∘ e) (f ∘ e)
      ⟨fun k => (hθ.mem (e k)).resolve_left fun hk =>
        Finset.mem_compl.1 (heJ k) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩),
        fun i j hij => hθ.separated _ _ (he.ne hij)⟩
      (fun k => hμ _) fun k => hf _
  have e : (fun x => ∑ j, f j x) = (fun x => ∑ j ∈ J, f j x) + fun x => ∑ j ∈ Jᶜ, f j x :=
    funext fun x => (Finset.sum_add_sum_compl J fun j => f j x).symm
  rw [e]
  refine (eLpNorm_add_le (by simpa using hr)).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  push_cast
  ring

/-- A separated family in a compact set has a bounded number of members. -/
theorem exists_card_bound {S : Set (Space n)} (hS : IsCompact S) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ N : ℕ, ∀ (m : ℕ) (θ : Fin m → Space n), IsSeparatedFamily S ϱ θ → m ≤ N := by
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1 hS.totallyBounded (ϱ / 2) (by positivity)
  refine ⟨htf.toFinset.card, fun m θ hθ => ?_⟩
  have h1 : ∀ j, ∃ y ∈ t, θ j ∈ Metric.ball y (ϱ / 2) := fun j => by
    simpa using ht (hθ.mem j)
  choose y hyt hy using h1
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have h2 := hθ.separated i j hne
    have h3 := hy i
    have h4 := hy j
    rw [← hij] at h4
    rw [Metric.mem_ball] at h3 h4
    have h5 := dist_triangle_right (θ i) (θ j) (y i)
    rw [dist_eq_norm] at h5
    linarith
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := htf.toFinset) y
    (fun j _ => by simpa using hyt j) hinj.injOn
  simpa using this

theorem norm_sum_le_squareFunction {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) :
    ‖∑ j, f j x‖ ≤ √m * squareFunction f x := by
  refine (norm_sum_le _ _).trans ?_
  rw [squareFunction, ← Real.sqrt_mul (Nat.cast_nonneg m)]
  refine Real.le_sqrt_of_sq_le ?_
  simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun j => ‖f j x‖)

/-- The estimate with few caps. -/
theorem eLpNorm_sum_le_of_card_le {m N : ℕ} (hm : m ≤ N) (f : Fin m → 𝓢(Space n, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (fun x => ∑ j, f j x) p volume
      ≤ (NNReal.sqrt N : ℝ≥0) * eLpNorm (squareFunction fun j => ⇑(f j)) p volume := by
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (continuous_finsetSum _ fun j _ => (f j).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_) p
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (squareFunction_nonneg _ _)]
  refine (norm_sum_le_squareFunction (fun j => ⇑(f j)) x).trans ?_
  gcongr
  exact squareFunction_nonneg _ _

/-- Small scales suffice on a compact set. -/
theorem surfaceEstimate_of_smallScale {M S : Set (Space n)} (hS : IsCompact S) {r γ : ℝ}
    (hγ : 0 < γ) (hsmall : SmallScaleEstimate M S r γ) : SurfaceEstimate M S r γ := by
  intro c C₀ hc
  obtain ⟨h₁, hh₁, A, hA⟩ := hsmall c C₀ hc
  obtain ⟨N, hN⟩ := exists_card_bound hS (mul_pos hc (Real.sqrt_pos.2 hh₁))
  refine ⟨A + NNReal.sqrt N, fun h h0 h1 m θ μ f hθ hμ hf => ?_⟩
  rcases lt_or_ge h h₁ with hlt | hge
  · refine (hA h h0 h1 hlt m θ μ f hθ hμ hf).trans ?_
    gcongr
    exact le_self_add
  · have hm : m ≤ N := hN m θ ⟨hθ.mem, fun i j hij =>
      (by gcongr : c * √h₁ ≤ c * √h).trans (hθ.separated i j hij)⟩
    refine (eLpNorm_sum_le_of_card_le hm f _).trans ?_
    gcongr
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (h ^ (-γ)) := by
      rw [ENNReal.one_le_ofReal]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by linarith)
    calc ((NNReal.sqrt N : ℝ≥0) : ℝ≥0∞) ≤ ((A + NNReal.sqrt N : ℝ≥0) : ℝ≥0∞) * 1 := by
          rw [mul_one]; exact_mod_cast le_add_self
      _ ≤ _ := by gcongr

end ReverseSquareKnapp.SurfaceSection
