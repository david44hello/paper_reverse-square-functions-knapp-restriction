-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.ExponentTwo

/-! # Gluing estimates for sectors of a cone over finitely many pieces -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-! ### Subfamilies -/

section Subfamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem squareFunction_apply_nonneg {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) :
    0 ≤ squareFunction f x := Real.sqrt_nonneg _

/-- A subfamily has a smaller square function. -/
theorem squareFunction_comp_le {α : Type*} {m k : ℕ} (f : Fin m → α → ℂ) {e : Fin k → Fin m}
    (he : Function.Injective e) (x : α) :
    squareFunction (fun i => f (e i)) x ≤ squareFunction f x := by
  classical
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := e) (f := fun j => ‖f j x‖ ^ 2)
    fun i _ j _ hij => he hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

theorem eLpNorm_squareFunction_comp_le {m k : ℕ} (g : Fin m → 𝓢(E, ℂ)) {e : Fin k → Fin m}
    (he : Function.Injective e) (p : ℝ≥0∞) :
    eLpNorm (squareFunction fun i => ⇑(g (e i))) p volume
      ≤ eLpNorm (squareFunction fun j => ⇑(g j)) p volume := by
  refine eLpNorm_mono (continuous_squareFunction fun i => g (e i)).aestronglyMeasurable fun x => ?_
  rw [Real.norm_of_nonneg (squareFunction_apply_nonneg _ _),
    Real.norm_of_nonneg (squareFunction_apply_nonneg _ _)]
  exact squareFunction_comp_le (fun j => ⇑(g j)) he x

/-- The trivial bound for families with at most `N` members. -/
theorem eLpNorm_sum_le_of_card_le {m N : ℕ} (hN : m ≤ N) (g : Fin m → 𝓢(E, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (fun z => ∑ j, g j z) p volume
      ≤ (NNReal.sqrt N : ℝ≥0) * eLpNorm (squareFunction fun j => ⇑(g j)) p volume := by
  have hc : Continuous fun z => ∑ j, g j z := continuous_finsetSum _ fun j _ => (g j).continuous
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := NNReal.sqrt N)
    hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_) p).trans_eq
      (by rw [ENNReal.smul_def, smul_eq_mul])
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.norm_of_nonneg (squareFunction_apply_nonneg _ _), squareFunction,
    ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖∑ j, g j z‖ ^ 2 ≤ (∑ j, ‖g j z‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (Finset.univ : Finset (Fin m)).card * ∑ j, ‖g j z‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ j, ‖g j z‖ ^ 2 := by
        have : ((Finset.univ : Finset (Fin m)).card : ℝ) ≤ N := by simpa using hN
        gcongr

end Subfamily

/-! ### Operations on the set of directions -/

section Cone

variable {n : ℕ} {Γ K K₁ K₂ : Set (Space (n + 1))} {r γ : ℝ}

theorem IsSeparatedFamily.comp {n m k : ℕ} {K K' : Set (Space n)} {ϱ : ℝ} {θ : Fin m → Space n}
    (hθ : IsSeparatedFamily K ϱ θ) {e : Fin k → Fin m} (he : Function.Injective e)
    (hK : ∀ i, θ (e i) ∈ K') : IsSeparatedFamily K' ϱ (fun i => θ (e i)) :=
  ⟨hK, fun _ _ hij => hθ.separated _ _ (he.ne hij)⟩

theorem coneEstimate_empty : ConeEstimate Γ ∅ r γ := by
  intro c c₁ C₁ C₀ _ _
  refine ⟨0, fun h _ _ m θ ν g hθ _ _ => ?_⟩
  have : IsEmpty (Fin m) := ⟨fun j => (hθ.mem j).elim⟩
  simp

theorem ConeEstimate.mono (h : ConeEstimate Γ K₂ r γ) (hK : K₁ ⊆ K₂) :
    ConeEstimate Γ K₁ r γ := by
  intro c c₁ C₁ C₀ hc hc₁
  obtain ⟨A, hA⟩ := h c c₁ C₁ C₀ hc hc₁
  exact ⟨A, fun h h0 h1 m θ ν g hθ => hA h h0 h1 m θ ν g ⟨fun j => hK (hθ.mem j), hθ.separated⟩⟩

theorem ConeEstimate.union (hr : 1 ≤ r) (h₁ : ConeEstimate Γ K₁ r γ) (h₂ : ConeEstimate Γ K₂ r γ) :
    ConeEstimate Γ (K₁ ∪ K₂) r γ := by
  classical
  intro c c₁ C₁ C₀ hc hc₁
  obtain ⟨A₁, hA₁⟩ := h₁ c c₁ C₁ C₀ hc hc₁
  obtain ⟨A₂, hA₂⟩ := h₂ c c₁ C₁ C₀ hc hc₁
  refine ⟨A₁ + A₂, fun h h0 h1 m θ ν g hθ hν hg => ?_⟩
  let S : Finset (Fin m) := Finset.univ.filter fun j => θ j ∈ K₁
  let e₁ : Fin S.card → Fin m := S.orderEmbOfFin rfl
  let e₂ : Fin Sᶜ.card → Fin m := Sᶜ.orderEmbOfFin rfl
  have he₁ : Function.Injective e₁ := (S.orderEmbOfFin rfl).injective
  have he₂ : Function.Injective e₂ := (Sᶜ.orderEmbOfFin rfl).injective
  have hm₁ : ∀ i, θ (e₁ i) ∈ K₁ := fun i => by
    have := S.orderEmbOfFin_mem rfl i
    exact (Finset.mem_filter.1 this).2
  have hm₂ : ∀ i, θ (e₂ i) ∈ K₂ := fun i => by
    have := Finset.mem_compl.1 (Sᶜ.orderEmbOfFin_mem rfl i)
    refine (hθ.mem (e₂ i)).resolve_left fun hh => this ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩
  have hsum : ∀ (T : Finset (Fin m)) z,
      ∑ i, g (T.orderEmbOfFin rfl i) z = ∑ j ∈ T, g j z := by
    intro T z
    rw [← Finset.sum_image (s := Finset.univ) (g := T.orderEmbOfFin rfl) (f := fun j => g j z)
      fun i _ j _ hij => (T.orderEmbOfFin rfl).injective hij, Finset.image_orderEmbOfFin_univ]
  have hsplit : (fun z => ∑ j, g j z)
      = (fun z => ∑ i, g (e₁ i) z) + fun z => ∑ i, g (e₂ i) z := by
    ext z
    rw [Pi.add_apply, hsum S z, hsum Sᶜ z, Finset.sum_add_sum_compl]
  have b₁ := hA₁ h h0 h1 _ (fun i => θ (e₁ i)) (fun i => ν (e₁ i)) (fun i => g (e₁ i))
    (hθ.comp he₁ hm₁) (fun i => hν _) (fun i => hg _)
  have b₂ := hA₂ h h0 h1 _ (fun i => θ (e₂ i)) (fun i => ν (e₂ i)) (fun i => g (e₂ i))
    (hθ.comp he₂ hm₂) (fun i => hν _) (fun i => hg _)
  rw [hsplit]
  refine (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hr)).trans ?_
  calc _ ≤ _ + _ := add_le_add b₁ b₂
    _ ≤ A₁ * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume +
        A₂ * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume := by
        gcongr
        · exact eLpNorm_squareFunction_comp_le g he₁ _
        · exact eLpNorm_squareFunction_comp_le g he₂ _
    _ = _ := by
        push_cast
        ring

/-- An estimate near every point of a compact set gives the estimate on the set. -/
theorem coneEstimate_of_locally (hr : 1 ≤ r) (hK : IsCompact K)
    (h : ∀ ζ₀ ∈ K, ∃ V ∈ 𝓝 ζ₀, ConeEstimate Γ (K ∩ V) r γ) :
    ConeEstimate Γ K r γ := by
  refine hK.induction_on (p := fun S => ConeEstimate Γ S r γ) coneEstimate_empty
    (fun S T hST hT => hT.mono hST) (fun S T hS hT => hS.union hr hT) fun ζ hζ => ?_
  obtain ⟨V, hV, hE⟩ := h ζ hζ
  exact ⟨K ∩ V, inter_mem_nhdsWithin _ hV, hE⟩

/-- Families of unit vectors separated at a scale bounded below are bounded. -/
theorem exists_card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ (m : ℕ) (θ : Fin m → E), (∀ j, ‖θ j‖ = 1) →
      (∀ i j, i ≠ j → c ≤ ‖θ i - θ j‖) → m ≤ N := by
  obtain ⟨N, hN⟩ := exists_card_near_le (E := E) hc 1
  refine ⟨N, fun m θ h1 hθ => ?_⟩
  have := hN 1 one_pos m θ (by simpa using hθ) 0
  simpa [h1] using this

/-- It suffices to prove the cone estimate for small `h`. -/
theorem coneEstimate_of_small (hγ : 0 ≤ γ) (hK : ∀ θ ∈ K, ‖θ‖ = 1)
    (H : ∀ c c₁ C₁ C₀ : ℝ, 0 < c → 0 < c₁ → ∃ (h₀ : ℝ) (A : ℝ≥0), 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < 1 → h < h₀ → ∀ (m : ℕ) (θ ν : Fin m → Space (n + 1))
        (g : Fin m → 𝓢(Space (n + 1), ℂ)), IsSeparatedFamily K (c * √h) θ →
        (∀ j, IsUnitNormal Γ (θ j) (ν j)) →
        (∀ j, FourierSupportedIn (g j) (coneSector (θ j) (ν j) h c₁ C₁ C₀)) →
        eLpNorm (fun z => ∑ j, g j z) (ENNReal.ofReal r) volume
          ≤ A * ENNReal.ofReal (h ^ (-γ)) *
            eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume) :
    ConeEstimate Γ K r γ := by
  intro c c₁ C₁ C₀ hc hc₁
  obtain ⟨h₀, A, hh₀, hA⟩ := H c c₁ C₁ C₀ hc hc₁
  obtain ⟨N, hN⟩ := exists_card_le_of_separated (E := Space (n + 1)) (c := c * √h₀) (by positivity)
  refine ⟨max A (NNReal.sqrt N), fun h h0 h1 m θ ν g hθ hν hg => ?_⟩
  rcases lt_or_ge h h₀ with hlt | hge
  · refine (hA h h0 h1 hlt m θ ν g hθ hν hg).trans ?_
    gcongr
    exact le_max_left _ _
  · have hm : m ≤ N := hN m θ (fun j => hK _ (hθ.mem j)) fun i j hij =>
      le_trans (by gcongr) (hθ.separated i j hij)
    refine (eLpNorm_sum_le_of_card_le hm g _).trans ?_
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (h ^ (-γ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by linarith))
    gcongr
    calc ((NNReal.sqrt N : ℝ≥0) : ℝ≥0∞) ≤ (max A (NNReal.sqrt N) : ℝ≥0) := by
          exact_mod_cast le_max_right _ _
      _ = (max A (NNReal.sqrt N) : ℝ≥0) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr

end Cone

end ReverseSquareKnapp
