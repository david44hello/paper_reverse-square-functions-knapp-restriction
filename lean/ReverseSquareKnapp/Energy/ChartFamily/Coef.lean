-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.ChartFamily.Poly

/-! # Taylor coefficients of the rotated phase -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ContDiff RealInnerProductSpace

namespace ChartFam

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor coefficients of degrees `2, …, N + 1` of `v ↦ φ (θ + J v)` at the origin. -/
noncomputable def coefT (φ : E → ℝ) (θ : E) (J : Space d →ₗᵢ[ℝ] E) (N : ℕ) : Idx N d → ℝ :=
  fun i => (((i.1 : ℕ) + 2).factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ ((i.1 : ℕ) + 2) φ θ (fun j => J (EuclideanSpace.single (i.2 j) 1))

theorem polyR_coefT (φ : E → ℝ) (θ : E) (J : Space d →ₗᵢ[ℝ] E) (N : ℕ) (v : Space d) :
    polyR (coefT φ θ J N, v) = ∑ k : Fin N, (((k : ℕ) + 2).factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ ((k : ℕ) + 2) φ θ (fun _ => J v) := by
  have hv : v = ∑ j, v j • (EuclideanSpace.single j (1 : ℝ) : Space d) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hJ : J v = ∑ j, v j • J (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul]
  unfold polyR
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hJ, ContinuousMultilinearMap.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [coefT, smul_eq_mul]
  ring

/-- The Hessian of the Taylor polynomial at the origin is the Hessian of the phase. -/
theorem hessian_coefT (φ : E → ℝ) (θ : E) (J : Space d →ₗᵢ[ℝ] E) (N : ℕ) (w : Space d) :
    iteratedFDeriv ℝ 2 (fun v => polyR (coefT φ θ J (N + 1), v)) 0 (fun _ => w)
      = iteratedFDeriv ℝ 2 φ θ (fun _ => J w) := by
  rw [iteratedFDeriv_two_line (contDiff_polyR_right _)]
  have h1 : (fun s : ℝ => polyR (coefT φ θ J (N + 1), s • w)) =
      fun s : ℝ => ∑ k : Fin (N + 1), ((((k : ℕ) + 2).factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ ((k : ℕ) + 2) φ θ (fun _ => J w)) * s ^ ((k : ℕ) + 2) := by
    funext s
    rw [polyR_coefT]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := (iteratedFDeriv ℝ ((k : ℕ) + 2) φ θ).map_smul_univ (fun _ => s) (fun _ => J w)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    rw [map_smul, h2]
    ring
  rw [h1, deriv_deriv_sum_pow]
  have h3 : ((Nat.factorial (((0 : Fin (N + 1)) : ℕ) + 2) : ℕ) : ℝ) = 2 := by simp [Nat.factorial]
  rw [h3, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rfl

/-- The Taylor coefficients are bounded, uniformly on a compact set and over all isometric frames. -/
theorem exists_coefT_bound {φ : E → ℝ} {Ω K : Set E} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (N : ℕ) :
    ∃ M : ℝ, ∀ θ ∈ K, ∀ J : Space d →ₗᵢ[ℝ] E, ‖coefT φ θ J N‖ ≤ M := by
  have h1 : ∀ k : ℕ, ∃ B : ℝ, ∀ θ ∈ K, ‖iteratedFDeriv ℝ k φ θ‖ ≤ B := fun k => by
    have hcont : ContinuousOn (iteratedFDeriv ℝ k φ) Ω :=
      (hφ.continuousOn_iteratedFDerivWithin (natCast_le_infty_cf k) hΩ.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen _ hΩ hx).symm
    exact hK.exists_bound_of_continuousOn (hcont.mono hKΩ)
  choose B hB using h1
  refine ⟨∑ k : Fin N, |B ((k : ℕ) + 2)|, fun θ hθ J => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  intro i
  have h2 := (iteratedFDeriv ℝ ((i.1 : ℕ) + 2) φ θ).le_opNorm
    (fun j => J (EuclideanSpace.single (i.2 j) 1))
  have h0 : ∀ j : Fin d, ‖(EuclideanSpace.single j (1 : ℝ) : Space d)‖ = 1 := fun j => by simp
  simp only [LinearIsometry.norm_map, h0, Finset.prod_const_one, mul_one] at h2
  have h3 : ‖(((i.1 : ℕ) + 2).factorial : ℝ)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  calc ‖coefT φ θ J N i‖ = ‖(((i.1 : ℕ) + 2).factorial : ℝ)⁻¹‖ * ‖iteratedFDeriv ℝ ((i.1 : ℕ) + 2) φ θ
        (fun j => J (EuclideanSpace.single (i.2 j) 1))‖ := norm_mul _ _
    _ ≤ 1 * |B ((i.1 : ℕ) + 2)| := by
        gcongr
        exact (h2.trans (hB _ θ hθ)).trans (le_abs_self _)
    _ = |B ((i.1 : ℕ) + 2)| := one_mul _
    _ ≤ _ := Finset.single_le_sum (f := fun k : Fin N => |B ((k : ℕ) + 2)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i.1)

/-- The Hessian of a homogeneous phase is uniformly positive on `θ^⊥` for `θ` in a compact patch. -/
theorem exists_hessian_lower {n : ℕ} {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ θ ∈ K, ∀ u : Space n, ⟪θ, u⟫ = 0 →
      2 * c₁ * ‖u‖ ^ 2 ≤ iteratedFDeriv ℝ 2 φ θ (fun _ => u) := by
  set S : Set (Space n × Space n) := (K ×ˢ Metric.sphere 0 1) ∩ {p | ⟪p.1, p.2⟫ = 0} with hS
  have hSc : IsCompact S := (hK.isCompact.prod (isCompact_sphere _ _)).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 φ) Ω :=
    (hφ.smooth.continuousOn_iteratedFDerivWithin (natCast_le_infty_cf 2)
      hφ.isOpen.uniqueDiffOn).congr
      fun x hx => (iteratedFDerivWithin_of_isOpen _ hφ.isOpen hx).symm
  have hF : ContinuousOn (fun p : Space n × Space n => iteratedFDeriv ℝ 2 φ p.1 (fun _ => p.2)) S := by
    have h1 : ContinuousOn (fun p : Space n × Space n => iteratedFDeriv ℝ 2 φ p.1) S :=
      hcont.comp continuousOn_fst fun p hp => hK.subset hp.1.1
    have h2 : ContinuousOn (fun p : Space n × Space n => (fun _ : Fin 2 => p.2)) S := by fun_prop
    exact h1.eval h2
  have hpos : ∀ p ∈ S, (0 : ℝ) < iteratedFDeriv ℝ 2 φ p.1 (fun _ => p.2) := by
    rintro ⟨θ, u⟩ ⟨⟨hθ, hu⟩, hθu⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have := hφ.hessian θ (hK.subset hθ) u hθu hu0
    rwa [vec_eta] at this
  obtain ⟨a, ha, h⟩ := hSc.exists_forall_le' hF hpos
  refine ⟨a / 2, by positivity, fun θ hθ u hu => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    have h1 := (iteratedFDeriv ℝ 2 φ θ).map_zero
    have h2 : (iteratedFDeriv ℝ 2 φ θ) (fun _ => (0 : Space n)) = 0 := h1
    rw [h2]; simp
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hmem : (θ, ‖u‖⁻¹ • u) ∈ S := by
    refine ⟨⟨hθ, ?_⟩, ?_⟩
    · simp [norm_smul, hun]
    · simp [inner_smul_right, hu]
  have h1 := h _ hmem
  have h2 := (iteratedFDeriv ℝ 2 φ θ).map_smul_univ (fun _ => ‖u‖) (fun _ => ‖u‖⁻¹ • u)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_smul,
    mul_inv_cancel₀ hun, one_smul] at h2
  rw [h2]
  have h3 : 0 ≤ ‖u‖ ^ 2 := by positivity
  simp only at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-! ### The frame of slopes -/

/-- The embedding `v ↦ (v, 0)`. -/
noncomputable def baseEmb (d : ℕ) : Space d →ₗᵢ[ℝ] Space (d + 1) where
  toFun v := WithLp.toLp 2 (Fin.snoc (fun j => v j) 0 : Fin (d + 1) → ℝ)
  map_add' v w := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' t v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  norm_map' v := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]

theorem ofSlope_one (v : Space d) :
    ofSlope 1 v = EuclideanSpace.single (Fin.last d) 1 + baseEmb d v := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [ofSlope, baseEmb]
  · simp [ofSlope, baseEmb, Fin.castSucc_ne_last]

theorem inner_last_baseEmb (v : Space d) :
    ⟪(EuclideanSpace.single (Fin.last d) 1 : Space (d + 1)), baseEmb d v⟫ = 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [baseEmb]

end ChartFam

end ReverseSquareKnapp
