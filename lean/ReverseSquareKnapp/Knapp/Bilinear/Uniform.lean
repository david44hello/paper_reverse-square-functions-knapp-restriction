-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Gluing
public import ReverseSquareKnapp.Knapp.Bilinear.Norms
public import ReverseSquareKnapp.Knapp.Bilinear.Phase
public import ReverseSquareKnapp.Knapp.Bilinear.Scaling

/-! # Uniform bilinear bounds in rescaled coordinates -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ} {ψ : Space d → ℝ}

theorem eq_zero_of_le_indicator {A : Set (Space d)} {g : Space d → ℂ}
    (hb : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) {v : Space d} (hv : v ∉ A) : g v = 0 := by
  have := hb v
  rw [indicator_of_notMem hv] at this
  exact norm_le_zero_iff.1 this

theorem le_one_of_le_indicator {A : Set (Space d)} {g : Space d → ℂ}
    (hb : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) (v : Space d) : ‖g v‖ ≤ 1 :=
  (hb v).trans (indicator_le_self' (fun _ _ => zero_le_one) v)

/-- The diagonal bound for all rescaled phases at small scales near the origin. -/
theorem exists_diagonal_bound (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1)) {δ : ℝ}
    (hψ : IsConvexPhase ψ δ) {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ≥0, ∀ (z : Space d) (R : ℝ), ‖z‖ ≤ ρ → 0 < R → R ≤ ρ →
      ∀ (A : Set (Space d)) (g : Space d → ℂ), MeasurableSet A →
        A ⊆ Metric.closedBall 0 √d → Measurable g →
        (∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) →
        eLpNorm (graphExtension (rescaledPhase ψ z R) univ g) (ENNReal.ofReal s) volume
          ≤ C * volume A ^ (1 / s) := by
  have hδ := hψ.pos
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have hsq : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdpos
  set l : ℝ := δ / (√d + 2) with hl
  have hl0 : 0 < l := by positivity
  have hlδ : l * (√d + 2) = δ := div_mul_cancel₀ _ (by positivity)
  have hmem : ∀ v ∈ Metric.ball (0 : Space d) (√d + 2),
      (0 : Space d) + l • v ∈ Metric.ball (0 : Space d) δ := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    rw [zero_add, norm_smul, Real.norm_of_nonneg hl0.le, ← hlδ]
    gcongr
  have hsm : ∀ v ∈ Metric.ball (0 : Space d) δ, ContDiffAt ℝ ∞ ψ v := fun v hv =>
    hψ.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
  obtain ⟨C, hC⟩ := uniform_diagonal (ψ := rescaledPhase ψ 0 l)
    (Ω := Metric.ball 0 (√d + 2)) (Z := Metric.closedBall 0 1) (ϱ := √d) hd hChen
    Metric.isOpen_ball
    (fun v hv => (contDiffAt_rescaledPhase (hsm _ (hmem v hv))).contDiffWithinAt)
    (fun v hv w hw => by
      rw [iteratedFDeriv_rescaledPhase hl0.ne' (hsm _ (hmem v hv)) 0, pow_zero, one_smul]
      exact hψ.hessian _ (hmem v hv) w hw)
    (isCompact_closedBall _ _) hsq
    (fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      refine Metric.closedBall_subset_ball' ?_
      rw [dist_zero_right]; linarith) hs
  refine ⟨l, hl0, C, fun z R hz hR hRl A g hA hAs hg hb => ?_⟩
  have hz' : l⁻¹ • z ∈ Metric.closedBall (0 : Space d) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le]
    exact (inv_mul_le_one₀ hl0).2 hz
  have hr' : R / l ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hl0).2 hRl⟩
  have hlz : l • l⁻¹ • z = z := by rw [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
  have hzδ : z ∈ Metric.ball (0 : Space d) δ := by
    rw [mem_ball_zero_iff]
    refine hz.trans_lt ?_
    rw [← hlδ]; nlinarith
  have hphase : rescaledPhase (rescaledPhase ψ 0 l) (l⁻¹ • z) (R / l) = rescaledPhase ψ z R := by
    rw [rescaledPhase_rescaledPhase hl0.ne' hr'.1.ne'
      (by rw [hlz]; exact (hsm z hzδ).differentiableAt (by simp)), hlz, mul_div_cancel₀ _ hl0.ne']
  have hle := eLpNorm_le_of_indicator (μ := volume.restrict (Metric.closedBall (0 : Space d) √d))
    hA hg hb hs0
  have hle2 : volume.restrict (Metric.closedBall (0 : Space d) √d) A ^ (1 / s) ≤
      volume A ^ (1 / s) := by
    gcongr
    exact Measure.restrict_le_self
  have hfin : volume A ^ (1 / s) < ⊤ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    exact ((measure_mono hAs).trans_lt measure_closedBall_lt_top).ne
  have hmain := hC _ hz' _ hr' g ((hle.trans hle2).trans_lt hfin)
  rw [hphase] at hmain
  have hext : graphExtension (rescaledPhase ψ z R) (Metric.closedBall 0 √d) g =
      graphExtension (rescaledPhase ψ z R) univ g := by
    ext1 X
    exact graphExtension_eq_univ
      (fun v hv => eq_zero_of_le_indicator hb fun h => hv (hAs h)) X
  rw [hext] at hmain
  refine hmain.trans ?_
  gcongr
  exact hle.trans hle2

/-- The bilinear bound in the normalization `e^{i(x·y + tΦ(y))}`. -/
theorem exists_bilinear_bound (hTVV : TaoVargasVegaBilinear d) :
    ∃ (N : ℕ) (ε : ℝ) (C : ℝ≥0), 0 < ε ∧
    ∀ Φ : Space d → ℝ, IsEllipticPhase (2 * (√d + 1) ^ 2) N ε Φ →
    ∀ p₁ p₂ : Space d,
      closedCube p₁ (1 / 5) ⊆ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 →
      closedCube p₂ (1 / 5) ⊆ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 →
      (∀ v ∈ closedCube p₁ (1 / 5), ∀ w ∈ closedCube p₂ (1 / 5), 1 / 5 ≤ ‖v - w‖) →
    ∀ (A₁ A₂ : Set (Space d)) (g₁ g₂ : Space d → ℂ), MeasurableSet A₁ → MeasurableSet A₂ →
      A₁ ⊆ closedCube p₁ (1 / 5) → A₂ ⊆ closedCube p₂ (1 / 5) → Measurable g₁ → Measurable g₂ →
      (∀ v, ‖g₁ v‖ ≤ A₁.indicator (fun _ => (1 : ℝ)) v) →
      (∀ v, ‖g₂ v‖ ≤ A₂.indicator (fun _ => (1 : ℝ)) v) →
      AEStronglyMeasurable
        (fun X => graphExtension Φ univ g₁ X * graphExtension Φ univ g₂ X) volume →
      eLpNorm (fun X => graphExtension Φ univ g₁ X * graphExtension Φ univ g₂ X) 2 volume
        ≤ C * (volume A₁ ^ ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1))) *
          volume A₂ ^ ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1)))) := by
  obtain ⟨N, ε, C, hε, hC⟩ := hTVV (2 * (√d + 1) ^ 2) (1 / 5) (by positivity) (by norm_num)
  obtain ⟨K, hK⟩ := eLpNorm_two_le_comp_smul d (c := -(2 * Real.pi))
    (by have := Real.pi_pos; simp [this.ne'])
  refine ⟨N, ε, K * C, hε, fun Φ hΦ p₁ p₂ hp₁ hp₂ hsep A₁ A₂ g₁ g₂ hA₁ hA₂ hAp₁ hAp₂ hg₁ hg₂
    hb₁ hb₂ hmeas => ?_⟩
  have h1 := hC Φ hΦ p₁ p₂ (1 / 5) (1 / 5) le_rfl le_rfl hp₁ hp₂ hsep g₁ g₂ hg₁ hg₂
    ⟨1, fun v => ⟨le_one_of_le_indicator hb₁ v, le_one_of_le_indicator hb₂ v⟩⟩
  have hd0 : (0 : ℝ) < 3 * ((d : ℝ) + 1) - 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hexp : (0 : ℝ) < 4 * ((d : ℝ) + 1) / (3 * ((d : ℝ) + 1) - 2) := by positivity
  have hrhs : ∀ (p : Space d) (A : Set (Space d)) (g : Space d → ℂ), MeasurableSet A →
      Measurable g → (∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) →
      eLpNorm g (ENNReal.ofReal (4 * ((d : ℝ) + 1) / (3 * ((d : ℝ) + 1) - 2)))
        (volume.restrict (closedCube p (1 / 5))) ≤
        volume A ^ ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1))) := by
    intro p A g hA hg hb
    refine (eLpNorm_le_of_indicator hA hg hb hexp).trans ?_
    rw [one_div_div]
    gcongr
    exact Measure.restrict_le_self
  have hlhs : ∀ (p : Space d) (A : Set (Space d)) (g : Space d → ℂ), A ⊆ closedCube p (1 / 5) →
      (∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) → ∀ X : Space d × ℝ,
      ∫ y in closedCube p (1 / 5), cexp (-(2 * Real.pi * I * (⟪X.1, y⟫ + X.2 * Φ y : ℝ))) * g y =
        graphExtension Φ univ g (-(2 * Real.pi) • X) := by
    intro p A g hA hb X
    rw [← graphExtension_eq_univ (D := closedCube p (1 / 5))
      (fun v hv => eq_zero_of_le_indicator hb fun h => hv (hA h)), graphExtension]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, smul_eq_mul, conj_trivial]
    congr 2
    push_cast
    ring
  simp only [hlhs p₁ A₁ g₁ hAp₁ hb₁, hlhs p₂ A₂ g₂ hAp₂ hb₂] at h1
  calc eLpNorm (fun X => graphExtension Φ univ g₁ X * graphExtension Φ univ g₂ X) 2 volume
      ≤ K * eLpNorm (fun X : Space d × ℝ => graphExtension Φ univ g₁ (-(2 * Real.pi) • X) *
          graphExtension Φ univ g₂ (-(2 * Real.pi) • X)) 2 volume := hK _ hmeas
    _ ≤ K * (C * (volume A₁ ^ ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1))) *
          volume A₂ ^ ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1))))) := by
        gcongr
        refine h1.trans ?_
        rw [mul_assoc]
        gcongr
        · exact hrhs p₁ A₁ g₁ hA₁ hg₁ hb₁
        · exact hrhs p₂ A₂ g₂ hA₂ hg₂ hb₂
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

/-- Combination of powers in the interpolation step. -/
theorem interp_arith (a b C₁ C₂ : ℝ≥0∞) {x₀ s τ : ℝ} (hx₀ : 0 ≤ x₀) (hs : 0 < s) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    (C₁ * (a ^ x₀ * b ^ x₀)) ^ (1 - τ) * (C₂ * a ^ (1 / s) * (C₂ * b ^ (1 / s))) ^ τ =
      C₁ ^ (1 - τ) * (C₂ * C₂) ^ τ * (a * b) ^ ((1 - τ) * x₀ + τ * (1 / s)) := by
  have h1 : 0 ≤ 1 - τ := by linarith
  have h2 : 0 ≤ x₀ * (1 - τ) := by positivity
  have h3 : 0 ≤ 1 / s * τ := by positivity
  have e1 : C₂ * a ^ (1 / s) * (C₂ * b ^ (1 / s)) = C₂ * C₂ * (a * b) ^ (1 / s) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
  rw [e1, ← ENNReal.mul_rpow_of_nonneg _ _ hx₀, ENNReal.mul_rpow_of_nonneg _ _ h1,
    ENNReal.mul_rpow_of_nonneg _ _ hτ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ h2 h3, mul_comm x₀, mul_comm (1 / s)]

/-- The bilinear bound with a gain, uniform over all small scales near the origin. -/
theorem exists_uniform_bilinear (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1))
    (hTVV : TaoVargasVegaBilinear d) {δ : ℝ} (hψ : IsConvexPhase ψ δ)
    (hnorm : ∀ w : Space d, iteratedFDeriv ℝ 2 ψ 0 ![w, w] = ‖w‖ ^ 2) {q s τ : ℝ} (hq : 0 < q)
    (hs : 2 * ((d : ℝ) + 1) / d < s) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hqs : 1 / (q / 2) = (1 - τ) / 2 + τ / (s / 2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ≥0, ∀ (z : Space d) (R : ℝ), ‖z‖ ≤ ρ → 0 < R → R ≤ ρ →
    ∀ p₁ p₂ : Space d,
      closedCube p₁ (1 / 5) ⊆ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 →
      closedCube p₂ (1 / 5) ⊆ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 →
      (∀ v ∈ closedCube p₁ (1 / 5), ∀ w ∈ closedCube p₂ (1 / 5), 1 / 5 ≤ ‖v - w‖) →
    ∀ (A₁ A₂ : Set (Space d)) (g₁ g₂ : Space d → ℂ), MeasurableSet A₁ → MeasurableSet A₂ →
      A₁ ⊆ closedCube p₁ (1 / 5) → A₂ ⊆ closedCube p₂ (1 / 5) → Measurable g₁ → Measurable g₂ →
      (∀ v, ‖g₁ v‖ ≤ A₁.indicator (fun _ => (1 : ℝ)) v) →
      (∀ v, ‖g₂ v‖ ≤ A₂.indicator (fun _ => (1 : ℝ)) v) →
      AEStronglyMeasurable (fun X => graphExtension (rescaledPhase ψ z R) univ g₁ X *
        graphExtension (rescaledPhase ψ z R) univ g₂ X) volume ∧
      eLpNorm (fun X => graphExtension (rescaledPhase ψ z R) univ g₁ X *
          graphExtension (rescaledPhase ψ z R) univ g₂ X) (ENNReal.ofReal (q / 2)) volume
        ≤ C * (volume A₁ * volume A₂) ^
          ((1 - τ) * ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1))) + τ * (1 / s)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := lt_trans (by positivity) hs
  obtain ⟨N, ε, C₁, hε, hC₁⟩ := exists_bilinear_bound hTVV
  obtain ⟨ρ₁, hρ₁, hell⟩ := exists_isEllipticPhase hψ hnorm N hε
  obtain ⟨ρ₂, hρ₂, C₂, hC₂⟩ := exists_diagonal_bound hd hChen hψ hs
  refine ⟨min ρ₁ ρ₂, by positivity, C₁ ^ (1 - τ) * (C₂ * C₂) ^ τ, ?_⟩
  intro z R hz hR hRρ p₁ p₂ hp₁ hp₂ hsep A₁ A₂ g₁ g₂ hA₁ hA₂ hAp₁ hAp₂ hg₁ hg₂ hb₁ hb₂
  have hΦ := hell z R (hz.trans (min_le_left _ _)) hR (hRρ.trans (min_le_left _ _))
  have hball : closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 ⊆
      Metric.closedBall (0 : Space d) √d := fun v hv => by
    rw [mem_closedBall_zero_iff]; exact norm_le_sqrt_of_mem_cube hv
  have hdiag := hC₂ z R (hz.trans (min_le_right _ _)) hR (hRρ.trans (min_le_right _ _))
  have hAb₁ := (hAp₁.trans hp₁).trans hball
  have hAb₂ := (hAp₂.trans hp₂).trans hball
  have h1 := hdiag A₁ g₁ hA₁ hAb₁ hg₁ hb₁
  have h2 := hdiag A₂ g₂ hA₂ hAb₂ hg₂ hb₂
  have hfin : ∀ A : Set (Space d), A ⊆ Metric.closedBall 0 √d →
      (C₂ : ℝ≥0∞) * volume A ^ (1 / s) ≠ ⊤ := fun A hA =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ((measure_mono hA).trans_lt measure_closedBall_lt_top).ne)
  have hm₁ := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top (hfin A₁ hAb₁) h1)
  have hm₂ := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top (hfin A₂ hAb₂) h2)
  have hm := hm₁.mul hm₂
  refine ⟨hm, ?_⟩
  have h3 := hC₁ _ hΦ p₁ p₂ hp₁ hp₂ hsep A₁ A₂ g₁ g₂ hA₁ hA₂ hAp₁ hAp₂ hg₁ hg₂ hb₁ hb₂ hm
  have h4 := (eLpNorm_mul_le_half hm₁ hm₂ hs0).trans (mul_le_mul' h1 h2)
  have h5 := eLpNorm_le_interp hm two_pos (by positivity : 0 < s / 2) (by positivity : 0 < q / 2)
    hτ0 hτ1 hqs
  rw [ENNReal.ofReal_ofNat] at h5
  have h1τ : 0 ≤ 1 - τ := by linarith
  have hx₀ : 0 ≤ (3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1)) :=
    div_nonneg (by linarith) (by positivity)
  refine h5.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h3 h1τ)
    (ENNReal.rpow_le_rpow h4 hτ0.le)).trans_eq ?_)
  rw [interp_arith _ _ _ _ hx₀ hs0 hτ0 hτ1, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ h1τ,
    ENNReal.coe_rpow_of_nonneg _ hτ0.le, ENNReal.coe_mul]

end ReverseSquareKnapp
