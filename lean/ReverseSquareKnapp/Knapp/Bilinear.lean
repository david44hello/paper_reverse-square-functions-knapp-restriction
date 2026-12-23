-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Gluing
public import ReverseSquareKnapp.Knapp.Bilinear.Uniform

/-! # The scale-invariant bilinear bound for separated cubes -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The powers of the scale in the change of variables. -/
theorem scale_arith_real {d : ℕ} (hd : 0 < d) {R q x : ℝ} (hR : 0 < R) (hq : 0 < q) :
    R ^ d * R ^ d * (((R ^ (d + 2))⁻¹) ^ (1 / (q / 2)) * ((R ^ d)⁻¹ * (R ^ d)⁻¹) ^ x) =
      R ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : R ^ d = R ^ (d : ℝ) := (Real.rpow_natCast R d).symm
  have e2 : R ^ (d + 2) = R ^ ((d : ℝ) + 2) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [e1, e2, ← Real.rpow_neg hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_add hR,
    ← Real.rpow_add hR, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
    ← Real.rpow_add hR]
  congr 1
  field_simp
  ring

theorem scale_arith {d : ℕ} (hd : 0 < d) {R q x : ℝ} (hR : 0 < R) (hq : 0 < q) (hx : 0 ≤ x)
    (C a b : ℝ≥0∞) :
    ENNReal.ofReal (R ^ d * R ^ d) * (ENNReal.ofReal ((R ^ (d + 2))⁻¹) ^ (1 / (q / 2)) *
      (C * (ENNReal.ofReal ((R ^ d)⁻¹) * a * (ENNReal.ofReal ((R ^ d)⁻¹) * b)) ^ x)) =
      C * ENNReal.ofReal (R ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x))) *
        (a * b) ^ x := by
  have e : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v →
      ENNReal.ofReal (u * (v * w)) = ENNReal.ofReal u * (ENNReal.ofReal v * ENNReal.ofReal w) :=
    fun u v w hu hv => by rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_mul hv]
  rw [← scale_arith_real hd hR hq, mul_mul_mul_comm (ENNReal.ofReal ((R ^ d)⁻¹)),
    ENNReal.mul_rpow_of_nonneg _ _ hx, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    e _ _ _ (by positivity) (by positivity)]
  ring

/-- Undoing the parabolic rescaling in the bilinear bound. -/
theorem eLpNorm_mul_graphExtension_rescale {d : ℕ} (ψ : Space d → ℝ) (z : Space d) {R : ℝ}
    (hR : 0 < R) (g₁ g₂ : Space d → ℂ) {p : ℝ} (hp : 0 < p)
    (hF : AEStronglyMeasurable (fun X =>
      graphExtension (rescaledPhase ψ z R) univ (fun u => g₁ (z + R • u)) X *
        graphExtension (rescaledPhase ψ z R) univ (fun u => g₂ (z + R • u)) X) volume) :
    eLpNorm (fun X => graphExtension ψ univ g₁ X * graphExtension ψ univ g₂ X)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (R ^ d * R ^ d) * (ENNReal.ofReal ((R ^ (d + 2))⁻¹) ^ (1 / p) *
        eLpNorm (fun X =>
          graphExtension (rescaledPhase ψ z R) univ (fun u => g₁ (z + R • u)) X *
            graphExtension (rescaledPhase ψ z R) univ (fun u => g₂ (z + R • u)) X)
          (ENNReal.ofReal p) volume) := by
  set F : Space d × ℝ → ℂ := fun X =>
    graphExtension (rescaledPhase ψ z R) univ (fun u => g₁ (z + R • u)) X *
      graphExtension (rescaledPhase ψ z R) univ (fun u => g₂ (z + R • u)) X with hFdef
  set c : Space d × ℝ → ℂ := fun X => cexp (I * (⟪X.1, z⟫ + X.2 * ψ z : ℝ)) with hc
  have hcc : Continuous c := by
    rw [hc]; fun_prop
  have hcn : ∀ X, ‖c X‖ = 1 := fun X => by
    change ‖cexp (I * _)‖ = 1
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hFL := aestronglyMeasurable_comp_physMap (gradient ψ z) hR hF
  have hG : (fun X => graphExtension ψ univ g₁ X * graphExtension ψ univ g₂ X) =
      fun X => ((R ^ d * R ^ d : ℝ) : ℂ) * ((c X * c X) * F (physMap (gradient ψ z) R X)) := by
    ext1 X
    rw [graphExtension_rescale ψ z hR g₁ X, graphExtension_rescale ψ z hR g₂ X]
    simp only [hFdef, hc]
    push_cast
    ring
  rw [hG, ← eLpNorm_comp_physMap (gradient ψ z) hR hF hp]
  have hRR : ENNReal.ofReal (R ^ d * R ^ d) = ‖((R ^ d * R ^ d : ℝ) : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hRR, ← eLpNorm_const_smul]
  refine eLpNorm_mono ?_ fun X => ?_
  · exact aestronglyMeasurable_const.mul ((hcc.mul hcc).aestronglyMeasurable.mul hFL)
  · simp [hcn]

/-- The geometry of a pair of separated cubes after rescaling. -/
theorem cube_pair_geometry {d : ℕ} (hd : 0 < d) {p₁ p₂ : Space d} {r η : ℝ} (hr : 0 < r)
    (h₁ : closedCube p₁ r ⊆ Metric.ball 0 η)
    (hsep : ∀ v ∈ closedCube p₁ r, ∀ w ∈ closedCube p₂ r, r ≤ ‖v - w‖)
    (hnear : ∀ v ∈ closedCube p₁ r, ∀ w ∈ closedCube p₂ r, ∀ i, |v i - w i| ≤ 4 * r) :
    ‖p₁‖ ≤ η ∧ 5 * r ≤ 10 * η ∧
      closedCube ((5 * r)⁻¹ • (p₁ - p₁)) (1 / 5) ⊆
        closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 ∧
      closedCube ((5 * r)⁻¹ • (p₂ - p₁)) (1 / 5) ⊆
        closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 ∧
      ∀ v ∈ closedCube ((5 * r)⁻¹ • (p₁ - p₁)) (1 / 5),
        ∀ w ∈ closedCube ((5 * r)⁻¹ • (p₂ - p₁)) (1 / 5), 1 / 5 ≤ ‖v - w‖ := by
  have hself : ∀ p : Space d, p ∈ closedCube p r := fun p i => ⟨le_rfl, by linarith⟩
  have hp₁ : ‖p₁‖ < η := mem_ball_zero_iff.1 (h₁ (hself p₁))
  have hR : 0 < 5 * r := by linarith
  have hcube : ∀ p : Space d, (∀ v ∈ closedCube p r, ∀ i, |p₁ i - v i| ≤ 4 * r) →
      closedCube ((5 * r)⁻¹ • (p - p₁)) (1 / 5) ⊆
        closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 := by
    intro p hp u hu i
    have h1 := hp _ ((mem_closedCube_affine hr u).2 hu) i
    have h2 : (p₁ + (5 * r) • u) i = p₁ i + 5 * r * u i := by simp
    rw [h2, abs_le] at h1
    simp only
    constructor <;> nlinarith [h1.1, h1.2]
  refine ⟨hp₁.le, ?_, hcube p₁ fun v hv i => ?_, hcube p₂ fun v hv => hnear p₁ (hself p₁) v hv, ?_⟩
  · -- the side of the cube is at most the diameter of the ball
    have hq : p₁ + EuclideanSpace.single (⟨0, hd⟩ : Fin d) r ∈ closedCube p₁ r := by
      intro i
      have h3 : (p₁ + EuclideanSpace.single (⟨0, hd⟩ : Fin d) r) i =
          p₁ i + if i = ⟨0, hd⟩ then r else 0 := by
        simp
      rw [h3]
      split_ifs <;> constructor <;> linarith
    have h4 : ‖p₁ + EuclideanSpace.single (⟨0, hd⟩ : Fin d) r‖ < η :=
      mem_ball_zero_iff.1 (h₁ hq)
    have h5 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) r‖ = r := by
      rw [PiLp.norm_single, Real.norm_of_nonneg hr.le]
    have h6 := norm_sub_le (p₁ + EuclideanSpace.single (⟨0, hd⟩ : Fin d) r) p₁
    rw [add_sub_cancel_left, h5] at h6
    linarith
  · obtain ⟨h3, h4⟩ := hv i
    rw [abs_le]
    constructor <;> linarith
  · intro v hv w hw
    have h3 := hsep _ ((mem_closedCube_affine hr v).2 hv) _ ((mem_closedCube_affine hr w).2 hw)
    have h4 : p₁ + (5 * r) • v - (p₁ + (5 * r) • w) = (5 * r) • (v - w) := by
      rw [smul_sub]; abel
    rw [h4, norm_smul, Real.norm_of_nonneg hR.le] at h3
    have h5 : r * 1 ≤ r * (5 * ‖v - w‖) := by linarith
    have h6 := le_of_mul_le_mul_left h5 hr
    linarith

theorem bilinearGain_of_inputs {d : ℕ} (hd : 2 ≤ d) (hChen : ChenOpenRange (d + 1))
    (hTVV : TaoVargasVegaBilinear d) {q : ℝ} (hq : 2 * ((d : ℝ) + 1) / d < q) (hq4 : q < 4)
    {ψ : Space d → ℝ} {δ : ℝ} (hψ : IsConvexPhase ψ δ)
    (hnorm : ∀ w : Space d, iteratedFDeriv ℝ 2 ψ 0 ![w, w] = ‖w‖ ^ 2) :
    ∃ η x : ℝ, 0 < η ∧ η < δ ∧ 1 - ((d : ℝ) + 2) / (d * q) < x ∧ x ≤ 1 ∧
      BilinearGain ψ η q x := by
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hδ := hψ.pos
  obtain ⟨s, τ, x, hs, -, hτ0, hτ1, hqs, hx, hκ, hx0, hx1⟩ := exists_bilinear_exponents hd hq hq4
  obtain ⟨ρ, hρ, C, hC⟩ :=
    exists_uniform_bilinear (by omega) hChen hTVV hψ hnorm hq0 hs hτ0 hτ1 hqs
  rw [← hx] at hC
  refine ⟨min (ρ / 10) (δ / 2), x, by positivity, (min_le_right _ _).trans_lt (by linarith), hκ,
    hx1, C, ?_⟩
  set η := min (ρ / 10) (δ / 2) with hη
  have hηρ : 10 * η ≤ ρ := by
    have := min_le_left (ρ / 10) (δ / 2)
    linarith
  intro p₁ p₂ r hr hc₁ hc₂ hsep hnear A₁ A₂ g₁ g₂ hA₁ hA₂ hAp₁ hAp₂ hg₁ hg₂ hb₁ hb₂
  obtain ⟨hz, hRη, hq₁, hq₂, hsep'⟩ := cube_pair_geometry hd0 hr hc₁ hsep hnear
  have hR : 0 < 5 * r := by linarith
  have hη0 : 0 < η := by positivity
  have hmeas : Measurable fun u : Space d => p₁ + (5 * r) • u := by fun_prop
  have hsub : ∀ (p : Space d) (A : Set (Space d)), A ⊆ closedCube p r →
      (fun u : Space d => p₁ + (5 * r) • u) ⁻¹' A ⊆ closedCube ((5 * r)⁻¹ • (p - p₁)) (1 / 5) :=
    fun p A hA u hu => (mem_closedCube_affine hr u).1 (hA hu)
  obtain ⟨hF, hbound⟩ := hC p₁ (5 * r) (by linarith) hR (hRη.trans hηρ) _ _ hq₁ hq₂ hsep'
    _ _ (fun u => g₁ (p₁ + (5 * r) • u)) (fun u => g₂ (p₁ + (5 * r) • u))
    (hmeas hA₁) (hmeas hA₂) (hsub p₁ A₁ hAp₁) (hsub p₂ A₂ hAp₂)
    (hg₁.comp hmeas) (hg₂.comp hmeas) (fun u => hb₁ _) (fun u => hb₂ _)
  rw [volume_preimage_affine p₁ hR, volume_preimage_affine p₁ hR] at hbound
  have hball : ∀ (p : Space d) (A : Set (Space d)) (g : Space d → ℂ), A ⊆ closedCube p r →
      closedCube p r ⊆ Metric.ball 0 η → (∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) →
      graphExtension ψ (Metric.closedBall 0 η) g = graphExtension ψ univ g := by
    intro p A g hA hp hb
    ext1 X
    exact graphExtension_eq_univ (fun v hv => eq_zero_of_le_indicator hb fun h =>
      hv (Metric.ball_subset_closedBall (hp (hA h)))) X
  rw [hball p₁ A₁ g₁ hAp₁ hc₁ hb₁, hball p₂ A₂ g₂ hAp₂ hc₂ hb₂]
  refine (eLpNorm_mul_graphExtension_rescale ψ p₁ hR g₁ g₂ (by positivity)
    hF).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right hbound _) _).trans ?_
  rw [scale_arith hd0 hR hq0 hx0.le]
  -- the factor five only helps, since the exponent is negative
  have hexp : 2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hfive : ENNReal.ofReal ((5 * r) ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x))) ≤
      ENNReal.ofReal (r ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x))) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr (by linarith) hexp)
  gcongr

end ReverseSquareKnapp
