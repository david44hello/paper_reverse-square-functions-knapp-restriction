-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Symbol.Cutoff

/-! # The cubic errors as uniform families in the scaled variables -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

-- needed for the norm on nested spaces of linear maps
set_option maxSynthPendingDepth 3

/-- The data over which the constants are uniform: a chart, the scales, and the point `W`. -/
structure SymIdx (d : ℕ) (P : Params) where
  f : Space d → ℝ
  L : CSpace d → ℂ
  chart : IsChart P f L
  h : ℝ
  s : ℝ
  δ : ℝ
  R : ℝ
  W : CSpace d
  v₀ : Space d
  h_pos : 0 < h
  s_pos : 0 < s
  δ_pos : 0 < δ
  δ_sq : δ ^ 2 * s = h
  R_one : 1 ≤ R
  δR_le : δ * R ≤ 1
  small : 3 * (δ * R) < P.r₀ / 2
  W_le : ‖W‖ ≤ P.w₀
  v₀_le : ‖v₀‖ ≤ P.r₀ / 2
  re_eq : ∀ j, (W j).re = gradient f v₀ j
  im_le : ∀ j, |(W j).im| ≤ δ * R

variable {d : ℕ} {P : Params}

namespace SymIdx

theorem R_pos (i : SymIdx d P) : 0 < i.R := zero_lt_one.trans_le i.R_one

theorem δR_pos (i : SymIdx d P) : 0 < i.δ * i.R := mul_pos i.δ_pos i.R_pos

theorem δ_le (i : SymIdx d P) : i.δ ≤ i.δ * i.R := le_mul_of_one_le_right i.δ_pos.le i.R_one

theorem δ_le_one (i : SymIdx d P) : i.δ ≤ 1 := i.δ_le.trans i.δR_le

theorem W_lt (hP : P.Valid) (i : SymIdx d P) : ‖i.W‖ < P.ϱ := by
  have h1 := i.W_le
  have h2 := hP.w₀_pos
  have h3 := hP.w₀_ϱ
  linarith

/-- The distance of `W` to its real center. -/
theorem norm_W_sub_le (i : SymIdx d P) :
    ‖i.W - toC (gradient i.f i.v₀)‖ ≤ ((d : ℝ) + 1) * (i.δ * i.R) := by
  have h0 := i.δR_pos
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ j : Fin d, ‖(i.W - toC (gradient i.f i.v₀)) j‖ ^ 2 ≤ (i.δ * i.R) ^ 2 := fun j => by
    have h2 : (i.W - toC (gradient i.f i.v₀)) j = ((i.W j).im : ℂ) * I := by
      apply Complex.ext <;> simp [toC, i.re_eq j]
    rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    have := i.im_le j
    gcongr
  calc ∑ j, ‖(i.W - toC (gradient i.f i.v₀)) j‖ ^ 2 ≤ ∑ _j : Fin d, (i.δ * i.R) ^ 2 :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = (d : ℝ) * (i.δ * i.R) ^ 2 := by simp
    _ ≤ ((d : ℝ) + 1) ^ 2 * (i.δ * i.R) ^ 2 := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = _ := by ring

/-- The slope `v₀ + δ y`. -/
noncomputable def pt (i : SymIdx d P) (y : Space d) : Space d := i.v₀ + i.δ • y

theorem norm_pt_lt (i : SymIdx d P) {y : Space d} (hy : ‖y‖ < 3 * i.R) : ‖i.pt y‖ < P.r₀ := by
  have h1 := i.small
  have h2 := i.v₀_le
  have h3 : ‖i.δ • y‖ ≤ i.δ * (3 * i.R) := by
    rw [norm_smul, Real.norm_of_nonneg i.δ_pos.le]
    exact mul_le_mul_of_nonneg_left hy.le i.δ_pos.le
  calc ‖i.pt y‖ ≤ ‖i.v₀‖ + ‖i.δ • y‖ := norm_add_le _ _
    _ < P.r₀ := by linarith

/-- The complexified gradient at `v₀ + δ y`. -/
noncomputable def U (i : SymIdx d P) (y : Space d) : CSpace d := toC (gradient i.f (i.pt y))

/-- The gradients are uniform on the slope ball. -/
theorem unif_grad : UnifSym (fun _ : SymIdx d P => Metric.ball (0 : Space d) P.r₀)
    (fun _ => (1 : ℝ)) (fun i v => toC (gradient i.f v)) := by
  have h1 : UnifSym (fun _ : SymIdx d P => Metric.ball (0 : Space d) P.r₀) (fun _ => (1 : ℝ))
      (fun i => i.f) :=
    ⟨fun i => i.chart.smooth.contDiffOn, fun j => ⟨|P.C j|, abs_nonneg _, fun i z hz => by
      rw [mul_one]
      exact (i.chart.bound j z (mem_ball_zero_iff.1 hz).le).trans (le_abs_self _)⟩⟩
  have h2 := (h1.fderiv fun _ => Metric.isOpen_ball).clm (fun _ => Metric.isOpen_ball)
    (toCLSymbol d ∘L gradCLSymbol d)
  refine h2.congr (fun _ => Metric.isOpen_ball) fun i z _ => ?_
  change _ = toCLSymbol d (gradCLSymbol d (_root_.fderiv ℝ i.f z))
  rw [← gradient_eq_gradCLSymbol, toCLSymbol_apply]

/-- The functions `L` are uniform on the complex ball. -/
theorem unif_L : UnifSym (fun _ : SymIdx d P => Metric.ball (0 : CSpace d) P.ϱ)
    (fun _ => (1 : ℝ)) (fun i => i.L) :=
  ⟨fun i z hz => (i.chart.contDiffAt_real_symbol (mem_ball_zero_iff.1 hz)).contDiffWithinAt,
    fun j => ⟨|P.C j|, abs_nonneg _, fun i z hz => by
      rw [mul_one]
      exact (i.chart.bound_L j z (mem_ball_zero_iff.1 hz)).trans (le_abs_self _)⟩⟩

/-- The regions of the scaled variables. -/
def region (K : ℝ) (i : SymIdx d P) : Set ((ℝ × Space d) × (ℝ × Space d)) := pairRegion d K i.R

theorem isOpen_region (K : ℝ) (i : SymIdx d P) : IsOpen (i.region K) := isOpen_pairRegion _ _

/-- The points `U = ∇f(v₀ + δ y)` stay near `W`. -/
theorem nearFamily (hP : P.Valid) (K : ℝ) (p : ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] Space d)
    (hp : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖p q‖ < 3 * i.R) :
    NearFamily (fun i : SymIdx d P => i.region K) (Metric.ball (0 : CSpace d) P.ϱ)
      (fun i q => i.U (p q)) (fun i => i.W) (fun i => i.δ * i.R) := by
  have hS : ∀ i : SymIdx d P, IsOpen (i.region K) := isOpen_region K
  have hO : ∀ _ : SymIdx d P, IsOpen (Metric.ball (0 : Space d) P.r₀) :=
    fun _ => Metric.isOpen_ball
  have hm : ∀ i : SymIdx d P, MapsTo (fun q => i.v₀ + i.δ • p q) (i.region K)
      (Metric.ball (0 : Space d) P.r₀) := fun i q hq =>
    mem_ball_zero_iff.2 (i.norm_pt_lt (hp i q hq))
  have hδ1 : ∀ i : SymIdx d P, |i.δ| ≤ 1 := fun i => by
    rw [abs_of_pos i.δ_pos]; exact i.δ_le_one
  have hU : UnifSym (fun i : SymIdx d P => i.region K) (fun _ => (1 : ℝ)) (fun i q => i.U (p q)) :=
    UnifSym.comp_affine hS Metric.isOpen_ball unif_grad p (fun i => i.v₀) (fun i => i.δ) hδ1 hm
  have hdU := UnifSym.comp_affine hS Metric.isOpen_ball (unif_grad.fderiv hO) p
    (fun i : SymIdx d P => i.v₀) (fun i => i.δ) hδ1 hm
  refine ⟨hS, Metric.isOpen_ball, convex_ball _ _, fun i => mem_ball_zero_iff.2 (i.W_lt hP),
    fun i q hq => mem_ball_zero_iff.2 (i.chart.norm_grad_symbol (i.norm_pt_lt (hp i q hq)).le),
    hU.smooth, ?_, fun i => i.δR_pos.le, fun i => i.δR_le, ?_⟩
  · have h1 := (hdU.clm hS ((ContinuousLinearMap.compL ℝ
      ((ℝ × Space d) × (ℝ × Space d)) (Space d) (CSpace d)).flip
      p)).smul hS (fun i => i.δ) (fun i => i.δ * i.R) (fun i => by
        rw [abs_of_pos i.δ_pos]; exact i.δ_le)
    refine (h1.mono 1 zero_le_one fun i => le_of_eq (by ring)).congr hS fun i q hq => ?_
    have h2 : HasFDerivAt (fun v => toC (gradient i.f v))
        (_root_.fderiv ℝ (fun v => toC (gradient i.f v)) (i.v₀ + i.δ • p q)) (i.v₀ + i.δ • p q) :=
      ((unif_grad.contDiffAt hO (i := i) (hm i hq)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun q => i.v₀ + i.δ • p q) (i.δ • p) q :=
      (p.hasFDerivAt.const_smul i.δ).const_add i.v₀
    have h4 := h2.comp q h3
    have h5 : _root_.fderiv ℝ (fun q => i.U (p q)) q = _ := h4.fderiv
    rw [h5, ContinuousLinearMap.comp_smul]
    rfl
  · obtain ⟨M, hM, hb⟩ := (unif_grad (d := d) (P := P)).bound 1
    refine ⟨(d : ℝ) + 1 + M * 3, by positivity, fun i q hq => ?_⟩
    have hv₀ : i.v₀ ∈ Metric.ball (0 : Space d) P.r₀ := mem_ball_zero_iff.2 (by
      have := i.v₀_le; have := hP.r₀_pos; linarith)
    have h1 := norm_sub_le_of_unif (convex_ball _ _) Metric.isOpen_ball (unif_grad.smooth i)
      (M := M) (fun y hy => by simpa using hb i y hy) hv₀ (hm i hq)
    have h2 : ‖i.v₀ - (i.v₀ + i.δ • p q)‖ ≤ 3 * (i.δ * i.R) := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg i.δ_pos.le]
      calc i.δ * ‖p q‖ ≤ i.δ * (3 * i.R) := mul_le_mul_of_nonneg_left (hp i q hq).le i.δ_pos.le
        _ = _ := by ring
    calc ‖i.W - i.U (p q)‖ = ‖(i.W - toC (gradient i.f i.v₀)) +
          (toC (gradient i.f i.v₀) - i.U (p q))‖ := by congr 1; abel
      _ ≤ ((d : ℝ) + 1) * (i.δ * i.R) + M * (3 * (i.δ * i.R)) :=
          (norm_add_le _ _).trans (add_le_add i.norm_W_sub_le
            (h1.trans (mul_le_mul_of_nonneg_left h2 hM)))
      _ = _ := by ring

section Families

variable (K : ℝ) (p p' p'' :
  ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] Space d)

/-- The cubic error `E(v, v'; W)` is a uniform family of size `(δR)³`. -/
theorem unif_cubicErr (hP : P.Valid)
    (hp : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖p q‖ < 3 * i.R)
    (hp' : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖p' q‖ < 3 * i.R) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => (i.δ * i.R) ^ 3)
      (fun i q => cubicErr i.f i.L (i.pt (p q)) (i.pt (p' q)) i.W) := by
  have hS : ∀ i : SymIdx d P, IsOpen (i.region K) := isOpen_region K
  have hn := nearFamily hP K p hp
  have hn' := nearFamily hP K p' hp'
  have h1 := hn'.remTwo unif_L
  have h2 := hn'.remOne (unif_L.fderiv fun _ => Metric.isOpen_ball)
  have h3 := (UnifSym.clm_apply hS (fun i => by positivity) h2 (hn.diff.neg hS)).mono
    (A' := fun i => (i.δ * i.R) ^ 3) 1 zero_le_one fun i => le_of_eq (by ring)
  have h4 := (h1.clm hS ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)).add hS h3
  refine h4.congr hS fun i q hq => ?_
  have h5 := i.norm_pt_lt (hp' i q hq)
  change cubicErr i.f i.L (i.pt (p q)) (i.pt (p' q)) i.W = (2 : ℝ) • _ + _
  rw [i.chart.cubicErr_eq_aux hP _ h5 (i.W_lt hP),
    cubicAux_eq (i.chart.contDiffAt_real_symbol (i.chart.norm_grad_symbol h5.le)),
    neg_sub, Complex.real_smul]
  norm_num
  rfl

/-- The derivative of the cubic error in `W` in the direction `∇f(v'') - W` is a uniform family of
size `(δR)³`. -/
theorem unif_fderiv_cubicErr (hP : P.Valid)
    (hp : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖p q‖ < 3 * i.R)
    (hp' : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖p' q‖ < 3 * i.R)
    (hp'' : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖p'' q‖ < 3 * i.R) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => (i.δ * i.R) ^ 3)
      (fun i q => _root_.fderiv ℂ (cubicErr i.f i.L (i.pt (p q)) (i.pt (p' q))) i.W
        (i.U (p'' q) - i.W)) := by
  have hS : ∀ i : SymIdx d P, IsOpen (i.region K) := isOpen_region K
  have hO : ∀ _ : SymIdx d P, IsOpen (Metric.ball (0 : CSpace d) P.ϱ) := fun _ => Metric.isOpen_ball
  have hn := (nearFamily hP K p hp).diff.neg hS
  have hn' := nearFamily hP K p' hp'
  have hn'' := (nearFamily hP K p'' hp'').diff.neg hS
  have h2 := hn'.remOne (unif_L.fderiv hO)
  have h3 := (UnifSym.clm_apply hS (fun i => by positivity) h2 hn'').mono
    (A' := fun i => (i.δ * i.R) ^ 3) 1 zero_le_one fun i => le_of_eq (by ring)
  have h4 := hn'.remZero ((unif_L.fderiv hO).fderiv hO)
  have h5 := (UnifSym.clm_apply hS (fun i => mul_nonneg i.δR_pos.le i.δR_pos.le)
    (UnifSym.clm_apply hS (fun i => i.δR_pos.le) h4 hn'') hn).mono
    (A' := fun i => (i.δ * i.R) ^ 3) 1 zero_le_one fun i => le_of_eq (by ring)
  refine (h3.add hS h5).congr hS fun i q hq => ?_
  have h6 := i.norm_pt_lt (hp' i q hq)
  simp only [neg_sub]
  exact i.chart.fderiv_cubicErr hP _ h6 (i.W_lt hP) _

end Families

end SymIdx

end ReverseSquareKnapp
