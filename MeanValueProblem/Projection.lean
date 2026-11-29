module

public import MeanValueProblem.Products
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
namespace MeanValueProblem
open Complex Metric Set Polynomial Finset

/-- A polynomial bounded on a set whose real projection contains the unit
interval has leading coefficient at most four to its degree times that bound. -/
theorem projectionBound {S : Set ℂ} (cover : Icc (0 : ℝ) 1 ⊆ Complex.re '' S)
    (P : ℂ[X]) (B : ℝ) (bound : ∀ u ∈ S, ‖P.eval u‖ ≤ B) :
    ‖P.leadingCoeff‖ * (1 / 4 : ℝ) ^ P.natDegree ≤ B := by
  obtain ⟨a, ha⟩ := enumerateFactors P rfl
  let F (w : ℂ) := P.leadingCoeff *
    ∏ i, ((w + 1) ^ 2 / 4 - (a i).re * w)
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have edge (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ‖F w‖ ≤ B := by
    have hw1 : ‖w‖ = 1 := by simpa using hw
    let x := (w.re + 1) / 2
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      have hh := w.abs_re_le_norm
      rw [hw1, abs_le] at hh
      constructor <;> dsimp [x] <;> linarith [hh.1, hh.2]
    obtain ⟨u, hu, hu'⟩ := cover hx
    have hid : (w + 1) ^ 2 / 4 = w * (x : ℂ) := by
      have hc : w * (starRingEnd ℂ w) = 1 := by simp [Complex.mul_conj', hw1]
      have hr := Complex.add_conj w
      dsimp only [x]
      push_cast
      push_cast at hr
      linear_combination (w / 4) * hr - hc / 4
    have hp := congrArg (fun p : ℂ[X] ↦ ‖p.eval u‖) ha
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_prod] at hp
    apply le_trans _ (bound u hu)
    rw [hp, show F w = _ from rfl, norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro i _
    rw [hid, mul_comm ((a i).re : ℂ), ← mul_sub, norm_mul, hw1, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← hu']
    exact (u - a i).abs_re_le_norm
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := F)
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) hF.diffContOnCl
    (by simpa [frontier_ball (0 : ℂ) one_ne_zero] using edge)
    (subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  simpa [F, norm_mul, norm_pow] using hmax

private theorem exists_nonneg_re {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DiffContOnCl ℂ f (ball 0 r)) (hf : f 0 = 0) :
    ∃ v ∈ sphere (0 : ℂ) r, 0 ≤ (f v).re := by
  have he : DiffContOnCl ℂ (fun x ↦ Complex.exp (f x)) (ball 0 r) :=
    ⟨Complex.differentiable_exp.comp_differentiableOn hd.1,
      Complex.continuous_exp.comp_continuousOn hd.2⟩
  obtain ⟨v, hv, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0, mem_ball_self hr⟩ he
  rw [frontier_ball _ hr.ne'] at hv
  refine ⟨v, hv, ?_⟩
  have hm := hmax (subset_closure (mem_ball_self hr))
  simpa [Function.comp_def, hf, Complex.norm_exp] using hm

theorem reciprocalProjection {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hg : g 0 = 0)
    (hinj : InjOn g (ball 0 R)) (homit : ∀ w ∈ ball 0 R, g w ≠ 1) :
    Icc (0 : ℝ) 1 ⊆ Complex.re '' ((fun w ↦ (g w)⁻¹) '' sphere (0 : ℂ) r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self (hr.trans hrR)
  have hn (w) (hw : w ∈ sphere (0 : ℂ) r) : g w ≠ 0 := by
    intro he
    have := hinj (hsub (sphere_subset_closedBall hw)) h0 (he.trans hg.symm)
    exact hr.ne' (by simpa [this] using hw.symm)
  have hdc {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (ball 0 R)) :
      DiffContOnCl ℂ f (ball 0 r) := ⟨h.mono (ball_subset_ball hrR.le),
        h.continuousOn.mono ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans hsub)⟩
  obtain ⟨a, ha, hal⟩ := exists_nonneg_re hr (hdc hd.neg) (by simp [hg])
  let k (w : ℂ) := g w / (1 - g w)
  have hk : DifferentiableOn ℂ k (ball 0 R) :=
    hd.div (hd.const_sub 1) (fun w hw ↦ sub_ne_zero.mpr (homit w hw).symm)
  obtain ⟨b, hb, hbr⟩ := exists_nonneg_re hr (hdc hk) (by simp [k, hg])
  have hla : ((g a)⁻¹).re ≤ 0 := by
    simp only [Pi.neg_apply, Complex.neg_re, Left.nonneg_neg_iff] at hal
    rw [Complex.inv_re]
    exact mul_nonpos_of_nonpos_of_nonneg hal (inv_nonneg.mpr (Complex.normSq_nonneg _))
  have hlb : 1 ≤ ((g b)⁻¹).re := by
    have he : ((g b)⁻¹ - 1)⁻¹ = k b := by
      dsimp [k]
      field_simp [hn b hb]
    have hx : 0 ≤ ((((g b)⁻¹ - 1)⁻¹).re) := he ▸ hbr
    have hne : (g b)⁻¹ - 1 ≠ 0 := by
      simpa [sub_eq_zero] using homit b (hsub (sphere_subset_closedBall hb))
    rw [Complex.inv_re] at hx
    have hh := nonneg_of_mul_nonneg_left hx (inv_pos.mpr (Complex.normSq_pos.mpr hne))
    simpa using hh
  intro x hx
  have hconn := isPreconnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) (0 : ℂ) r
  have ht : ContinuousOn (fun w ↦ ((g w)⁻¹).re) (sphere (0 : ℂ) r) :=
    Complex.continuous_re.comp_continuousOn
      ((hd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).inv₀ hn)
  obtain ⟨w, hw, he⟩ := hconn.intermediate_value ha hb ht ⟨hla.trans hx.1, hx.2.trans hlb⟩
  exact ⟨_, ⟨w, hw, rfl⟩, he⟩

end MeanValueProblem
