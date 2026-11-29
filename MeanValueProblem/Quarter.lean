module

public import MeanValueProblem.Projection
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
namespace MeanValueProblem
open Real Complex Metric Polynomial Finset Set MeasureTheory Filter
open scoped Topology

/-- Taylor coefficients of the geometric kernel as polynomials in its parameter. -/
private theorem kernelPolynomial {g : ℂ → ℂ} {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hd : DifferentiableOn ℂ g (ball 0 r)) (hg : g 0 = 0) (hder : deriv g 0 ≠ 0)
    (S : Set ℂ) (hnon : ∀ u ∈ S, ∀ w ∈ ball 0 r, 1 - u * g w ≠ 0)
    (B : ℝ) (hB : ∀ u ∈ S, ∀ w ∈ sphere 0 s, ‖(1 - u * g w)⁻¹‖ ≤ B) (n : ℕ) :
    ∃ P : ℂ[X], P.natDegree = n ∧ P.leadingCoeff = (deriv g 0) ^ n ∧
      ∀ u ∈ S, ‖P.eval u‖ ≤ B / s ^ n := by
  let h := dslope g 0
  have hfac (w : ℂ) : w * h w = g w := by simpa [h, hg] using sub_smul_dslope g 0 w
  have hh : DifferentiableOn ℂ h (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (hs.trans hsr))).mpr hd
  have hsub : sphere (0 : ℂ) s ⊆ ball 0 r := sphere_subset_closedBall.trans (closedBall_subset_ball hsr)
  have hw0 (w : ℂ) (hw : w ∈ sphere 0 s) : w ≠ 0 := fun he ↦ hs.ne (by simpa [he] using hw)
  have mean {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r)) :
      circleAverage f 0 s = f 0 :=
    DiffContOnCl.circleAverage (by rw [abs_of_pos hs]; exact hf.diffContOnCl_ball (closedBall_subset_ball hsr))
  let b (k : ℕ) := circleAverage (fun w ↦ g w ^ k / w ^ n) 0 s
  have bn : b n = (deriv g 0) ^ n := by
    calc
      _ = circleAverage (fun w ↦ h w ^ n) 0 s := by
        apply circleAverage_congr_sphere
        rw [abs_of_pos hs]
        intro w hw
        change g w ^ n / w ^ n = h w ^ n
        rw [← hfac w, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (hw0 w hw))]
      _ = _ := by simpa [h, dslope_same] using mean (f := fun w ↦ h w ^ n) (hh.pow n)
  let P := ∑ k ∈ range (n+1), monomial k (b k)
  have hc : P.coeff n = b n := by simp [P, finsetSum_coeff, coeff_monomial]
  have hdeg : P.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
    · rw [hc, bn]; exact pow_ne_zero _ hder
  refine ⟨P, hdeg, by rwa [leadingCoeff, hdeg, hc], ?_⟩
  intro u hu
  let A (w : ℂ) := (1 - u * g w)⁻¹
  have hA : DifferentiableOn ℂ A (ball 0 r) :=
    ((hd.const_mul u).const_sub 1).inv (hnon u hu)
  let T (w : ℂ) := w * (u * h w) ^ (n+1) * A w
  have hT : DifferentiableOn ℂ T (ball 0 r) :=
    (differentiableOn_id.mul ((hh.const_mul u).pow _)).mul hA
  let V (k : ℕ) (w : ℂ) := u ^ k * (g w ^ k / w ^ n)
  have hV (k) : ContinuousOn (V k) (sphere 0 s) :=
    continuousOn_const.mul (((hd.continuousOn.mono hsub).pow k).div (continuousOn_id.pow n)
      (fun w hw ↦ pow_ne_zero _ (hw0 w hw)))
  have havg : P.eval u = circleAverage (fun w ↦ ∑ k ∈ range (n+1), V k w) 0 s := by
    rw [circleAverage_fun_sum (fun i _ ↦ (hV i).circleIntegrable hs.le)]
    simp only [P, eval_finsetSum, eval_monomial]
    apply sum_congr rfl
    intro k _
    rw [mul_comm]
    exact (circleAverage_fun_smul (a := u ^ k) (f := fun w ↦ g w ^ k / w ^ n)).symm
  have hid : circleAverage (fun w ↦ A w / w ^ n) 0 s =
      circleAverage (fun w ↦ ∑ k ∈ range (n+1), V k w) 0 s + circleAverage T 0 s := by
    rw [← circleAverage_fun_add ((continuousOn_finsetSum _ fun i _ ↦ hV i).circleIntegrable hs.le)
      ((hT.continuousOn.mono hsub).circleIntegrable hs.le)]
    apply circleAverage_congr_sphere
    rw [abs_of_pos hs]
    intro w hw
    have hgeom := geom_sum_mul_neg (u * g w) (n+1)
    have he : ∑ k ∈ range (n+1), V k w = (∑ k ∈ range (n+1), (u * g w) ^ k) / w ^ n := by
      simp [V, sum_div, mul_pow, mul_div_assoc]
    change A w / w ^ n = (∑ k ∈ range (n+1), V k w) + T w
    rw [he]
    dsimp [T, A]
    field_simp [hnon u hu w (hsub hw), hw0 w hw]
    rw [← hfac w] at hgeom ⊢
    linear_combination -hgeom
  rw [mean hT, show T 0 = 0 by simp [T], add_zero, ← havg] at hid
  rw [← hid]
  apply norm_circleAverage_le_circleAverage_norm.trans
  apply circleAverage_mono_on_of_le_circle
  · exact (((hA.continuousOn.mono hsub).div (continuousOn_id.pow n)
      (fun w hw ↦ pow_ne_zero _ (hw0 w hw))).norm.circleIntegrable hs.le)
  · rw [abs_of_pos hs]
    intro w hw
    have hw' : ‖w‖ = s := by simpa using hw
    simpa only [norm_div, norm_pow, hw'] using
      (div_le_div_of_nonneg_right (hB u hu w hw) (pow_nonneg hs.le n))

/-- The omitting-value form of the Koebe one-quarter theorem. -/
theorem quarterBound {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hg : g 0 = 0)
    (hinj : InjOn g (ball 0 R)) (homit : ∀ w ∈ ball 0 R, g w ≠ 1) :
    R * ‖deriv g 0‖ ≤ 4 := by
  by_cases hdz : deriv g 0 = 0
  · simp [hdz]
  have hnorm : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr hdz
  by_contra! hcontra
  have hlow : 4 / ‖deriv g 0‖ < R := (div_lt_iff₀ hnorm).mpr hcontra
  obtain ⟨s, hds, hsR⟩ := exists_between hlow
  obtain ⟨r, hsr, hrR⟩ := exists_between hsR
  have hs : 0 < s := lt_trans (by positivity : 0 < 4 / ‖deriv g 0‖) hds
  have hr := hs.trans hsr
  let S := (fun w ↦ (g w)⁻¹) '' sphere (0 : ℂ) r
  have subr : sphere (0 : ℂ) r ⊆ ball 0 R := sphere_subset_closedBall.trans (closedBall_subset_ball hrR)
  have gnz (v) (hv : v ∈ sphere (0 : ℂ) r) : g v ≠ 0 := by
    intro h
    have e := hinj (subr hv) (mem_ball_self hR) (h.trans hg.symm)
    exact hr.ne (by simpa [e] using hv)
  have hSc : IsCompact S := (isCompact_sphere _ _).image_of_continuousOn ((hd.continuousOn.mono subr).inv₀ gnz)
  have hh (u) (hu : u ∈ S) (w) (hw : w ∈ ball 0 r) : 1 - u * g w ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := hu
    intro e
    have eq : g v = g w := by
      have := congrArg (fun x : ℂ ↦ g v * x) (sub_eq_zero.mp e)
      simpa [← mul_assoc, gnz v hv] using this
    have hvw := hinj (subr hv) (ball_subset_ball hrR.le hw) eq
    exact (sphere_disjoint_ball.ne_of_mem hv hw) hvw
  let A (x : ℂ × ℂ) := (1 - x.1 * g x.2)⁻¹
  have hcont : ContinuousOn A (S ×ˢ sphere 0 s) := by
    apply ContinuousOn.inv₀
    · exact continuousOn_const.sub (continuous_fst.continuousOn.mul
        (hd.continuousOn.comp continuous_snd.continuousOn (fun x hx ↦ sphere_subset_closedBall.trans
          (closedBall_subset_ball hsR) hx.2)))
    · exact fun x hx ↦ hh _ hx.1 _ (sphere_subset_closedBall.trans (closedBall_subset_ball hsr) hx.2)
  obtain ⟨B, hB⟩ := (hSc.prod (isCompact_sphere _ _)).bddAbove_image hcont.norm
  have hbound (n : ℕ) : (s * ‖deriv g 0‖ / 4) ^ n ≤ B := by
    obtain ⟨P, hdP, hlP, hP⟩ := kernelPolynomial hs hsr (hd.mono (ball_subset_ball hrR.le)) hg hdz S hh B
      (fun u hu w hw ↦ hB ⟨(u,w), ⟨hu, hw⟩, rfl⟩) n
    have h := projectionBound (reciprocalProjection hr hrR hd hg hinj homit) P _ hP
    rw [hdP, hlP, norm_pow, le_div_iff₀ (pow_pos hs n), ← mul_pow, ← mul_pow] at h
    convert h using 2
    ring
  have hbase : 1 < s * ‖deriv g 0‖ / 4 := by have := (div_lt_iff₀ hnorm).mp hds; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hbase
  exact hn.not_ge (hbound n)

end MeanValueProblem
