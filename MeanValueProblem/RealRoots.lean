module

public import MeanValueProblem.Products
public import MeanValueProblem.RealEstimate
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace MeanValueProblem
open Polynomial Finset MeasureTheory

private theorem criticalOnLine (p : ℂ[X]) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x, p.eval x = p.eval z → x.im = z.im) {c : ℂ} (hc : p.derivative.eval c = 0) :
    c.im = z.im := by
  let f := p - C (p.eval z)
  have hf : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by simp [f]; omega)
  have hr : c ∈ f.derivative.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr hf).ne', by simpa [f] using hc⟩
  have hs : f.rootSet ℂ ⊆ Complex.imLm ⁻¹' {z.im} := by
    intro x hx
    rw [mem_rootSet, coe_aeval_eq_eval] at hx
    exact h x (sub_eq_zero.mp (by simpa [f] using hx.2))
  exact convexHull_min hs ((convex_singleton z.im).linear_preimage Complex.imLm)
    (f.rootSet_derivative_subset_convexHull_rootSet hf hr)

private theorem segmentIntegral (p : ℂ[X]) (z w : ℂ) (n : ℕ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖p.derivative.eval (z + t * w)‖ ≤ ‖p.derivative.eval z‖ * (1 - t ^ n)) :
    ‖p.eval (z + w) - p.eval z‖ ≤
      ‖w‖ * (‖p.derivative.eval z‖ * ((n : ℝ) / (n + 1))) := by
  let g (t : ℝ) := p.derivative.eval (z + t * w) * w
  have hg : Continuous g := by unfold g; fun_prop
  have hdiff (t : ℝ) : HasDerivAt (fun x : ℝ ↦ p.eval (z + x * w)) (g t) t := by
    have ha : HasDerivAt (fun u : ℂ ↦ z + u * w) w (t : ℂ) := by
      simpa using (((hasDerivAt_id (t : ℂ)).mul_const w).const_add z)
    exact ((p.hasDerivAt _).comp _ ha).comp_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hdiff t) (hg.intervalIntegrable ..)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at he
  rw [← he]
  have hcomp : (∫ t in (0 : ℝ)..1, ‖g t‖) ≤
      ∫ t in (0 : ℝ)..1, (‖w‖ * ‖p.derivative.eval z‖) * (1 - t ^ n) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hg.norm.intervalIntegrable ..)
      (Continuous.intervalIntegrable (by fun_prop) ..)
    intro t ht
    simpa [g, norm_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg w)
  have := (intervalIntegral.norm_integral_le_integral_norm (f := g) zero_le_one).trans hcomp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (g := fun x : ℝ ↦ x ^ n)
    (continuous_const.intervalIntegrable ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_const, integral_pow] at this
  simp at this
  convert this using 1
  field_simp
  ring

set_option linter.unusedVariables false in
lemma mean_value_problem_of_real_roots (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x : ℂ, p.eval x = p.eval z → x.im = z.im) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  classical
  by_cases hz : p.derivative.eval z = 0
  · exact ⟨z, hz, by simp [hz]⟩
  let n := p.natDegree - 1
  have hd : p.natDegree = n + 1 := by dsimp [n]; omega
  have hn : 0 < n := by omega
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, hc⟩ := enumerateFactors p.derivative (n := n) (by simp [n])
  have de (x) : p.derivative.eval x = p.derivative.leadingCoeff * ∏ i, (x - c i) := by
    simpa [eval_prod] using congrArg (eval x) hc
  have crit (i) : p.derivative.eval (c i) = 0 := by
    rw [de, prod_eq_zero (mem_univ i) (sub_self _), mul_zero]
  let u (i : Fin n) := (c i).re - z.re
  have cu (i) : c i - z = (u i : ℂ) := by
    apply Complex.ext
    · simp [u]
    · simp [criticalOnLine p hp z h (crit i)]
  have hu (i) : u i ≠ 0 := by
    intro e
    have hh : c i = z := sub_eq_zero.mp (by simp [cu, e])
    exact hz (hh ▸ crit i)
  obtain ⟨j, hle, hsum⟩ := orientReciprocals (fun i ↦ (u i)⁻¹) (fun i ↦ inv_ne_zero (hu i))
  let r (i : Fin n) := u j / u i
  change 0 ≤ ∑ i, (u i)⁻¹ / (u j)⁻¹ at hsum
  simp only [inv_div_inv] at hle hsum
  let w : ℂ := u j
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr (hu j)
  have hwj : z + w = c j := by change z + (u j : ℂ) = _; rw [← cu]; ring
  have ray (t : ℝ) : p.derivative.eval (z + t * w) =
      p.derivative.eval z * ((∏ i, (1 - r i * t) : ℝ) : ℂ) := by
    rw [de, de, Complex.ofReal_prod, mul_assoc, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    have he : z - c i = -(u i : ℂ) := by rw [← cu]; ring
    dsimp only [r, w]
    push_cast
    rw [show z + (t : ℂ) * (u j : ℂ) - c i = (z - c i) + t * u j by ring, he]
    field_simp [hu i]
    ring
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖p.derivative.eval (z + t * w)‖ ≤ ‖p.derivative.eval z‖ * (1 - t ^ n) := by
    rw [ray, norm_mul, Complex.norm_of_nonneg]
    · exact mul_le_mul_of_nonneg_left (segmentProduct r j (div_self (hu j)) hle hsum t ht)
        (norm_nonneg _)
    · exact prod_nonneg fun i _ ↦ sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (hle i) ht.1).trans (by simpa using ht.2))
  have hbound := segmentIntegral p z w n hseg
  rw [hwj] at hbound
  refine ⟨c j, crit j, ?_⟩
  rw [norm_sub_rev (p.eval z), norm_sub_rev z, cu, div_le_iff₀ (norm_pos_iff.mpr hw),
    hd, Nat.cast_add_one, add_sub_cancel_right]
  simpa [w, mul_assoc, mul_comm, mul_left_comm] using hbound

end MeanValueProblem
