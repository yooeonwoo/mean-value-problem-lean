module

public import MeanValueProblem.Products

@[expose] public section
namespace MeanValueProblem
open Polynomial Finset

private theorem circularProduct {n : ℕ} (hn : 0 < n) (z : ℂ) (a c : Fin n → ℂ)
    (R : ℝ) (hR : 0 < R) (ha : ∀ i, ‖a i - z‖ = R)
    (hc : ∀ i, ((n : ℝ) + 1) * ∏ j, ‖a i - c j‖ =
      R * ∏ j ∈ univ.erase i, ‖a i - a j‖) :
    ∃ j, (∏ i, ‖c j - a i‖) ≤ (n : ℝ) / (n + 1) * R ^ n := by
  let b (i : Fin n) := (a i - z) / (R : ℂ)
  have hb (i) : ‖b i‖ = 1 := by simp [b, ha, abs_of_pos hR, hR.ne']
  have hd (i j) : ‖a i - a j‖ = R * ‖b i - b j‖ := by
    simp [b, ← sub_div, sub_sub_sub_cancel_right, abs_of_pos hR, field]
  have row (i : Fin n) : ((n : ℝ) + 1) * ∏ j, ‖a i - c j‖ =
      R ^ n * ∏ j ∈ univ.erase i, ‖b i - b j‖ := by
    rw [hc, prod_congr rfl (fun j _ ↦ hd i j), prod_mul_distrib]
    simp only [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  have prodBound : ((n : ℝ) + 1) ^ n * (∏ j, ∏ i, ‖c j - a i‖) ≤
      (R ^ n * n) ^ n := by
    have hr := prod_congr (s₁ := univ) rfl (fun i _ ↦ row i)
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hr
    rw [prod_comm (f := fun j i ↦ ‖c j - a i‖)]
    simp_rw [norm_sub_rev (c _) (a _)]
    rw [hr, mul_pow]
    exact mul_le_mul_of_nonneg_left (unitDistanceProduct hn b hb) (by positivity)
  by_contra! h
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let : NeZero n := ⟨hn.ne'⟩
  have hh := prod_lt_prod_of_nonempty₀ (s := univ) (f := fun _ : Fin n ↦ (n : ℝ) / (n + 1) * R ^ n)
    (by intros; positivity) (fun j _ ↦ h j) univ_nonempty
  simp only [prod_const, card_univ, Fintype.card_fin] at hh
  have hlt := mul_lt_mul_of_pos_left hh (show 0 < ((n : ℝ) + 1) ^ n by positivity)
  rw [← mul_pow] at hlt
  have he : ((n : ℝ) + 1) * (n / (n + 1) * R ^ n) = R ^ n * n := by field_simp
  rw [he] at hlt
  exact hlt.not_ge prodBound

private theorem derivativeAtFactor {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    (derivative (∏ k, (X - C (a k)))).eval (a i) =
      ∏ j ∈ univ.erase i, (a i - a j) := by
  rw [← mul_prod_erase univ (fun k ↦ X - C (a k)) (mem_univ i), derivative_mul]
  simp [eval_prod]

set_option linter.unusedVariables false in
lemma mean_value_problem_of_roots_same_norm (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x y : ℂ, p.eval x = p.eval z → p.eval y = p.eval z → x ≠ z → y ≠ z →
      ‖x - z‖ = ‖y - z‖) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  classical
  by_cases hz : p.derivative.eval z = 0
  · exact ⟨z, hz, by simp [hz]⟩
  obtain ⟨q, hq⟩ : X - C z ∣ p - C (p.eval z) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  have hp0 : p - C (p.eval z) ≠ 0 := fun e ↦ by
    have hdeg := congrArg natDegree e
    simp only [natDegree_sub_C, natDegree_zero] at hdeg
    omega
  have hq0 : q ≠ 0 := by intro e; simp [e] at hq; exact hp0 hq
  let n := q.natDegree
  have deg : p.natDegree = n + 1 := by
    calc
      _ = (p - C (p.eval z)).natDegree := natDegree_sub_C.symm
      _ = _ := by rw [hq, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C]; omega
  have hn : 0 < n := by omega
  obtain ⟨a, ha⟩ := enumerateFactors q (n := n) rfl
  obtain ⟨c, hc⟩ := enumerateFactors p.derivative (n := n) (by simp [deg])
  have hL : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hlead : p.leadingCoeff = q.leadingCoeff := by
    have h0 : p.natDegree ≠ 0 := by omega
    have e := congrArg leadingCoeff hq
    rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)))] at e
    simpa using e
  have qe (x) : q.eval x = q.leadingCoeff * ∏ i, (x - a i) := by
    calc
      _ = (C q.leadingCoeff * ∏ i, (X - C (a i))).eval x := congrArg (eval x) ha
      _ = _ := by simp [eval_prod]
  have pe (x) : p.eval x - p.eval z = (x - z) * q.eval x := by
    simpa using congrArg (eval x) hq
  have de (x) : p.derivative.eval x = q.eval x + (x - z) * q.derivative.eval x := by
    simpa [derivative_mul] using congrArg (fun r : ℂ[X] ↦ r.derivative.eval x) hq
  have qa (i) : q.eval (a i) = 0 := by
    rw [qe, prod_eq_zero (mem_univ i) (sub_self _), mul_zero]
  have pa (i) : p.eval (a i) = p.eval z := sub_eq_zero.mp (by simp [pe, qa])
  have az (i) : a i ≠ z := by
    intro he
    exact hz (by simpa [← he, qa] using de (a i))
  let i₀ : Fin n := ⟨0, hn⟩
  let R := ‖a i₀ - z‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (az i₀))
  have hR' (i) : ‖a i - z‖ = R := h _ _ (pa i) (pa i₀) (az i) (az i₀)
  have dc (x) : p.derivative.eval x =
      q.leadingCoeff * ((n : ℂ) + 1) * ∏ j, (x - c j) := by
    simpa [eval_prod, hlead, deg] using congrArg (eval x) hc
  have crit (j) : p.derivative.eval (c j) = 0 := by
    rw [dc, prod_eq_zero (mem_univ j) (sub_self _), mul_zero]
  have da (i) : q.derivative.eval (a i) =
      q.leadingCoeff * ∏ j ∈ univ.erase i, (a i - a j) := by
    simpa [derivative_mul, derivativeAtFactor] using
      congrArg (fun r : ℂ[X] ↦ r.derivative.eval (a i)) ha
  have row (i) : ((n : ℝ) + 1) * ∏ j, ‖a i - c j‖ =
      R * ∏ j ∈ univ.erase i, ‖a i - a j‖ := by
    have e := congrArg norm (de (a i))
    rw [dc, qa, zero_add, da] at e
    simp only [norm_mul, norm_prod, hR'] at e
    have en : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      exact_mod_cast Complex.norm_natCast (n + 1)
    rw [en] at e
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hL)
    linarith only [e, mul_assoc ‖q.leadingCoeff‖ ((n : ℝ) + 1) (∏ j, ‖a i - c j‖),
      mul_left_comm R ‖q.leadingCoeff‖ (∏ j ∈ univ.erase i, ‖a i - a j‖)]
  obtain ⟨j, hj⟩ := circularProduct hn z a c R hR hR' row
  refine ⟨c j, crit j, ?_⟩
  have cjz : c j ≠ z := fun he ↦ hz (he ▸ crit j)
  have dz : ‖p.derivative.eval z‖ = ‖q.leadingCoeff‖ * R ^ n := by
    rw [de, sub_self, zero_mul, add_zero, qe, norm_mul, norm_prod]
    simp_rw [norm_sub_rev z (a _), hR']
    simp
  rw [norm_sub_rev (p.eval z), norm_sub_rev z, pe, norm_mul,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr cjz)), qe, norm_mul,
    norm_prod, dz, deg, Nat.cast_add_one, add_sub_cancel_right]
  calc
    _ ≤ ‖q.leadingCoeff‖ * ((n : ℝ) / (n + 1) * R ^ n) := mul_le_mul_of_nonneg_left hj (norm_nonneg _)
    _ = _ := by ring

end MeanValueProblem
