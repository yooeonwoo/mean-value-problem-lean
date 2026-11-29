module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic

@[expose] public section
namespace MeanValueProblem
open Finset

private theorem binomialGeom {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t / m) ^ m ≤ ∑ k ∈ range (m + 1), t ^ k := by
  rw [add_comm, add_pow]
  apply sum_le_sum
  intro k _
  simp only [one_pow, mul_one, div_pow]
  have h : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow m k
  calc
    _ = t ^ k * (m.choose k / (m : ℝ) ^ k) := by ring
    _ ≤ t ^ k * 1 := by gcongr; exact (div_le_one (by positivity)).mpr h
    _ = _ := mul_one _

/-- Choose a critical direction so that the reciprocals, divided by the chosen
one, are bounded above by one and have nonnegative sum. -/
theorem orientReciprocals {n : ℕ} [NeZero n] (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) :
    ∃ j, (∀ i, v i / v j ≤ 1) ∧ 0 ≤ ∑ i, v i / v j := by
  have posCase (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (hs : 0 ≤ ∑ i, w i) :
      ∃ j, (∀ i, w i / w j ≤ 1) ∧ 0 ≤ ∑ i, w i / w j := by
    obtain ⟨j, _, hj⟩ := exists_max_image univ w univ_nonempty
    have hp : 0 < w j := by
      by_contra! he
      have hneg (i) : w i < 0 := lt_of_le_of_ne ((hj i (mem_univ i)).trans he) (hw i)
      exact (sum_neg (fun i _ ↦ hneg i) univ_nonempty).not_ge hs
    exact ⟨j, fun i ↦ (div_le_one hp).mpr (hj i (mem_univ i)),
      by rw [← sum_div]; exact div_nonneg hs hp.le⟩
  by_cases h : 0 ≤ ∑ i, v i
  · exact posCase v hv h
  · simpa using posCase (fun i ↦ -v i) (by simpa) (by simpa using (le_of_not_ge h))

/-- Bound the normalized derivative on the segment to the chosen critical point. -/
theorem segmentProduct {n : ℕ} (r : Fin n → ℝ) (j : Fin n)
    (hj : r j = 1) (hr : ∀ i, r i ≤ 1) (hs : 0 ≤ ∑ i, r i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i, (1 - r i * t)) ≤ 1 - t ^ n := by
  let s := (univ : Finset (Fin n)).erase j
  let m := s.card
  have hn : m + 1 = n := by simp [m, s, Nat.sub_add_cancel (show 1 ≤ n from j.pos)]
  have hnon (i) : 0 ≤ 1 - r i * t := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (hr i) ht.1).trans (by simpa using ht.2))
  have hrSum : -1 ≤ ∑ i ∈ s, r i := by
    have hh := sum_erase_add univ r (mem_univ j)
    change (∑ i ∈ s, r i) + r j = _ at hh
    linarith
  rw [← mul_prod_erase univ (fun i ↦ 1 - r i * t) (mem_univ j), hj, one_mul]
  change (1 - t) * (∏ i ∈ s, (1 - r i * t)) ≤ _
  have hgeo : ∏ i ∈ s, (1 - r i * t) ≤ ∑ k ∈ range (m + 1), t ^ k := by
    by_cases h0 : m = 0
    · have hEmpty : s = ∅ := card_eq_zero.mp h0
      simp [hEmpty, h0]
    have hmr : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hgm := Real.geom_mean_le_arith_mean s (fun _ ↦ (1 : ℝ)) (fun i ↦ 1 - r i * t)
      (by simp) (by simpa [m] using hmr) (fun i _ ↦ hnon i)
    simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hgm
    have hle : (∑ i ∈ s, (1 - r i * t)) / m ≤ 1 + t / m := by
      rw [div_le_iff₀ hmr, sum_sub_distrib, ← sum_mul]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hrSum ht.1]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ ↦ hnon i) _) (hgm.trans hle) m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg fun i _ ↦ hnon i),
      inv_mul_cancel₀ hmr.ne', Real.rpow_one] at hpow
    exact hpow.trans (binomialGeom (Nat.pos_of_ne_zero h0) ht.1)
  have hfinal := mul_le_mul_of_nonneg_left hgeo (sub_nonneg.mpr ht.2)
  rw [hn, mul_comm (1-t) (∑ k ∈ range n, t ^ k), geom_sum_mul_neg] at hfinal
  exact hfinal

end MeanValueProblem
