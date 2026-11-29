module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic

@[expose] public section

namespace MeanValueProblem
open Polynomial Matrix Finset
open scoped ComplexConjugate ComplexOrder

/-- Enumerate the linear factors, retaining multiplicities. -/
theorem enumerateFactors (p : ℂ[X]) {n : ℕ} (h : p.natDegree = n) :
    ∃ a : Fin n → ℂ, p = C p.leadingCoeff * ∏ i, (X - C (a i)) := by
  let l := p.roots.toList
  have hl : l.length = n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, h]
  subst n
  refine ⟨fun i ↦ l.get (i.cast hl.symm), ?_⟩
  refine ((IsAlgClosed.splits p).eq_prod_roots).trans ?_
  -- Replace the multiset by its chosen list before changing the index type.
  have he : (p.roots.map fun x ↦ X - C x).prod =
      ∏ i : Fin p.natDegree, (X - C (l.get (i.cast hl.symm))) := by
    calc
      _ = (l.map fun x ↦ X - C x).prod := by
        change _ = ((↑(l.map fun x ↦ X - C x) : Multiset ℂ[X])).prod
        rw [← Multiset.map_coe, Multiset.coe_toList]
      _ = ∏ i : Fin l.length, (X - C (l.get i)) := by
        rw [← Fin.prod_ofFn]
        change (l.map _).prod = (List.ofFn ((fun x : ℂ ↦ X - C x) ∘ l.get)).prod
        rw [← List.map_ofFn, List.ofFn_get]
      _ = _ := (Equiv.prod_comp (finCongr hl).symm _).symm
  exact congrArg (_ * ·) he

/-- Squared determinant bound for a matrix with unit-modulus entries. -/
theorem unitMatrixDet {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ‖A i j‖ = 1) : ‖A.det‖ ^ 2 ≤ (n : ℝ) ^ n := by
  let H := A * Aᴴ
  have hH : H.PosSemidef := posSemidef_self_mul_conjTranspose A
  let e := hH.isHermitian.eigenvalues
  have hs : ∑ i, e i = (n : ℝ) * n := by
    have ht : H.trace = (n : ℂ) * n := by
      simp [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.mul_conj', hA]
    have h := hH.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at h
    change (n : ℂ) * n = ∑ i, (e i : ℂ) at h
    rw [← Complex.ofReal_sum] at h
    apply Complex.ofReal_injective
    simpa using h.symm
  have he : ∀ i, 0 ≤ e i := hH.eigenvalues_nonneg
  have hprod : ‖A.det‖ ^ 2 = ∏ i, e i := by
    have h := hH.isHermitian.det_eq_prod_eigenvalues
    change (A * Aᴴ).det = ∏ i, (e i : ℂ) at h
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at h
    simpa [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_prod] using h
  rw [hprod]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hgm := Real.geom_mean_le_arith_mean univ (fun _ : Fin n ↦ (1 : ℝ)) e
    (by simp) (by simpa using hnr) (fun i _ ↦ he i)
  simp [hs, hnr.ne'] at hgm
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ he i) _) hgm n
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ he i),
    inv_mul_cancel₀ hnr.ne', Real.rpow_one] at hh

/-- The squared Vandermonde product for points on the unit circle. -/
theorem unitDistanceProduct {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    (∏ i, ∏ j ∈ univ.erase i, ‖a i - a j‖) ≤ (n : ℝ) ^ n := by
  have h := unitMatrixDet hn (vandermonde a) (by simp [vandermonde_apply, norm_pow, ha])
  rw [det_vandermonde] at h
  simp only [norm_prod] at h
  let f (i j : Fin n) := ‖a j - a i‖
  have hrow (i : Fin n) : ∏ j ∈ univ.erase i, ‖a i - a j‖ =
      (∏ j ∈ Iio i, f j i) * (∏ j ∈ Ioi i, f i j) := by
    have he : univ.erase i = Iio i ∪ Ioi i := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    rw [he, prod_union (by simpa [Finset.disjoint_left] using
      (fun j (hj : j < i) (hj' : i < j) ↦ (lt_asymm hj hj')))]
    congr 1
    exact prod_congr rfl fun j _ ↦ norm_sub_rev _ _
  simp_rw [hrow]
  rw [prod_mul_distrib]
  have he : (∏ i, ∏ j ∈ Iio i, f j i) = (∏ j, ∏ i ∈ Ioi j, f j i) := by
    simp only [← filter_gt_eq_Iio, ← filter_lt_eq_Ioi, prod_filter]
    exact prod_comm
  rw [he, ← sq]
  exact h

end MeanValueProblem
