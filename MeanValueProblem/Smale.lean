module

public import MeanValueProblem.Quarter
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
namespace MeanValueProblem
open Polynomial Complex Metric Finset Set Filter
open scoped Topology

/-- Lift the identity on a disc of regular values to the sheet through a
prescribed preimage of its center. -/
private theorem inverseBranch (f : ℂ[X]) (z : ℂ) (hf : f.eval z = 0) {R : ℝ}
    (hR : 0 < R) (hreg : ∀ x, f.derivative.eval x = 0 → R ≤ ‖f.eval x‖) :
    ∃ G : ℂ → ℂ, G 0 = z ∧ (∀ w ∈ ball 0 R, f.eval (G w) = w) ∧
      ∀ w ∈ ball 0 R, HasDerivAt G (f.derivative.eval (G w))⁻¹ w := by
  classical
  let D := ball (0 : ℂ) R
  let : ContractibleSpace D := Metric.contractibleSpace_ball hR
  let : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  let a : D := ⟨0, mem_ball_self hR⟩
  let ι : C(D, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨L, ⟨hL, he⟩, _⟩ := f.isCoveringMapOn_eval.existsUnique_continuousMap_lifts
    (a₀ := a) (e₀ := z) ι hf (by
      intro w ⟨x, hx, hval⟩
      have hlt : ‖(w : ℂ)‖ < R := by simpa only [D, mem_ball, dist_zero_right] using w.property
      change f.eval x = (w : ℂ) at hval
      exact hlt.not_ge (hval ▸ hreg x hx))
  let G (w : ℂ) := if hw : w ∈ D then L ⟨w, hw⟩ else z
  have eqG (w : D) : G w = L w := dite_eq_left w.property
  have hG : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert L.continuous using 1
    exact funext eqG
  have hGf (w) (hw : w ∈ D) : f.eval (G w) = w := by
    rw [show G w = L ⟨w, hw⟩ from dite_eq_left hw]
    exact congrFun he ⟨w, hw⟩
  refine ⟨G, (eqG a).trans hL, hGf, ?_⟩
  intro w hw
  apply HasDerivAt.of_local_left_inverse (hG.continuousAt (isOpen_ball.mem_nhds hw))
    (f.hasDerivAt (G w))
  · intro h
    have hlt : ‖w‖ < R := by simpa using hw
    exact hlt.not_ge (hGf w hw ▸ hreg (G w) h)
  · filter_upwards [isOpen_ball.mem_nhds hw] with x hx using hGf x hx

set_option linter.unusedVariables false in
lemma mean_value_problem_leq_4 (p : Polynomial ℂ) (hp : 2 ≤ p.degree) (z : ℂ) (K : ℝ):
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ 4 *‖p.derivative.eval z‖ := by
  classical
  by_cases hz : p.derivative.eval z = 0
  · exact ⟨z, hz, by simp [hz]⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hd : 2 ≤ p.natDegree := by
    rw [degree_eq_natDegree hp0] at hp
    exact_mod_cast hp
  let f := p - C (p.eval z)
  have hf (x) : f.eval x = p.eval x - p.eval z := by simp [f]
  have hD : f.derivative = p.derivative := by simp [f]
  have hd' : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  let T := p.derivative.roots.toFinset
  have hT : T.Nonempty := Multiset.toFinset_nonempty.mpr ((IsAlgClosed.splits _).roots_ne_zero hd')
  obtain ⟨c, hc, hmin⟩ := exists_min_image T (fun x ↦ ‖f.eval x‖) hT
  have crit : p.derivative.eval c = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hc)
  refine ⟨c, crit, ?_⟩
  let R := ‖f.eval c‖
  have reg (x) (hx : f.derivative.eval x = 0) : R ≤ ‖f.eval x‖ := by
    apply hmin x
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (derivative_ne_zero.mpr (by omega : p.natDegree ≠ 0))).mpr
    rwa [hD] at hx
  rw [norm_sub_rev (p.eval z), ← hf]
  by_cases h0 : R = 0
  · change R / _ ≤ _
    rw [h0, zero_div]
    positivity
  have hR : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  obtain ⟨G, hG0, hGf, hdG⟩ := inverseBranch f z (by simp [hf]) hR reg
  have hcz : c - z ≠ 0 := sub_ne_zero.mpr (fun he ↦ hz (he ▸ crit))
  let g (w : ℂ) := (G w - z) / (c - z)
  have dg (w) (hw : w ∈ ball 0 R) :
      HasDerivAt g ((f.derivative.eval (G w))⁻¹ / (c - z)) w :=
    ((hdG w hw).sub_const z).div_const _
  have hgi : InjOn g (ball 0 R) := by
    intro x hx y hy he
    have e : G x = G y := by simpa [g, hcz] using he
    rw [← hGf x hx, ← hGf y hy, e]
  have hgo (w) (hw : w ∈ ball 0 R) : g w ≠ 1 := by
    intro h
    have e : G w = c := sub_left_inj.mp ((div_eq_one_iff_eq hcz).mp h)
    have ew := hGf w hw
    rw [e] at ew
    have hlt : ‖w‖ < R := by simpa using hw
    exact hlt.ne (congrArg norm ew.symm)
  have bound := quarterBound hR (fun x hx ↦ (dg x hx).differentiableAt.differentiableWithinAt)
    (by simp [g, hG0]) hgi hgo
  rw [(dg 0 (mem_ball_self hR)).deriv, hG0, hD, norm_div, norm_inv] at bound
  have hdn := norm_pos_iff.mpr hz
  have hcn := norm_pos_iff.mpr hcz
  rw [norm_sub_rev z, div_le_iff₀ hcn]
  change R ≤ _
  field_simp at bound
  linarith

end MeanValueProblem
