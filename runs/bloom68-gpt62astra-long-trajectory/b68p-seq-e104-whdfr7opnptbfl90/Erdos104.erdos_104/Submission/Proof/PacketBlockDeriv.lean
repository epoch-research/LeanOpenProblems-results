import Mathlib

/-! # Partial derivatives and a compact barrier perturbation -/
namespace PacketBlock
noncomputable section
open MvPolynomial Set Filter Topology
open scoped Classical
variable {v : Type*}

theorem partial_degree (i : v) (p : MvPolynomial v ℝ) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro e he
  have h := (mem_support_iff.mp he)
  rw [coeff_pderiv] at h
  have hm := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.sum_add_index' (by simp) (by simp)] at hm
  omega

/-- Restrict to the line of the `i`th coordinate. -/
theorem partial_deriv [DecidableEq v] (p : MvPolynomial v ℝ) (z : v → ℝ) (i : v) :
    HasDerivAt (fun t => eval (Function.update z i t) p) (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (z i) a
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    by_cases e : j = i
    · subst j; simpa [pderiv_mul,add_comm,mul_comm] using hp.fun_mul (hasDerivAt_id' (z i))
    · simpa [pderiv_mul,Ne.symm e,e, Function.update_of_ne,mul_comm] using hp.fun_mul (hasDerivAt_const (z i) (z j))

theorem partial_zero_of_max (p : MvPolynomial v ℝ) (z : v → ℝ) (i : v) (h : IsLocalMax (fun y => eval y p) z) :
    eval z (pderiv i p) = 0 := by
  let f (t : ℝ) := Function.update z i t
  have hz : f (z i) = z := Function.update_eq_self i z
  have h' : IsLocalMax (fun y => eval y p) (f (z i)) := hz.symm ▸ h
  exact (partial_deriv p z i).deriv.symm.trans ((h'.comp_continuous
    (show ContinuousAt f (z i) from (continuous_const.update i continuous_id).continuousAt)).deriv_eq_zero)

/-- A boundary gap is stable under sufficiently small perturbations. The same
coefficient works for a finite menu of perturbations/regions (take a minimum).
This formulation treats an empty boundary without a special hypothesis. -/
theorem small_perturbation {α : Type*} [TopologicalSpace α] {K U : Set α} (hK : IsCompact K)
    (hU : IsOpen U) (hUK : U ⊆ K) {z : α} (hz : z ∈ K) {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgap : ∀ y ∈ K \ U, f y < f z) :
    ∃ δ > (0:ℝ), ∀ ε, 0 < ε → ε < δ → ∃ y ∈ U, IsLocalMax (fun x => f x + ε * g x) y := by
  let E := K \ U
  have hE : IsCompact E := hK.diff hU
  have ⟨C,hC⟩ := hK.bddAbove_image hg.abs.continuousOn
  have hb (x) (hx : x ∈ K) : |g x| ≤ C := hC ⟨_,hx,rfl⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb z hz)
  obtain ⟨d,hd,hg₀⟩ : ∃ d > (0:ℝ), ∀ y ∈ E, f y ≤ f z - d := by
    rcases E.eq_empty_or_nonempty with he | hn
    · exact ⟨1,one_pos,by simp [he]⟩
    · obtain ⟨w,hw,hm⟩ := hE.exists_isMaxOn hn hf.continuousOn
      exact ⟨_,sub_pos.mpr (hgap w hw),fun y hy => by simpa using hm hy⟩
  refine ⟨d / (2*C+1),div_pos hd (by linarith),fun ε he he' => ?_⟩
  apply hK.exists_isLocalMax_mem_open hUK (hf.add (continuous_const.mul hg)).continuousOn hz _ hU
  intro y hy
  have h1 := (abs_le.mp (hb z hz)).1
  have h2 := (abs_le.mp (hb y hy.1)).2
  have h3 := (lt_div_iff₀ (by linarith : 0 < 2*C+1)).mp he'
  have h4 := hg₀ y hy
  change f y + ε*g y < f z + ε*g z
  nlinarith only [h3,h4,he,mul_le_mul_of_nonneg_left h1 he.le,mul_le_mul_of_nonneg_left h2 he.le]

/-- Take one positive infinitesimal-scale real for an arbitrary finite list of thresholds. -/
theorem common_small {J : Type*} [Fintype J] (δ : J → ℝ) (hd : ∀ j, 0 < δ j) :
    ∃ ε > (0:ℝ), ∀ j, ε < δ j := by
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨1,one_pos,fun j => isEmptyElim j⟩
  · obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image δ Finset.univ_nonempty
    exact ⟨δ a / 2,half_pos (hd a),fun j => (half_lt_self (hd a)).trans_le (ha _ (Finset.mem_univ j))⟩

end
end PacketBlock
