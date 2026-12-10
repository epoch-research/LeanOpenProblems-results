import FormalConjecturesUtil

/-!
# Finite expectation selection for Erdős 138

It suffices to average over assignments on the union of the finite supports.
-/

namespace Erdos138.Selection

/-- If the expected sum of nonnegative product potentials is below one, a single
assignment makes every potential below one. -/
theorem potential_choice {I X V : Type*} [DecidableEq X] [Fintype V] [Nonempty V]
    (E : Finset I) (A : I → Finset X) (q : X → V → ℝ) (coeff : I → ℝ) (z : I → X → V → ℝ)
    (hq : ∀ s b, 0 ≤ q s b) (hqsum : ∀ s, ∑ b, q s b = 1)
    (hc : ∀ i ∈ E, 0 ≤ coeff i) (hz : ∀ i ∈ E, ∀ s ∈ A i, ∀ b, 0 ≤ z i s b)
    (hsmall : (∑ i ∈ E, coeff i * ∏ s ∈ A i, ∑ b, q s b * z i s b) < 1) :
    ∃ c : X → V, ∀ i ∈ E, coeff i * (∏ s ∈ A i, z i s (c s)) < 1 := by
  classical
  let S := E.biUnion A
  let extend (a : S → V) (s : X) : V :=
    if h : s ∈ S then a ⟨s, h⟩ else Classical.choice ‹Nonempty V›
  have hext (a : S → V) (s : S) : extend a s = a s := dif_pos s.property
  let w (a : S → V) : ℝ := ∏ s : S, q s (a s)
  have hw (a : S → V) : 0 ≤ w a := Finset.prod_nonneg fun s _ => hq s (a s)
  have hmass : ∑ a, w a = 1 := by
    change (∑ a : S → V, ∏ s : S, q s (a s)) = 1
    rw [← Fintype.prod_sum (fun (s : S) (b : V) => q s b)]
    simp [hqsum]
  -- Independence: the average of a product factors into coordinate averages.
  have hfactor (f : X → V → ℝ) :
      (∑ a : S → V, w a * ∏ s ∈ S, f s (extend a s)) =
        ∏ s ∈ S, ∑ b, q s b * f s b := by
    simp_rw [← Finset.prod_coe_sort S, hext]
    simp only [w, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (s : S) (b : V) => q s b * f s b)).symm
  have hmean (i : I) (hi : i ∈ E) :
      (∑ a : S → V, w a * ∏ s ∈ A i, z i s (extend a s)) =
        ∏ s ∈ A i, ∑ b, q s b * z i s b := by
    -- Pad the potential with ones outside its own support.
    let f (s : X) (b : V) : ℝ := if s ∈ A i then z i s b else 1
    have hcap : S ∩ A i = A i := Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem A hi)
    have havg (s : X) : (∑ b, q s b * f s b) =
        if s ∈ A i then ∑ b, q s b * z i s b else 1 := by
      by_cases hs : s ∈ A i <;> simp [f, hs, hqsum]
    have h := hfactor f
    simp_rw [havg] at h
    simpa only [f, Finset.prod_ite_mem, hcap] using h
  let P (a : S → V) (i : I) : ℝ := coeff i * ∏ s ∈ A i, z i s (extend a s)
  have htotal : (∑ a : S → V, w a * ∑ i ∈ E, P a i) < 1 := by
    calc
      _ = ∑ i ∈ E, ∑ a : S → V, w a * P a i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i ∈ E, coeff i * ∏ s ∈ A i, ∑ b, q s b * z i s b := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← hmean i hi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
      _ < 1 := hsmall
  obtain ⟨a, ha⟩ : ∃ a : S → V, (∑ i ∈ E, P a i) < 1 := by
    by_contra! hall
    apply htotal.not_ge
    calc
      (1 : ℝ) = ∑ a, w a := hmass.symm
      _ ≤ _ := Finset.sum_le_sum fun a _ => le_mul_of_one_le_right (hw a) (hall a)
  refine ⟨extend a, fun i hi => ?_⟩
  exact (Finset.single_le_sum (f := P a) (fun j hj =>
    mul_nonneg (hc j hj) (Finset.prod_nonneg fun s hs => hz j hj s hs _)) hi).trans_lt ha

end Erdos138.Selection
