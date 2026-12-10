import Submission.Proof.FiberSweepSurface

/-! No links can escape through vertical infinity. The high pure power in
`force` gives a fixed nonzero leading coefficient in that variable, even on
singular base slices. Compactness is used only to choose a box, not to price it. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open MvPolynomial Finset Set
open scoped Classical NNReal
set_option linter.unusedSimpArgs false

theorem profile_degree (x : Point) (p : P4) : (profile x p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le; intro m hm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod]
  apply Polynomial.natDegree_mul_le.trans
  rw [show profile x (C (coeff m p))=Polynomial.C (coeff m p) by simp [profile],Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ i, m i := by
      apply sum_le_sum; intro i _; rw [map_pow]; apply (Polynomial.natDegree_pow_le ..).trans
      suffices h : ((profile x) (X i)).natDegree ≤ 1 by simpa [mul_comm] using Nat.mul_le_mul_left (m i) h
      by_cases e : i=3 <;> simp [profile,e,Polynomial.natDegree_add_le_of_degree_le]
    _ ≤ _ := by have h := le_totalDegree hm; rwa [Finsupp.sum_fintype _ _ (by simp)] at h

theorem fixed_vertical (s t u : ℝ) (p : P4) {h : ℕ} (hp : p.totalDegree≤h) {a : ℝ} (ha : a≠0) :
    let B := profile ![s,t,u,0] (force p h a)
    B.natDegree=h+9 ∧ B.leadingCoeff=a := by
  let z : Point := ![s,t,u,0]
  let v := Polynomial.X (R := ℝ)
  let c := Polynomial.C (R := ℝ)
  let rest := c (a*(s^(h+10)+u^(h+8)))+c (a*u^(h+6))*v+c (a*s^(h+3))*v^2
  have eq : profile z (force p h a)=(profile z p+rest)+c a*v^(h+9) := by
    simp only [force,map_add,map_mul,map_pow,rest]; have read (i : Fin 4) : profile z (X i)=if i=3 then v else c (z i) := by
      by_cases e : i=3 <;> simp [profile,e,v,c,z,Matrix.cons_val_three]
    simp [read,z,c,v,profile,Matrix.cons_val_three]; ring
  have bound : rest.natDegree ≤ 2 := by
    apply (Polynomial.natDegree_add_le ..).trans; apply max_le
    · apply (Polynomial.natDegree_add_le ..).trans; apply max_le (by rw [Polynomial.natDegree_C]; decide); exact (Polynomial.natDegree_C_mul_le ..).trans (by simp [v])
    · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp [v])
  have lt : (profile z p+rest).natDegree < (c a*v^(h+9)).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow _ _ ha]; exact (Polynomial.natDegree_add_le ..).trans_lt (max_lt (((profile_degree ..).trans hp).trans_lt (by omega)) (bound.trans_lt (by omega)))
  change (profile z _).natDegree=_ ∧ (profile z _).leadingCoeff=_
  rw [eq,Polynomial.natDegree_add_eq_right_of_natDegree_lt lt,Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree lt)]
  exact ⟨Polynomial.natDegree_C_mul_X_pow _ _ ha,Polynomial.leadingCoeff_C_mul_X_pow ..⟩

/-- A uniform bound valid for ALL roots, not just tracked roots. This also
works for a compact product of a base window and a horizontal clip. -/
theorem height_bound {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (s t u : K → ℝ) (cs : Continuous s) (ct : Continuous t) (cu : Continuous u) (p : P4) {h : ℕ}
    (hp : p.totalDegree≤h) {a : ℝ} (ha : a≠0) : ∃ R : ℝ, ∀ k v, eval ![s k,t k,u k,v] (force p h a)=0 → v ∈ Icc (-R) R := by
  let z (k : K) : Point := ![s k,t k,u k,0]
  have cz : Continuous z := by apply continuous_pi; intro i; fin_cases i <;> dsimp [z] <;> fun_prop
  let B (k : K) := profile (z k) (force p h a)
  have deg (k : K) := fixed_vertical (s k) (t k) (u k) p hp ha
  have cb : Continuous (fun k => (B k).cauchyBound) := by
    simp only [Polynomial.cauchyBound,B,z,(deg _).1,(deg _).2]
    apply Continuous.add _ continuous_const; apply Continuous.div_const
    apply Continuous.finset_sup_apply; intro i _; exact ((profile_family z cz (force p h a)).2 i).nnnorm
  obtain ⟨R,bd⟩ := isCompact_univ.bddAbove_image (continuous_subtype_val.comp cb).continuousOn
  refine ⟨R,fun k v hv => ?_⟩
  have nz : B k ≠ 0 := fun e => ha (by rw [←(deg k).2]; change (B k).leadingCoeff=0; simp [e])
  have vr : (B k).IsRoot v := by
    change (profile (z k) (force p h a)).eval v=0; rw [profile_val]; have sh : shift (z k) v=![s k,t k,u k,v] := by funext i; fin_cases i <;> simp [shift,z,Function.update,Fin.reduceFinMk]
    rwa [sh]
  have le : (‖v‖₊ : ℝ) ≤ R := (show (‖v‖₊ : ℝ) ≤ (B k).cauchyBound from by exact_mod_cast (vr.norm_lt_cauchyBound nz).le).trans (bd ⟨k,Set.mem_univ _,rfl⟩)
  simpa [Real.norm_eq_abs,abs_le] using le

end
end Research104.FiberSweep.Polar
