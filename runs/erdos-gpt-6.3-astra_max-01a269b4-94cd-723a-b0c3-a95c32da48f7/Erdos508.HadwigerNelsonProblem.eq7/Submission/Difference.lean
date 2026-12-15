import FormalConjecturesUtil

/-! # Degree reduction by taking differences at distinct translates -/

namespace Erdos508.Average
open Polynomial

lemma affine_of_degree_one {p : ℝ[X]} (h : p.natDegree = 1) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : ℝ, eval x p = a*x+b := by
  obtain ⟨a,b,e⟩ := exists_eq_X_add_C_of_natDegree_le_one h.le
  refine ⟨a,b,?_,fun x => by rw [e]; simp⟩
  rintro rfl
  simp [e] at h

lemma degree_difference {p : ℝ[X]} (hp : 1 < p.natDegree) {x y : ℝ} (h : x ≠ y) :
    (taylor x p - taylor y p).natDegree = p.natDegree - 1 := by
  apply le_antisymm
  · apply natDegree_le_pred
    · simpa only [natDegree_taylor,max_self] using natDegree_sub_le (taylor x p) (taylor y p)
    · rw [coeff_sub,coeff_taylor_natDegree,coeff_taylor_natDegree,sub_self]
  · have e : (hasseDeriv (p.natDegree - 1) p).natDegree = 1 := by
      rw [natDegree_hasseDeriv]; omega
    obtain ⟨a,b,ha,hb⟩ := affine_of_degree_one e
    apply le_natDegree_of_ne_zero
    rw [coeff_sub,taylor_coeff,taylor_coeff,hb,hb,sub_ne_zero]
    exact fun r => h (mul_left_cancel₀ ha (add_right_cancel r))

end Erdos508.Average
