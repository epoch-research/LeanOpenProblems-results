import Submission.Proof.MixedCoverageLaw

/-! Role tests occur AFTER the physical centre law. Exactly 1/256 of the
usable-middle statistic survives, on average over physical partitions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
attribute [local instance 2000] Classical.propDecidable
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

lemma roles_probability (T K B : SimpleGraph V) (hTK : T ≤ K) (p A c z : V) (h : Cell T K B p A c z) :
    (fairColorLaw V (Fin 4)).prob (fun role => Roles role p A c z) = 1/256 := by
  have he := four_color_probability (![p,A,z,c]) (cell_square hTK h).frame_injective
    (![0,2,3,1] : Fin 4 → Fin 4)
  norm_num at he
  simpa [Roles,Fin.forall_fin_succ,and_assoc,and_left_comm,and_comm] using he

lemma coeff_role_expect (T K B : SimpleGraph V) (hTK : T ≤ K) (p A z c : V) :
    (fairColorLaw V (Fin 4)).expect (fun role => coeff T K B role p A z c) =
      if K.Adj p A ∧ K.Adj p z ∧ A ≠ z then kernel T K B A z p c / 256 else 0 := by
  by_cases hg : K.Adj p A ∧ K.Adj p z ∧ A ≠ z
  · by_cases hc : c ∈ pool T K B p A z
    · have he (role : V → Fin 4) : coeff T K B role p A z c =
          (kernel T K B A z p c)*(if Roles role p A c z then 1 else 0) := by
        unfold coeff
        by_cases hr : Roles role p A c z <;> simp [hg.1,hg.2.1,hg.2.2,hr]
      simp_rw [he]
      rw [FiniteLaw.expect_const_mul]
      change _ * (fairColorLaw V (Fin 4)).prob _ = _
      rw [roles_probability T K B hTK p A c z ⟨hg.1,hg.2.1,hg.2.2,hc⟩,if_pos hg]
      ring
    · simp [coeff,kernel,hc,hg,FiniteLaw.expect_const]
  · have he (role : V → Fin 4) : coeff T K B role p A z c = 0 := by
      unfold coeff
      split_ifs with h
      · exact (hg ⟨h.1,h.2.1,h.2.2.1⟩).elim
      · rfl
    simp only [he,FiniteLaw.expect_const,if_neg hg]

lemma uncolored_row (T K B : SimpleGraph V) (p A z : V) :
    (∑ c : V, if K.Adj p A ∧ K.Adj p z ∧ A ≠ z then kernel T K B A z p c else 0) =
      if K.Adj p A ∧ z ∈ Mstar T K B p A then 1 else 0 := by
  by_cases hg : K.Adj p A ∧ K.Adj p z ∧ A ≠ z
  · simp only [if_pos hg,kernel_row]
    simp [Mstar,hg.1,hg.2.1,Ne.symm hg.2.2]
  · have hn : ¬ (K.Adj p A ∧ z ∈ Mstar T K B p A) := by
      rintro ⟨hA,hz⟩
      obtain ⟨hz,hne,_⟩ := (mem_Mstar T K B p A z).mp hz
      exact hg ⟨hA,hz,hne.symm⟩
    simp only [if_neg hg,sum_const_zero,if_neg hn]

/-- The exact mean, not a supplied role density. -/
theorem role_average (T K B : SimpleGraph V) (hTK : T ≤ K) :
    (fairColorLaw V (Fin 4)).expect (fun role => ∑ p, ∑ A, probability T K B role p A) =
      Qstar T K B / 256 := by
  simp_rw [FiniteLaw.expect_sum,probability_sum,FiniteLaw.expect_sum,
    div_eq_mul_inv,FiniteLaw.expect_mul_const,coeff_role_expect T K B hTK]
  have he (p A z : V) :
      (∑ c, (if K.Adj p A ∧ K.Adj p z ∧ A ≠ z then kernel T K B A z p c / 256 else 0) *
        (K.degree p:ℝ)⁻¹) =
      (if K.Adj p A ∧ z ∈ Mstar T K B p A then (1:ℝ) else 0) / (K.degree p:ℝ) / 256 := by
    have hh := uncolored_row T K B p A z
    by_cases hg : K.Adj p A ∧ K.Adj p z ∧ A ≠ z
    · simp only [if_pos hg] at hh ⊢
      rw [← sum_mul,← sum_div,hh]; ring
    · simp only [if_neg hg,sum_const_zero] at hh ⊢
      rw [← hh]; simp
  simp_rw [he]
  unfold Qstar
  rw [← div_eq_mul_inv, sum_div]
  apply sum_congr rfl
  intro p _
  rw [sum_div]
  have hA (A : V) : (∑ z, (if K.Adj p A ∧ z ∈ Mstar T K B p A then (1:ℝ) else 0) / (K.degree p:ℝ) / 256) =
      if A ∈ K.neighborFinset p then ((Mstar T K B p A).card:ℝ) / K.degree p / 256 else 0 := by
    by_cases h : K.Adj p A
    · simp only [h,true_and,← sum_div,Finset.sum_boole,SimpleGraph.mem_neighborFinset,if_true,filter_mem_eq_inter,univ_inter]
    · simp [h]
  simp_rw [hA]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter]

lemma exists_roles (T K B : SimpleGraph V) (hTK : T ≤ K) : ∃ role : V → Fin 4,
    Qstar T K B /256 ≤ ∑ p, ∑ A, probability T K B role p A := by
  obtain ⟨role,hrole⟩ := (fairColorLaw V (Fin 4)).exists_expect_le
    (fun role => ∑ p, ∑ A, probability T K B role p A)
  exact ⟨role,(role_average T K B hTK).symm ▸ hrole⟩

end MixedCoverage
