import Submission.Diameter
import Submission.Small
import Submission.Select
import Submission.FiberCard
import Submission.ClusterCount
import Submission.ClusterPair
import Submission.Negative
import Submission.Budget

/-! # A polynomial bound on the cardinality of positive sets. -/

namespace Erdos126

theorem positive_cubic_estimate (A S : Finset ℕ) (hApos : ∀ a ∈ A, 0 < a)
    (hSpr : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (nsum a b).primeFactors ⊆ S) :
    A.card ≤ 300 * (S.card + 1)^3 := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨x, hx, z, hz, hmax, hfar⟩ := exists_diameter A hApos hne
    let M := nsum x z
    by_cases hM : 16 < M
    · have hH : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      let P (b p y : ℕ) := 0 < depth p b y ∧ Real.log M ≤ 4*(S.card:ℝ)*score p b y
      have cover' (b y : ℕ) (hb : b ∈ A) (hy : y ∈ A) (h : M ≤ (nsum b y)^2) :
          ∃ p ∈ S, P b p y := by
        have hby : b ≠ y := by
          rintro rfl
          rw [nsum_self_pos (hApos b hb)] at h
          omega
        exact select_deep hM h (hApos _ hb) (hApos _ hy) (hsupp _ hb _ hy hby)
      have cover (a : ℕ) (ha : a ∈ A) : (∃ p ∈ S, P x p a) ∨ ∃ p ∈ S, P z p a :=
        (hfar a ha).imp (cover' _ _ hx ha) (cover' _ _ hz ha)
      have bound : A.card ≤ 2 * S.card * (4 * S.card^2 + 1) := by
        apply card_le_two_endpoint_fibers x z cover
        intro b hbx p hp B hBA _ hP
        have hb : b ∈ A := hbx.elim (· ▸ hx) (· ▸ hz)
        apply card_le_of_cluster_scaled kern hp hH
        · intro q hq
          apply prime_mass_budget B (hSpr _ hq) (by omega)
            (fun _ ha => hApos _ (hBA ha))
          exact fun a ha a' ha' => hmax _ (hBA ha) _ (hBA ha')
        · intro i hi
          rcases Finset.mem_offDiag.mp hi with ⟨ha, ha', haa'⟩
          exact sum_kern_le_zero_of_subset (hApos _ (hBA ha)) (hApos _ (hBA ha')) haa'
            (hsupp _ (hBA ha) _ (hBA ha') haa')
        · intro i hi
          rcases Finset.mem_offDiag.mp hi with ⟨ha, ha', haa'⟩
          have hpair := cluster_pair (hSpr _ hp) (hApos _ hb) (hApos _ (hBA ha))
            (hApos _ (hBA ha')) haa' (hP _ ha).1 (hP _ ha').1
          rcases le_total (score p b i.1) (score p b i.2) with h|h
          · rw [min_eq_left h] at hpair
            exact (hP _ ha).2.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
          · rw [min_eq_right h] at hpair
            exact (hP _ ha').2.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
      exact bound.trans (by nlinarith [sq_nonneg S.card, Nat.zero_le (S.card^3)])
    · have hsmall := card_le_of_nsum_le_sixteen A hApos hne
          (fun _ ha _ hb => (hmax _ ha _ hb).trans (by omega : M ≤ 16))
      have hpos : 0 < (S.card + 1)^3 := by positivity
      omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end Erdos126
