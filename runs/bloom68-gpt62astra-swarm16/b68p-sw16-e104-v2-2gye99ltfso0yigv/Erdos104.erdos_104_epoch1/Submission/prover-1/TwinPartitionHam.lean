import Submission.TwinPartitionHamCore
import Submission.E104Bisect

/-! TwinPartitionHam. -/

namespace Erdos104.Polar
open E104Partition
open scoped BigOperators
attribute [local instance low] Classical.propDecidable

theorem raw_cut_at_scale {n K : ℕ} (hK : 0 < K) (hKn : K ≤ n)
    (A : Finset (Fin 2 → ℝ)) (hA : A.card ≤ n) : Nonempty (RawCut A K (hamScale n K)) := by
  let r := hamScale n K
  obtain ⟨P, hn, hd, hb⟩ := exists_partition_signs finite_ham_sandwich
    (k := 2) (by decide) r A id
  refine ⟨⟨2 * Nat.clog 2 r, P, hn, ?_, ?_⟩⟩
  · have hm := factorCount_scale_le 2 r
    change (∑ i, (P i).totalDegree) ≤ 16 * (r - 1) at hd
    change (∑ i, (1 + (P i).totalDegree)) ≤ 32 * r
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  · intro w hw
    have hwidth : r^2 * (A.filter (fun x => hamWord P x = w)).card ≤ A.card := hb w hw
    have hcap : n ≤ K * r^2 := (hamScale_le_iff (hK.trans_le hKn) hK).mp le_rfl
    rw [Nat.mul_comm K] at hcap
    exact (Nat.mul_le_mul_left_iff (pow_pos (hamScale_pos n K) 2)).mp
      (hwidth.trans (hA.trans hcap))

theorem exists_raw_cut {n K : ℕ} (hK : 0 < K) (hKn : K ≤ n) :
    ∃ r : ℕ, 0 < r ∧ r^2 ≤ 4 * (n / K) ∧
      ∀ A : Finset (Fin 2 → ℝ), A.card ≤ n → Nonempty (RawCut A K r) :=
  ⟨hamScale n K, hamScale_pos n K, hamScale_sq_le hK hKn, raw_cut_at_scale hK hKn⟩

end Erdos104.Polar
