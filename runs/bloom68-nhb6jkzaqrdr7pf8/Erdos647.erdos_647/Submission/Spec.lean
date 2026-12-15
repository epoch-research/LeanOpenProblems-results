import FormalConjecturesUtil
import Submission.Basic
import Submission.Closing

/-!
# Erdős Problem 647

*Reference:* [erdosproblems.com/647](https://www.erdosproblems.com/647)
-/

namespace Erdos647

open Filter ArithmeticFunction.sigma

/-- Let $\tau(n)$ count the number of divisors of $n$. Is there some $n > 24$ such that
$$
  \max_{m < n}(m + \tau(m)) \leq n + 2?
$$ -/
theorem erdos_647 : ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := by
  sorry

end Erdos647

theorem Erdos647.erdos_647.disproof : ¬ (type_of% @Erdos647.erdos_647) := by
  intro hex
  obtain ⟨n, hn, h360360, h_all, h_min⟩ := Erdos647.exists_minimal_counterexample hex
  obtain ⟨j₁, hj1_lt, hj1_even, hj1_wit, hj1_nonlift, hj1_min, htrich⟩ :=
    Erdos647.minimal_half_witness_trichotomy hn h360360 h_all h_min
  obtain ⟨A₀, hA16, hA_le, hA_not, hA_min, hk_pos, hk_lt, hk_dvd, hAh_gt1, hdvd_M⟩ :=
    Erdos647.exists_smallest_non_divisor (by omega) h360360
  obtain ⟨a₀, ha₀_pos, hp_prime, hA_pow, hB_pow, htau_A₀, htau_B₀,
    hc_pos, hc_lt_p, hk_eq, h2a_le, hp2_struct, ha1_struct⟩ :=
    Erdos647.prime_pow_bound_of_min_non_divisor hn hA16 hA_not hA_min h_all
  obtain ⟨hA_sq_half, hA_sq_n⟩ :=
    Erdos647.sq_min_non_divisor_le_sqrt hn hA16 hA_min
  rcases htrich with
    ⟨hnot16, hj1_4, hmod64, hp8, htau8, htau4⟩ |
    ⟨h16, h64, hnot32, hj1_8⟩ |
    ⟨h16, hnot64, hj1_14, hj1_16⟩
  · obtain ⟨hA_eq16, _, _, hp24⟩ :=
      Erdos647.eq_sixteen_and_prime_cofactors_of_not_dvd_16 hn h360360 hA16 hA_min hnot16 h_all
    sorry
  · obtain ⟨a16, ha16_mem, hdvd_2a, hnot_2a1, hp16, htau_half8⟩ :=
      Erdos647.exists_prime_cofactor_sub_sixteen_of_dvd_64 hn h64 h_all
    obtain ⟨hmod17, hmod19, hmod23⟩ :=
      Erdos647.mod_17_19_23_of_dvd_16 hn h360360 h16 h_all
    obtain ⟨hA17, hA32, hA_class⟩ :=
      Erdos647.min_non_divisor_classification_of_not_dvd_32 hn hA16 hA_not hA_min h_all h16 hnot32
    sorry
  · obtain ⟨hmod17, hmod19, hmod23⟩ :=
      Erdos647.mod_17_19_23_of_dvd_16 hn h360360 h16 h_all
    have h49_imp := fun (h49_lt : 49 < A₀) =>
      Erdos647.sixteen_le_of_lt_49_min_non_divisor (Nat.lt_trans (by decide) hn) hA_min h49_lt hj1_16
    have h121_imp := fun (h121_lt : 121 < A₀) (hj16 : 16 ≤ j₁) (hj24 : j₁ ≤ 24) =>
      Erdos647.half_witness_le_24_classification_of_gt_121 hn h360360 h121_lt hA_min h_all
        hj16 hj24 hj1_even hj1_wit
    sorry
