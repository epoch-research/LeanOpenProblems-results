import Submission.NonFano.FanoDefs
import Submission.NonFano.NFGroupQuotient
import Submission.NonFano.NFGroupOrder

/-! Round a large separated near-system of Hamming translations to a group of
order a power of two. This uses only the permutation hypotheses in `NearSystem`. -/
namespace NonFano
open Finset GroupRounding

/-- The order of a positive-size near-system is within the indicated factors of
an actual power of two. -/
theorem nearSystem_pow {N : ℕ} (hN : 0 < N) (T : NearSystem N) :
    ∃ k : ℕ, 9*N ≤ 10*2^k ∧ 9*2^k ≤ 10*N := by
  classical
  let G := Rounded hN T
  let e : Row T ↪ G := ⟨rowClass hN, rowClass_injective hN⟩
  let I := univ.map e
  have hcard : I.card = T.rows.card := by simp only [I, card_map, card_univ, row_card]
  have hlo : 99*N ≤ 100*I.card := hcard.symm ▸ T.high
  have hup : 98*Fintype.card G ≤ 100*N := card_upper hN T
  have hI : 3*Fintype.card G < 4*I.card := by omega
  obtain ⟨k,hk⟩ := order_pow_two I hI (by
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_map.mp ht
    exact inv_eq_of_mul_eq_one_left (rowClass_sq hN x))
  have := I.card_le_univ
  exact ⟨k, by omega, by omega⟩

end NonFano
