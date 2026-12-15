import Submission.Order

/-! A finite propagation certificate and its consequence for cubic Fermat congruences. -/

open Nat

namespace Erdos364

private def Forced (k n r : ℕ) := n ∣ k ∧ n ≠ 0 ∧ (oddSupport n).card = r ∧ Binary.expo (oddSupport n) = n

private lemma extend {k n r : ℕ} (h : Center (2 ^ k)) (hs : Forced k n r) (q d : ℕ)
    (hp : q.Prime)
    (ht : q ≠ 2 ∧ ¬ q ∣ n ∧ d ∣ n ∧ q ∣ (2 ^ d) ^ 2 - 1 ∧ ¬ q ^ 2 ∣ (2 ^ d) ^ 2 - 1) :
    Forced k (n * q) (r + 1) := by
  obtain ⟨hd,hn,hr,hex⟩ := hs
  obtain ⟨h2,hq,he,h1⟩ := ht
  have hqk : q ∣ k := by
    obtain ⟨l,rfl⟩ := he.trans hd
    rw [pow_mul] at h
    exact dvd_mul_of_dvd_right (h.dvd_multiplier ⟨hp,h1⟩) _
  refine ⟨(hp.coprime_iff_not_dvd.mpr hq).symm.mul_dvd_of_dvd_of_dvd hd hqk,
    Nat.mul_ne_zero hn hp.ne_zero, ?_⟩
  have hnot : q ∉ oddSupport n := fun hm ↦ hq (mem_primeFactors.mp (Finset.mem_erase.mp hm).2).2.1
  have he' : oddSupport (n * q) = insert q (oddSupport n) := by
    rw [oddSupport, Nat.primeFactors_mul hn hp.ne_zero, hp.primeFactors, Finset.union_singleton,
      Finset.erase_insert_of_ne h2]
    rfl
  rw [he', Finset.card_insert_of_notMem hnot, hr, Binary.expo, Finset.prod_insert hnot]
  exact ⟨rfl, (congrArg (q * ·) hex).trans (Nat.mul_comm q n)⟩

set_option exponentiation.threshold 500000 in
set_option maxHeartbeats 2000000 in
/-- Each line supplies a prime `q` and an already forced divisor `d` of `k`.
    The prime divides `4 ^ d - 1` once, so it too must divide `k`. -/
theorem Center.two_certificate {k : ℕ} (h : Center (2 ^ k)) :
    68 ≤ (oddSupport k).card ∧ 10 ^ 321 ≤ Binary.expo (oddSupport k) := by
  have s : Forced k 1 0 := ⟨one_dvd _, one_ne_zero, by simp [oddSupport, Binary.expo]⟩
  have s := extend h s 3 1 (by norm_num) (by decide)
  have s := extend h s 7 3 (by norm_num) (by decide)
  have s := extend h s 43 7 (by norm_num) (by decide)
  have s := extend h s 127 7 (by norm_num) (by decide)
  have s := extend h s 337 21 (by norm_num) (by decide)
  have s := extend h s 431 43 (by norm_num) (by decide)
  have s := extend h s 863 431 (by norm_num) (by decide)
  have s := extend h s 1033 129 (by norm_num) (by decide)
  have s := extend h s 2287 381 (by norm_num) (by decide)
  have s := extend h s 3049 381 (by norm_num) (by decide)
  have s := extend h s 3449 431 (by norm_num) (by decide)
  have s := extend h s 5179 2589 (by norm_num) (by decide)
  have s := extend h s 5419 21 (by norm_num) (by decide)
  have s := extend h s 6199 3099 (by norm_num) (by decide)
  have s := extend h s 6899 3449 (by norm_num) (by decide)
  have s := extend h s 9719 43 (by norm_num) (by decide)
  have s := extend h s 13723 6861 (by norm_num) (by decide)
  have s := extend h s 13799 6899 (by norm_num) (by decide)
  have s := extend h s 15241 381 (by norm_num) (by decide)
  have s := extend h s 18199 337 (by norm_num) (by decide)
  have s := extend h s 21569 337 (by norm_num) (by decide)
  have s := extend h s 37339 2667 (by norm_num) (by decide)
  have s := extend h s 42463 7077 (by norm_num) (by decide)
  have s := extend h s 43963 1293 (by norm_num) (by decide)
  have s := extend h s 61991 6199 (by norm_num) (by decide)
  have s := extend h s 74219 37109 (by norm_num) (by decide)
  have s := extend h s 82339 41169 (by norm_num) (by decide)
  have s := extend h s 96587 48293 (by norm_num) (by decide)
  have s := extend h s 103471 10347 (by norm_num) (by decide)
  have s := extend h s 103561 2589 (by norm_num) (by decide)
  have s := extend h s 123983 61991 (by norm_num) (by decide)
  have s := extend h s 124183 20697 (by norm_num) (by decide)
  have s := extend h s 130057 16257 (by norm_num) (by decide)
  have s := extend h s 136067 68033 (by norm_num) (by decide)
  have s := extend h s 136379 6199 (by norm_num) (by decide)
  have s := extend h s 148439 74219 (by norm_num) (by decide)
  have s := extend h s 160091 16009 (by norm_num) (by decide)
  have s := extend h s 174943 29157 (by norm_num) (by decide)
  have s := extend h s 196271 1033 (by norm_num) (by decide)
  have s := extend h s 198337 3099 (by norm_num) (by decide)
  have s := extend h s 217519 108759 (by norm_num) (by decide)
  have s := extend h s 243857 15241 (by norm_num) (by decide)
  have s := extend h s 248593 5179 (by norm_num) (by decide)
  have s := extend h s 272759 136379 (by norm_num) (by decide)
  have s := extend h s 289759 144879 (by norm_num) (by decide)
  have s := extend h s 347587 9147 (by norm_num) (by decide)
  have s := extend h s 349759 381 (by norm_num) (by decide)
  have s := extend h s 382271 38227 (by norm_num) (by decide)
  have s := extend h s 392543 196271 (by norm_num) (by decide)
  have s := extend h s 441569 13799 (by norm_num) (by decide)
  have s := extend h s 444793 55599 (by norm_num) (by decide)
  have s := extend h s 448057 2667 (by norm_num) (by decide)
  have s := extend h s 483281 6041 (by norm_num) (by decide)
  have s := extend h s 490631 301 (by norm_num) (by decide)
  have s := extend h s 514711 903 (by norm_num) (by decide)
  have s := extend h s 519527 37109 (by norm_num) (by decide)
  have s := extend h s 581663 290831 (by norm_num) (by decide)
  have s := extend h s 609641 15241 (by norm_num) (by decide)
  have s := extend h s 620827 310413 (by norm_num) (by decide)
  have s := extend h s 657607 328803 (by norm_num) (by decide)
  have s := extend h s 672103 112017 (by norm_num) (by decide)
  have s := extend h s 672379 48027 (by norm_num) (by decide)
  have s := extend h s 743881 6199 (by norm_num) (by decide)
  have s := extend h s 780343 390171 (by norm_num) (by decide)
  have s := extend h s 799543 133257 (by norm_num) (by decide)
  have s := extend h s 873553 54597 (by norm_num) (by decide)
  have s := extend h s 892657 6199 (by norm_num) (by decide)
  have s := extend h s 981263 490631 (by norm_num) (by decide)
  have he := Finset.card_le_card (Finset.erase_subset_erase 2
    (Nat.primeFactors_mono s.1 h.base.2.2.ne'))
  change (oddSupport _).card ≤ (oddSupport k).card at he
  rw [s.2.2.1] at he
  have hsub := Finset.erase_subset_erase 2 (Nat.primeFactors_mono s.1 h.base.2.2.ne')
  have hdiv := Binary.expo_dvd hsub
  have hdiv := dvd_trans (dvd_of_eq s.2.2.2.symm) hdiv
  exact ⟨he, le_trans (by decide) (Nat.le_of_dvd (Binary.valid_oddSupport k).pos hdiv)⟩

theorem Center.two_support {k : ℕ} (h : Center (2 ^ k)) : 68 ≤ (oddSupport k).card :=
  h.two_certificate.1

/-- In addition to the count below, one of the primes has to exceed twice
    the product lower bound, with the full odd support as the order of four. -/
theorem Center.two_large_cube {k : ℕ} (h : Center (2 ^ k)) :
    ∃ q, CubePrime 2 q ∧ q % 4 = 3 ∧ 2 * 10 ^ 321 < q ∧
      ∀ j : ℕ, q ∣ 4 ^ j - 1 ↔ Binary.expo (oddSupport k) ∣ j := by
  have hn := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 68) h.two_support)
  obtain ⟨q,hq,h3,_,hd,ho⟩ := h.cube_of_exact_order (by decide) hn
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hd
  have hb := h.two_certificate.2
  exact ⟨q,hq,h3,by omega,ho⟩

/-- A putative center that is a power of two would require at least this many
    distinct primes, all `3 (mod 4)`, with `2 ^ (q - 1) ≡ 1 (mod q ^ 3)`. -/
theorem Center.two_many_cubes {k : ℕ} (h : Center (2 ^ k)) :
    ∃ T : Finset ℕ, 590295810358705651574 ≤ T.card ∧
      ∀ q ∈ T, CubePrime 2 q ∧ q % 4 = 3 ∧ ¬q ∣ k ∧ q ∣ (2 ^ k) ^ 2 - 1 := by
  obtain ⟨T,hT,hc⟩ := h.many_cubes (by decide)
  have bound (r : ℕ) (hr : 68 ≤ r) : 590295810358705651574 + r * 2 ≤ (2 ^ r - 1) * 2 := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  exact ⟨T, by have := bound _ h.two_support; omega, hT⟩

end Erdos364
