import Submission.Descent
import Mathlib.Tactic.NormNum.Prime

/-! Prime witnesses determine a divisibility sequence of necessary exponents. -/

open Nat

namespace Erdos364

/-- All prime witnesses to failure of powerfulness in the two neighbors. -/
def batch (m : ℕ) := (m ^ 2 - 1).primeFactors.filter (fun p ↦ ¬p ^ 2 ∣ m ^ 2 - 1)

lemma mem_batch {p m : ℕ} : p ∈ batch m ↔ SimplePrime p (m ^ 2 - 1) := by
  rw [batch, Finset.mem_filter, mem_primeFactors]
  refine ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1, ?_⟩, h.2.2⟩⟩
  exact fun he ↦ h.2.2 (he.symm ▸ dvd_zero _)

def multiplier (m : ℕ) := ∏ p ∈ batch m, p

lemma multiplier_pos (m : ℕ) : 0 < multiplier m :=
  Finset.prod_pos fun _ hp ↦ (mem_batch.mp hp).1.pos

lemma dvd_multiplier_iff {m p : ℕ} (hp : p.Prime) :
    p ∣ multiplier m ↔ SimplePrime p (m ^ 2 - 1) := by
  rw [multiplier, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    have h := mem_batch.mp hq
    exact ((prime_dvd_prime_iff_eq hp h.1).mp hd).symm ▸ h
  · exact fun h ↦ ⟨p, mem_batch.mpr h, dvd_refl _⟩

lemma Center.multiplier_dvd {m k : ℕ} (h : Center (m ^ k)) : multiplier m ∣ k := by
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id ?_) (prod_primeFactors_dvd k)
  intro p hp
  have hs := mem_batch.mp hp
  exact mem_primeFactors.mpr ⟨hs.1, h.dvd_multiplier hs, h.base.2.2.ne'⟩

/-- Start at one and repeatedly adjoin the prime witnesses in the neighbors of the
resulting power. Each step uses the entire batch, even if it contains several primes. -/
def trajectory (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => trajectory a i * multiplier (a ^ trajectory a i)

lemma trajectory_pos (a i : ℕ) : 0 < trajectory a i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos ih (multiplier_pos _)

lemma Center.trajectory_dvd {a k : ℕ} (h : Center (a ^ k)) (i : ℕ) :
    trajectory a i ∣ k := by
  induction i with
  | zero => exact one_dvd _
  | succ i ih =>
    obtain ⟨c, rfl⟩ := ih
    rw [pow_mul] at h
    exact Nat.mul_dvd_mul_left _ h.multiplier_dvd

lemma powerful_pow_pos {a k : ℕ} (h : Powerful a) (hk : 0 < k) : Powerful (a ^ k) := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h1 | h2
  · simpa [← h1]
  · exact powerful_pow h2

lemma trajectory_lt_of_not_center {a i : ℕ} (ha : 0 < a) (he : 2 ∣ a) (hp : Powerful a)
    (hn : ¬ Center (a ^ trajectory a i)) : trajectory a i < trajectory a (i + 1) := by
  have ht := trajectory_pos a i
  have hx : ¬Powerful ((a ^ trajectory a i) ^ 2 - 1) := fun hx ↦
    hn ⟨Nat.pow_pos ha, he.trans (dvd_pow_self _ ht.ne'), powerful_pow_pos hp ht, hx⟩
  obtain ⟨p, h⟩ := not_powerful_iff.mp hx
  have h1 := lt_of_lt_of_le h.1.one_lt (Nat.le_of_dvd (multiplier_pos _) ((dvd_multiplier_iff h.1).mpr h))
  rw [trajectory]
  simpa using Nat.mul_lt_mul_of_pos_left h1 ht

/-- For an even powerful base, the trajectory is bounded precisely when some power
has powerful neighbors. In that case it actually reaches a center, and the exponent
it reaches divides every exponent giving a center. -/
theorem bounded_iff_power_center {a : ℕ} (ha : 0 < a) (he : 2 ∣ a) (hp : Powerful a) :
    (∃ b, ∀ i, trajectory a i ≤ b) ↔ ∃ k : ℕ, Center (a ^ k) := by
  constructor
  · rintro ⟨b, hb⟩
    suffices hu : ∃ i, Center (a ^ trajectory a i) by
      obtain ⟨i, hi⟩ := hu
      exact ⟨_, hi⟩
    by_contra! hn
    have hgt (i : ℕ) : i < trajectory a i := by
      induction i with
      | zero => exact trajectory_pos _ _
      | succ i ih => exact lt_of_le_of_lt ih (trajectory_lt_of_not_center ha he hp (hn _))
    exact (hgt b).not_ge (hb b)
  · rintro ⟨k, hk⟩
    exact ⟨k, fun i ↦ Nat.le_of_dvd hk.base.2.2 (hk.trajectory_dvd i)⟩

theorem exists_triple_iff_bounded :
    (∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ∃ a : ℕ, 0 < a ∧ 2 ∣ a ∧ Powerful a ∧ ∃ b, ∀ i, trajectory a i ≤ b := by
  constructor
  · intro h
    obtain ⟨m, hc, _⟩ := exists_triple_iff_leastCenter.mp h
    exact ⟨m, hc.1, hc.2.1, hc.2.2.1,
      (bounded_iff_power_center hc.1 hc.2.1 hc.2.2.1).mpr ⟨1, by simpa⟩⟩
  · rintro ⟨a, ha, he, hp, hb⟩
    obtain ⟨k, hc⟩ := (bounded_iff_power_center ha he hp).mp hb
    by_contra hn
    exact not_powerful_iff.mpr (no_triple_iff_simplePrime.mp hn _ hc.1 hc.2.1 hc.2.2.1) hc.2.2.2

/-- Each new batch is linked by divisibility to its predecessor. -/
theorem trajectory_predecessor {a i p : ℕ} (ha : 0 < a)
    (hp : p ∈ batch (a ^ trajectory a (i + 1))) :
    ∃ q ∈ batch (a ^ trajectory a i), q ∣ p - 1 ∧ q < p := by
  have hs := mem_batch.mp hp
  let j := trajectory a i
  let k := multiplier (a ^ j)
  have h' : SimplePrime p (a ^ (j * 2 * k) - 1) := by
    rw [trajectory, ← pow_mul, mul_right_comm] at hs
    exact hs
  have hpos : 0 < j * 2 := Nat.mul_pos (trajectory_pos _ _) (by decide)
  have hk : 0 < k := multiplier_pos _
  have ho : ¬ SimplePrime p (a ^ (j * 2) - 1) := by
    intro hh
    rw [pow_mul] at hh
    have hd : p ∣ k := (dvd_multiplier_iff hh.1).mpr hh
    exact ((simplePrime_pow_iff ha (Nat.mul_pos hpos hk)).mp h').2.2 (dvd_mul_of_dvd_right hd _)
  obtain ⟨q, hq, hd, h1, h2⟩ := predecessor_of_new_prime ha hpos hk h' ho
  exact ⟨q, mem_batch.mpr ((dvd_multiplier_iff hq).mp hd), h1, h2⟩

/-- The first few batches already force this divisor in every solution over base 2. -/
theorem Center.two_power_factor {k : ℕ} (h : Center (2 ^ k)) : 209430786243 ∣ k := by
  have hd3 := h.dvd_multiplier (show SimplePrime 3 (2 ^ 2 - 1) from ⟨by norm_num, by decide⟩)
  obtain ⟨j, rfl⟩ := hd3
  rw [pow_mul] at h
  have hd7 := h.dvd_multiplier (show SimplePrime 7 ((2 ^ 3) ^ 2 - 1) from ⟨by norm_num, by decide⟩)
  obtain ⟨l, rfl⟩ := hd7
  rw [← pow_mul, ← mul_assoc, pow_mul] at h
  have h₁ : 43 ∣ l := h.dvd_multiplier ⟨by norm_num, by decide⟩
  have h₂ : 127 ∣ l := h.dvd_multiplier ⟨by norm_num, by decide⟩
  have h₃ : 337 ∣ l := h.dvd_multiplier ⟨by norm_num, by decide⟩
  have h₄ : 5419 ∣ l := h.dvd_multiplier ⟨by norm_num, by decide⟩
  have h₁₂ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 43 127) h₁ h₂
  have h₃₄ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 337 5419) h₃ h₄
  have h₅ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h₁₂ h₃₄
  rw [← mul_assoc]
  exact Nat.mul_dvd_mul_left (3 * 7) h₅

end Erdos364
