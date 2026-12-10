import Submission.CounterCore

namespace Erdos1.Counter

/-- The prime factors of the `k`-th Fermat number exceed `k`, for `k ≥ 2`. -/
private theorem fermat_coprime_of_le_index {k m : ℕ} (hk : 1 < k) (hm : 0 < m)
    (hmk : m ≤ k) : Nat.Coprime (Nat.fermatNumber k) m := by
  apply Nat.coprime_of_dvd
  intro p hp hF hpm
  obtain ⟨a, ha⟩ := Nat.fermat_primeFactors_one_lt k p hk hp hF
  have hpk : p ≤ k := (Nat.le_of_dvd hm hpm).trans hmk
  cases a with
  | zero => exact hp.ne_one (by simpa using ha)
  | succ a =>
    rw [Nat.succ_mul] at ha
    have := (k + 2).lt_two_pow_self
    omega

/-- For a squaring sequence starting at least at 16, the extra `+1` in each
factor fits in the gap: `15 * ∏ (bᵢ + 1) + 1 ≤ 16 * ∏ bᵢ ≤ bₙ`. -/
private theorem squaring_product_bound (b : ℕ → ℕ) (hb : 16 ≤ b 0)
    (hsq : ∀ j, b (j + 1) = b j * b j) (n : ℕ) :
    15 * (∏ i : Fin n, (b i.val + 1)) + 1 ≤ 16 * (∏ i : Fin n, b i.val) ∧
    16 * (∏ i : Fin n, b i.val) ≤ b n := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    obtain ⟨hp, hd⟩ := ih
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, hsq n]
    constructor
    · nlinarith only [Nat.mul_le_mul_right (b n) hp, hp.trans hd]
    · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (b n) hd

/-- Choose block lengths from a consecutive tail of Fermat numbers. -/
theorem choose_blocks (n : ℕ) (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0) :
    ∃ L : Fin n → ℕ, (∀ i, 4 ≤ L i) ∧ (∀ i, Even (L i)) ∧
      (Pairwise fun i j => Nat.Coprime (2 ^ L i + 1) (2 ^ L j + 1)) ∧
      (∀ i, Nat.Coprime (2 ^ L i + 1) (w i).natAbs) ∧
      15 * (∏ i, (2 ^ L i + 1 : ℕ)) ≤ 16 * 2 ^ (∑ i, L i) := by
  let r := max 2 (Finset.univ.sup (fun i => (w i).natAbs))
  have hr : 2 ≤ r := le_max_left ..
  have hi (i : Fin n) : 2 ≤ r + i.val := by omega
  refine ⟨fun i => 2 ^ (r + i.val), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Nat.pow_le_pow_right Nat.zero_lt_two (hi i)
  · intro i
    exact even_two.pow_of_ne_zero (by omega : r + i.val ≠ 0)
  · intro i j hij
    apply Nat.coprime_fermatNumber_fermatNumber (m := r + i.val) (n := r + j.val)
    exact fun h => hij (Fin.ext (Nat.add_left_cancel h))
  · intro i
    have hwle : (w i).natAbs ≤ r :=
      (Finset.le_sup (f := fun j => (w j).natAbs) (Finset.mem_univ i)).trans (le_max_right ..)
    exact fermat_coprime_of_le_index (k := r + i.val) (by omega) (Int.natAbs_pos.mpr (hw i))
      (by omega)
  · let b (j : ℕ) : ℕ := 2 ^ 2 ^ (r + j)
    have hb : 16 ≤ b 0 := Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.pow_le_pow_right Nat.zero_lt_two hr)
    have hsq (j : ℕ) : b (j + 1) = b j * b j := by
      simp only [b, Nat.add_succ, pow_succ (2 : ℕ) (r + j), pow_mul, pow_two]
    have hprod := (squaring_product_bound b hb hsq n).1
    simpa only [b, Finset.prod_pow_eq_pow_sum] using (Nat.le_succ _).trans hprod

end Erdos1.Counter
