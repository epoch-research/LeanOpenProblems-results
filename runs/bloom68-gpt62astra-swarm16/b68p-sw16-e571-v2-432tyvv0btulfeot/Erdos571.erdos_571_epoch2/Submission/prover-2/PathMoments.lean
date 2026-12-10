import Mathlib

/-! Counting closed walks and the contribution from a specified repeated vertex,
using (pointwise and global) log-convexity of the even return counts. -/

namespace Erdos571.Theta

open Finset

section Convex

variable (m : ℕ → ℕ) (hm : ∀ i, 0 < m i)
    (hc : ∀ i, m (i+1)^2 ≤ m i * m (i+2))

include hm hc in
lemma ratios_mono {a b : ℕ} (h : a ≤ b) : m (a+1) * m b ≤ m a * m (b+1) := by
  induction b, h using Nat.le_induction with
  | base => simp [Nat.mul_comm]
  | succ b hb ih =>
    apply Nat.le_of_mul_le_mul_right (c := m b) _ (hm b)
    calc
      m (a+1) * m (b+1) * m b = (m (a+1) * m b) * m (b+1) := by ring
      _ ≤ (m a * m (b+1)) * m (b+1) := Nat.mul_le_mul_right _ ih
      _ = m a * m (b+1)^2 := by ring
      _ ≤ m a * (m b * m (b+2)) := Nat.mul_le_mul_left _ (hc b)
      _ = m a * m (b+1+1) * m b := by ring

include hm hc in
lemma moment_four (a b h : ℕ) (hab : a ≤ b) : m (a+h) * m b ≤ m a * m (b+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply Nat.le_of_mul_le_mul_right (c := m (a+h)) _ (hm _)
    calc
      m (a+(h+1)) * m b * m (a+h) = m (a+h+1) * (m (a+h) * m b) := by
        rw [← Nat.add_assoc]; ac_rfl
      _ ≤ m (a+h+1) * (m a * m (b+h)) := Nat.mul_le_mul_left _ ih
      _ = m a * (m (a+h+1) * m (b+h)) := by ring
      _ ≤ m a * (m (a+h) * m (b+h+1)) :=
        Nat.mul_le_mul_left _ (ratios_mono m hm hc (Nat.add_le_add_right hab h))
      _ = m a * m (b+(h+1)) * m (a+h) := by rw [← Nat.add_assoc]; ac_rfl

include hm hc in
lemma moment_cap {k L : ℕ} (hk : m (k+1) ≤ L * m k) : m (k+1) ≤ m 0 * L^(k+1) := by
  have hratio (i : ℕ) (hi : i ≤ k) : m (i+1) ≤ m i * L := by
    apply Nat.le_of_mul_le_mul_right (c := m k) _ (hm k)
    calc
      m (i+1) * m k ≤ m i * m (k+1) := ratios_mono m hm hc hi
      _ ≤ m i * (L * m k) := Nat.mul_le_mul_left _ hk
      _ = m i * L * m k := by ring
  have haux (i : ℕ) (hi : i ≤ k+1) : m i ≤ m 0 * L^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [pow_succ, Nat.mul_assoc] using
        (hratio i (by omega)).trans (Nat.mul_le_mul_right L (ih (by omega)))
  exact haux _ le_rfl

end Convex

variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ)

/-- Even return count, at a specified vertex. -/
def moment (u : V) (k : ℕ) : ℕ := (A^(2*k)) u u

/-- Number of all even closed walks, with start specified. -/
def mass (k : ℕ) : ℕ := ∑ u, moment A u k

lemma moment_zero (u : V) : moment A u 0 = 1 := by simp [moment]

lemma mass_zero : mass A 0 = Fintype.card V := by simp [mass, moment_zero]

lemma matrix_pow_add_diag (hA : A.IsSymm) (u : V) (i j : ℕ) :
    (A^(i+j)) u u = ∑ v, (A^i) u v * (A^j) u v := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun v _ => congrArg _ ((hA.pow j).apply u v)

lemma moment_eq_squares (hA : A.IsSymm) (u : V) (k : ℕ) :
    moment A u k = ∑ v, ((A^k) u v)^2 := by
  simpa only [moment, two_mul, pow_two] using matrix_pow_add_diag A hA u k k

lemma pow_diag_cauchy (hA : A.IsSymm) (u : V) (i j : ℕ) :
    ((A^(i+j)) u u)^2 ≤ moment A u i * moment A u j := by
  rw [matrix_pow_add_diag A hA, moment_eq_squares A hA, moment_eq_squares A hA]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ _ _

lemma moment_convex (hA : A.IsSymm) (u : V) (i : ℕ) :
    (moment A u (i+1))^2 ≤ moment A u i * moment A u (i+2) := by
  simpa only [moment, show 2*(i+1) = i+(i+2) by omega] using pow_diag_cauchy A hA u i (i+2)

lemma mass_convex (hA : A.IsSymm) (i : ℕ) : (mass A (i+1))^2 ≤ mass A i * mass A (i+2) := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun u _ => moment_convex A hA u i)

/-- At a non-isolated vertex every even return count is positive. -/
lemma moment_pos (u : V) (d : 0 < moment A u 1) (i : ℕ) : 0 < moment A u i := by
  induction i with
  | zero => simp [moment_zero]
  | succ i ih =>
    have he : 2*(i+1) = 2*i + 2*1 := by omega
    rw [moment, he, pow_add, Matrix.mul_apply]
    exact (Nat.mul_pos ih d).trans_le
      (Finset.single_le_sum (fun (w : V) (_ : w ∈ (univ : Finset V)) =>
        Nat.zero_le ((A ^ (2*i)) u w * (A ^ (2*1)) w u)) (mem_univ u))

lemma mass_pos [Nonempty V] (hA : ∀ u, 0 < moment A u 1) (i : ℕ) : 0 < mass A i := by
  let u : V := Classical.arbitrary V
  exact (moment_pos A u (hA u) i).trans_le (single_le_sum
    (fun w (_ : w ∈ (univ : Finset V)) => Nat.zero_le (moment A w i)) (mem_univ u))

lemma split_even_bound (hA : A.IsSymm) (u : V) (hu : 0 < moment A u 1)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    moment A u i * moment A u j ≤ moment A u 1 * moment A u (i+j-1) := by
  have h := moment_four (moment A u) (moment_pos A u hu) (moment_convex A hA u)
    1 j (i-1) hj
  rwa [show 1+(i-1) = i by omega, show j+(i-1) = i+j-1 by omega] at h

/-- For an odd cut of an even closed walk, compare the two neighboring even cuts. -/
lemma split_odd_bound (hA : A.IsSymm) (u : V) (hu : 0 < moment A u 1)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (A^(2*i+1)) u u * (A^(2*j+1)) u u ≤ moment A u 1 * moment A u (i+j) := by
  have h₁ : ((A^(2*i+1)) u u)^2 ≤ moment A u i * moment A u (i+1) := by
    simpa only [show i+(i+1)=2*i+1 by omega] using pow_diag_cauchy A hA u i (i+1)
  have h₂ : ((A^(2*j+1)) u u)^2 ≤ moment A u j * moment A u (j+1) := by
    simpa only [show j+(j+1)=2*j+1 by omega] using pow_diag_cauchy A hA u j (j+1)
  have h₃ : moment A u i * moment A u (j+1) ≤ moment A u 1 * moment A u (i+j) := by
    simpa only [show i+(j+1)-1 = i+j by omega] using
      split_even_bound A hA u hu hi (Nat.succ_pos j)
  have h₄ : moment A u (i+1) * moment A u j ≤ moment A u 1 * moment A u (i+j) := by
    simpa only [show i+1+j-1 = i+j by omega] using
      split_even_bound A hA u hu (Nat.succ_pos i) hj
  have hs : ((A^(2*i+1)) u u * (A^(2*j+1)) u u)^2 ≤ (moment A u 1 * moment A u (i+j))^2 := by
    rw [mul_pow, pow_two (moment A u 1 * _)]
    refine (Nat.mul_le_mul h₁ h₂).trans ?_
    calc
      _ = (moment A u i * moment A u (j+1)) * (moment A u (i+1) * moment A u j) := by ring
      _ ≤ _ := Nat.mul_le_mul h₃ h₄
  exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hs

/-- Contribution at one vertex from a cut of a closed `2*k`-walk, giving a specified
repeat at two fixed distinct positions. -/
lemma split_bound (hA : A.IsSymm) (u : V) (hu : 0 < moment A u 1) (hn : A u u = 0)
    {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hl : i+j = 2*k) :
    (A^i) u u * (A^j) u u ≤ moment A u 1 * moment A u (k-1) := by
  by_cases h : i=1 ∨ j=1
  · rcases h with h|h <;> simp [h, hn]
  by_cases h : i%2 = 0
  · obtain ⟨ii, hii⟩ : ∃ ii, i = 2*ii := ⟨i/2, by omega⟩
    obtain ⟨jj, hjj⟩ : ∃ jj, j = 2*jj := ⟨j/2, by omega⟩
    have hk : k = ii+jj := by omega
    simpa [hii, hjj, hk, moment] using
      split_even_bound A hA u hu (show 0 < ii by omega) (show 0 < jj by omega)
  · obtain ⟨ii, hii⟩ : ∃ ii, i = 2*ii+1 := ⟨i/2, by omega⟩
    obtain ⟨jj, hjj⟩ : ∃ jj, j = 2*jj+1 := ⟨j/2, by omega⟩
    have hk : k-1=ii+jj := by omega
    simpa [hii,hjj,hk] using split_odd_bound A hA u hu
      (show 0 < ii by omega) (show 0 < jj by omega)

lemma minrow_pow {d : ℕ} (hd : ∀ u, d ≤ ∑ v, A u v) (k : ℕ) (u : V) :
    d^k ≤ ∑ v, (A^k) u v := by
  induction k generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ' d, pow_succ' A]
    calc
      d * d^k ≤ (∑ v, A u v) * d^k := Nat.mul_le_mul_right _ (hd u)
      _ = ∑ v, A u v * d^k := Finset.sum_mul ..
      _ ≤ ∑ v, A u v * ∑ w, (A^k) v w := sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (ih v))
      _ = ∑ w, (A * A^k) u w := by simp_rw [mul_sum, Matrix.mul_apply]; exact sum_comm

lemma mass_lower [Nonempty V] (hA : A.IsSymm) {d : ℕ}
    (hd : ∀ u, d ≤ ∑ v, A u v) (k : ℕ) : d^(2*k) ≤ mass A k := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun p => (A^k) p.1 p.2) (fun _ => (1:ℕ))
  simp only [mul_one, one_pow, sum_const, Nat.nsmul_eq_mul, card_univ,
    Fintype.card_prod, Fintype.sum_prod_type] at hc
  have h1 : Fintype.card V * d^k ≤ ∑ u, ∑ v, (A^k) u v := by
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
      (sum_le_sum (fun (u : V) (_ : u ∈ univ) => minrow_pow A hd k u))
  have h2 := (Nat.pow_le_pow_left h1 2).trans hc
  have he : mass A k = ∑ u, ∑ v, ((A^k) u v)^2 := by simp [mass, moment_eq_squares A hA]
  rw [← he, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_two (Fintype.card V)] at h2
  rw [Nat.mul_comm (mass A k)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos)

/-- For a positive-minimum-row-sum matrix, if the ratio of successive trace moments is
at most `L`, then `d ^ (2*k) ≤ |V| L ^ k`. -/
lemma mass_ratio_obstruction [Nonempty V] (hA : A.IsSymm) {d k L : ℕ}
    (hd : ∀ u, d ≤ ∑ v, A u v) (hpos : ∀ u, 0 < moment A u 1)
    (hr : mass A (k+1) ≤ L * mass A k) : d ^ (2*(k+1)) ≤ Fintype.card V * L^(k+1) := by
  simpa only [mass_zero] using (mass_lower A hA hd (k+1)).trans
    (moment_cap (mass A) (mass_pos A hpos) (mass_convex A hA) hr)

end Erdos571.Theta
