import Submission.FlowDefs

/-! Amplification by concatenating blocks in a mixed radix. -/

namespace Erdos1Flow

/-- All modular relations are exact, and the balanced ones are trivial. -/
private def Separates {n : ℕ} (Q : ℤ) (b : Fin n → ℤ) : Prop :=
  ∀ z : Fin n → ℤ, (∀ i, |z i| ≤ 1) → Q ∣ (∑ i, b i * z i) →
    (∑ i, b i * z i) = 0 ∧ ((∑ i, z i) = 0 → ∀ i, z i = 0)

private theorem digit_sum_bound {n : ℕ} (z : Fin n → ℤ) (hz : ∀ i, |z i| ≤ 1) :
    |∑ i, z i| ≤ (n : ℤ) := by
  calc
    |∑ i, z i| ≤ ∑ i, |z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (1 : ℤ) := Finset.sum_le_sum (fun i _ => hz i)
    _ = n := by simp

private theorem separates_append {n m : ℕ} {Q q d : ℤ} {b : Fin n → ℤ} {c : Fin m → ℤ}
    (hQ : 0 < Q) (hd : (n : ℤ) < d) (hold : Separates Q b)
    (hnew : ∀ y : Fin m → ℤ, (∀ j, |y j| ≤ 1) → q ∣ (∑ j, c j * y j) →
      (∑ j, c j * y j) = 0 ∧ ((∀ j, y j = 0) ∨ |∑ j, y j| = d)) :
    Separates (Q * q) (Fin.append b (fun j => Q * c j)) := by
  intro z hz hdiv
  let x : Fin n → ℤ := fun i => z (Fin.castAdd m i)
  let y : Fin m → ℤ := fun j => z (Fin.natAdd n j)
  have hx : ∀ i, |x i| ≤ 1 := fun i => hz (Fin.castAdd m i)
  have hy : ∀ j, |y j| ≤ 1 := fun j => hz (Fin.natAdd n j)
  have hsplit : (∑ i, Fin.append b (fun j => Q * c j) i * z i) =
      (∑ i, b i * x i) + Q * ∑ j, c j * y j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, x, y, mul_assoc, Finset.mul_sum]
  rw [hsplit] at hdiv ⊢
  -- Modulo Q only the old block contributes. Once its dot product vanishes,
  -- cancel Q to obtain the new block's relation modulo q.
  have hxdiv : Q ∣ (∑ i, b i * x i) :=
    (dvd_add_left (dvd_mul_right Q _)).mp ((dvd_mul_right Q q).trans hdiv)
  obtain ⟨hxdot, hxbal⟩ := hold x hx hxdiv
  rw [hxdot, zero_add] at hdiv ⊢
  have hydiv : q ∣ (∑ j, c j * y j) := (mul_dvd_mul_iff_left hQ.ne').mp hdiv
  obtain ⟨hydot, hycases⟩ := hnew y hy hydiv
  refine ⟨by rw [hydot, mul_zero], ?_⟩
  intro hsum
  have hxy : (∑ i, x i) + (∑ j, y j) = 0 := (Fin.sum_univ_add z).symm.trans hsum
  -- A nonzero new block has imbalance d, too large for the old digits to cancel.
  have hyzero : ∀ j, y j = 0 := by
    rcases hycases with h | h
    · exact h
    · have heq : (∑ j, y j) = -(∑ i, x i) := by omega
      rw [heq, abs_neg] at h
      have := digit_sum_bound x hx
      omega
  have hysum : (∑ j, y j) = 0 := Finset.sum_eq_zero (fun j _ => hyzero j)
  rw [hysum, add_zero] at hxy
  exact Fin.addCases (hxbal hxy) hyzero

private theorem iterated_offsets (hb : ∀ d : ℤ, 2 ≤ d → HasBlock d) (r : ℕ) :
    ∃ (n : ℕ) (Q : ℤ) (b : Fin n → ℤ),
      0 < Q ∧ (Q : ℝ) ≤ (3 / 4 : ℝ) ^ r * 2 ^ n ∧
        (∀ i, |b i| ≤ Q) ∧ Separates Q b := by
  induction r with
  | zero =>
    refine ⟨0, 1, fun _ => 0, by decide, by norm_num, fun i => i.elim0, ?_⟩
    intro z _ _
    exact ⟨by simp, fun _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨n, Q, b, hQ, hsize, hbound, hsep⟩ := ih
    obtain ⟨m, q, c, hq, hsize', hbound', hrel⟩ := hb ((n : ℤ) + 2) (by omega)
    refine ⟨n + m, Q * q, Fin.append b (fun j => Q * c j), mul_pos hQ hq, ?_, ?_,
      separates_append hQ (show (n : ℤ) < n + 2 by omega) hsep hrel⟩
    · have hqR : 4 * (q : ℝ) ≤ 3 * 2 ^ m := by exact_mod_cast hsize'
      have hqBound : (q : ℝ) ≤ (3 / 4 : ℝ) * 2 ^ m := by linarith only [hqR]
      calc
        ((Q * q : ℤ) : ℝ) = (Q : ℝ) * (q : ℝ) := Int.cast_mul ..
        _ ≤ ((3 / 4 : ℝ) ^ r * 2 ^ n) * ((3 / 4 : ℝ) * 2 ^ m) :=
          mul_le_mul hsize hqBound (by exact_mod_cast hq.le) (by positivity)
        _ = (3 / 4 : ℝ) ^ (r + 1) * 2 ^ (n + m) := by rw [pow_succ, pow_add]; ring
    · refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [Fin.append_left]
        exact (hbound i).trans (le_mul_of_one_le_right hQ.le (by omega))
      · rw [Fin.append_right, abs_mul, abs_of_pos hQ]
        exact mul_le_mul_of_nonneg_left (hbound' j) hQ.le

/-- Use enough blocks to absorb the factor of three needed to shift all offsets
into positive natural weights. -/
theorem amplify (hb : ∀ d : ℤ, 2 ≤ d → HasBlock d) (C : ℝ) (hC : 0 < C) :
    HasSmallFamily C := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (3 / 4 : ℝ) ^ r < C / 3 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, Q, b, hQ, hsize, hbound, hsep⟩ := iterated_offsets hb r
  let w : Fin n → ℕ := fun i => (2 * Q + b i).toNat
  let N := (3 * Q).toNat
  have hwBound (i : Fin n) : 0 < 2 * Q + b i ∧ 2 * Q + b i ≤ 3 * Q := by
    have := abs_le.mp (hbound i)
    omega
  have hw (i : Fin n) : (w i : ℤ) = 2 * Q + b i := Int.toNat_of_nonneg (hwBound i).1.le
  have hN : (N : ℤ) = 3 * Q := Int.toNat_of_nonneg (by omega)
  refine ⟨n, w, N, by omega, ?_, ?_, ?_⟩
  · intro i
    have := hwBound i
    have := hw i
    omega
  · intro z hz heq
    have htotal : (2 * Q) * (∑ i, z i) + (∑ i, b i * z i) = 0 := by
      simpa only [hw, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using heq
    have hdiv : Q ∣ (∑ i, b i * z i) := by
      refine ⟨-(2 * ∑ i, z i), ?_⟩
      linear_combination htotal
    obtain ⟨hdot, hbal⟩ := hsep z hz hdiv
    apply hbal
    rw [hdot, add_zero] at htotal
    exact (mul_eq_zero.mp htotal).resolve_left (mul_ne_zero (by decide) hQ.ne')
  · calc
      (N : ℝ) = 3 * (Q : ℝ) := by exact_mod_cast hN
      _ ≤ 3 * ((3 / 4 : ℝ) ^ r * 2 ^ n) := mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ = (3 * (3 / 4 : ℝ) ^ r) * 2 ^ n := (mul_assoc ..).symm
      _ ≤ C * 2 ^ n := mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)

end Erdos1Flow
