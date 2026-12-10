import Submission.CounterCombine
import Submission.CounterFold
import Submission.CounterRadices
import Submission.CounterFinset

/-!
# Contraction of the normalized largest weight

Replace each parent weight `w i` by a signed-digit block of length `L i + 1`,
scaled by `w i * (Q / q i)`, where `q i = 2 ^ L i + 1` and `Q` is the
product of the moduli. The blocks preserve independence. Their local height
cost is at most `5/6` of the modulus; the overhead of all the `+1` terms
together is at most `16/15`. Thus the height divided by `2 ^ card` contracts
by a factor of at most `8/9`, independently of the parent dimension.
-/

namespace Erdos1.Counter

private theorem weight_ne_zero {ι : Type*} [Fintype ι] {w : ι → ℤ}
    (hw : Independent w) (i : ι) : w i ≠ 0 := by
  classical
  intro h
  let e (j : ι) : ℤ := if j = i then 1 else 0
  have he (j : ι) : |e j| ≤ 1 := by by_cases h : j = i <;> simp [e, h]
  have hsum : (∑ j, e j * w j) = 0 := by simp [e, ite_mul, h]
  simpa [e] using hw e he hsum i

private theorem reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℤ}
    (hw : Independent w) (f : κ ≃ ι) : Independent (fun j => w (f j)) := by
  intro e he hrel
  let d (i : ι) := e (f.symm i)
  have hd : (∑ i, d i * w i) = 0 := by
    rw [← f.sum_comp (fun i => d i * w i)]
    simpa [d] using hrel
  intro j
  simpa [d] using hw d (fun i => he (f.symm i)) hd (f j)

private def Small (c : ℝ) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ w : Fin n → ℤ, Independent w ∧
    ∀ i, ((|w i| : ℤ) : ℝ) ≤ c * 2 ^ n

private theorem small_one : Small 1 := by
  refine ⟨1, by decide, fun _ => 1, ?_, ?_⟩
  · intro e _ he i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [Fin.sum_univ_one, hi] using he
  · intro i; norm_num

private theorem shrink {c : ℝ} (hc : 0 ≤ c) (h : Small c) : Small (c * (8 / 9)) := by
  classical
  obtain ⟨n, hn, w, hw, hwbound⟩ := h
  obtain ⟨L, hL, hEven, hpair, hcop, hprod⟩ := choose_blocks n w (weight_ne_zero hw)
  let q (i : Fin n) : ℕ := 2 ^ L i + 1
  let Q := ∏ i, q i
  let P (i : Fin n) := Q / q i
  have hPQ (i : Fin n) : P i * q i = Q := Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let I := (i : Fin n) × Fin (L i + 1)
  let W (p : I) : ℤ := (w p.1 * (P p.1 : ℤ)) * fold (L p.1) p.2
  have hW : Independent W := combine w hw q (fun i => Nat.succ_ne_zero _) hpair hcop
    (fun i => fold (L i)) (fun i => by simpa [q] using fold_carry (L i) (hL i) (hEven i))
  have hcard : Fintype.card I = n + ∑ i, L i := by
    simp [I, Finset.sum_add_distrib, add_comm]
  let f := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, by omega, fun j => W (f j), reindex hW f, ?_⟩
  suffices h : ∀ p : I, ((|W p| : ℤ) : ℝ) ≤ c * (8 / 9) * 2 ^ Fintype.card I from
    fun j => h (f j)
  rintro ⟨i, j⟩
  have hfold : 6 * |fold (L i) j| ≤ 5 * (q i : ℤ) := by
    simpa only [q, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      fold_bound (L i) (hL i) (hEven i) j
  have hi : 6 * |W ⟨i,j⟩| ≤ 5 * |w i| * (Q : ℤ) := calc
    _ = (|w i| * (P i : ℤ)) * (6 * |fold (L i) j|) := by simp only [W, abs_mul, Nat.abs_cast]; ring
    _ ≤ (|w i| * (P i : ℤ)) * (5 * (q i : ℤ)) := by gcongr
    _ = _ := by rw [← hPQ i, Nat.cast_mul]; ring
  have hir : 6 * ((|W ⟨i,j⟩| : ℤ) : ℝ) ≤ 5 * ((|w i| : ℤ) : ℝ) * (Q : ℝ) := by
    exact_mod_cast hi
  have hQr : 15 * (Q : ℝ) ≤ 16 * (2 : ℝ) ^ (∑ i, L i) := by exact_mod_cast hprod
  have hQ' : (Q : ℝ) ≤ (16 / 15) * 2 ^ (∑ i, L i) := by linarith only [hQr]
  have hbound : 5 * ((|w i| : ℤ) : ℝ) * (Q : ℝ) ≤
      5 * (c * 2 ^ n) * ((16 / 15) * 2 ^ (∑ i, L i)) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hwbound i) (by norm_num)) hQ' (by positivity)
      (by positivity)
  rw [hcard, pow_add]
  linarith only [hir.trans hbound]

/-- Arbitrarily small normalized maxima occur among nonempty sum-distinct sets. -/
theorem arbitrarily_small {C : ℝ} (hC : 0 < C) : ∃ (N : ℕ) (A : Finset ℕ),
    N ≠ 0 ∧ (N : ℝ) < C * 2 ^ A.card ∧ A ⊆ Finset.Icc 1 N ∧
    (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  have hsmall (k : ℕ) : Small ((8 / 9 : ℝ) ^ k) := by
    induction k with
    | zero => simpa using small_one
    | succ k ih => rw [pow_succ]; exact shrink (by positivity) ih
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (8 / 9 : ℝ) ^ k < C := exists_pow_lt_of_lt_one hC (by norm_num)
  obtain ⟨n, hn, w, hw, hB⟩ := hsmall k
  obtain ⟨N, A, hN, hmax, hcard, hsub, hinj⟩ := realize n hn w hw _ hB
  refine ⟨N, A, hN, ?_, hsub, hinj⟩
  rw [hcard]
  exact hmax.trans_lt (mul_lt_mul_of_pos_right hk (by positivity))

end Erdos1.Counter
