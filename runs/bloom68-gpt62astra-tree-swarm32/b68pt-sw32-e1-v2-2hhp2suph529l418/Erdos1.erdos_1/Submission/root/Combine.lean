import Submission.Model

/-! # Combining the blocks using coprime moduli -/

namespace DistinctSum

private theorem crt_split {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hq : Pairwise fun i j => Nat.Coprime (q i) (q j)) (z : ι → ℤ)
    (hz : (∑ i, ((∏ j ∈ Finset.univ.erase i, q j : ℕ) : ℤ) * z i) = 0) :
    ∀ i, (q i : ℤ) ∣ z i := by
  classical
  let u i : ℤ := ((∏ j ∈ Finset.univ.erase i, q j : ℕ) : ℤ) * z i
  intro i
  have hcop : (q i).Coprime (∏ j ∈ Finset.univ.erase i, q j) :=
    Nat.Coprime.prod_right fun j hj => hq (Finset.ne_of_mem_erase hj).symm
  apply hcop.isCoprime.dvd_of_dvd_mul_left
  change (q i : ℤ) ∣ u i
  have hi : (q i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, u j := by
    apply Finset.dvd_sum
    intro j hj
    have hij := (Finset.ne_of_mem_erase hj).symm
    have h : q i ∣ ∏ k ∈ Finset.univ.erase j, q k := Finset.dvd_prod_of_mem q (Finset.mem_erase_of_ne_of_mem hij (Finset.mem_univ _))
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _
  exact (dvd_add_left hi).mp (by rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hz ▸ dvd_zero _)

private theorem crt_prod_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) (i : ι) :
    ((∏ k ∈ Finset.univ.erase i, q k : ℕ) : ℤ) * (q i : ℤ) = ((∏ k, q k : ℕ) : ℤ) := by
  exact_mod_cast Finset.prod_erase_mul Finset.univ q (Finset.mem_univ i)

private theorem crt_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ) (t : ι → ℕ)
    (B : ∀ i, Block (t i) (a i)) (i : ι) (j : Fin (t i + 1)) :
    3 * |((∏ k ∈ Finset.univ.erase i, modulus (t k) : ℕ) : ℤ) * (B i).b j| ≤
      ((∏ k, modulus (t k) : ℕ) : ℤ) * (2 * |a i| + 3) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_left_comm,
      ← crt_prod_erase (fun k => modulus (t k)) i, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((B i).small j) (Int.natCast_nonneg _)

private theorem crt_reindex {ι : Type*} [Fintype ι] (t : ι → ℕ) (c : ι → ℤ)
    (f : (i : ι) → Fin (t i + 1) → ℤ) (x : (Σ i, Fin (t i + 1)) → ℤ) :
    (∑ p : Σ i, Fin (t i + 1), x p * (c p.1 * f p.1 p.2)) =
      ∑ i, c i * ∑ j, x ⟨i, j⟩ * f i j := by
  simp only [Fintype.sum_sigma, Finset.mul_sum, mul_left_comm]

theorem combine {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι→ℤ) (ha : Free a) (t : ι→ℕ)
    (hc : Pairwise fun i j => Nat.Coprime (modulus (t i)) (modulus (t j)))
    (B : ∀ i, Block (t i) (a i)) :
    ∃ b : (Σ i, Fin (t i + 1)) → ℤ, Free b ∧ ∀ p,
      3 * |b p| ≤ ((∏ i, modulus (t i) : ℕ) : ℤ) * (2 * |a p.1| + 3) := by
  classical
  let q : ι → ℕ := fun i => modulus (t i)
  let c : ι → ℤ := fun i => ((∏ j ∈ Finset.univ.erase i, q j : ℕ) : ℤ)
  refine ⟨fun p => c p.1 * (B p.1).b p.2, ?_, ?_⟩
  · intro x hx hz p
    let z : ι → ℤ := fun i => ∑ j, x ⟨i,j⟩ * (B i).b j
    have hsum : ∑ i, c i * z i = 0 := by
      rw [← crt_reindex t c (fun i => (B i).b) x]
      exact hz
    have hdiv := crt_split q hc z hsum
    have hdecode (i : ι) := (B i).decode (fun j => x ⟨i,j⟩) (fun j => hx ⟨i,j⟩) (hdiv i)
    choose e he hval hzero using hdecode
    have hscaled : ((∏ k, q k : ℕ) : ℤ) * (∑ i, e i * a i) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
      change ((∏ k, q k : ℕ) : ℤ) * (e i * a i) = c i * ∑ j, x ⟨i,j⟩ * (B i).b j
      rw [hval i, ← crt_prod_erase q i]
      change (c i * (q i : ℤ)) * (e i * a i) = c i * ((q i : ℤ) * (e i * a i))
      exact mul_assoc _ _ _
    have hp : 0 < ∏ i, q i := Finset.prod_pos (fun i _ => by simp [q, modulus])
    have hprod : ((∏ i, q i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    have hrel : (∑ i, e i * a i) = 0 := (mul_eq_zero.mp hscaled).resolve_left hprod
    exact hzero p.1 (ha e he hrel p.1) p.2
  · intro p
    exact crt_bound a t B p.1 p.2

end DistinctSum
