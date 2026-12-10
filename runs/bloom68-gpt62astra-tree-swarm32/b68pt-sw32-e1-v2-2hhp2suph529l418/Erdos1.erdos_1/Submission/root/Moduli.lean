import Submission.Model

/-! # Choosing independent Fermat moduli with small product overhead -/

namespace DistinctSum

private lemma moduli_sum_exp (n : ℕ) :
    (∑ i ∈ Finset.range n, 2 ^ (i+2)) + 4 = (2 : ℕ) ^ (n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, show n+1+2 = (n+2)+1 by omega, pow_succ 2 (n+2)]
    omega

private lemma moduli_prod_exp (n : ℕ) :
    15 * (∏ i ∈ Finset.range n, modulus (2 ^ (i+2))) + 1 = 2 ^ (2 ^ (n+2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, show n+1+2 = (n+2)+1 by omega,
      pow_succ (2 : ℕ) (n+2), pow_mul]
    unfold modulus at *
    nlinarith only [ih, congrArg (· * (2 ^ (2 ^ (n+2)) + 1)) ih]

private lemma moduli_prod_bound (n : ℕ) :
    (∏ i ∈ Finset.range n, (modulus (2 ^ (i+2)) : ℝ)) ≤
      (9/8 : ℝ) * 2^(∑ i ∈ Finset.range n, 2 ^ (i+2)) := by
  have hP := moduli_prod_exp n
  rw [← moduli_sum_exp n, pow_add] at hP
  have h : 8 * (∏ i ∈ Finset.range n, modulus (2 ^ (i+2))) ≤
      9 * 2^(∑ i ∈ Finset.range n, 2 ^ (i+2)) := by omega
  have h' : (8 : ℝ) * (∏ i ∈ Finset.range n, (modulus (2 ^ (i+2)) : ℝ)) ≤
      9 * 2^(∑ i ∈ Finset.range n, 2 ^ (i+2)) := by exact_mod_cast h
  linarith

theorem choose_moduli (ι : Type*) [Fintype ι] : ∃ t : ι → ℕ,
    (∀ i, Nat.Coprime (modulus (t i)) 6) ∧
    (Pairwise fun i j => Nat.Coprime (modulus (t i)) (modulus (t j))) ∧
    (∏ i, (modulus (t i) : ℝ)) ≤ (9/8 : ℝ) * 2^(∑ i, t i) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨fun i => 2 ^ ((e i).val+2), ?_, ?_, ?_⟩
  · intro i
    change (Nat.fermatNumber ((e i).val+2)).Coprime (2*3)
    apply Nat.Coprime.mul_right
    · exact (Nat.odd_fermatNumber _).coprime_two_right
    · change (Nat.fermatNumber _).Coprime (Nat.fermatNumber 0)
      exact Nat.coprime_fermatNumber_fermatNumber (by omega)
  · intro i j hij
    apply Nat.coprime_fermatNumber_fermatNumber
    intro h
    exact hij (e.injective (Fin.ext (by omega)))
  · rw [e.prod_comp (fun i => (modulus (2 ^ (i.val+2)) : ℝ)),
        e.sum_comp (fun i => (2 : ℕ) ^ (i.val+2)),
        Fin.prod_univ_eq_prod_range (fun i => (modulus (2 ^ (i+2)) : ℝ)),
        Fin.sum_univ_eq_sum_range (fun i => (2 : ℕ) ^ (i+2))]
    exact moduli_prod_bound _

end DistinctSum
