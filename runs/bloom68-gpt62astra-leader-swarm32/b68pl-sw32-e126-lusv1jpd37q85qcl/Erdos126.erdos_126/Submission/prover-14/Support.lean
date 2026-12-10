import Submission.Basic

namespace Erdos126

lemma offDiag_prod_pos (A : Finset ℕ) : 0 < ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) := by
  apply Nat.pos_of_ne_zero
  refine Finset.prod_ne_zero_iff.mpr ?_
  rintro ⟨a,b⟩ h
  have hab := (Finset.mem_offDiag.mp h).2.2
  change a ≠ b at hab
  dsimp
  omega

lemma primeFactors_add_subset_primeSet {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a+b).primeFactors ⊆ primeSet A := by
  apply Nat.primeFactors_mono _ (offDiag_prod_pos A).ne'
  exact Finset.dvd_prod_of_mem (fun ⟨x,y⟩ => x+y) (show (a,b) ∈ A.offDiag from
    Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩)

lemma primeFactors_nsum_subset_primeSet {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (nsum a b).primeFactors ⊆ primeSet A := by
  refine Finset.Subset.trans (Nat.primeFactors_mono ?_ (by omega : a+b ≠ 0))
    (primeFactors_add_subset_primeSet ha hb hab)
  exact Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

theorem exists_primeSet_minimizer {f : ℕ → ℕ} (hf : ∀ n,
    IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ (primeSet A).card} (f n))
    (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ (primeSet A).card = f n := by
  by_contra! hn
  have hle : f n + 1 ≤ f n := (hf n).2 (show f n + 1 ∈
      {m | ∀ A : Finset ℕ, A.card = n → m ≤ (primeSet A).card} from by
    intro A hA
    have hmin := (hf n).1 A hA
    have hne := hn A hA
    omega)
  omega

theorem cardinality_bound_of_maximal {C : ℕ} {f : ℕ → ℕ}
    (h : ∀ A : Finset ℕ, A.card ≤ C * ((primeSet A).card + 1)^3)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card = n →
        m ≤ (primeSet A).card} (f n)) (n : ℕ) : n ≤ C * (f n + 1)^3 := by
  obtain ⟨A,hA,hfA⟩ := exists_primeSet_minimizer hf n
  simpa only [hA,hfA] using h A

end Erdos126
