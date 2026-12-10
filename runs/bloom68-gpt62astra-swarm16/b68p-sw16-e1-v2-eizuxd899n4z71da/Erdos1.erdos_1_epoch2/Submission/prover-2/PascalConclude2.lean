import Submission.LatticeBridge8
import Submission.Final14

/-! ## Lifting admissible Pascal matrices to sum-distinct sets. -/

namespace PascalConclude2

open Matrix Finset Filter Topology ErdosLattice8

/-- The obstruction obtained by placing arbitrarily many threshold splitters side by side. -/
def Obstruction : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∃ K : Matrix (Fin (n+1)) (Fin n) ℤ,
    (∀ z : Fin n → ℤ, z ≠ 0 → ∃ i, (2:ℤ) ≤ |(K *ᵥ z) i|) ∧
     ∀ i : Fin (n+1), (((K.submatrix i.succAbove id).det.natAbs : ℕ) : ℝ) / (2:ℝ)^n ≤ (3/4:ℝ)^k

theorem refute (H : Obstruction) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N) := by
  apply Final14.refute
  intro C hC
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4:ℝ) < 1)
  obtain ⟨n,K,hmin,hco⟩ := H k
  have hSep (z : Fin n → ℤ) (hne : z ≠ 0) : 2 ≤ ht (K *ᵥ z) := by
    obtain ⟨i,hi⟩ := hmin z hne
    have ha : 2 ≤ ((K *ᵥ z) i).natAbs := by exact_mod_cast (show (2:ℤ) ≤ (((K *ᵥ z) i).natAbs : ℤ) by simpa using hi)
    exact ha.trans (le_sup (f := fun j => ((K *ᵥ z) j).natAbs) (mem_univ i))
  obtain ⟨rows,hs,hl⟩ := dyadic_row_approx K (D:=2) (by decide) hSep
  exact ⟨n,rows,hs,fun i => ⟨_, (hco i).trans_lt hk, by simpa using hl i⟩⟩

end PascalConclude2
