import Submission.SignChoice

/-! # Fix all label signs before selecting the prime -/

namespace Erdos66.SignFamily
open Finset

/-- The same signs, including the nonsquare twist, work on the full prime progression. -/
theorem choose_fixed (K : ℕ) (hK : 0 < K) :
    ∃ (e : Fin K → ℤ) (m a : ℕ), (∀ i, e i = 1 ∨ e i = -1) ∧
      (∀ s, (∑ ij ∈ anti K s, e ij.1 * e ij.2)^4 ≤ 500*(K:ℤ)^3) ∧ 0 < m ∧ a.Coprime m ∧
      ∀ p, [Fact (Nat.Prime p)] → p ≡ a [MOD m] →
        p ≡ 1 [MOD 8] ∧ quadraticChar (ZMod p) (label K K : ℕ) = -1 ∧
          ∀ i : Fin K, quadraticChar (ZMod p) (label K i.val : ℕ) = e i := by
  obtain ⟨e, he, hb⟩ := exists_signs K hK
  let e' := Fin.snoc (α := fun _ : Fin (K+1) ↦ ℤ) e (-1 : ℤ)
  have he' (i : Fin (K+1)) : e' i = 1 ∨ e' i = -1 := by
    cases i using Fin.lastCases <;> simp [e', he]
  obtain ⟨m,a,hm,ha,hp⟩ := signs_progression e' he'
  refine ⟨e,m,a,he,hb,hm,ha,?_⟩
  intro p inst hp'
  obtain ⟨h8, hs⟩ := hp p hp'
  exact ⟨h8, by simpa [e'] using hs (Fin.last K), fun i ↦ by simpa [e'] using hs i.castSucc⟩

end Erdos66.SignFamily
