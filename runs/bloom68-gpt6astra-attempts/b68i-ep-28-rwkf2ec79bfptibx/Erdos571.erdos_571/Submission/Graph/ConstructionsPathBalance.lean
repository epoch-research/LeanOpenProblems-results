import Submission.Graph.ConstructionsRooted

/-! The finite path-incidence inequalities used in the balancedness proof.
No asymptotics or graph-theoretic assumptions are needed here. -/
namespace Erdos571Proof
namespace PathIncidence

open Finset
variable {m : ℕ} (J : Finset (Fin m)) (I : Finset (Fin (m + 1)))

 theorem card_le : J.card ≤ m := by simpa using J.card_le_univ

/-- Select the following edge for each internal vertex, and the first edge. -/
theorem bound_left (h : ∀ j ∈ J, j.succ ∈ I) (h0 : (0 : Fin (m + 1)) ∈ I) :
    J.card + 1 ≤ I.card := by
  classical
  have hn : (0 : Fin (m + 1)) ∉ J.image Fin.succ := by simp
  have hs : insert 0 (J.image Fin.succ) ⊆ I := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h0
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact h j hj
  have hh := Finset.card_le_card hs
  simpa [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Fin.succ_injective m)] using hh

/-- Select the preceding edge for each internal vertex, and the last edge. -/
theorem bound_right (h : ∀ j ∈ J, j.castSucc ∈ I) (hl : Fin.last m ∈ I) :
    J.card + 1 ≤ I.card := by
  classical
  have hn : Fin.last m ∉ J.image Fin.castSucc := by
    rintro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hv := congrArg Fin.val hj
    have := j.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  have hs : insert (Fin.last m) (J.image Fin.castSucc) ⊆ I := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hl
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact h j hj
  have hh := Finset.card_le_card hs
  simpa [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Fin.castSucc_injective m)] using hh

/-- A nonempty internal selection touches at least one more path edge than vertices. -/
theorem bound_nonempty (hJ : J.Nonempty)
    (hprev : ∀ j ∈ J, j.castSucc ∈ I) (hnext : ∀ j ∈ J, j.succ ∈ I) :
    J.card + 1 ≤ I.card := by
  classical
  let j := J.max' hJ
  have hj : j ∈ J := Finset.max'_mem J hJ
  have hn : j.succ ∉ J.image Fin.castSucc := by
    intro hi
    obtain ⟨l, hl, hlj⟩ := Finset.mem_image.mp hi
    have hle : l ≤ j := Finset.le_max' J l hl
    have hval := congrArg Fin.val hlj
    change l.val ≤ j.val at hle
    simp only [Fin.val_castSucc, Fin.val_succ] at hval
    omega
  have hs : insert j.succ (J.image Fin.castSucc) ⊆ I := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hnext j hj
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
      exact hprev l hl
  have hh := Finset.card_le_card hs
  simpa [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Fin.castSucc_injective m)] using hh

/-- This division-free form also holds for `m = 0`. -/
theorem mul_bound (hprev : ∀ j ∈ J, j.castSucc ∈ I)
    (hnext : ∀ j ∈ J, j.succ ∈ I) :
    (m + 1) * J.card ≤ m * I.card := by
  by_cases hj : J.Nonempty
  · have hi := bound_nonempty J I hj hprev hnext
    have hc := card_le J
    have hm := Nat.mul_le_mul_left m hi
    nlinarith
  · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
    simp [he]

/-- The algebraic last step of the two-hub balancedness argument. -/
theorem balance_arithmetic (a b m v f j₁ j₀ p₁ p₀ : ℕ)
    (hbalance : b * v ≤ a * f)
    (hcap₁ : j₁ ≤ m * f) (hcap₀ : j₀ ≤ m * b)
    (hinc₁ : f + j₁ ≤ p₁) (hinc₀ : (m + 1) * j₀ ≤ m * p₀) :
    (a + (m + 1) * b) * (v + j₁ + j₀) ≤ (a + m * b) * (v + p₁ + p₀) := by
  have hpart₁ : (a + (m + 1) * b) * (v + j₁) ≤ (a + m * b) * (v + p₁) := by
    have h1 := Nat.mul_le_mul_left (a + m * b) hinc₁
    have h2 := Nat.mul_le_mul_left b hcap₁
    nlinarith
  have hpart₀ : (a + (m + 1) * b) * j₀ ≤ (a + m * b) * p₀ := by
    by_cases hm : m = 0
    · have hj₀ : j₀ = 0 := by simpa [hm] using hcap₀
      simp [hj₀]
    · have hh := Nat.mul_le_mul_left (a + m * b) hinc₀
      have hscaled : m * ((a + (m + 1) * b) * j₀) ≤ m * ((a + m * b) * p₀) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_left hscaled (by omega)
  nlinarith

end PathIncidence
end Erdos571Proof
