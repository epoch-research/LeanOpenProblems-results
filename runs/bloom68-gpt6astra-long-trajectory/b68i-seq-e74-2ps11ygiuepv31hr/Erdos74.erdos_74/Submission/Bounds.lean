import Submission.Basic

/-! Radii and finite bounds used in the supported-transversal induction. -/
namespace E74
universe u

/-- There are more annular blocks than endpoints of a smaller deletion set. -/
def radius : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 * n + 3) * (radius n + 3)

@[simp] theorem radius_zero : radius 0 = 0 := rfl
@[simp] theorem radius_succ (n : ℕ) :
    radius (n + 1) = (2 * n + 3) * (radius n + 3) := rfl

theorem radius_le_succ (n : ℕ) : radius n ≤ radius (n + 1) := by
  rw [radius_succ]
  nlinarith

theorem radius_mono : Monotone radius := monotone_nat_of_le_succ radius_le_succ

/-- A uniform short-walk bound inside the radius prescribed for b edges. -/
def walkBound (b : ℕ) : ℕ := 4 * (radius b + 1) * (4 * b + 1) + 1

/-- The cardinality of a finite obstruction found at deletion level b. -/
def obstructionBound (b : ℕ) : ℕ := certSize (walkBound b) b

/-- A finite set with fewer than m points misses a block among m disjoint blocks
of positive integer levels. The upper endpoint of block i is (i+1)*w. -/
theorem clean_block {V : Type u} (E : Finset V) (d : V → ℕ) (m w : ℕ)
    (hm : E.card < m) :
    ∃ i < m, ∀ v ∈ E, d v < i * w + 1 ∨ (i + 1) * w < d v := by
  classical
  let occupied := E.image (fun v => (d v - 1) / w)
  have hc : occupied.card < (Finset.range m).card := by
    simp only [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hm
  obtain ⟨i, hi, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  intro v hv
  by_contra h
  push Not at h
  have hindex : (d v - 1) / w = i := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  apply hfree
  exact Finset.mem_image.mpr ⟨v, hv, hindex⟩

end E74
