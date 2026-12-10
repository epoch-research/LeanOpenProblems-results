import Submission.E713LatinApprox

/-! # Estimating row multiplication from commutations at a base column -/

namespace E713.Latin

open Equiv
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X]

/-- The indicator of one failed commutation, at one column. -/
def swapErr (R : X → Perm X) (i j y : X) := bit ((R i * R j) y ≠ (R j * R i) y)

def swapRate (R : X → Perm X) := avg (fun i ↦ avg (fun j ↦ hd (R i * R j) (R j * R i)))

def swapCol (R : X → Perm X) (y : X) := avg (fun i ↦ avg (fun j ↦ swapErr R i j y))

omit [Nonempty X] in
theorem mean_swapCol (R : X → Perm X) : avg (swapCol R) = swapRate R := calc
  _ = avg (fun i ↦ avg (fun y ↦ avg (fun j ↦ swapErr R i j y))) := avg_swap _
  _ = _ := avg_congr fun _ ↦ avg_swap _

private theorem bit_or_le (a b : Prop) : bit (a ∨ b) ≤ bit a + bit b := by
  classical by_cases ha : a <;> by_cases hb : b <;> simp [bit, ha, hb]

private theorem bit_six {p a b c d e f : Prop} (h : p → a ∨ b ∨ c ∨ d ∨ e ∨ f) :
    bit p ≤ bit a + bit b + bit c + bit d + bit e + bit f := by
  linarith [bit_mono h, bit_or_le a (b ∨ c ∨ d ∨ e ∨ f), bit_or_le b (c ∨ d ∨ e ∨ f),
    bit_or_le c (d ∨ e ∨ f), bit_or_le d (e ∨ f), bit_or_le e f]

omit [Fintype X] [Nonempty X] in
/-- This is the pointwise resampling argument. When the six tests pass,
`R i * R j` and its candidate `R (R i j)` agree at the test index `t`. -/
private theorem base_tests (R : X → Perm X) (o i j t : X) :
    bit ((R i * R j) t ≠ R (R i j) t) ≤
      bit (R t o ≠ t) + swapErr R j t o + bit (R j o ≠ j) + swapErr R i t j +
      bit (R (R i j) o ≠ R i j) + swapErr R t (R i j) o := by
  apply bit_six; intro bad; by_contra! hh
  obtain ⟨ht, hjt, hj, hit, hij, htij⟩ := hh
  apply bad
  change R j (R t o) = R t (R j o) at hjt
  change R i (R t j) = R t (R i j) at hit
  change R t (R (R i j) o) = R (R i j) (R t o) at htij
  calc
    (R i * R j) t = R i (R j (R t o)) := by rw [ht]; rfl
    _ = R i (R t j) := by rw [hjt, hj]
    _ = R t (R i j) := hit
    _ = R t (R (R i j) o) := by rw [hij]
    _ = R (R i j) t := by rw [htij, ht]

/-- Completing a nearly full column to a permutation and reindexing the rows
by it gives the candidate `R (R i j)`. Each reindexing in the estimate below
is an *exact* permutation; failures of base-column coverage are charged separately. -/
theorem defect_of_base (R : X → Perm X) (o : X) :
    avg (fun i ↦ defect R (R i)) ≤
      3 * avg (fun i ↦ bit (R i o ≠ i)) + 2 * swapCol R o + swapRate R := by
  let m := fun i ↦ bit (R i o ≠ i)
  have h := avg_mono (fun i ↦ avg_mono (fun j ↦ avg_mono (fun t ↦ base_tests R o i j t)))
  change avg (fun i ↦ defect R (R i)) ≤ avg (fun i ↦ avg (fun j ↦ avg (fun t ↦
    m t + swapErr R j t o + m j + swapErr R i t j + m (R i j) + swapErr R t (R i j) o))) at h
  have hr (i : X) : avg (fun j ↦ avg (fun t ↦ swapErr R t (R i j) o)) = swapCol R o := calc
    _ = avg (fun j ↦ avg (fun t ↦ swapErr R t j o)) := avg_perm (R i) _
    _ = _ := avg_swap _
  have hs (i : X) : avg (fun j ↦ avg (fun t ↦ swapErr R i t j)) = avg (fun t ↦ hd (R i * R t) (R t * R i)) :=
    avg_swap _
  have hm (i : X) : avg (fun j ↦ m (R i j)) = avg m := avg_perm (R i) _
  simp only [avg_add, avg_const, hr, hs, hm] at h
  change avg (fun i ↦ defect R (R i)) ≤
    avg m + swapCol R o + avg m + swapRate R + avg m + swapCol R o at h
  change _ ≤ 3 * avg m + 2 * swapCol R o + swapRate R; linarith

/-- Distinct partial-Latin rows are separated up to the holes of either row. -/
theorem separated_of_holes (r s : Perm X) (A B : X → Prop)
    (h : ∀ y, A y → B y → r y ≠ s y) :
    1 ≤ hd r s + avg (fun y ↦ bit (¬A y)) + avg (fun y ↦ bit (¬B y)) := by
  have hpoint (y : X) : 1 ≤ bit (r y ≠ s y) + bit (¬A y) + bit (¬B y) := by
    by_cases ha : A y <;> by_cases hb : B y <;> by_cases e : r y = s y <;> simp_all [bit]
  simpa only [avg_const, avg_add, hd] using avg_mono hpoint

/-- A final Markov bound selects rows which simultaneously have few holes,
small multiplication error, and small inverse error. -/
theorem binary_of_means (R : X → Perm X) (Holes : X → ℝ) (hn : ∀ i, 0 ≤ Holes i)
    (hs : ∀ i j, i ≠ j → 1 ≤ hd (R i) (R j) + Holes i + Holes j)
    (hm : avg (fun i ↦ defect R (R i) + hd (R i) (R i)⁻¹ + Holes i) ≤ 0.00000001) :
    ∃ a : ℕ, 0.95 * (Fintype.card X : ℝ) ≤ 2 ^ a ∧ (2 ^ a : ℝ) ≤ 1.05 * Fintype.card X := by
  let E := fun i ↦ defect R (R i) + hd (R i) (R i)⁻¹ + Holes i
  let S := fun i ↦ E i ≤ 0.000001
  have nE (i : X) : 0 ≤ E i := by dsimp [E]; linarith [defect_nonneg R (R i), hd_nonneg (R i) (R i)⁻¹, hn i]
  have comp {i : X} (hi : S i) : defect R (R i) ≤ 0.000001 ∧ hd (R i) (R i)⁻¹ ≤ 0.000001 ∧ Holes i ≤ 0.000001 := by
    change defect R (R i) + hd (R i) (R i)⁻¹ + Holes i ≤ 0.000001 at hi
    have nd := defect_nonneg R (R i); have nh := hd_nonneg (R i) (R i)⁻¹
    have n := hn i
    exact ⟨by linarith, by linarith, by linarith⟩
  have hS : NearlyClosed R S := {
    rare := by
      have h := markov E nE 0.000001
      change avg E ≤ _ at hm
      simp only [S, not_le]; linarith
    sep := fun i j hi hj hij ↦ by linarith [hs i j hij, (comp hi).2.2, (comp hj).2.2]
    closedRow := fun i hi ↦ ⟨R i, (comp hi).1⟩ }
  exact hS.binary_order fun _ hi ↦ (comp hi).2.1.trans (by norm_num)

end
end E713.Latin
