import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A mixed radix lemma

The place values are the running products of `m * a i`, with a final place `C`.
Every relation with digits `z` and final digit `t` can be resolved into carries:
`z i` differs from `m * a i * y i` by the preceding carry. This forces a
short relation to be close to a vector of the scaled diagonal lattice.
-/

namespace Erdos1

variable {I : Type} [DecidableEq I] {m : ℤ}

private lemma carry_bound {a z t K : ℤ} (hm : 1 ≤ m) (ha : a ≠ 0)
    (hz : |z| ≤ (m - 1) * K) (hu : |z + m * a * t| ≤ K) : |t| ≤ K := by
  have he := abs_sub (z + m * a * t) z
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (show 0 < m by omega)] at he
  apply le_of_mul_le_mul_left _ (show 0 < m by omega)
  have h := le_mul_of_one_le_right (show 0 ≤ m by omega) (Int.one_le_abs ha)
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg t)]

private lemma radix_on (s : Finset I) (hm : 1 ≤ m) (a : I → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∃ (c : I → ℤ) (C : ℤ), |C| = ∏ i ∈ s, |m * a i| ∧
      (∀ i ∈ s, |c i| * m ≤ |C|) ∧
      ∀ (z : I → ℤ) (t K : ℤ), 0 ≤ K → (∀ i ∈ s, |z i| ≤ (m - 1) * K) →
        (∑ i ∈ s, c i * z i) + C * t = 0 →
        |t| ≤ K ∧ ∃ y : I → ℤ, (∀ i ∈ s, |z i - m * (a i * y i)| ≤ K) ∧
          ((∀ i ∈ s, y i = 0) → (∀ i ∈ s, z i = 0) ∧ t = 0) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, by simp, by simp, ?_⟩
    intro z t K hk _ ht
    simp only [Finset.sum_empty, zero_add, one_mul] at ht
    exact ⟨by simpa [ht] using hk, 0, by simp, by simp [ht]⟩
  | @insert i s hi ih =>
    obtain ⟨c, C, hc, hci, hrel⟩ := ih
    have hm' : 0 < m := by omega
    have hma : m ≤ |m * a i| := by
      rw [abs_mul, abs_of_pos hm']
      exact le_mul_of_one_le_right hm'.le (Int.one_le_abs (ha i))
    have hne : ∀ j ∈ s, j ≠ i := fun j hj h => hi (h ▸ hj)
    refine ⟨Function.update c i C, C * (m * a i), ?_, ?_, ?_⟩
    · rw [abs_mul, Finset.prod_insert hi, hc, mul_comm]
    · intro j hj
      rw [abs_mul]
      rcases Finset.mem_insert.mp hj with h|h
      · rw [h, Function.update_self]
        exact mul_le_mul_of_nonneg_left hma (abs_nonneg _)
      · rw [Function.update_of_ne (hne j h)]
        exact (hci j h).trans (le_mul_of_one_le_right (abs_nonneg _) (hm.trans hma))
    · intro z t K hk hz ht
      have hsum : (∑ j ∈ s, Function.update c i C j * z j) = ∑ j ∈ s, c j * z j := by
        exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (hne j hj)]
      rw [Finset.sum_insert hi, hsum, Function.update_self] at ht
      let u := z i + m * a i * t
      have he : (∑ j ∈ s, c j * z j) + C * u = 0 := by
        unfold u
        linarith
      obtain ⟨hu, y, hy, hy₀⟩ := hrel z u K hk
        (fun j hj => hz j (Finset.mem_insert_of_mem hj)) he
      refine ⟨carry_bound hm (ha i) (hz i (Finset.mem_insert_self _ _)) hu,
        Function.update y i (-t), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with h|h
        · rw [h, Function.update_self, show z i - m * (a i * -t) = u by unfold u; ring]
          exact hu
        · rw [Function.update_of_ne (hne j h)]
          exact hy j h
      · intro hg
        have ht₀ : t = 0 := by simpa using hg i (Finset.mem_insert_self _ _)
        obtain ⟨hz₀, hu₀⟩ := hy₀ fun j hj => by
          simpa only [Function.update_of_ne (hne j hj)] using hg j (Finset.mem_insert_of_mem hj)
        refine ⟨?_, ht₀⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with h|h
        · simpa [u, ht₀, h] using hu₀
        · exact hz₀ j h

lemma radix [Fintype I] (hm : 1 ≤ m) (a : I → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∃ (c : I → ℤ) (C : ℤ), |C| = m ^ Fintype.card I * ∏ i, |a i| ∧
      (∀ i, |c i| * m ≤ |C|) ∧
      ∀ (z : I → ℤ) (t K : ℤ), 0 ≤ K → (∀ i, |z i| ≤ (m - 1) * K) →
        c ⬝ᵥ z + C * t = 0 →
        |t| ≤ K ∧ ∃ y : I → ℤ, (∀ i, |z i - m * (a i * y i)| ≤ K) ∧
          (y = 0 → z = 0 ∧ t = 0) := by
  obtain ⟨c, C, hc, hci, hrel⟩ := radix_on Finset.univ hm a ha
  refine ⟨c, C, ?_, fun i => hci i (Finset.mem_univ i), ?_⟩
  · simp only [hc, abs_mul, abs_of_pos (show 0 < m by omega), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  · intro z t K hk hz ht
    obtain ⟨hu, y, hy, h⟩ := hrel z t K hk (fun i _ => hz i) ht
    refine ⟨hu, y, fun i => hy i (Finset.mem_univ i), ?_⟩
    intro he
    obtain ⟨h₁, h₂⟩ := h fun i _ => congrFun he i
    exact ⟨funext fun i => h₁ i (Finset.mem_univ i), h₂⟩

end Erdos1
