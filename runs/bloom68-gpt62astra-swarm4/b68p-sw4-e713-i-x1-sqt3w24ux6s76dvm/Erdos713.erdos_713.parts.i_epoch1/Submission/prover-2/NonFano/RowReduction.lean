import Submission.NonFano.FanoDefs
import Submission.NonFano.NFRowProducts
import Submission.NonFano.NFRowMatching

/-! From a chart of separately completed rows to a near-system of Hamming
translations (the row-reduction part of the non-Fano argument). -/
namespace NonFano
open Finset

namespace RowReduction

/-- A single weighted row cost controls the holes, the square defect and the
conditional mean product defect. The last has two free indices, so the first
two terms are multiplied by `N` to put them on the same scale. -/
lemma near_of_named {N : ℕ} (hN : 0 < N) (A : Named N (10^15)) : Nonempty (NearSystem N) := by
  classical
  let F := A.tr
  let H (a : Fin N) := ∑ c, miss (A.dom a c)
  let I (a : Fin N) := sqErr (F a)
  let M (a : Fin N) := ∑ b, prodErr F a b
  let W (a : Fin N) := N*H a + N*I a + M a
  have hW : 10^15 * (∑ a, W a) ≤ 29*N^3 := by
    calc
      _ = N*(10^15 * ∑ a, H a) + N*(10^15 * ∑ a, I a) + 10^15 * (∑ a, M a) := by
        simp only [W, sum_add_distrib, ← mul_sum]; ring
      _ ≤ N*N^2 + N*N^2 + 27*N^3 :=
        add_le_add (add_le_add (Nat.mul_le_mul_left N A.holes) (Nat.mul_le_mul_left N A.squares)) (assoc_bound A)
      _ = _ := by ring
  have tiny : 1000 * (10^6 * ∑ a, W a) ≤ N^3 := by norm_num1 at hW ⊢; omega
  let U := univ.filter (fun a => 10^6 * W a ≤ N^2)
  have memU (a : Fin N) : a ∈ U ↔ 10^6 * W a ≤ N^2 := by simp [U]
  have few : 1000 * failures (fun a => a ∈ U) ≤ N := by
    have he : (fun a => a ∈ U) = (fun a => 10^6 * W a ≤ N^2) := funext fun a => propext (memU a)
    rw [he]
    apply Nat.le_of_mul_le_mul_right (c := N^2) ?_ (pow_pos hN 2)
    calc
      _ = 1000 * (failures (fun a => 10^6 * W a ≤ N^2) * N^2) := by ring
      _ ≤ 1000 * (10^6 * ∑ a, W a) := Nat.mul_le_mul_left _ (markov W _ _)
      _ ≤ N*N^2 := by simpa only [← pow_succ'] using tiny
  have budgets {a : Fin N} (ha : a ∈ U) :
      1000*H a ≤ N ∧ 1000*I a ≤ N ∧ 10^6*M a ≤ N^2 := by
    have hw := (memU a).mp ha
    have shrink {x : ℕ} (hx : N*x ≤ W a) : 1000*x ≤ N := by
      apply Nat.le_of_mul_le_mul_left ?_ hN
      calc
        N*(1000*x) = 1000*(N*x) := by ring
        _ ≤ 10^6 * W a := Nat.mul_le_mul (by decide) hx
        _ ≤ N*N := by simpa only [pow_two] using hw
    refine ⟨shrink (by dsimp only [W]; omega), shrink (by dsimp only [W]; omega), ?_⟩
    exact (Nat.mul_le_mul_left _ (show M a ≤ W a by dsimp only [W]; omega)).trans hw
  refine near_of_labels hN F U few ?_ (fun a ha => (budgets ha).2.1) ?_
  · intro a b ha hb hne
    -- Distinct labels disagree on every common originally defined column.
    have point (c : Fin N) : 1 ≤ miss (F a c = F b c) + miss (A.dom a c) + miss (A.dom b c) := by
      have h := miss_three (s := False) (fun (he : F a c = F b c) h₁ h₂ => hne (A.col h₁ h₂ he))
      simpa only [show miss False = 1 by simp [miss]] using h
    have hs : N ≤ hdist (F a) (F b) + H a + H b := by
      simpa [hd_sum, H, sum_add_distrib] using (sum_le_sum (s := univ) (fun c _ => point c))
    have h₁ := (budgets ha).1
    have h₂ := (budgets hb).1
    omega
  · intro a ha
    change 1000 * failures (fun b => 1000 * prodErr F a b ≤ N) ≤ N
    apply Nat.le_of_mul_le_mul_right ?_ hN
    calc
      _ = 1000 * (failures (fun b => 1000 * prodErr F a b ≤ N) * N) := by ring
      _ ≤ 1000 * (1000 * ∑ b, prodErr F a b) := Nat.mul_le_mul_left _ (markov (prodErr F a) 1000 N)
      _ = 10^6 * M a := by dsimp only [M]; ring
      _ ≤ N*N := by simpa only [pow_two] using (budgets ha).2.2

end RowReduction

/-- A positive-size partial Latin chart with the stated cell and rectangle
failure counts yields a large separated near-system of row permutations. -/
theorem chart_near (N : ℕ) (hN : 0 < N) (T : Chart N)
    (hcell : 10^15 * failures (fun p : Fin N × Fin N => T.defined p.1 p.2) ≤ N^2)
    (hrect : 10^15 * failures (fun u : Fin N × Fin N × Fin N => T.rect u.1 u.2.1 u.2.2) ≤ N^3) :
    Nonempty (NearSystem N) := by
  obtain ⟨B⟩ := RowReduction.base_rows hN T hcell hrect
  obtain ⟨A⟩ := RowReduction.name_rows hN B
  exact RowReduction.near_of_named hN A

end NonFano

#print axioms NonFano.chart_near
