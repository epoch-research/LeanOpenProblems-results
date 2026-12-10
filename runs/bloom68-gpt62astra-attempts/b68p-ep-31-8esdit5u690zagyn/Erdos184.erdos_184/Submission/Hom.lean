import Submission.Weak
import Submission.Coarse
import Submission.SafeBanks
import Submission.BankRoute
import Submission.BankClose
import Submission.Crude

/-!
# The near-linear minimum-degree case

Optimize the cluster partition at density `d/(2n)`. Between its parts, keep
links with at least `n^1.25` edges and take connected components of the link
graph. Pay for the weak boundary by joining short paths inside parts. Within
each remaining component, two disjoint banks suffice to close bounded-ends
path partitions. The leftover graph on the banks costs only `O(n)` by the
crude superlinear bound applied at its own order.
-/

open SimpleGraph Finset

namespace EG184
universe u

theorem hom_statement : HomStatement.{u} := by
  classical
  obtain ⟨N₁, bound⟩ := Coarse.boundary_bounds.{u}
  obtain ⟨N₂, absorb⟩ := weak_absorption.{u}
  obtain ⟨N₃, remain⟩ := Coarse.remainder_bounds.{u}
  obtain ⟨N₄, banks⟩ := exists_safe_banks.{u}
  obtain ⟨N₅, route⟩ := routes_of_safe.{u,u}
  obtain ⟨N₆, spokes⟩ := exists_spokes.{u}
  obtain ⟨A, hA, small⟩ := crude_small_support.{u}
  let N₀ := 1 + N₁ + N₂ + N₃ + N₄ + N₅ + N₆
  refine ⟨max (A + 75) (N₀ : ℝ), le_trans (by positivity : 0 ≤ A + 75) (le_max_left ..), ?_⟩
  intro V _ G hdeg
  let n := Fintype.card V
  by_cases hlarge : N₀ ≤ n
  · have hns : 0 < n ∧ N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧ N₄ ≤ n ∧ N₅ ≤ n ∧ N₆ ≤ n := by
      dsimp [N₀] at hlarge
      omega
    obtain ⟨hn, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hns
    obtain ⟨P, hP'⟩ := exists_power_clusterPartition_on G (univ : Finset V)
      (N := (n : ℝ)) (η := (1 / 10000 : ℝ)) (by positivity)
      (by rw [card_univ]) (by
        intro x _
        rw [degInto_eq_card_inter, inter_univ, card_neighborFinset_eq_degree]
        exact hdeg x)
    have hP : IsClusterPartition G P (2 * (n : ℝ) ^ (0.0001 : ℝ))
        ((n : ℝ) ^ (0.9998 : ℝ) / 8) ((n : ℝ) ^ (0.9998 : ℝ) / 4) := by
      convert! hP' using 1 <;> norm_num
    let F := Coarse.boundary G P n
    obtain ⟨hFG, hout, hE⟩ := bound n h₁ G P hP.card_le
    obtain ⟨K, hKG, hint, hd, hFK⟩ := absorb n h₂ (le_rfl : Fintype.card V ≤ n) G F P hP hE hout
    let H := Coarse.remainder G P n K
    obtain ⟨hZone, hLinks, hClusters⟩ := remain n h₃ G P K hP (fun {_ _} h => hint _ _ h) hd
    obtain ⟨B, hB, hs⟩ := banks n h₄ (le_rfl : Fintype.card V ≤ n) G H P hClusters hLinks
    obtain ⟨S⟩ := spokes n h₆ (le_rfl : Fintype.card V ≤ n) H B (fun i => (hs i).deg)
    obtain ⟨R, hRH, hsupport, hOff⟩ := bank_close hZone hB
      (fun i => route n h₅ H (zone G P n) (B i) (hs i)) S
    have hsupport' : (R.support.ncard : ℝ) ≤ 6 * (n : ℝ) ^ (0.99 : ℝ) := calc
      _ ≤ ((B false ∪ B true).card : ℝ) := by
        have hh := Set.ncard_le_ncard hsupport
        simpa only [Set.ncard_coe_finset] using (Nat.cast_le (α := ℝ)).mpr hh
      _ ≤ ((B false).card : ℝ) + (B true).card := by exact_mod_cast card_union_le ..
      _ ≤ _ := by linarith only [(hs false).size_le, (hs true).size_le]
    have hR := small R n hsupport'
    have hH : Fits H (A * n + 6 * n) := by
      have h := fits_sup disjoint_sdiff_self_right hR hOff
      rwa [sup_sdiff_cancel_right hRH] at h
    have hG : Fits G (69 * n + (A * n + 6 * n)) :=
      sup_sdiff_cancel_right (sup_le hFG hKG) ▸ fits_sup disjoint_sdiff_self_right hFK hH
    exact fits_mono hG ((by ring : 69 * (n : ℝ) + (A * n + 6 * n) = (A + 75) * n).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg n)))
  · apply fits_mono (fits_singles G)
    have hb : G.edgeFinset.card ≤ n * N₀ := (Ears.card_edges_le_card_mul_maxDegree G).trans
      (Nat.mul_le_mul_left n (by
        exact G.maxDegree_le_of_forall_degree_le _ (fun v => (card_le_univ (G.neighborFinset v)).trans (le_of_not_ge hlarge))))
    calc
      _ ≤ (N₀ : ℝ) * n := by rw [mul_comm]; exact_mod_cast hb
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg n)

end EG184
