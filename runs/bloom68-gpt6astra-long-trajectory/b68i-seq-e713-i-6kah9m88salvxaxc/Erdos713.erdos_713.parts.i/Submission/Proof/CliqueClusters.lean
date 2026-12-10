/-
Portions Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
See the module docstring for the exact Mathlib source and the generalizations.
-/
import Submission.Proof.CliqueCounting
import Mathlib.Order.Partition.Equipartition

/-!
# Extracting distinct regular clusters from a reduced clique

The partition-size floor estimate adapts `aux` and `card_bound` from Mathlib's
`Triangle/Removal.lean` (Yaël Dillies, Bhavik Mehta, Apache 2.0), commit
`0df444a360eaa60ab8c11dca51a86af692955474`, with an arbitrary bound `M`.
All clique enumeration and cluster-extraction arguments below are general in
clique order; in particular no triangle-specific decomposition is used.
-/
set_option maxHeartbeats 0

open Finset Fintype
namespace SimpleGraph
namespace CliqueRemoval

variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α}
  [DecidableRel G.Adj] {P : Finpartition (univ : Finset α)}

lemma twice_floor_bound {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by
  rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
    Nat.mod_add_div n k, add_comm, add_lt_add_iff_right]
  apply (Nat.mod_lt n hk).trans_le
  simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hn)

lemma card_part_lower_bound {M : ℕ} {s : Finset α} (hP : P.IsEquipartition)
    (hM : #P.parts ≤ M) (hs : s ∈ P.parts) :
    (card α : ℝ) / (2 * M) ≤ #s := by
  cases isEmpty_or_nonempty α
  · simp [Fintype.card_eq_zero]
  have hk : 0 < #P.parts := Finset.Nonempty.card_pos ⟨_, hs⟩
  have hMpos : 0 < M := hk.trans_le hM
  calc
    _ ≤ card α / (2 * #P.parts : ℝ) := by gcongr
    _ ≤ ↑(card α / #P.parts) :=
      (div_le_iff₀' (by positivity)).2 <| mod_cast (twice_floor_bound hk P.card_parts_le_card).le
    _ ≤ (#s : ℝ) := mod_cast hP.average_le_card_part hs

/-- Enumerating a reduced clique and taking its containing partition parts
produces distinct, disjoint clusters. Pair regularity and densities are
inherited from actual reduced edges. -/
lemma clusters_of_reduced_clique {n : ℕ} {ρ d : ℝ} {C : Finset α}
    (hC : (G.regularityReduced P ρ d).IsNClique n C) :
    ∃ V : Fin n → Finset α, (∀ i, V i ∈ P.parts) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      Pairwise (fun i j => G.IsUniform ρ (V i) (V j)) ∧
      Pairwise (fun i j => d ≤ G.edgeDensity (V i) (V j)) := by
  classical
  let e : C ≃ Fin n := C.equivFinOfCardEq hC.card_eq
  let f : Fin n → α := fun i => (e.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hex (i : Fin n) := P.exists_mem (mem_univ (f i))
  choose V hVP hfV using hex
  have hedge {i j : Fin n} (hij : i ≠ j) :
      (G.regularityReduced P ρ d).Adj (f i) (f j) :=
    hC.isClique (e.symm i).property (e.symm j).property (fun h => hij (hf h))
  have hpairs {i j : Fin n} (hij : i ≠ j) :
      V i ≠ V j ∧ G.IsUniform ρ (V i) (V j) ∧ d ≤ G.edgeDensity (V i) (V j) := by
    obtain ⟨_, U, hU, W, hW, hiU, hjW, hUW, hreg, hdens⟩ := hedge hij
    have hi : V i = U := P.disjoint.elim (hVP i) hU
      (not_disjoint_iff.2 ⟨f i, hfV i, hiU⟩)
    have hj : V j = W := P.disjoint.elim (hVP j) hW
      (not_disjoint_iff.2 ⟨f j, hfV j, hjW⟩)
    simpa [hi, hj] using And.intro hUW (And.intro hreg hdens)
  exact ⟨V, hVP, fun i j hij => P.disjoint (hVP i) (hVP j) (hpairs hij).1,
    fun _ _ hij => (hpairs hij).2.1, fun _ _ hij => (hpairs hij).2.2⟩

/-- A single clique in the actual spanning reduced graph forces many cliques
in the original, arbitrary graph. -/
lemma regularityReduced_clique_count {n M : ℕ} {q ρ d : ℝ} {C : Finset α}
    (hq : 0 < q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
    (hbudget : 2 * ((n : ℝ) + 1) * ρ ≤ q ^ n) (hd : q + ρ ≤ d)
    (hP : P.IsEquipartition) (hM : #P.parts ≤ M)
    (hC : (G.regularityReduced P ρ d).IsNClique n C) :
    cliqueCountingFactor q n * ((card α : ℝ) / (2 * M)) ^ n ≤ #(G.cliqueFinset n) := by
  obtain ⟨V, hVP, hdisj, hreg, hdens⟩ := clusters_of_reduced_clique hC
  apply le_trans _ (G.clique_counting V hq hq1 hρ hbudget hdisj hreg
    (fun _ _ hij => hd.trans (hdens hij)))
  apply mul_le_mul_of_nonneg_left _ (cliqueCountingFactor_pos hq n).le
  calc
    _ = ∏ _i : Fin n, ((card α : ℝ) / (2 * M)) := by simp [div_pow]
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity)
      (fun i _ => card_part_lower_bound hP hM (hVP i))

end CliqueRemoval
end SimpleGraph
