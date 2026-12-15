import Submission.RankTwo.Sharp.Arithmetic

/-!
# Edge count from a matching-budget certificate

This module is independent of how the certificate is obtained.  It bounds a
2-uniform edge family whenever the edges can be covered by a vertex set and
component vertex sets, with a matching-budget bound on their sizes.  The
component sets need not be disjoint for this implication.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll
open scoped BigOperators

/-- Edges contained in the vertex set `C`. -/
def edgesIn {α : Type} [DecidableEq α] (F : Finset (Finset α)) (C : Finset α) :
    Finset (Finset α) := F.filter (fun A => A ⊆ C)

/-- The degree and simple-graph bounds on edges inside a vertex set. -/
theorem edgesIn_bounds {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (C : Finset α) (d : ℕ)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d) :
    2 * (edgesIn F C).card ≤ C.card * d ∧
      2 * (edgesIn F C).card ≤ C.card * (C.card - 1) := by
  classical
  let G := edgesIn F C
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have hGunif : ∀ A ∈ G, A.card = 2 := fun A hA => hF A (hGF hA)
  have hGsub : ∀ A ∈ G, A ⊆ C := fun A hA => (Finset.mem_filter.mp hA).2
  have hsum : (∑ x ∈ C, (G.filter (fun A => x ∈ A)).card) = 2 * G.card := by
    rw [degree_sum_eq_intersection_sum]
    calc
      (∑ A ∈ G, (A ∩ C).card) = ∑ _A ∈ G, 2 := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [Finset.inter_eq_left.mpr (hGsub A hA), hGunif A hA]
      _ = 2 * G.card := by simp; omega
  have hdegreeG (x : α) : (G.filter (fun A => x ∈ A)).card ≤ d := by
    apply (Finset.card_le_card ?_).trans (hdegree x)
    exact Finset.filter_subset_filter _ hGF
  have hd : 2 * G.card ≤ C.card * d := by
    rw [← hsum]
    calc
      (∑ x ∈ C, (G.filter (fun A => x ∈ A)).card) ≤ ∑ _x ∈ C, d :=
        Finset.sum_le_sum (fun x _ => hdegreeG x)
      _ = C.card * d := by simp
  have hp : G ⊆ C.powersetCard 2 := by
    intro A hA
    exact Finset.mem_powersetCard.mpr ⟨hGsub A hA, hGunif A hA⟩
  have hc : G.card ≤ Nat.choose C.card 2 := by
    simpa using Finset.card_le_card hp
  have hc2 : 2 * Nat.choose C.card 2 ≤ C.card * (C.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    exact Nat.div_mul_le_self _ _
  exact ⟨hd, (Nat.mul_le_mul_left 2 hc).trans hc2⟩

/-- An abstract Tutte-style certificate implies the full Chvátal–Hanson
    numerical upper bound, for arbitrary degree and matching budgets. -/
theorem graph_card_le_of_partition_certificate {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (F : Finset (Finset α)) (S : Finset α) (I : Finset ι) (C : ι → Finset α)
    (d ν : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hcover : ∀ A ∈ F, (A ∩ S).Nonempty ∨ ∃ i ∈ I, A ⊆ C i)
    (hbudget : S.card + ∑ i ∈ I, (C i).card / 2 ≤ ν) :
    F.card ≤ d * ν + (d / 2) * (ν / ((d + 1) / 2)) := by
  classical
  let J := F.filter (fun A => (A ∩ S).Nonempty)
  let groups : α → Finset (Finset α) := fun x => F.filter (fun A => x ∈ A)
  have hJcover : J ⊆ S.biUnion groups := by
    intro A hA
    obtain ⟨hAF, x, hx⟩ := Finset.mem_filter.mp hA
    have hxA := (Finset.mem_inter.mp hx).1
    have hxS := (Finset.mem_inter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
  have hJcard : J.card ≤ S.card * d := by
    calc
      J.card ≤ (S.biUnion groups).card := Finset.card_le_card hJcover
      _ ≤ S.card * d := Finset.card_biUnion_le_card_mul S groups d (fun x _ => hdegree x)
  have hrestcover : F \ J ⊆ I.biUnion (edgesIn F ∘ C) := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_sdiff.mp hA).1
    have hnot : ¬(A ∩ S).Nonempty := by
      intro hh
      exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨hAF, hh⟩)
    obtain ⟨i, hi, hAC⟩ := (hcover A hAF).resolve_left hnot
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hAF, hAC⟩⟩
  have hrest : (F \ J).card ≤ ∑ i ∈ I, (edgesIn F (C i)).card := by
    calc
      (F \ J).card ≤ (I.biUnion (edgesIn F ∘ C)).card := Finset.card_le_card hrestcover
      _ ≤ ∑ i ∈ I, (edgesIn F (C i)).card := Finset.card_biUnion_le
  have hdecomp : (F \ J).card + J.card = F.card := by
    have h := Finset.card_sdiff_add_card F J
    rw [Finset.union_eq_left.mpr (Finset.filter_subset _ _)] at h
    exact h
  have hnum := component_sum_arithmetic I (fun i => (C i).card)
    (fun i => (edgesIn F (C i)).card) d ν S.card hd
    (fun i hi => (edgesIn_bounds F (C i) d hF hdegree).1)
    (fun i hi => (edgesIn_bounds F (C i) d hF hdegree).2) hbudget
  omega

end Erdos20SharpRankTwo
