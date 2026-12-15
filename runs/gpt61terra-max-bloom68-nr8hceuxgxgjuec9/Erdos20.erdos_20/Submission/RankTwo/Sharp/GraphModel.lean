import Submission.RankTwo.Sharp.PartitionBound
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# A universal-vertex extension of a finite two-set graph

We adjoin `m` universal vertices to the graph represented by `F`.  If `F`
has matching number at most `ν`, a perfect matching in the extension can
cover at most `m + 2ν` original vertices.  This is the finite matching
bridge needed to apply mathlib's Tutte theorem without adding assumptions.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll

/-- The graph on original vertices and `m` new universal vertices. -/
def universalExtension {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (m : ℕ) : SimpleGraph (α ⊕ Fin m) where
  Adj u v := u ≠ v ∧ ∀ a b : α, u = Sum.inl a → v = Sum.inl b → ({a, b} : Finset α) ∈ F
  symm := by
    constructor
    intro u v huv
    refine ⟨huv.1.symm, ?_⟩
    intro a b ha hb
    rw [Finset.pair_comm]
    exact huv.2 b a hb ha
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

@[simp] theorem extension_inl_adj {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (m : ℕ) (a b : α) :
    (universalExtension F m).Adj (Sum.inl a) (Sum.inl b) ↔
      a ≠ b ∧ ({a, b} : Finset α) ∈ F := by
  simp [universalExtension]

theorem extension_inr_adj {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (m : ℕ) (u : α ⊕ Fin m) (j : Fin m)
    (h : u ≠ Sum.inr j) : (universalExtension F m).Adj u (Sum.inr j) := by
  refine ⟨h, ?_⟩
  intro a b ha hb
  cases hb

/-- If there are more original vertices than new vertices plus twice the
    matching bound, the extension cannot possess a perfect matching. -/
theorem extension_no_perfect_matching {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (m ν : ℕ)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ ν)
    (hn : 2 * ν + m < Fintype.card α) :
    ∀ M : (universalExtension F m).Subgraph, ¬ M.IsPerfectMatching := by
  classical
  intro M hM
  let P : Finset (Finset α) := F.filter (fun A =>
    ∃ a b : α, A = {a, b} ∧ M.Adj (Sum.inl a) (Sum.inl b))
  have hPF : P ⊆ F := Finset.filter_subset _ _
  have hPvertex {A : Finset α} (hA : A ∈ P) {x : α} (hx : x ∈ A) :
      ∃ y : α, A = {x, y} ∧ M.Adj (Sum.inl x) (Sum.inl y) := by
    obtain ⟨_, a, b, rfl, hab⟩ := Finset.mem_filter.mp hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, rfl, hab⟩
    · exact ⟨a, Finset.pair_comm _ _, hab.symm⟩
  have hPdisj : DisjointPacking P := by
    intro A hA B hB hAB
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨y, hAy, hxy⟩ := hPvertex hA hxA
    obtain ⟨z, hBz, hxz⟩ := hPvertex hB hxB
    have hyz : y = z := Sum.inl.inj (hM.1.eq_of_adj_left hxy hxz)
    exact hAB (hAy.trans (by rw [hyz, hBz]))
  have hPcard : P.card ≤ ν := hmatching P hPF hPdisj
  have hPsize : ∀ A ∈ P, A.card = 2 := by
    intro A hA
    obtain ⟨_, a, b, rfl, hab⟩ := Finset.mem_filter.mp hA
    have hne : a ≠ b := (extension_inl_adj F m a b).mp (M.adj_sub hab) |>.1
    exact Finset.card_pair hne
  let C := P.biUnion id
  have hCeq : C.card = 2 * P.card := by
    have hd : (P : Set (Finset α)).PairwiseDisjoint id := by
      intro A hA B hB hAB
      exact hPdisj hA hB hAB
    rw [show C = P.biUnion id by rfl, Finset.card_biUnion hd]
    change (∑ A ∈ P, A.card) = 2 * P.card
    rw [Finset.sum_const_nat hPsize]
    omega
  have hCcard : C.card ≤ 2 * ν := by rw [hCeq]; omega
  let U : Finset α := Finset.univ \ C
  have hU (x : α) (hx : x ∈ U) : ∃ j : Fin m, M.Adj (Sum.inl x) (Sum.inr j) := by
    obtain ⟨v, hv, _⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) (Sum.inl x)
    cases v with
    | inl y =>
      have hxy : ({x, y} : Finset α) ∈ F :=
        ((extension_inl_adj F m x y).mp (M.adj_sub hv)).2
      have hp : ({x, y} : Finset α) ∈ P :=
        Finset.mem_filter.mpr ⟨hxy, x, y, rfl, hv⟩
      have hxC : x ∈ C := Finset.mem_biUnion.mpr ⟨{x, y}, hp, by simp⟩
      exact ((Finset.mem_sdiff.mp hx).2 hxC).elim
    | inr j => exact ⟨j, hv⟩
  let g : U → Fin m := fun x => (hU x x.2).choose
  have hg (x : U) : M.Adj (Sum.inl (x : α)) (Sum.inr (g x)) :=
    (hU x x.2).choose_spec
  have hginj : Function.Injective g := by
    intro x y heq
    have hxy : Sum.inl (x : α) = Sum.inl (y : α) :=
      hM.1.eq_of_adj_right (hg x) (heq ▸ hg y)
    exact Subtype.ext (Sum.inl.inj hxy)
  have hUcard : U.card ≤ m := by
    have h := Fintype.card_le_of_injective g hginj
    simpa using h
  have hCsub : C ⊆ (Finset.univ : Finset α) := Finset.subset_univ _
  have hcard : U.card + C.card = Fintype.card α := by
    have h := Finset.card_sdiff_add_card (Finset.univ : Finset α) C
    rw [Finset.union_eq_left.mpr hCsub, Finset.card_univ] at h
    exact h
  omega

end Erdos20SharpRankTwo
