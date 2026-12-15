import Submission.EightCoreThetaPaths

/-!
# The theta bound with bounded codegrees

The preceding Moore estimate is hereditary. Deleting a low-degree vertex
therefore gives an explicit cube-root edge bound on every bounded-codegree,
bipartite theta-free graph.
-/
open SimpleGraph
namespace Erdos713EightCoreTheta
open Erdos713EightCore

open scoped Classical in
/-- Induction on an induced subgraph can only decrease a common-neighbor
    count. -/
theorem commonNeighbors_induce_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) [DecidablePred (· ∈ S)] (u v : S) :
    (Erdos713SixVertex.commonNeighbors (G.induce S) u v).card ≤
      (Erdos713SixVertex.commonNeighbors G u.val v.val).card := by
  classical
  let f : (Erdos713SixVertex.commonNeighbors (G.induce S) u v) →
      (Erdos713SixVertex.commonNeighbors G u.val v.val) := fun x => by
    have hx := (Erdos713SixVertex.mem_commonNeighbors (G.induce S)).mp x.property
    exact ⟨x.val.val, (Erdos713SixVertex.mem_commonNeighbors G).mpr ⟨hx.1, hx.2⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (Erdos713SixVertex.commonNeighbors G u.val v.val) => z.val) he
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe] using h

universe u
set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- A hereditary degeneracy bound, in a division-free cubic form. -/
theorem bounded_edge_fixed_cube (N k : ℕ) (hcube : 28 * N < k ^ 3) :
    ∀ m : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = m → m ≤ N → H.IsBipartite → Theta333.Free H →
      (∀ x y, x ≠ y → (Erdos713SixVertex.commonNeighbors H x y).card ≤ 7) →
      H.edgeFinset.card ≤ k * m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ H hm hN hbip hfree hc
    by_cases hm0 : m = 0
    · have he := H.card_edgeFinset_le_card_choose_two
      rw [hm, hm0] at he
      simpa [hm0] using he
    · have hnonempty : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      let : Nonempty W := hnonempty
      have hlow : ∃ v, H.degree v ≤ k := by
        by_contra hn
        have hdeg : ∀ v, k + 1 ≤ H.degree v := by
          intro v
          by_contra hv
          exact hn ⟨v, by omega⟩
        have hmoore := bounded_codegree_moore H hbip hfree hc (k + 1) hdeg
        rw [hm] at hmoore
        have hk : k ^ 3 ≤ (k + 1) * ((k + 1) - 1) ^ 2 := by
          simp only [Nat.add_sub_cancel]
          calc
            k ^ 3 = k * k ^ 2 := by ring
            _ ≤ (k + 1) * k ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ k)
        have hmN : 28 * m ≤ 28 * N := Nat.mul_le_mul_left 28 hN
        omega
      obtain ⟨v, hv⟩ := hlow
      let S : Set W := {v}ᶜ
      let H' : SimpleGraph S := H.induce S
      have hcard : Fintype.card S + 1 = m := by
        have hcS : Fintype.card S + 1 = Fintype.card W := by
          change Fintype.card {w : W // w ≠ v} + 1 = Fintype.card W
          rw [← Fintype.card_option]
          exact Fintype.card_congr (Equiv.optionSubtypeNe v)
        omega
      let inc : H' →g H := ⟨Subtype.val, by intro x y hxy; exact hxy⟩
      have hcopy : H' ⊑ H := ⟨inc.toCopy Subtype.val_injective⟩
      have hbip' : H'.IsBipartite := SimpleGraph.Colorable.of_hom inc hbip
      have hfree' : Theta333.Free H' := fun h => hfree (h.trans hcopy)
      have hc' (x y : S) (hxy : x ≠ y) :
          (Erdos713SixVertex.commonNeighbors H' x y).card ≤ 7 := by
        have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        exact (commonNeighbors_induce_card_le H S x y).trans (hc x.val y.val hne)
      have hsmall : Fintype.card S < m := by omega
      have he' := ih (Fintype.card S) hsmall S H' rfl (by omega) hbip' hfree' hc'
      have hdel : H'.edgeFinset.card = H.edgeFinset.card - H.degree v := by
        dsimp [H', S]
        rw [H.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_deleteIncidenceSet]
      have hdeg_edge := H.degree_le_card_edgeFinset v
      calc
        H.edgeFinset.card = H'.edgeFinset.card + H.degree v := by omega
        _ ≤ k * Fintype.card S + k := Nat.add_le_add he' hv
        _ = k * m := by rw [← hcard, Nat.mul_add]; simp

open scoped Classical in
/-- Every bounded-codegree theta-free bipartite graph has at most
    `n(⌊(28n)^(1/3)⌋+1)` edges. -/
theorem bounded_edge_nthRoot {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hbip : H.IsBipartite) (hfree : Theta333.Free H)
    (hc : ∀ x y, x ≠ y → (Erdos713SixVertex.commonNeighbors H x y).card ≤ 7) :
    H.edgeFinset.card ≤ Fintype.card W * (Nat.nthRoot 3 (28 * Fintype.card W) + 1) := by
  classical
  have h := bounded_edge_fixed_cube (Fintype.card W) (Nat.nthRoot 3 (28 * Fintype.card W) + 1)
    (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (28 * Fintype.card W))
    (Fintype.card W) W H rfl le_rfl hbip hfree hc
  simpa only [mul_comm] using h

#print axioms commonNeighbors_induce_card_le
#print axioms bounded_edge_fixed_cube
#print axioms bounded_edge_nthRoot
end Erdos713EightCoreTheta
