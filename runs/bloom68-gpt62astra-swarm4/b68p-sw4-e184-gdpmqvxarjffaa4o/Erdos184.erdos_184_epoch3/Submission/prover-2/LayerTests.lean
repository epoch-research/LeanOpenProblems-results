import Submission.Layers
import Submission.ColorSpec

/-! # Large neighborhood tests for all the layerings of a clustered graph -/

namespace Erdos184.Dense

variable {W K : Type*}

open scoped Classical in
/-- Count the sturdy cut by its endpoint outside `B`, as in the layer growth lemma. -/
private theorem clusterLinks_card_cut (A : SimpleGraph W) (C B : Finset W) :
    (clusterLinks A B (C \ B)).card = cutCount A C B := by
  simp only [clusterLinks, cutCount, nb, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [A.adj_comm w v]

/-- Choose layers for each possible destination, and collect the large sets on which
color counts will be needed: one neighborhood per vertex and at most one descent set
per ordered pair of vertices. -/
theorem prepare_tests [Fintype W] [Fintype K] (A : SimpleGraph W) (cl : W → K)
    (supply : K → K → Finset (W × W)) (n q : ℕ) (hq : 10 ^ 8 ≤ q)
    (h2 : n ≤ 2 * q ^ 100) (hv : Fintype.card W ≤ n)
    (ap : ClusterApprox A cl (q ^ 96) (q ^ 30) (200 * n) (q ^ 50) supply) :
    ∃ (rank : W → W → ℕ) (T : Finset (Finset W)), T.card ≤ n + n ^ 2 ∧
      (∀ S ∈ T, q ^ 91 ≤ S.card) ∧
      (∀ r, Layered A (cell cl (cl r)) r (q ^ 10) (q ^ 91) (rank r)) ∧
      (∀ v, nb A (cell cl (cl v)) v ∈ T) ∧
      ∀ r v, cl v = cl r → 0 < rank r v → earlier A (cell cl (cl r)) (rank r) v ∈ T := by
  classical
  have hq8 : 8 ≤ q := (by decide : 8 ≤ 10 ^ 8).trans hq
  have hqpos : 0 < q := by omega
  have hpg : 4 * n * q ^ 91 ≤ (q ^ 96) ^ 2 := calc
    _ ≤ 4 * (2 * q ^ 100) * q ^ 91 := by gcongr
    _ = 8 * q ^ 191 := by ring
    _ ≤ q * q ^ 191 := Nat.mul_le_mul_right _ hq8
    _ = _ := by ring
  have hp : 2 * n * q ^ 91 ≤ q ^ 96 * q ^ 96 := calc
    _ ≤ 4 * n * q ^ 91 := by gcongr; decide
    _ ≤ _ := hpg.trans_eq (pow_two _)
  have hp' : 2 * q ^ 91 ≤ q ^ 96 := calc
    _ ≤ q * q ^ 91 := Nat.mul_le_mul_right _ (by omega)
    _ = q ^ 92 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hqpos (by decide)
  have hℓ : n ≤ q ^ 10 * q ^ 91 := calc
    n ≤ 2 * q ^ 100 := h2
    _ ≤ q * q ^ 100 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hd (k : K) (x : W) (hx : x ∈ cell cl k) : q ^ 96 ≤ (nb A (cell cl k) x).card :=
    sturdy_degree (ap.sturdy k) (ap.nonsingleton k) hx
  have layers (r : W) : ∃ R : W → ℕ, Layered A (cell cl (cl r)) r (q ^ 10) (q ^ 91) R := by
    refine exists_layers A (cell cl (cl r)) r (mem_cell.mpr rfl) n (q ^ 96) (q ^ 96)
      (q ^ 91) (q ^ 91) (q ^ 10) ((Finset.card_le_univ _).trans hv) (hd _) ?_
      (pow_pos hqpos _) le_rfl (pow_pos hqpos _) hpg hp hp' hℓ
    intro B hB
    exact ((ap.sturdy (cl r)) B hB).trans_eq (clusterLinks_card_cut A _ B)
  choose rank hrank using layers
  let N (v : W) := nb A (cell cl (cl v)) v
  let P : Finset (W × W) := Finset.univ.filter fun z => cl z.2 = cl z.1 ∧ 0 < rank z.1 z.2
  let E (z : W × W) := earlier A (cell cl (cl z.1)) (rank z.1) z.2
  refine ⟨rank, Finset.univ.image N ∪ P.image E, ?_, ?_, hrank, ?_, ?_⟩
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans hv)
    · calc
        (P.image E).card ≤ P.card := Finset.card_image_le
        _ ≤ Fintype.card (W × W) := Finset.card_le_univ _
        _ = (Fintype.card W) ^ 2 := by rw [Fintype.card_prod, pow_two]
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hv _
  · intro S hS
    rcases Finset.mem_union.mp hS with hN | hE
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hN
      exact (Nat.pow_le_pow_right hqpos (by decide : 91 ≤ 96)).trans
        (hd (cl v) v (mem_cell.mpr rfl))
    · obtain ⟨⟨r, v⟩, hP, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hc, hpos⟩ := (Finset.mem_filter.mp hP).2
      exact (hrank r).many v (mem_cell.mpr hc) hpos
  · intro v
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem N (Finset.mem_univ v))
  · intro r v hc hpos
    have hP : (r, v) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hpos⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem E hP)

end Erdos184.Dense
