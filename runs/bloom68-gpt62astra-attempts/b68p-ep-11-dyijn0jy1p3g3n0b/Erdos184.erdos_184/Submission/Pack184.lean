import Submission.ClusterDefs
import Submission.Pack184Maximal
import Submission.Pack184Edges

/-!
# Finite packing of cluster channels

Use a maximal aggregate batch, with separate size and load caps for each
ordered pair. In each unfilled pair mark only its saturated vertices. A
channel avoiding all reserved edges and all marked vertices would augment
that pair, so its pair must in fact be full.
-/

namespace EG184.Routing

/-- Simultaneous packing on all ordered core pairs. Existence itself does
not require the cores to be disjoint or `E` to be loop-free; in the stated
setting the reserved edges also avoid every core interior, by
`Packed.batchEdges_disjoint_inside`. -/
theorem exists_packed {s : ℕ} (_hs : 1 ≤ s) {I V : Type*} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V)
    (_hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hCU : ∀ i, C i ⊆ U)
    (_hp : proper E) (hEU : supported E U) : ∃ B bad, Packed C E U B bad s := by
  classical
  let M := 4096 * U.card
  let D := s^778
  obtain ⟨B, hB, hmax⟩ := Packing.exists_maximal_batch C E M D
  let S (ij : I × I) := U.filter fun x ↦
    (B ij).card < M ∧ D ≤ ((B ij).filter (fun q ↦ x ∈ q)).card
  let bad := Finset.univ.biUnion S
  have hsat (ij : I × I) : (S ij).card * D ≤ 3 * M :=
    hB.saturated_card_le ij (S ij) fun _ hx ↦ (Finset.mem_filter.mp hx).2.2
  refine ⟨B, bad, hB.valid, hB.separated, hB.capacity, hB.cap, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun ij _ ↦ Finset.filter_subset ..
  · calc
      bad.card * D ≤ (∑ ij, (S ij).card) * D := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ ij, (S ij).card * D := Finset.sum_mul ..
      _ ≤ ∑ _ij : I × I, 3 * M := Finset.sum_le_sum fun ij _ ↦ hsat ij
      _ = 3 * M * (Fintype.card I)^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_id, pow_two]
        ac_rfl
  · intro ij p hc he hf hgood
    by_contra hne
    have hroom : (B ij).card < M := lt_of_le_of_ne (hB.capacity ij) hne
    apply hne (hmax ij p hc he hf ?_)
    intro x hx
    apply lt_of_not_ge
    intro hl
    exact hgood x hx (Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hc.mem_support hCU hEU he hx, hroom, hl⟩⟩)

end EG184.Routing
