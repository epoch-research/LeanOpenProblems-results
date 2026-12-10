import Submission.EGSeparator
import Submission.EGExtraction
import Submission.EGSplitBanks

/-! # From separators to extraction rounds -/

namespace Erdos184.EG

universe u

/-- Partition a short graph into small bags, charging each bag to the vertices
removed from the support at that step. -/
theorem Hbag {V : Type u} [Fintype V] (E : Edges V) (S : Finset V) (k : ℕ)
    (hloop : Loopless E) (hs : Supported E S) (hk : 2 ≤ k) (hshort : Short E k) :
    Nonempty (BagData E S (4 * k)) := by
  classical
  obtain rfl | ⟨e, he⟩ := E.eq_empty_or_nonempty
  · exact ⟨⟨[], by simp, by simp, by simp, banksDisjoint_nil, bankEdges_nil, by simp⟩⟩
  have hS : S.Nonempty := ⟨_, hs e he _ (Sym2.out_fst_mem e)⟩
  obtain ⟨A, X, hAS, hA, _, hAX, hXS, hnbr, hsize, hcharge⟩ :=
    exists_separator E S k hloop hs hk hshort hS
  let I := E.filter fun e ↦ ∃ x ∈ A, x ∈ e
  have hI : Supported I X := by
    intro e he
    obtain ⟨heE, x, hx, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact Sym2.forall_mem_pair.mpr ⟨hAX hx, hnbr x hx y heE⟩
  have hrest : Supported (E \ I) (S \ A) := by
    intro e he x hx
    obtain ⟨heE, heI⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨hs e heE x hx, fun hxA ↦
      heI (Finset.mem_filter.mpr ⟨heE, x, hxA, hx⟩)⟩
  obtain ⟨d⟩ := Hbag (E \ I) (S \ A) k (hloop.mono Finset.sdiff_subset) hrest hk
    (hshort.mono_edges Finset.sdiff_subset)
  refine ⟨{
    bags := ⟨X, I⟩ :: d.bags
    domains := List.forall_mem_cons.mpr ⟨hXS, fun b hb ↦ (d.domains b hb).trans Finset.sdiff_subset⟩
    supports := List.forall_mem_cons.mpr ⟨hI, d.supports⟩
    bounded := List.forall_mem_cons.mpr ⟨hsize, d.bounded⟩
    disjoint := banksDisjoint_cons.mpr ⟨?_, d.disjoint⟩
    edges_eq := ?_
    mass_le := ?_ }⟩
  · rw [d.edges_eq]
    exact Finset.disjoint_sdiff
  · rw [bankEdges_cons, d.edges_eq]
    exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  · rw [bankMass_cons]
    exact (Nat.add_le_add hcharge d.mass_le).trans_eq (by
      rw [← Nat.mul_add, Nat.add_comm, Finset.card_sdiff_add_card_eq_card hAS])
termination_by S.card
decreasing_by
  classical
  exact Finset.card_lt_card (Finset.sdiff_ssubset hAS hA)

/-- A single cutoff suffices for extraction over every finite vertex type. -/
theorem extracts : ∃ T₀ : ℕ, ∀ {V : Type u} [Fintype V], Extracts V T₀ := by
  apply extracts_of_helpers Hbag
  intro W _ E S M input hl a _
  exact split_banks input hl a

end Erdos184.EG
