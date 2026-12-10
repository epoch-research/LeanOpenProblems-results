import Submission.Basic

/-! # Finite geometric extraction

The abstract extraction lemma is used twice: for the codegree partition,
and to cover an index set by groups of regions hit by one vertex each.
-/

namespace EG.Classes

variable {V : Type*} [DecidableEq V]

/-- A partition represented as a finset of its nonempty parts. -/
structure IsPartitionOf (X : Finset V) (P : Finset (Finset V)) : Prop where
  nonempty : ∀ C ∈ P, C.Nonempty
  disjoint : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D
  cover : P.biUnion id = X

theorem IsPartitionOf.subset {X : Finset V} {P : Finset (Finset V)} (h : IsPartitionOf X P)
    {C : Finset V} (hC : C ∈ P) : C ⊆ X := h.cover ▸ Finset.subset_biUnion_of_mem id hC

/-- Total class map for a partition: the unique part containing `x` if it
exists, and `∅` for an uncovered vertex. No choice of ordering is needed. -/
def classOf (P : Finset (Finset V)) (x : V) : Finset V :=
  (P.filter fun C => x ∈ C).biUnion id

theorem IsPartitionOf.classOf_eq {X : Finset V} {P : Finset (Finset V)} (h : IsPartitionOf X P)
    {C : Finset V} (hC : C ∈ P) {x : V} (hx : x ∈ C) : classOf P x = C := by
  ext y
  constructor
  · intro hy
    obtain ⟨D, hD, hyD⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hDP, hxD⟩ := Finset.mem_filter.mp hD
    rcases eq_or_ne C D with rfl | hne
    · exact hyD
    · exact (Finset.disjoint_left.mp (h.disjoint C hC D hDP hne) hx hxD).elim
  · intro hy
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC,hx⟩, hy⟩

theorem IsPartitionOf.classOf_spec {X : Finset V} {P : Finset (Finset V)} (h : IsPartitionOf X P)
    {x : V} (hx : x ∈ X) : classOf P x ∈ P ∧ x ∈ classOf P x := by
  obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (h.cover ▸ hx)
  rw [h.classOf_eq hC hxC]; exact ⟨hC, hxC⟩

theorem IsPartitionOf.classOf_eq_empty {X : Finset V} {P : Finset (Finset V)} (h : IsPartitionOf X P)
    {x : V} (hx : x ∉ X) : classOf P x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨C, hC, _⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hm, hxC⟩ := Finset.mem_filter.mp hC
  exact hx (h.subset hm hxC)

protected theorem IsPartitionOf.empty : IsPartitionOf (∅ : Finset V) ∅ :=
  ⟨by simp, by simp, by simp⟩

theorem IsPartitionOf.insert {X C : Finset V} {P : Finset (Finset V)}
    (hP : IsPartitionOf (X \ C) P) (hC : C ⊆ X) (hne : C.Nonempty) :
    IsPartitionOf X (insert C P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | h
    · exact hne
    · exact hP.nonempty A h
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with rfl | hAP <;>
      rcases Finset.mem_insert.mp hB with rfl | hBP
    · exact (hAB rfl).elim
    · exact Finset.disjoint_of_subset_right (hP.subset hBP) Finset.disjoint_sdiff
    · exact (Finset.disjoint_of_subset_right (hP.subset hAP) Finset.disjoint_sdiff).symm
    · exact hP.disjoint _ hAP _ hBP hAB
  · rw [Finset.biUnion_insert, hP.cover]; exact Finset.union_sdiff_of_subset hC

/-- If every nonempty remainder contains a `Q`-part of relative size `f`,
there is a partition into at most `k` such parts once `|X|(1-f)^k < 1`. -/
theorem partition_by_extraction (X : Finset V) (Q : Finset V → Prop) {f : ℝ} (hf : f ≤ 1)
    (hstep : ∀ S ⊆ X, S.Nonempty → ∃ C ⊆ S, C.Nonempty ∧ Q C ∧ (S.card : ℝ) * f ≤ C.card)
    (k : ℕ) (hk : (X.card : ℝ) * (1-f)^k < 1) :
    ∃ P, IsPartitionOf X P ∧ (∀ C ∈ P, Q C) ∧ P.card ≤ k := by
  classical
  suffices aux : ∀ (j : ℕ) (S : Finset V), S ⊆ X → (S.card : ℝ)*(1-f)^j < 1 →
      ∃ P, IsPartitionOf S P ∧ (∀ C ∈ P, Q C) ∧ P.card ≤ j from aux k X (by rfl) hk
  intro j
  induction j with
  | zero =>
    intro S _ hb
    have he : S = ∅ := Finset.card_eq_zero.mp (Nat.cast_lt_one.mp (by simpa using hb : (S.card : ℝ) < 1))
    exact ⟨∅, he ▸ IsPartitionOf.empty, by simp, by simp⟩
  | succ j ih =>
    intro S hSX hb
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, IsPartitionOf.empty, by simp, by simp⟩
    obtain ⟨C, hC, hneC, hQ, hcard⟩ := hstep S hSX hne
    have hdiff : ((S \ C).card : ℝ) + C.card = S.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hC
    have hrem : ((S \ C).card : ℝ) * (1-f)^j < 1 := calc
      _ ≤ ((S.card : ℝ)*(1-f))*(1-f)^j := mul_le_mul_of_nonneg_right
        (by linarith only [hdiff, hcard]) (pow_nonneg (sub_nonneg.mpr hf) _)
      _ = S.card * (1-f)^(j+1) := by ring
      _ < 1 := hb
    obtain ⟨P, hP, hPQ, hlen⟩ := ih _ (Finset.sdiff_subset.trans hSX) hrem
    refine ⟨insert C P, hP.insert hC hneC, ?_, (Finset.card_insert_le ..).trans (by omega)⟩
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hQ
    · exact hPQ _ hA

end EG.Classes
