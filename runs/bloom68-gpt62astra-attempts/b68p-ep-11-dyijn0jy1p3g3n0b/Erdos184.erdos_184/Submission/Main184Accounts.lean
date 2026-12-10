import Submission.JobDefs
import Submission.Pack184

/-! # Global accounts for a finite selection of typed channels

Disjointness of the packed footprints preserves the exact edge multiset.
For terminals, count the selected words that contain a vertex, over all
ordered pairs; only those words can bill it, at most twice each.
-/

namespace EG184.Routing.MainPaths

variable {I V : Type*} [Fintype I] {U bad : Finset V} {E : Finset (Sym2 V)}
    {C : I → Finset V} {B : Batch I V} {s : ℕ}

private theorem channel_footprint_val (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {ij : I × I} {p : List V} (hc : channel C ij p) : (footprint p).val = wordEdges p := by
  classical
  have hn : (edges p).Nodup := by
    obtain ⟨hij, a, ha, b, hb, rfl | ⟨z, _, rfl⟩⟩ := hc
    · simp [edges]
    · have hab : a ≠ b := fun he ↦ Finset.disjoint_left.mp (hd hij) ha (he ▸ hb)
      have hne : s(a,z) ≠ s(z,b) := fun he ↦ hab (Sym2.congr_left.mp (he.trans Sym2.eq_swap))
      simp [edges, hne]
  rw [footprint, List.toFinset_val, List.dedup_eq_self.mpr hn]

/-- Collect the selected footprints without deduplicating any charged edge. -/
theorem collect (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (pack : Packed C E U B bad s)
    (A : Finset ((I × I) × List V)) (ha : ∀ z ∈ A, z.2 ∈ B z.1) :
    ∃ X : Finset (Sym2 V), X ⊆ batchEdges B ∧ X.val = wordSum (A.val.map Prod.snd) := by
  let f (z : (I × I) × List V) := footprint z.2
  have sep : (A : Set _).PairwiseDisjoint f := fun z hz w hw hzw ↦
    pack.separated z.1 w.1 z.2 w.2 (ha z hz) (ha w hw) hzw
  refine ⟨A.disjiUnion f sep, ?_, ?_⟩
  · intro e he
    obtain ⟨z, hz, hze⟩ := Finset.mem_disjiUnion.mp he
    exact footprint_subset_batchEdges (ha z hz) hze
  · rw [Finset.disjiUnion_val, wordSum, Multiset.bind_map]
    exact Multiset.bind_congr fun z hz ↦ channel_footprint_val hd (pack.valid _ _ (ha z hz)).1

open scoped Classical in
private theorem count_ends_le (p : List V) (v : V) :
    (ends p).count v ≤ if v ∈ p then 2 else 0 := by
  by_cases hv : v ∈ p
  · rw [if_pos hv]
    apply (Multiset.count_le_card v (ends p)).trans
    cases h : p.head? <;> cases k : p.getLast? <;> simp [ends, h, k]
  · rw [if_neg hv]
    apply le_of_eq (Multiset.count_eq_zero_of_notMem ?_)
    intro hm
    apply hv
    rcases List.mem_append.mp (Multiset.mem_coe.mp hm) with h | h
    · exact List.mem_of_head? (Option.mem_toList.mp h)
    · exact List.mem_of_getLast? (Option.mem_toList.mp h)

open scoped Classical in
/-- Uniform bound on port ends, independent of how many jobs use them. -/
theorem port_bound (pack : Packed C E U B bad s) (A : Finset ((I × I) × List V))
    (ha : ∀ z ∈ A, z.2 ∈ B z.1) (v : V) :
    ((A.val.map Prod.snd).bind ends).count v ≤ 2 * s^778 * (Fintype.card I)^2 := by
  let T := A.filter fun z ↦ v ∈ z.2
  let R (ij : I × I) := ((B ij).filter fun p ↦ v ∈ p).image (Prod.mk ij)
  have hsub : T ⊆ Finset.univ.biUnion R := by
    intro z hz
    obtain ⟨hzA, hv⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨z.1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨z.2, Finset.mem_filter.mpr ⟨ha z hzA, hv⟩, rfl⟩⟩
  have hT : T.card ≤ (Fintype.card I)^2 * s^778 := calc
    _ ≤ (Finset.univ.biUnion R).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (I × I)).card * s^778 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun ij _ ↦ Finset.card_image_le.trans (pack.cap ij v)
    _ = _ := by rw [Finset.card_univ, Fintype.card_prod, pow_two]
  rw [Multiset.bind_map, Multiset.count_bind]
  change (∑ z ∈ A, (ends z.2).count v) ≤ _
  calc
    _ ≤ ∑ z ∈ A, if v ∈ z.2 then 2 else 0 := Finset.sum_le_sum fun z _ ↦ count_ends_le z.2 v
    _ = T.card * 2 := by simp [Finset.sum_ite, T]
    _ ≤ ((Fintype.card I)^2 * s^778) * 2 := Nat.mul_le_mul_right _ hT
    _ = _ := by ac_rfl

end EG184.Routing.MainPaths
