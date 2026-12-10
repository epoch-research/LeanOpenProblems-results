import Submission.Routing.Hops
import Submission.Routing.Estimates

/-! A capped maximum packing for one class pair is either a transversal or
contains a large bin-monochromatic packing. No separation across pairs is used. -/

noncomputable section
open Finset SimpleGraph
namespace EG.Routing
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ} (T : Classes G A m)

open Classical in
private lemma pack_hops (i j : Fin T.r) (k : ℕ) : ∃ P : Finset (Hop V),
    (∀ t ∈ P, Valid T i j t) ∧ (P : Set (Hop V)).PairwiseDisjoint Hop.edges ∧ P.card ≤ k ∧
    ∀ t, Valid T i j t → Disjoint t.edges (P.biUnion Hop.edges) → k ≤ P.card := by
  let C := univ.filter (fun P : Finset (Hop V) => (∀ t ∈ P, Valid T i j t) ∧
    (P : Set (Hop V)).PairwiseDisjoint Hop.edges ∧ P.card ≤ k)
  obtain ⟨P,hP,hmax⟩ := exists_max_image C Finset.card ⟨∅, by simp [C]⟩
  obtain ⟨hv,hd,hc⟩ := (mem_filter.mp hP).2
  refine ⟨P,hv,hd,hc,?_⟩
  intro t ht hdis
  by_contra! hlt
  have hnot : t ∉ P := by
    intro h
    obtain ⟨e,he⟩ := t.edges_nonempty
    exact disjoint_left.mp hdis he (mem_biUnion.mpr ⟨t,h,he⟩)
  have hins : insert t P ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · intro u hu
      obtain rfl | hu := mem_insert.mp hu
      · exact ht
      · exact hv _ hu
    · rw [coe_insert]
      exact hd.insert fun u hu _ => hdis.mono_right (subset_biUnion_of_mem Hop.edges hu)
    · rwa [card_insert_of_notMem hnot]
  simpa [card_insert_of_notMem hnot] using hmax _ hins

private abbrev Pattern (q : ℕ) := Bool × Fin q × Fin q × Fin q

private def pattern (t : Hop V) : Pattern (m^30000) :=
  let b (v : V) : Fin (m^30000) := ⟨T.bin v, T.bin_lt v⟩
  (t.mid.isSome, b t.src, b (t.mid.getD t.src), b t.dst)

private def labels {q : ℕ} (p : Pattern q) : Finset ℕ :=
  {p.2.1.val, p.2.2.1.val, p.2.2.2.val}

private lemma mem_labels {t : Hop V} {x : V} (hx : x ∈ t.verts) :
    T.bin x ∈ labels (pattern T t) := by
  rcases t with ⟨a,b,_ | z⟩ <;> simp only [Hop.verts, mem_insert, mem_singleton] at hx
  · rcases hx with rfl | rfl <;> simp [labels, pattern]
  · rcases hx with rfl | rfl | rfl <;> simp [labels, pattern]

/-- Data for one increasing pair. An unhit transition certifies that the
stored family is large. In the other case the stored family can be empty. -/
structure PairStore (i j : Fin T.r) where
  cut : ES V
  bins : Finset ℕ
  family : Finset (Hop V)
  cut_size : cut.card ≤ 2*m^1200000
  bin_count : bins.card ≤ 3
  valid : ∀ t ∈ family, Valid T i j t
  sep : (family : Set (Hop V)).PairwiseDisjoint Hop.edges
  binned : ∀ t ∈ family, ∀ z ∈ t.verts, T.bin z ∈ bins
  large_of_miss : ∀ t, Valid T i j t → Disjoint t.edges cut → m^1109000 ≤ family.card

lemma store_exists (hm : 1024 ≤ m) (i j : Fin T.r) : Nonempty (PairStore T i j) := by
  classical
  obtain ⟨P,hv,hd,hcap,hmax⟩ := pack_hops T i j (m^1200000)
  by_cases hbig : m^1200000 ≤ P.card
  · have hq : 0 < m^30000 := DRC.pow_pos_nat (by omega) _
    let b : Fin (m^30000) := ⟨0,hq⟩
    have hne : (univ : Finset (Pattern (m^30000))).Nonempty := ⟨(false,b,b,b), mem_univ _⟩
    have hsize : (univ : Finset (Pattern (m^30000))).card * m^1109000 ≤ P.card := by
      simpa only [Pattern, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
        (pattern_budget hm).trans hbig
    obtain ⟨p,_,hp⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := P) (f := pattern T) (fun _ _ => mem_univ _) hne hsize
    refine ⟨{ cut := ∅, bins := labels p, family := P.filter (fun t => pattern T t = p),
              cut_size := by simp, bin_count := card_le_three,
              valid := fun t ht => hv t (mem_filter.mp ht).1,
              sep := hd.subset (fun _ ht => (mem_filter.mp ht).1),
              binned := ?_, large_of_miss := fun _ _ _ => hp }⟩
    intro t ht z hz
    rw [← (mem_filter.mp ht).2]; exact mem_labels T hz
  · refine ⟨{ cut := P.biUnion Hop.edges, bins := ∅, family := ∅,
              cut_size := ?_, bin_count := by simp, valid := by simp, sep := by simp,
              binned := by simp, large_of_miss := fun t ht h => (hbig (hmax t ht h)).elim }⟩
    calc (P.biUnion Hop.edges).card ≤ P.card*2 := card_biUnion_le_card_mul _ _ _ fun t _ => t.card_edges
         _ ≤ 2*m^1200000 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hcap

end EG.Routing
