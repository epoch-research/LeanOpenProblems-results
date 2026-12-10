import Submission.Family
import Submission.Circumference

/-! Dyadic peeling of long simple cycles. -/

open SimpleGraph
namespace Erdos184.Core

variable {V : Type*} [Fintype V]

open scoped Classical in
def Bound (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ T : Finset (Finset (Sym2 V)), (∀ t ∈ T, Good G t) ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t) ∧ T.biUnion id = G.edgeFinset ∧ T.card ≤ b

open scoped Classical in
theorem trivial_bound (G : SimpleGraph V) : Bound G G.edgeFinset.card := by
  classical
  let T := G.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V)))
  refine ⟨T, ?_, ?_, ?_, Finset.card_image_le⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨e, he, rfl⟩
    exact Or.inl ⟨e, he, rfl⟩
  · intro s hs t ht hne
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨f, _, rfl⟩
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using
      (show e ≠ f from fun h ↦ hne (h ▸ rfl))
  · ext; simp [T]

theorem Bound.mono {G : SimpleGraph V} {a b : ℕ} (h : Bound G a) (hab : a ≤ b) : Bound G b := by
  obtain ⟨T, ht, hd, hu, hn⟩ := h
  exact ⟨T, ht, hd, hu, hn.trans hab⟩

open scoped Classical in
theorem Good.mono {G H : SimpleGraph V} {t : Finset (Sym2 V)} (h : Good H t) (hHG : H ≤ G) :
    Good G t := by
  rcases h with ⟨e, he, rfl⟩ | ⟨u, p, hp, rfl⟩
  · exact Or.inl ⟨e, edgeFinset_mono hHG he, rfl⟩
  · exact Or.inr ⟨u, p.mapLe hHG, hp.mapLe hHG, by simp⟩

open scoped Classical in
theorem Good.subset {G : SimpleGraph V} {t : Finset (Sym2 V)} (h : Good G t) : t ⊆ G.edgeFinset := by
  rcases h with ⟨e, he, rfl⟩ | ⟨u, p, _, rfl⟩
  · simpa using he
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (by simpa using he))

open scoped Classical in
theorem restore {G : SimpleGraph V} {s : Finset (Sym2 V)} (hs : Good G s) {b : ℕ}
    (h : Bound (G.deleteEdges s) b) : Bound G (b + 1) := by
  classical
  obtain ⟨T, ht, hd, hu, hn⟩ := h
  have hu' : T.biUnion id = G.edgeFinset \ s := by
    refine hu.trans ?_
    convert! edgeFinset_deleteEdges (G := G) s using 1
    ext e; simp
  have hdis (t) (ht : t ∈ T) : Disjoint s t := by
    refine Finset.disjoint_left.mpr (fun e hs he ↦ ?_)
    have hi : e ∈ T.biUnion id := Finset.mem_biUnion.mpr ⟨t, ht, he⟩
    rw [hu'] at hi
    exact (Finset.mem_sdiff.mp hi).2 hs
  refine ⟨insert s T, ?_, ?_, ?_, (Finset.card_insert_le _ _).trans (by omega)⟩
  · intro t hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hs
    · exact (ht t hh).mono (SimpleGraph.deleteEdges_le _)
  · intro t ha u hb hne
    by_cases ha' : t = s
    · subst t
      exact hdis _ ((Finset.mem_insert.mp hb).resolve_left hne.symm)
    have haT := (Finset.mem_insert.mp ha).resolve_left ha'
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hdis _ haT).symm
    · exact hd t haT u hb hne
  · rw [Finset.biUnion_insert, hu', id_eq]
    exact Finset.union_sdiff_of_subset hs.subset

open scoped Classical in
theorem phase (k b : ℕ) (hk : 2 ≤ k)
    (base : ∀ G : SimpleGraph V, G.edgeFinset.card ≤ k * Fintype.card V → Bound G b)
    (c : ℕ) (G : SimpleGraph V) (hm : G.edgeFinset.card ≤ k * (Fintype.card V + c)) :
    Bound G (b + c) := by
  classical
  induction c generalizing G with
  | zero => simpa using base G (by simpa using hm)
  | succ c ih =>
    by_cases hb : G.edgeFinset.card ≤ k * Fintype.card V
    · exact (base G hb).mono (by omega)
    obtain ⟨u, p, hp, hl⟩ := exists_long_cycle G k hk (Nat.lt_of_not_ge hb)
    let s := p.edges.toFinset
    have hs : Good G s := Or.inr ⟨u, p, hp, rfl⟩
    have hsc : s.card = p.length := by simp [s, List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
    have hm' : (G.deleteEdges s).edgeFinset.card ≤ k * (Fintype.card V + c) := by
      rw [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hs.subset, hsc]
      rw [show Fintype.card V + (c + 1) = Fintype.card V + c + 1 by omega, Nat.mul_succ] at hm
      omega
    exact restore hs (ih _ (by
      convert! hm' using 1
      congr 1
      ext e; simp))

open scoped Classical in
theorem dyadic_aux (i : ℕ) (G : SimpleGraph V)
    (hm : G.edgeFinset.card ≤ 2 ^ (i + 1) * Fintype.card V) : Bound G ((i + 2) * Fintype.card V) := by
  classical
  induction i generalizing G with
  | zero => exact (trivial_bound G).mono hm
  | succ i ih =>
    have hk : 2 ≤ 2 ^ (i + 1) := by rw [pow_succ]; have := Nat.two_pow_pos i; omega
    convert! phase (2^(i+1)) ((i+2) * Fintype.card V) hk ih (Fintype.card V) G ?_ using 1
    · ring
    · convert! hm using 1
      ring

/- The resulting log-linear graph decomposition, with all pieces genuine cycles or single edges. -/
open scoped Classical in
theorem log_bound (G : SimpleGraph V) : ∃ D : Finset G.Subgraph, (∀ H ∈ D, Shape H) ∧
    IsDecomposition G D ∧ D.card ≤ ((Fintype.card V).log2 + 2) * Fintype.card V := by
  classical
  let n := Fintype.card V
  have hm : G.edgeFinset.card ≤ 2 ^ (n.log2+1) * n := calc
    _ ≤ n.choose 2 := G.card_edgeFinset_le_card_choose_two
    _ ≤ n ^ 2 := Nat.choose_le_pow ..
    _ = n * n := pow_two n
    _ ≤ _ := Nat.mul_le_mul_right n Nat.lt_log2_self.le
  obtain ⟨T, ht, hd, hu, hn⟩ := dyadic_aux _ G hm
  obtain ⟨D, hd1, hd2, hd3⟩ := build T ht hd hu
  exact ⟨D, hd1, hd2, hd3.trans hn⟩

end Erdos184.Core
