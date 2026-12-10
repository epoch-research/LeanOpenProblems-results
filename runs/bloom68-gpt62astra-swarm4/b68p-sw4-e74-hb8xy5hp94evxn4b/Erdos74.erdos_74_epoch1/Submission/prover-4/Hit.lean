import FormalConjecturesUtil

/-!
# Bounded witnesses for hitting all short odd walks

If a family of sets of size at most `R` has no hitting set of size `k`,
there is a subfamily of bounded size with the same property. Apply this
to the edge sets of short odd closed walks.
-/

open SimpleGraph

namespace Erdos74

private def treeBound (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => R * treeBound R k + 1

/-- Bound on the total number of vertices in a witness to the nonexistence
of a `k`-edge transversal of the odd walks of length at most `R`. -/
def witnessBound (R k : ℕ) : ℕ := treeBound R k * (R + 1)

private theorem fin_obstruction {I E : Type*} (edge : I → Finset E) (R : ℕ)
    (hr : ∀ i, (edge i).card ≤ R) (k : ℕ) (P : I → Prop)
    (h : ∀ S : Finset E, S.card ≤ k → ∃ i, P i ∧ Disjoint (edge i) S) :
    ∃ F : Finset I, F.card ≤ treeBound R k ∧ (∀ i ∈ F, P i) ∧
      ∀ S : Finset E, S.card ≤ k → ∃ i ∈ F, Disjoint (edge i) S := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨i, hi, -⟩ := h ∅ (by simp)
    refine ⟨{i}, by simp [treeBound], by simpa using hi, ?_⟩
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this]
  | succ k ih =>
    obtain ⟨i, hPi, -⟩ := h ∅ (by simp)
    have branch (e : E) : ∃ F : Finset I, F.card ≤ treeBound R k ∧
        (∀ j ∈ F, P j ∧ e ∉ edge j) ∧
        ∀ S : Finset E, S.card ≤ k → ∃ j ∈ F, Disjoint (edge j) S := by
      apply ih
      intro S hS
      obtain ⟨j, hj, hd⟩ := h (insert e S) ((Finset.card_insert_le _ _).trans (by omega))
      have hsep := Finset.disjoint_left.mp hd
      exact ⟨j, ⟨hj, fun he ↦ hsep he (Finset.mem_insert_self _ _)⟩,
        Finset.disjoint_left.mpr (fun _ he hs ↦ hsep he (Finset.mem_insert_of_mem hs))⟩
    choose br hbr hPbr hdis using branch
    refine ⟨insert i ((edge i).biUnion br), ?_, ?_, ?_⟩
    · apply (Finset.card_insert_le _ _).trans
      unfold treeBound
      gcongr
      exact ((edge i).card_biUnion_le_card_mul br (treeBound R k) (fun e _ ↦ hbr e)).trans
        (Nat.mul_le_mul_right _ (hr i))
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hPi
      · obtain ⟨e, _, hj⟩ := Finset.mem_biUnion.mp hj
        exact (hPbr e j hj).1
    · intro S hS
      by_cases hd : Disjoint (edge i) S
      · exact ⟨i, Finset.mem_insert_self _ _, hd⟩
      · obtain ⟨e, hei, hes⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨j, hj, hdj⟩ := hdis e (S.erase e)
          (by rw [Finset.card_erase_of_mem hes]; omega)
        refine ⟨j, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, hei, hj⟩), ?_⟩
        refine Finset.disjoint_left.mpr (fun x hx hSx ↦ ?_)
        apply Finset.disjoint_left.mp hdj hx
        exact Finset.mem_erase_of_ne_of_mem (fun hxe ↦ (hPbr e j hj).2 (hxe ▸ hx)) hSx

private lemma even_of_local_cut {V : Type*} {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) (s : Finset V) (D : Finset (Sym2 V))
    (hs : ∀ z ∈ p.support, z ∈ s)
    (hd : ∀ e ∈ p.edges, e ∉ D)
    (hb : ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).IsBipartite) :
    Even p.length := by
  classical
  let q := p.toDeleteEdges (D : Set (Sym2 V)) hd
  have hq : ∀ z ∈ q.support, z ∈ (s : Set V) := by simpa [q, Walk.toDeleteEdges] using hs
  let q' := q.induce (s : Set V) hq
  have hlen : q'.length = p.length := by
    have he := congrArg Walk.length (q.map_induce hq)
    have hh : q'.length = q.length := (Walk.length_map ..).symm.trans he
    exact hh.trans (p.length_transfer _)
  rw [← hlen]
  have b : ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).Coloring Bool :=
    hb.toColoring (by decide)
  exact (b.even_length_iff_congr q').2 Iff.rfl

theorem short_cut {V : Type*} (G : SimpleGraph V) (R k : ℕ)
    (hmain : ∀ s : Finset V, s.card ≤ witnessBound R k → ∃ D : Finset (Sym2 V),
      D.card ≤ k ∧ ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).IsBipartite) :
    ∃ (H : SimpleGraph V) (T : Finset V), T.card ≤ 2*k ∧
      (∀ {x y}, G.Adj x y → ¬ H.Adj x y → x ∈ T ∧ y ∈ T) ∧
      (∀ x (w : H.Walk x x), w.length ≤ R → Even w.length) := by
  classical
  let W := {w : Σ x, G.Walk x x // w.2.length ≤ R ∧ ¬ Even w.2.length}
  let ed : W → Finset (Sym2 V) := fun w ↦ w.1.2.edges.toFinset
  let vt : W → Finset V := fun w ↦ w.1.2.support.toFinset
  have hed (w : W) : (ed w).card ≤ R := by
    apply w.1.2.edges.toFinset_card_le.trans
    simpa only [Walk.length_edges] using w.2.1
  have hhit : ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∀ w : W, ¬ Disjoint (ed w) D := by
    by_contra! hbad
    obtain ⟨F, hF, _, hf⟩ := fin_obstruction ed R hed k (fun _ ↦ True)
      (fun S h ↦ by simpa using hbad S h)
    let s := F.biUnion vt
    have hs : s.card ≤ witnessBound R k := by
      apply (F.card_biUnion_le_card_mul vt (R+1) ?_).trans (Nat.mul_le_mul_right _ hF)
      intro w _
      apply w.1.2.support.toFinset_card_le.trans
      rw [Walk.length_support]
      exact Nat.add_le_add_right w.2.1 1
    obtain ⟨D, hD, hb⟩ := hmain s hs
    obtain ⟨w, hw, hd⟩ := hf D hD
    apply w.2.2
    apply even_of_local_cut _ s D _ _ hb
    · intro z hz
      exact Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hz⟩
    · intro e he
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr he)
  obtain ⟨D, hD, hhit⟩ := hhit
  refine ⟨G.deleteEdges D, D.biUnion Sym2.toFinset, ?_, ?_, ?_⟩
  · apply (D.card_biUnion_le_card_mul _ 2 (fun z _ ↦ ?_)).trans
    · simpa only [Nat.mul_comm 2 k] using Nat.mul_le_mul_right 2 hD
    · rw [Sym2.card_toFinset]; split <;> omega
  · intro x y he hnd
    have hm : s(x,y) ∈ D := by
      by_contra h
      exact hnd (deleteEdges_adj.mpr ⟨he, h⟩)
    exact ⟨Finset.mem_biUnion.mpr ⟨s(x,y), hm, by simp⟩,
      Finset.mem_biUnion.mpr ⟨s(x,y), hm, by simp⟩⟩
  · intro x w hw
    by_contra h'
    let p := w.mapLe (G.deleteEdges_le (D : Set (Sym2 V)))
    let w' : W := ⟨⟨x, p⟩, by simpa [p] using hw, by simpa [p] using h'⟩
    apply hhit w'
    refine Finset.disjoint_left.mpr (fun e he ↦ ?_)
    have hem : e ∈ w.edges := by simpa only [ed, w', List.mem_toFinset, p, Walk.edges_mapLe_eq_edges] using he
    have hh := w.edges_subset_edgeSet hem
    rw [edgeSet_deleteEdges] at hh
    exact hh.2

open Filter in
/-- There is a divergent natural-valued function growing slowly enough to be
at most `i` up to and including every prescribed cutoff `g i`. -/
theorem exists_slow (g : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ i n, n ≤ g i → f n ≤ i := by
  classical
  have h (n : ℕ) : ∃ i, n ≤ g i + i := ⟨n, by omega⟩
  refine ⟨fun n ↦ Nat.find (h n), ?_, fun i n hn ↦ Nat.find_min' _ (hn.trans (by omega))⟩
  rw [tendsto_atTop_atTop]
  intro b
  let B := (Finset.range b).sup (fun i ↦ g i + i)
  refine ⟨B+1, fun n hn ↦ ?_⟩
  have h' := Nat.find_spec (h n)
  by_contra! hlt
  have hnB : g (Nat.find (h n)) + (Nat.find (h n)) ≤ B :=
    Finset.le_sup (f := fun i ↦ g i + i) (Finset.mem_range.mpr hlt)
  omega

end Erdos74
