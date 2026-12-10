import Submission.LocalDefs

/-! # Short paths in a damaged expanding part

Deleting a graph of degree at most `d` and a set `Z` of vertices loses at most
`d + Z.card` units of cut expansion. On a shortest path, the neighbourhoods
at positions `0, 3, 6, ...` are disjoint. The estimates use the size of the
remaining part, not the order of the whole graph.
-/

open SimpleGraph
namespace Weighted184
universe u
variable {V : Type u} [Fintype V]

/-- A spanning representation of the residual graph: vertices outside `Q` are isolated. -/
private def residual (R B : SimpleGraph V) (Q : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ ¬ B.Adj x y ∧ x ∈ Q ∧ y ∈ Q
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2.1 e.symm, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => R.irrefl h.1⟩

open Classical in
private theorem residual_expands {R B : SimpleGraph V} {s d : ℕ} {C Z : Finset V}
    (hx : Expands R s C) (hb : ∀ x ∈ C \ Z, B.degree x ≤ d) (hd : d + Z.card ≤ s) :
    Expands (residual R B (C \ Z)) (s - (d + Z.card)) (C \ Z) := by
  classical
  let Q := C \ Z
  let H := residual R B Q
  intro X hX hhalf
  have hQC : Q ⊆ C := Finset.sdiff_subset
  have he := hx X (hX.trans hQC) (hhalf.trans (Finset.card_le_card hQC))
  have one (x) (h : x ∈ X) : ((C \ X).filter (R.Adj x)).card ≤
      ((Q \ X).filter (H.Adj x)).card + (d + Z.card) := by
    let Y := (Q \ X).filter (H.Adj x)
    have sub : (C \ X).filter (R.Adj x) ⊆ (Y ∪ B.neighborFinset x) ∪ Z := by
      intro y hy
      obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hy
      by_cases hz : y ∈ Z
      · exact Finset.mem_union_right _ hz
      apply Finset.mem_union_left
      by_cases hbad : B.Adj x y
      · exact Finset.mem_union_right _ ((B.mem_neighborFinset x y).mpr hbad)
      have hyQ : y ∈ Q := Finset.mem_sdiff.mpr ⟨hc, hz⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hyQ, hn⟩, hxy, hbad, hX h, hyQ⟩)
    have h₁ := Finset.card_le_card sub
    have h₂ := Finset.card_union_le (Y ∪ B.neighborFinset x) Z
    have h₃ := Finset.card_union_le Y (B.neighborFinset x)
    have h₄ : (B.neighborFinset x).card ≤ d := hb x (hX h)
    change _ ≤ Y.card + _
    omega
  have hcut : cut R X (C \ X) ≤ cut H X (Q \ X) + (d + Z.card) * X.card := by
    simpa only [cut, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_comm X.card, Nat.add_mul] using Finset.sum_le_sum one
  change (s - (d + Z.card)) * X.card ≤ cut H X (Q \ X)
  have eq := congrArg (· * X.card) (Nat.sub_add_cancel hd)
  rw [Nat.add_mul] at eq
  omega

/-- Positive expansion forces every reachability class in `Q` to contain more than half of `Q`. -/
private theorem reaches {H : SimpleGraph V} {t : ℕ} {Q : Finset V} (hx : Expands H t Q)
    (ht : 0 < t) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) : H.Reachable u v := by
  classical
  let S (x) := Q.filter (H.Reachable x)
  have large (x) (hxQ : x ∈ Q) : Q.card < 2 * (S x).card := by
    by_contra! hsmall
    have he := hx (S x) (Finset.filter_subset ..) hsmall
    have hz : cut H (S x) (Q \ S x) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro z hz ha
      obtain ⟨hzQ, hn⟩ := Finset.mem_sdiff.mp hz
      exact hn (Finset.mem_filter.mpr ⟨hzQ, (Finset.mem_filter.mp hy).2.trans ha.reachable⟩)
    have hpos : 0 < (S x).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxQ, .rfl⟩⟩
    exact (Nat.mul_pos ht hpos).not_ge (he.trans_eq hz)
  by_contra hn
  have hd : Disjoint (S u) (S v) := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    hn ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (H.Reachable u) Q)
    (Finset.filter_subset (H.Reachable v) Q))
  change (S u ∪ S v).card ≤ Q.card at hc
  rw [Finset.card_union_of_disjoint hd] at hc
  have := large u hu
  have := large v hv
  omega

omit [Fintype V] in
private theorem support_residual {R B : SimpleGraph V} {Q : Finset V} {u v : V}
    (p : (residual R B Q).Walk u v) (hu : u ∈ Q) : ∀ x ∈ p.support, x ∈ Q := by
  induction p with
  | nil => simpa using hu
  | cons ha _ ih => simpa using And.intro hu (ih ha.2.2.2)

omit [Fintype V] in
open Classical in
/-- Pack disjoint neighbourhoods at every third position along a geodesic. -/
private theorem geodesic_bound {H : SimpleGraph V} {Q : Finset V} {t : ℕ} {u v : V}
    (p : H.Walk u v) (hp : p.length = H.dist u v) (hin : ∀ x ∈ p.support, x ∈ Q)
    (hdeg : ∀ x ∈ Q, t ≤ (Q.filter (H.Adj x)).card) : t * p.length ≤ 3 * Q.card := by
  classical
  let I := Finset.range (p.length / 3 + 1)
  let N (i : ℕ) := Q.filter (H.Adj (p.getVert (3*i)))
  have pos (i : ℕ) (hi : i ∈ I) : H.dist u (p.getVert (3*i)) = 3*i := by
    have hlt := Finset.mem_range.mp hi
    have hle : 3*i ≤ p.length := by omega
    simpa only [Walk.take_length, inf_eq_left.mpr hle] using
      (length_eq_dist_of_subwalk hp (p.isSubwalk_take (3*i))).symm
  have dis : (I : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hi' := (Finset.mem_filter.mp hz).2.diff_dist_adj (u := u)
    have hj' := (Finset.mem_filter.mp hz').2.diff_dist_adj (u := u)
    rw [pos i hi] at hi'
    rw [pos j hj] at hj'
    omega
  have hs : I.card * t ≤ Q.card := calc
    _ = ∑ _ ∈ I, t := by simp
    _ ≤ ∑ i ∈ I, (N i).card := Finset.sum_le_sum fun i _ =>
      hdeg _ (hin _ (p.getVert_mem_support (3*i)))
    _ = (I.biUnion N).card := (Finset.card_biUnion dis).symm
    _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..)
  have hlen : p.length ≤ 3 * I.card := by simp [I]; omega
  calc
    _ ≤ t * (3 * I.card) := Nat.mul_le_mul_left t hlen
    _ = 3 * (I.card * t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 3 hs

open Classical in
/-- Short simple path after simultaneous vertex and edge damage. `B` is the graph
of forbidden edges (it need not be a subgraph of `R`); `Z` consists of vertices
to delete. Only surviving vertices need a degree bound in `B`. -/
theorem shortPath_of_damage {R B : SimpleGraph V} {C Z : Finset V} {s d : ℕ} {u v : V}
    (hex : Expands R s C) (hdeg : ∀ x ∈ C \ Z, B.degree x ≤ d) (hd : d + Z.card < s)
    (hu : u ∈ C \ Z) (hv : v ∈ C \ Z) :
    ∃ p : R.Walk u v, p.IsPath ∧ (s - (d + Z.card)) * p.length ≤ 3 * (C \ Z).card ∧
      (∀ x ∈ p.support, x ∈ C \ Z) ∧ Disjoint p.toSubgraph.edgeSet B.edgeSet := by
  classical
  let Q := C \ Z
  let H := residual R B Q
  let t := s - (d + Z.card)
  have hx : Expands H t Q := residual_expands hex hdeg hd.le
  have ht : 0 < t := Nat.sub_pos_of_lt hd
  have hreach := reaches hx ht hu hv
  obtain ⟨p, hsimple, hdist⟩ := hreach.exists_path_of_dist
  have hin := support_residual p hu
  have hlen : t * p.length ≤ 3 * Q.card := by
    by_cases h : u = v
    · simp [hdist, h]
    have hc : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, h⟩
    apply geodesic_bound p hdist hin
    intro x hxQ
    have hs := hx {x} (Finset.singleton_subset_iff.mpr hxQ) (by simpa using hc)
    have hh : t ≤ ((Q \ {x}).filter (H.Adj x)).card := by simpa [cut] using hs
    exact hh.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  have hHR : H ≤ R := fun _ _ h => h.1
  refine ⟨p.mapLe hHR, hsimple.mapLe hHR, ?_, ?_, ?_⟩
  · simpa only [Walk.length_mapLe] using hlen
  · simpa only [Walk.support_mapLe_eq_support] using hin
  · apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hxy := (Walk.adj_toSubgraph_mapLe hHR).mp (Subgraph.mem_edgeSet.mp he)
      exact (p.toSubgraph.adj_sub hxy).2.1

end Weighted184
