import Submission.CompressDefs

/-! Disjoint owners in overlapping banks, and absorption of internal edges and heavy stars. -/

namespace Erdos184.Local
open Finset
open scoped Classical

variable {V I : Type*}

private theorem adj_flip {R : Edges V} {a b : V} (h : s(a,b) ∈ R) : s(b,a) ∈ R :=
  Sym2.eq_swap (a := a) (b := b) ▸ h

theorem pair_neighbors_mono {R R' : Edges V} {A B : Finset V} (hR : R ⊆ R') (hA : A ⊆ B)
    (x : V) : neighbors R A x ⊆ neighbors R' B x := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hA hy, hR he⟩

theorem pair_cut_flip (R : Edges V) (A B : Finset V) : cut R A B = cut R B A := by
  classical
  simp only [cut, neighbors, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [Sym2.eq_swap (a := a) (b := b)]

variable [Fintype V] [Fintype I]

theorem pair_handshake (R : Edges V) (h : Loopless R) :
    ∑ x, (neighbors R univ x).card = 2 * R.card := by
  classical
  let G : SimpleGraph V := ⟨fun a b => s(a,b) ∈ R, ⟨fun _ _ => adj_flip⟩, ⟨h⟩⟩
  have hn (x : V) : neighbors R univ x = G.neighborFinset x := by
    ext y
    simp [neighbors, G.mem_neighborFinset, G]
  have he : G.edgeFinset = R := by
    ext e
    induction e using Sym2.inductionOn with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  simpa only [hn, SimpleGraph.card_neighborFinset_eq_degree, he] using
    (show ∑ x, (neighbors R univ x).card = 2 * G.edgeFinset.card by
      simpa only [hn, SimpleGraph.card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges)

/-- A single owner for each low-degree vertex in the bank union. The number of omitted
vertices has the handshake bound, even if some vertices lie in many original cores. -/
structure OwnerData (R : Edges V) (S : I → Finset V) (D : ℕ) where
  W : I → Finset V
  sub : ∀ i, W i ⊆ S i
  disj : Pairwise (fun i j => Disjoint (W i) (W j))
  degree : ∀ i x, x ∈ W i → (neighbors R univ x).card ≤ D
  cover : univ.biUnion W = (univ.biUnion S).filter (fun x => (neighbors R univ x).card ≤ D)
  lost : ((univ.biUnion S).card - (univ.biUnion W).card) * D ≤ 2 * R.card

noncomputable def chooseOwners (R : Edges V) (S : I → Finset V) (D : ℕ) (h : Loopless R) :
    OwnerData R S D := by
  classical
  let A := univ.biUnion S
  let G := A.filter (fun x => (neighbors R univ x).card ≤ D)
  have index (x : V) (hx : x ∈ G) : ∃ i, x ∈ S i := by
    simpa [A] using (mem_filter.mp hx).1
  let W (i : I) := G.filter (fun x => ∃ hx : x ∈ G, (index x hx).choose = i)
  have cover : univ.biUnion W = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).1
    · intro hx
      exact mem_biUnion.mpr ⟨_, mem_univ _, mem_filter.mpr ⟨hx, hx, rfl⟩⟩
  refine ⟨W, ?_, ?_, ?_, cover, ?_⟩
  · intro i x hx
    obtain ⟨_, hg, rfl⟩ := mem_filter.mp hx
    exact (index x hg).choose_spec
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨_, _, rfl⟩ := mem_filter.mp hi
    obtain ⟨_, _, rfl⟩ := mem_filter.mp hj
    exact hij rfl
  · intro i x hx
    exact (mem_filter.mp (mem_filter.mp hx).1).2
  · change (A.card - (univ.biUnion W).card) * D ≤ _
    rw [cover, ← card_sdiff_of_subset (show G ⊆ A from filter_subset _ _)]
    calc
      _ = ∑ _x ∈ A \ G, D := by simp
      _ ≤ ∑ x ∈ A \ G, (neighbors R univ x).card := by
        apply sum_le_sum
        intro x hx
        have ⟨ha, hg⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun hd => hg (mem_filter.mpr ⟨ha, hd⟩)
      _ ≤ ∑ x, (neighbors R univ x).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := pair_handshake R h

/-- `added i` contains exactly the internal owner edges and the heavy stars of bank `i`.
It uses weak edges alone. Thus the star guarantee survives any deletions from the old cores. -/
structure StarData (R : Edges V) (U : Finset V) (S W : I → Finset V) (D H : ℕ) where
  centers : I → Finset V
  added : I → Edges V
  R2 : Edges V
  center_iff : ∀ i z, z ∈ centers i ↔ z ∈ U ∧ H ≤ (neighbors R (W i) z).card
  centers_sub : ∀ i, centers i ⊆ U
  centers_unowned : ∀ i j, Disjoint (centers i) (W j)
  centers_bound : ∀ i, H * (centers i).card ≤ D * (W i).card
  added_iff : ∀ i e, e ∈ added i ↔ e ∈ R ∧ ∃ x ∈ W i, ∃ y ∈ W i ∪ centers i, e = s(x,y)
  added_supported : ∀ i, Supported (added i) (S i ∪ centers i)
  star_degree : ∀ i z, z ∈ centers i → H ≤ (neighbors (added i) (W i) z).card
  added_disj : Pairwise (fun i j => Disjoint (added i) (added j))
  residue_disj : Disjoint R2 (univ.biUnion added)
  partition : R2 ∪ univ.biUnion added = R
  sub : R2 ⊆ R
  no_internal : ∀ i, ∀ x ∈ W i, ∀ y ∈ W i, s(x,y) ∉ R2
  thin : ∀ i z, (neighbors R2 (W i) z).card < H
  degree : ∀ i x, x ∈ W i → (neighbors R2 univ x).card ≤ D

noncomputable def absorbStars {R : Edges V} {U : Finset V} {S : I → Finset V} {D H : ℕ}
    (o : OwnerData R S D) (hs : Supported R U) (hDH : D < H) : StarData R U S o.W D H := by
  classical
  let C (i : I) := U.filter (fun z => H ≤ (neighbors R (o.W i) z).card)
  let A (i : I) := R.filter (fun e => ∃ x ∈ o.W i, ∃ y ∈ o.W i ∪ C i, e = s(x,y))
  let J := univ.biUnion A
  have addSub (i : I) : A i ⊆ R := filter_subset _ _
  have jSub : J ⊆ R := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact addSub _ hi
  have inc (i : I) {x y : V} (hx : x ∈ o.W i) (hy : y ∈ o.W i ∪ C i) (hxy : s(x,y) ∈ R) :
      s(x,y) ∈ A i := mem_filter.mpr ⟨hxy, x, hx, y, hy, rfl⟩
  have inJ {i : I} {e : Sym2 V} (he : e ∈ A i) : e ∈ J := mem_biUnion.mpr ⟨i, mem_univ _, he⟩
  have small {i : I} {z : V} (hz : z ∈ o.W i) (Y : Finset V) : (neighbors R Y z).card ≤ D :=
    (card_le_card (pair_neighbors_mono (Subset.rfl) (subset_univ Y) z)).trans (o.degree _ _ hz)
  have unowned (i j : I) : Disjoint (C i) (o.W j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (not_le_of_gt hDH) ((mem_filter.mp hx).2.trans (small hy _))
  have bound (i : I) : H * (C i).card ≤ D * (o.W i).card := calc
    H * (C i).card = ∑ _z ∈ C i, H := by simp [mul_comm]
    _ ≤ cut R (C i) (o.W i) := sum_le_sum (fun z hz => (mem_filter.mp hz).2)
    _ = cut R (o.W i) (C i) := pair_cut_flip ..
    _ ≤ ∑ _z ∈ o.W i, D := sum_le_sum (fun z hz => small hz _)
    _ = _ := by simp [mul_comm]
  have resSub : R \ J ⊆ R := sdiff_subset
  refine ⟨C, A, R \ J, fun _ _ => mem_filter, fun i => filter_subset _ _, unowned, bound, fun _ _ => mem_filter,
    ?_, ?_, ?_, disjoint_left.mpr (fun _ he => (mem_sdiff.mp he).2), ?_, resSub, ?_, ?_, ?_⟩
  · intro i x y he
    obtain ⟨_, a, ha, b, hb, heq⟩ := mem_filter.mp he
    have ha' : a ∈ S i ∪ C i := mem_union_left _ (o.sub i ha)
    have hb' : b ∈ S i ∪ C i := union_subset_union_left (o.sub i) hb
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ha',hb'⟩
    · exact ⟨hb',ha'⟩
  · intro i z hz
    apply (mem_filter.mp hz).2.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, adj_flip (inc _ hx (mem_union_right _ hz) (adj_flip he))⟩
  · intro i j hij
    refine disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_filter.mp hi
    obtain ⟨_, a, ha, b, hb, heq⟩ := mem_filter.mp hj
    have ds := disjoint_left.mp (o.disj hij)
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ds hx ha
    · rcases mem_union.mp hy with h | h
      · exact ds h ha
      · exact disjoint_left.mp (unowned _ _) h ha
  · rw [union_comm]; exact union_sdiff_of_subset jSub
  · intro i x hx y hy hxy
    exact (mem_sdiff.mp hxy).2 (inJ (inc _ hx (mem_union_left _ hy) (resSub hxy)))
  · intro i z
    by_contra! hn
    have hp : 0 < (neighbors (R \ J) (o.W i) z).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    obtain ⟨hw,he⟩ := mem_filter.mp hx
    have he' := resSub he
    have hz : z ∈ C i := mem_filter.mpr ⟨(hs _ _ he').1,
      hn.trans (card_le_card (pair_neighbors_mono resSub (Subset.rfl) _))⟩
    exact (mem_sdiff.mp he).2 (inJ (adj_flip (inc _ hw (mem_union_right _ hz) (adj_flip he'))))
  · intro i x hx
    exact (card_le_card (pair_neighbors_mono resSub (Subset.rfl) x)).trans (o.degree _ _ hx)

end Erdos184.Local
