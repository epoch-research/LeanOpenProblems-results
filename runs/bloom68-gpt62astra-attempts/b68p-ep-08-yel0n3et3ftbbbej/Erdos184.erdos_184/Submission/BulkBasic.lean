import Submission.Packing

/-! Finite edge counts for the bulk packing. All vertex bounds are local to `W`. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

abbrev link (E : ES V) (x y : V) : Prop := s(x,y) ∈ E
abbrev verts (E : ES V) : Finset V := E.biUnion Sym2.toFinset
def inc (E : ES V) (x : V) := E.filter (fun e => x ∈ e)
def touch (S : Finset V) (E : ES V) := E.filter (fun e => ¬ Disjoint e.toFinset S)
def inner (S : Finset V) (E : ES V) := E.filter (fun e => e.toFinset ⊆ S)

def cuts (W : Finset V) (E : ES V) (X : Finset V) := ∑ v ∈ W \ X, (nb X E v).card

def Expands (W : Finset V) (E : ES V) (h : ℕ) : Prop :=
  ∀ X ⊆ W, h * min X.card (W \ X).card ≤ cuts W E X

/-- A robust hub: link two base-path ends through fresh, distinct internal hub vertices.
`P` consists of edges spent in previous rounds; large spent connector degrees are in `bad`. -/
def Joins (W : Finset V) (E : ES V) (U : Finset V) (d K : ℕ) : Prop :=
  ∀ (P : ES V) (bad avoid : Finset V) (B : ℕ),
    (∀ v ∈ W, v ∉ bad → (nb W (touch U P) v).card ≤ B) →
    bad.card + avoid.card + 2*B < K →
    ∀ x ∈ W \ (U ∪ bad), ∀ y ∈ W \ (U ∪ bad),
    ∃ I : List V, I.Nodup ∧ I ≠ [] ∧ I.length ≤ d ∧
      (∀ v ∈ I, v ∈ U ∧ v ∉ avoid) ∧ (x :: (I ++ [y])).IsChain (link (E \ P))

theorem inc_eq_image {W : Finset V} {E : ES V} (h : On W E) (x : V) :
    inc E x = (nb W E x).image (fun y => s(x,y)) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact mem_image.mpr ⟨y, (On.mem_nb_iff h).mpr he, rfl⟩
  · rintro he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(On.mem_nb_iff h).mp hy, Sym2.mem_mk_left ..⟩

theorem inc_card {W : Finset V} {E : ES V} (h : On W E) (x : V) :
    (inc E x).card = (nb W E x).card := by
  rw [inc_eq_image h, card_image_of_injective]
  intro y z he
  rcases Sym2.eq_iff.mp he with h | h
  · exact h.2
  · exact h.2.trans h.1

theorem touch_bound (X : Finset V) (E : ES V) (D : ℕ)
    (hd : ∀ x ∈ X, (inc E x).card ≤ D) : (touch X E).card ≤ X.card * D := by
  have hs : touch X E ⊆ X.biUnion (inc E) := by
    intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨x, hx', mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hx⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _x ∈ X, D := sum_le_sum hd
    _ = _ := by simp

theorem heavy_bound {W : Finset V} {E : ES V} (h : On W E) (B : ℕ) :
    (W.filter fun x => B < (nb W E x).card).card * B ≤ E.card * 2 := by
  let X := W.filter fun x => B < (nb W E x).card
  apply card_mul_le_card_mul (fun x e => x ∈ e)
  · intro x hx
    change B ≤ (inc E x).card
    exact (mem_filter.mp hx).2.le.trans_eq (inc_card h x).symm
  · intro e _
    have hs : X.filter (fun x => x ∈ e) ⊆ e.toFinset := fun x hx =>
      Sym2.mem_toFinset.mpr (mem_filter.mp hx).2
    exact (card_le_card hs).trans (by rw [Sym2.card_toFinset]; split <;> decide)

theorem touch_union (S : Finset V) (E F : ES V) : touch S (E ∪ F) = touch S E ∪ touch S F :=
  filter_union ..

theorem mem_verts {x : V} {E : ES V} : x ∈ verts E ↔ (inc E x).Nonempty := by
  simp [verts, inc, Finset.Nonempty]

theorem verts_cyclic {L : List V} : verts (cyclicEdges L) = L.toFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    rcases mem_cyclicEdges.mp he with ⟨a,b,hin,rfl⟩ | ⟨a,b,hl,hh,rfl⟩
    · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hxe) with rfl | rfl
      · exact List.mem_toFinset.mpr (hin.subset (by simp))
      · exact List.mem_toFinset.mpr (hin.subset (by simp))
    · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hxe) with rfl | rfl
      · exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? hl)
      · exact List.mem_toFinset.mpr (List.mem_of_mem_head? hh)
  · intro hx
    obtain ⟨l,t,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hx)
    cases t with
    | nil =>
      have hn : l ++ [x] ≠ [] := by simp
      let a := (l ++ [x]).head hn
      exact mem_biUnion.mpr ⟨s(x,a), mem_cyclicEdges.mpr (.inr ⟨x,a,by simp,
        List.head?_eq_some_head hn,rfl⟩), Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩
    | cons y t =>
      exact mem_biUnion.mpr ⟨s(x,y), mem_cyclicEdges.mpr (.inl ⟨x,y,⟨l,t,by simp⟩,rfl⟩),
        Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩

theorem inc_cycle_le_two [Fintype V] {W : Finset V} {E : ES V} (h : On W E) (hc : Cyc E)
    (x : V) : (inc E x).card ≤ 2 := by
  by_cases hn : (inc E x).Nonempty
  · obtain ⟨u,p,hp,rfl⟩ := hc
    have hx := mem_verts.mpr hn
    obtain ⟨e, he, hv⟩ := mem_biUnion.mp hx
    have hxp : x ∈ p.support := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mpr
      ⟨e, List.mem_toFinset.mp he, Sym2.mem_toFinset.mp hv⟩
    have hs : (nb W p.edges.toFinset x : Set V) ⊆ p.toSubgraph.neighborSet x := by
      intro y hy
      have he := List.mem_toFinset.mp (mem_nb.mp hy).2
      exact p.mem_edges_toSubgraph.mpr he
    rw [inc_card h, ← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hs).trans_eq (hp.ncard_neighborSet_toSubgraph_eq_two hxp)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem touch_cycle_bound [Fintype V] {W : Finset V} {E : ES V} (h : On W E) (hc : Cyc E)
    (U : Finset V) : (touch U E).card ≤ (verts E ∩ U).card * 2 := by
  have hsub : touch U E ⊆ touch (verts E ∩ U) E := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    obtain ⟨z,hze,hz⟩ := not_disjoint_iff.mp hd
    exact mem_filter.mpr ⟨he, not_disjoint_iff.mpr ⟨z,hze, mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨e,he,hze⟩,hz⟩⟩⟩
  exact (card_le_card hsub).trans (touch_bound _ _ _ fun x _ => inc_cycle_le_two h hc x)

end EG.Bulk
