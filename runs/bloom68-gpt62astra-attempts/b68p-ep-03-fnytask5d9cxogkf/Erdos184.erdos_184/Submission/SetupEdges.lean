import Submission.SetupAmbient

/-! Ownership and projection of nonreserved edges. An edge within a single band may
have both orientations as owner witnesses, but its projection is a single compact
edge. A far sparse edge has only the orientation from the strictly lower band. -/
namespace EG.Bands.SetupConstruction
open Finset OrderTools

variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ}

def ownedArcs (R : Ed V) (W : Fin m → Finset V) (i : Fin m) : Finset (V × V) :=
  univ.filter (fun p => p.1 ∈ W i ∧ (∃ j, i ≤ j ∧ p.2 ∈ W j) ∧ s(p.1,p.2) ∈ R)

def primary (R : Ed V) (W : Fin m → Finset V) (i : Fin m) := arcEdges (ownedArcs R W i)

def compact (R : Ed V) (W : Fin m → Finset V) (i : Fin m) :=
  inside (primary R W i) (ambient R W i)

def sparse (R : Ed V) (W : Fin m → Finset V) (i : Fin m) :=
  (ownedArcs R W i).filter (fun p => p.2 ∉ ambient R W i)

private theorem mem_owned {R : Ed V} {W : Fin m → Finset V} {i : Fin m} {p : V × V} :
    p ∈ ownedArcs R W i ↔ p.1 ∈ W i ∧ (∃ j, i ≤ j ∧ p.2 ∈ W j) ∧ s(p.1,p.2) ∈ R := by
  simp [ownedArcs]

omit [Fintype V] in
private theorem mem_project {T : Finset (V × V)} {u z : V} :
    s(u,z) ∈ arcEdges T ↔ (u,z) ∈ T ∨ (z,u) ∈ T := by
  constructor
  · intro he
    obtain ⟨⟨a,b⟩, h, heq⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact mem_image.mpr ⟨(u,z), h, rfl⟩
    · exact mem_image.mpr ⟨(z,u), h, Sym2.eq_swap⟩

theorem primary_sub (R : Ed V) (W : Fin m → Finset V) (i : Fin m) : primary R W i ⊆ R := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  exact (mem_owned.mp hp).2.2

private theorem primary_hits (R : Ed V) (W : Fin m → Finset V) (i : Fin m) :
    Port.Hits (primary R W i) (W i) := by
  intro a b h
  rcases mem_project.mp h with h | h
  · exact .inl (mem_owned.mp h).1
  · exact .inr (mem_owned.mp h).1

theorem disjoint_primary (R : Ed V) {W : Fin m → Finset V}
    (hW : Pairwise fun i j => Disjoint (W i) (W j)) :
    Pairwise fun i j => Disjoint (primary R W i) (primary R W j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hi
  obtain ⟨ha, ⟨k, hik, hb⟩, _⟩ := mem_owned.mp hab
  rcases mem_project.mp hj with hj | hj
  · exact hij (unique_band hW ha (mem_owned.mp hj).1)
  · obtain ⟨hbj, ⟨l, hjl, hal⟩, _⟩ := mem_owned.mp hj
    exact hij (le_antisymm (unique_band hW hb hbj ▸ hik) (unique_band hW hal ha ▸ hjl))

theorem parts_eq (R : Ed V) (W : Fin m → Finset V) (i : Fin m) :
    compact R W i ∪ arcEdges (sparse R W i) = primary R W i := by
  apply Finset.Subset.antisymm
  · apply union_subset (filter_subset ..)
    intro e hf
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩
  · intro e he
    obtain ⟨⟨u,z⟩, h, rfl⟩ := mem_image.mp he
    by_cases hz : z ∈ ambient R W i
    · exact mem_union_left _ (mem_inside.mpr ⟨he, own_subset R W i (mem_owned.mp h).1, hz⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(u,z), mem_filter.mpr ⟨h,hz⟩, rfl⟩)

theorem disjoint_parts (R : Ed V) (W : Fin m → Finset V) (i : Fin m) :
    Disjoint (compact R W i) (arcEdges (sparse R W i)) := by
  apply Finset.disjoint_left.mpr
  intro e hc hf
  obtain ⟨⟨u,z⟩, hp, rfl⟩ := mem_image.mp hf
  exact (mem_filter.mp hp).2 (mem_inside.mp hc).2.2

theorem compact_hits (R : Ed V) (W : Fin m → Finset V) (i : Fin m) :
    Port.Hits (compact R W i) (W i) :=
  fun a b he => primary_hits R W i a b (mem_inside.mp he).1

/-- Charge each edge to one endpoint in `S`, counting all its original neighbours
as an upper bound. The endpoint need not be unique. -/
private theorem hit_card {G F : Ed V} {S : Finset V} {k : ℕ} (hf : F ⊆ G)
    (hh : Port.Hits F S) (hd : ∀ v ∈ S, (nbr G v).card ≤ k) : F.card ≤ S.card * k := by
  have sub : F ⊆ Port.fanPool S (nbr G) := by
    intro e he
    induction e using Sym2.ind with | h u z =>
      rcases hh u z he with hu | hz
      · exact mem_biUnion.mpr ⟨u, hu, mem_image.mpr ⟨z, mem_nbr.mpr (hf he), rfl⟩⟩
      · exact mem_biUnion.mpr ⟨z, hz, mem_image.mpr ⟨u, mem_nbr.mpr (Sym2.eq_swap ▸ hf he), Sym2.eq_swap⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul S _ k (fun v hv => card_image_le.trans (hd v hv)))

theorem compact_size {R : Ed V} {W : Fin m → Finset V} (i : Fin m)
    (hd : ∀ u ∈ W i, (nbr R u).card ≤ K i) : (compact R W i).card ≤ (ambient R W i).card * K i :=
  (hit_card ((filter_subset ..).trans (primary_sub R W i)) (compact_hits R W i) hd).trans
    (Nat.mul_le_mul_right _ (card_le_card (own_subset R W i)))

theorem sparse_info {R : Ed V} {W : Fin m → Finset V} {i : Fin m} {p : V × V} (hp : p ∈ sparse R W i) :
    p.1 ∈ W i ∧ (∃ j : Fin m, (i:ℕ)+7 ≤ j ∧ p.2 ∈ W j) ∧ (incoming R W i p.2).card < K i := by
  obtain ⟨harc, hout⟩ := mem_filter.mp hp
  obtain ⟨ht, ⟨j, hij, hj⟩, _⟩ := mem_owned.mp harc
  have hf : (i:ℕ)+7 ≤ j := by
    by_contra! hl
    exact hout (mem_union_left _ (mem_near.mpr ⟨j,hij,hl,hj⟩))
  refine ⟨ht, ⟨j,hf,hj⟩, ?_⟩
  by_contra! hd
  exact hout (mem_union_right _ (mem_filter.mpr ⟨mem_far_bands.mpr ⟨j,hf,hj⟩, hd⟩))

theorem sparse_out {R : Ed V} {W : Fin m → Finset V} (i : Fin m) (v : V)
    (hd : ∀ u ∈ W i, (nbr R u).card ≤ K i) :
    ((sparse R W i).filter (fun e => e.1 = v)).card ≤ K i := by
  rcases ((sparse R W i).filter (fun e => e.1 = v)).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  obtain ⟨hsp,hv⟩ := mem_filter.mp hp
  apply le_trans _ (hd v (hv ▸ (sparse_info hsp).1))
  apply card_le_card_of_injOn Prod.snd
  · intro q hq
    obtain ⟨hq', hv'⟩ := mem_filter.mp hq
    exact mem_nbr.mpr (hv' ▸ (mem_owned.mp (mem_filter.mp hq').1).2.2)
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

theorem sparse_in (R : Ed V) (W : Fin m → Finset V) (i : Fin m) (v : V) :
    ((sparse R W i).filter (fun e => e.2 = v)).card ≤ K i := by
  rcases ((sparse R W i).filter (fun e => e.2 = v)).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  obtain ⟨hsp,hv⟩ := mem_filter.mp hp
  have hcap : (incoming R W i v).card < K i := hv ▸ (sparse_info hsp).2.2
  apply le_trans _ hcap.le
  apply card_le_card_of_injOn Prod.fst
  · intro q hq
    obtain ⟨hq', hv'⟩ := mem_filter.mp hq
    obtain ⟨hw, _, he⟩ := mem_owned.mp (mem_filter.mp hq').1
    exact mem_filter.mpr ⟨hw,hv' ▸ he⟩
  · intro a ha b hb he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

private theorem both_covered {R : Ed V} {W : Fin m → Finset V} {i j : Fin m} {u z : V}
    (he : s(u,z) ∈ R) (hu : u ∈ W i) (hz : z ∈ W j) : s(u,z) ∈ univ.biUnion (primary R W) := by
  rcases le_total i j with h | h
  · exact mem_biUnion.mpr ⟨i, mem_univ _, mem_project.mpr (.inl (mem_owned.mpr ⟨hu,⟨j,h,hz⟩,he⟩))⟩
  · exact mem_biUnion.mpr ⟨j, mem_univ _, mem_project.mpr (.inr (mem_owned.mpr ⟨hz,⟨i,h,hu⟩,Sym2.eq_swap ▸ he⟩))⟩

/-- Any remaining edge avoids the pool but was not owned, so at least one endpoint
is off all the bands. Only those off-band degrees are needed in the estimate. -/
theorem other_bound (E P : Ed V) (W : Fin m → Finset V) {b : ℕ}
    (hd : ∀ v, (∀ i, v ∉ W i) → (nbr E v).card ≤ b) :
    (E \ (univ.biUnion (fun i => compact (E\P) W i ∪ arcEdges (sparse (E\P) W i)) ∪ P)).card ≤
      b * Fintype.card V := by
  classical
  simp only [parts_eq]
  let S := univ.filter (fun v => ∀ i, v ∉ W i)
  apply le_trans _ (show S.card * b ≤ b * Fintype.card V by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left b S.card_le_univ)
  apply hit_card (G := E) sdiff_subset ?_ (fun v hv => hd v (mem_filter.mp hv).2)
  intro u z he
  obtain ⟨hE,hout⟩ := mem_sdiff.mp he
  by_cases hu : ∃ i, u ∈ W i
  · obtain ⟨i,hi⟩ := hu
    by_cases hz : ∃ j, z ∈ W j
    · obtain ⟨j,hj⟩ := hz
      have hR : s(u,z) ∈ E\P := mem_sdiff.mpr ⟨hE,fun h => hout (mem_union_right _ h)⟩
      exact (hout (mem_union_left _ (both_covered hR hi hj))).elim
    · exact .inr (mem_filter.mpr ⟨mem_univ _, fun j hj => hz ⟨j,hj⟩⟩)
  · exact .inl (mem_filter.mpr ⟨mem_univ _, fun i hi => hu ⟨i,hi⟩⟩)

end EG.Bands.SetupConstruction
