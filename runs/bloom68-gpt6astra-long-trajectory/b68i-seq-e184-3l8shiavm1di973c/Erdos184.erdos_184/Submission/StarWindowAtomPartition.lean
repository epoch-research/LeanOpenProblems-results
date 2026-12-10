import Submission.StarWindowAtomReservations

/-!
# Exact construction of the original-star partition

First reserve the selected--selected atoms. Every remaining spoke is paired
at its selected center; ambient evenness, not core parity, is used here.
The three-class pairing has at most one mixed atom at each center. All walks
have length two or three, and all ownership is on ORIGINAL `Sym2 V` edges.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S : Finset V}
variable {useCross : V → V → Bool} {row : V → Bool → Finset V}

/-- An undirected spoke has an unambiguous selected origin. -/
lemma spoke_eq_iff {v w x y : V} (hv : v ∈ S) (hw : w ∈ S)
    (hx : x ∉ S) (hy : y ∉ S) : s(v, x) = s(w, y) ↔ v = w ∧ x = y := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h
    · exact (hy (h.1 ▸ hv)).elim
  · rintro ⟨rfl, rfl⟩; rfl

/-- Selected--selected edges can never coincide with reserved or residual spokes. -/
lemma middle_ne_spoke {v w z x : V} (hv : v ∈ S) (hw : w ∈ S) (hx : x ∉ S) :
    s(v, w) ≠ s(z, x) := by
  intro h
  rcases Sym2.eq_iff.mp h with h | h
  · exact hx (h.2 ▸ hw)
  · exact hx (h.1 ▸ hv)

/-- A fixed finite ordering is only used to name each undirected original edge once. -/
def orientedDemands (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (demands G S).filter fun d => Fintype.equivFin V d.1 < Fintype.equivFin V d.2

lemma oriented_mem {d : V × V} (hd : d ∈ orientedDemands G S) :
    d.1 ∈ S ∧ d.2 ∈ S ∧ G.Adj d.1 d.2 :=
  (mem_demands G S d).mp (Finset.mem_filter.mp hd).1

lemma oriented_covers {v w : V} (hv : v ∈ S) (hw : w ∈ S) (ha : G.Adj v w) :
    (v, w) ∈ orientedDemands G S ∨ (w, v) ∈ orientedDemands G S := by
  have hn : Fintype.equivFin V v ≠ Fintype.equivFin V w :=
    (Fintype.equivFin V).injective.ne ha.ne
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨(mem_demands G S _).mpr ⟨hv, hw, ha⟩, h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨(mem_demands G S _).mpr ⟨hw, hv, ha.symm⟩, h⟩)

lemma oriented_unique {d e : V × V} (hd : d ∈ orientedDemands G S)
    (he : e ∈ orientedDemands G S) (h : s(d.1, d.2) = s(e.1, e.2)) : d = e := by
  rcases Sym2.eq_iff.mp h with h | h
  · exact Prod.ext h.1 h.2
  · have hd' := (Finset.mem_filter.mp hd).2
    have he' := (Finset.mem_filter.mp he).2
    rw [h.1, h.2] at hd'
    exact (lt_asymm hd' he').elim

namespace Reservations
variable (R : Reservations G S useCross row)

/-- The nonselected spokes actually reserved at a selected center. -/
def reserved (v : V) : Finset V := (selectedNeighbors G S v).image (R.port v)

lemma reserved_subset {v : V} (hv : v ∈ S) : R.reserved v ⊆ G.neighborFinset v \ S := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (R.adjacent v hv w hw),
    R.unselected v hv w hw⟩

lemma reserved_card {v : V} (hv : v ∈ S) : (R.reserved v).card = (selectedNeighbors G S v).card :=
  Finset.card_image_of_injOn (R.injective v hv)

/-- Remaining ORIGINAL nonselected spokes; selected edges are not forgotten. -/
def residual (v : V) : Finset V := (G.neighborFinset v \ S) \ R.reserved v

@[simp] lemma mem_residual (v x : V) : x ∈ R.residual v ↔
    G.Adj v x ∧ x ∉ S ∧ x ∉ R.reserved v := by
  simp [residual, and_assoc]

lemma residual_card {v : V} (hv : v ∈ S) :
    (R.residual v).card + 2 * (selectedNeighbors G S v).card = G.degree v := by
  have hr := Finset.card_sdiff_add_card_eq_card (R.reserved_subset hv)
  have hn := Finset.card_sdiff_add_card_inter (G.neighborFinset v) S
  rw [R.reserved_card hv] at hr
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hn
  change (R.residual v).card + (selectedNeighbors G S v).card = _ at hr
  change _ + (selectedNeighbors G S v).card = _ at hn
  omega

lemma residual_even (he : PhysicalGraph.EvenGraph G) {v : V} (hv : v ∈ S) :
    Even (R.residual v).card := by
  have hc := R.residual_card hv
  have hp := Nat.even_iff.mp (he v)
  rw [Nat.even_iff]
  omega

/-- The exact length-three original atom of a selected--selected edge. -/
def longAtom (d : V × V) : Shape V := .two (R.port d.1 d.2) d.1 d.2 (R.port d.2 d.1)

def longAtoms : Finset (Shape V) := (orientedDemands G S).image R.longAtom

lemma long_valid {d : V × V} (hd : d ∈ orientedDemands G S) :
    (R.longAtom d).Valid G S := by
  obtain ⟨hv, hw, ha⟩ := oriented_mem hd
  have hw' := (mem_selectedNeighbors G S d.1 d.2).mpr ⟨ha, hw⟩
  have hv' := (mem_selectedNeighbors G S d.2 d.1).mpr ⟨ha.symm, hv⟩
  exact ⟨(R.adjacent _ hv _ hw').symm, ha, R.adjacent _ hw _ hv',
    R.unselected _ hv _ hw', hv, hw, R.unselected _ hw _ hv', R.opposite _ hv _ hw'⟩

lemma mem_long_edges (d : V × V) (e : Sym2 V) : e ∈ (R.longAtom d).edges ↔
    e = s(d.1, R.port d.1 d.2) ∨ e = s(d.1, d.2) ∨ e = s(d.2, R.port d.2 d.1) := by
  simp [longAtom, Shape.edges, Shape.edgeList, Sym2.eq_swap]

/-- A selected--nonselected edge in a long atom is one of its two reservations. -/
lemma spoke_mem_long {d : V × V} (hd : d ∈ orientedDemands G S)
    {v x : V} (hv : v ∈ S) (hx : x ∉ S) :
    s(v, x) ∈ (R.longAtom d).edges ↔
      (v = d.1 ∧ x = R.port d.1 d.2) ∨ (v = d.2 ∧ x = R.port d.2 d.1) := by
  obtain ⟨hvD, hwD, ha⟩ := oriented_mem hd
  have hxD := R.unselected d.1 hvD d.2 ((mem_selectedNeighbors G S _ _).mpr ⟨ha, hwD⟩)
  have hyD := R.unselected d.2 hwD d.1 ((mem_selectedNeighbors G S _ _).mpr ⟨ha.symm, hvD⟩)
  rw [R.mem_long_edges]
  rw [spoke_eq_iff hv hvD hx hxD, spoke_eq_iff hv hwD hx hyD]
  have hn : s(v, x) ≠ s(d.1, d.2) := Ne.symm (middle_ne_spoke hvD hwD hx)
  simp [hn]

lemma middle_mem_long {d : V × V} (hd : d ∈ orientedDemands G S)
    {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    s(v, w) ∈ (R.longAtom d).edges ↔ s(v, w) = s(d.1, d.2) := by
  obtain ⟨hvD, hwD, ha⟩ := oriented_mem hd
  have hxD := R.unselected d.1 hvD d.2 ((mem_selectedNeighbors G S _ _).mpr ⟨ha, hwD⟩)
  have hyD := R.unselected d.2 hwD d.1 ((mem_selectedNeighbors G S _ _).mpr ⟨ha.symm, hvD⟩)
  rw [R.mem_long_edges]
  simp [middle_ne_spoke hv hw hxD, middle_ne_spoke hv hw hyD]

lemma long_disjoint : (↑R.longAtoms : Set (Shape V)).PairwiseDisjoint Shape.edges := by
  intro a ha b hb hab
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hv, hw, ha⟩ := oriented_mem hd
  obtain ⟨hz, ht, hb⟩ := oriented_mem he
  have hdw := (mem_selectedNeighbors G S _ _).mpr ⟨ha, hw⟩
  have hdv := (mem_selectedNeighbors G S _ _).mpr ⟨ha.symm, hv⟩
  have hew := (mem_selectedNeighbors G S _ _).mpr ⟨hb, ht⟩
  have hev := (mem_selectedNeighbors G S _ _).mpr ⟨hb.symm, hz⟩
  apply Finset.disjoint_left.mpr
  intro q hqd hqe
  have aux {v w : V} (hvS : v ∈ S) (hwS : w ∈ S) (hvw : G.Adj v w)
      (hown : s(v, w) = s(d.1, d.2))
      (hport : s(v, R.port v w) ∈ (R.longAtom e).edges) : False := by
    have hn := R.unselected v hvS w ((mem_selectedNeighbors G S _ _).mpr ⟨hvw, hwS⟩)
    rcases (R.spoke_mem_long he hvS hn).mp hport with ⟨hve, hpe⟩ | ⟨hve, hpe⟩
    · have hwE : w = e.2 := R.injective e.1 hz (hve ▸ (mem_selectedNeighbors G S _ _).mpr ⟨hvw, hwS⟩)
        hew (by simpa only [hve] using hpe)
      have hmid : s(d.1, d.2) = s(e.1, e.2) := by rw [← hown, hve, hwE]
      exact hab (congrArg R.longAtom (oriented_unique hd he hmid))
    · have hwE : w = e.1 := R.injective e.2 ht (hve ▸ (mem_selectedNeighbors G S _ _).mpr ⟨hvw, hwS⟩)
        hev (by simpa only [hve] using hpe)
      have hmid : s(d.1, d.2) = s(e.1, e.2) := by rw [← hown, hve, hwE]; exact Sym2.eq_swap
      exact hab (congrArg R.longAtom (oriented_unique hd he hmid))
  rcases (R.mem_long_edges d q).mp hqd with rfl | rfl | rfl
  · exact aux hv hw ha rfl hqe
  · exact hab (congrArg R.longAtom (oriented_unique hd he ((R.middle_mem_long he hv hw).mp hqe)))
  · exact aux hw hv ha.symm Sym2.eq_swap hqe

/-- The literal pair tables for all selected centers. -/
abbrev ResidualPairings := ∀ v : S, Pairing (R.residual v.val)

variable (P : R.ResidualPairings)

def shortAtoms : Finset (Shape V) := Finset.univ.biUnion fun v : S =>
  (P v).pairs.image fun p => Shape.one p.1 v.val p.2

lemma mem_shortAtoms (a : Shape V) : a ∈ R.shortAtoms P ↔
    ∃ v : S, ∃ p ∈ (P v).pairs, Shape.one p.1 v.val p.2 = a := by
  simp [shortAtoms]

lemma short_valid {v : S} {p : V × V} (hp : p ∈ (P v).pairs) :
    (Shape.one p.1 v.val p.2).Valid G S := by
  have hx := (R.mem_residual v p.1).mp ((P v).pair_subset hp (by simp [pairLabels]))
  have hy := (R.mem_residual v p.2).mp ((P v).pair_subset hp (by simp [pairLabels]))
  exact ⟨hx.1.symm, hy.1, hx.2.1, v.property, hy.2.1, (P v).distinct p hp⟩

lemma spoke_mem_short {v : S} {p : V × V} (hp : p ∈ (P v).pairs)
    {w x : V} (hw : w ∈ S) (hx : x ∉ S) :
    s(w, x) ∈ (Shape.one p.1 v.val p.2).edges ↔ w = v.val ∧ x ∈ pairLabels p := by
  have hvalid := R.short_valid P hp
  change G.Adj p.1 v.val ∧ G.Adj v.val p.2 ∧ p.1 ∉ S ∧ v.val ∈ S ∧ p.2 ∉ S ∧ p.1 ≠ p.2 at hvalid
  simp only [Shape.edges, Shape.edgeList, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  rw [show s(p.1, v.val) = s(v.val, p.1) from Sym2.eq_swap]
  rw [spoke_eq_iff hw v.property hx hvalid.2.2.1,
    spoke_eq_iff hw v.property hx hvalid.2.2.2.2.1]
  simp only [pairLabels, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma short_disjoint : (↑(R.shortAtoms P) : Set (Shape V)).PairwiseDisjoint Shape.edges := by
  intro a ha b hb hab
  obtain ⟨v, p, hp, rfl⟩ := (R.mem_shortAtoms P a).mp ha
  obtain ⟨w, q, hq, rfl⟩ := (R.mem_shortAtoms P b).mp hb
  apply Finset.disjoint_left.mpr
  intro e he he'
  have aux {x : V} (hx : x ∈ pairLabels p)
      (heq : s(v.val, x) ∈ (Shape.one q.1 w.val q.2).edges) : False := by
    have hxR := (R.mem_residual v x).mp ((P v).pair_subset hp hx)
    obtain ⟨hvw, hxq⟩ := (R.spoke_mem_short P hq v.property hxR.2.1).mp heq
    have hvs : v = w := Subtype.ext hvw
    subst w
    by_cases hpq : p = q
    · exact hab (hpq ▸ rfl)
    · exact Finset.disjoint_left.mp ((P v).disjoint hp hq hpq) hx hxq
  simp only [Shape.edges, Shape.edgeList, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact aux (x := p.1) (by simp [pairLabels]) (by simpa only [Sym2.eq_swap] using he')
  · exact aux (by simp [pairLabels]) he'

lemma residual_spoke_not_long {v x : V} (hv : v ∈ S) (hx : x ∈ R.residual v)
    {d : V × V} (hd : d ∈ orientedDemands G S) :
    s(v, x) ∉ (R.longAtom d).edges := by
  have hx' := (R.mem_residual v x).mp hx
  intro he
  obtain ⟨hvD, hwD, ha⟩ := oriented_mem hd
  rcases (R.spoke_mem_long hd hv hx'.2.1).mp he with ⟨hvd, hxp⟩ | ⟨hvd, hxp⟩
  · apply hx'.2.2
    rw [hvd, hxp]
    exact Finset.mem_image.mpr ⟨d.2, (mem_selectedNeighbors G S _ _).mpr ⟨ha, hwD⟩, rfl⟩
  · apply hx'.2.2
    rw [hvd, hxp]
    exact Finset.mem_image.mpr ⟨d.1, (mem_selectedNeighbors G S _ _).mpr ⟨ha.symm, hvD⟩, rfl⟩

lemma short_long_disjoint {a b : Shape V} (ha : a ∈ R.shortAtoms P) (hb : b ∈ R.longAtoms) :
    Disjoint a.edges b.edges := by
  obtain ⟨v, p, hp, rfl⟩ := (R.mem_shortAtoms P a).mp ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
  apply Finset.disjoint_left.mpr
  intro e he he'
  simp only [Shape.edges, Shape.edgeList, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact R.residual_spoke_not_long (x := p.1) v.property ((P v).pair_subset hp (by simp [pairLabels])) hd
      (by simpa only [Sym2.eq_swap] using he')
  · exact R.residual_spoke_not_long v.property ((P v).pair_subset hp (by simp [pairLabels])) hd he'

lemma covered_at_selected (hP : ∀ v, (P v).rest = ∅) {v x : V}
    (hv : v ∈ S) (ha : G.Adj v x) :
    ∃ a ∈ R.longAtoms ∪ R.shortAtoms P, s(v, x) ∈ a.edges := by
  by_cases hx : x ∈ S
  · rcases oriented_covers hv hx ha with h | h
    · refine ⟨R.longAtom (v, x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩), ?_⟩
      exact (R.mem_long_edges _ _).mpr (Or.inr (Or.inl rfl))
    · refine ⟨R.longAtom (x, v), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩), ?_⟩
      exact (R.mem_long_edges _ _).mpr (Or.inr (Or.inl Sym2.eq_swap))
  · by_cases hr : x ∈ R.reserved v
    · obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hr
      obtain ⟨haw, hwS⟩ := (mem_selectedNeighbors G S v w).mp hw
      rcases oriented_covers hv hwS haw with h | h
      · refine ⟨R.longAtom (v, w), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩), ?_⟩
        apply (R.mem_long_edges _ _).mpr
        exact Or.inl (by rw [hwx])
      · refine ⟨R.longAtom (w, v), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩), ?_⟩
        apply (R.mem_long_edges _ _).mpr
        exact Or.inr (Or.inr (by rw [hwx]))
    · let z : S := ⟨v, hv⟩
      have hxR : x ∈ R.residual z.val := (R.mem_residual _ _).mpr ⟨ha, hx, hr⟩
      have hxP : x ∈ (P z).pairs.biUnion pairLabels := by
        have hc := (P z).cover
        rw [hP z, Finset.union_empty] at hc
        exact hc.symm ▸ hxR
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hxP
      refine ⟨.one p.1 v p.2, Finset.mem_union_right _ ?_, ?_⟩
      · exact (R.mem_shortAtoms P _).mpr ⟨z, p, hp, rfl⟩
      · exact (R.spoke_mem_short P hp hv hx).mpr ⟨rfl, hxp⟩

/-- Actual finite edge partition, including every selected--selected edge. -/
def partition (hP : ∀ v, (P v).rest = ∅) : Partition G S where
  atoms := R.longAtoms ∪ R.shortAtoms P
  valid := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      exact R.long_valid hd
    · obtain ⟨v, p, hp, rfl⟩ := (R.mem_shortAtoms P a).mp ha
      exact R.short_valid P hp
  disjoint := by
    intro a ha b hb hne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact R.long_disjoint ha hb hne
    · exact (R.short_long_disjoint P hb ha).symm
    · exact R.short_long_disjoint P ha hb
    · exact R.short_disjoint P ha hb hne
  cover := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, he⟩ := Finset.mem_biUnion.mp he
      have hav : a.Valid G S := by
        rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha; exact R.long_valid hd
        · obtain ⟨v, p, hp, rfl⟩ := (R.mem_shortAtoms P a).mp ha; exact R.short_valid P hp
      exact (mem_originalEdges G S e).mpr ⟨a.edge_original hav he, a.edge_meets_selected hav he⟩
    · induction e using Sym2.ind with | _ v x =>
        intro he
        obtain ⟨ha, z, hz, hze⟩ := (mem_originalEdges G S _).mp he
        have ha' := G.mem_edgeSet.mp ha
        have hz' : z = v ∨ z = x := by simpa only [Sym2.mem_iff] using hze
        rcases hz' with rfl | rfl
        · obtain ⟨a, ha, he⟩ := R.covered_at_selected P hP hz ha'
          exact Finset.mem_biUnion.mpr ⟨a, ha, he⟩
        · obtain ⟨a, ha, he⟩ := R.covered_at_selected P hP hz ha'.symm
          exact Finset.mem_biUnion.mpr ⟨a, ha, by simpa only [Sym2.eq_swap] using he⟩

end Reservations

/-- All finite construction tables, not an assumed partition or routing law. -/
structure Atomization (G : SimpleGraph V) (S : Finset V) (useCross : V → V → Bool)
    (row : V → Bool → Finset V) (spokeClass : V → V → Fin 3) where
  reservations : Reservations G S useCross row
  pairs : reservations.ResidualPairings
  complete : ∀ v, (pairs v).rest = ∅
  one_mixed : ∀ v, ((pairs v).pairs.filter fun p => spokeClass v.val p.1 ≠ spokeClass v.val p.2).card ≤ 1

namespace Atomization
variable {spokeClass : V → V → Fin 3} (A : Atomization G S useCross row spokeClass)

/-- The stable original-edge interface obtained from the constructed tables. -/
def partition : Partition G S := A.reservations.partition A.pairs A.complete
end Atomization

/-- Main construction theorem. Every input is original graph geometry or an
explicit finite row-size test; the atom partition is NOT an input field. -/
theorem exists_atomization [Nonempty V] (he : PhysicalGraph.EvenGraph G)
    (useCross : V → V → Bool) (row : V → Bool → Finset V) (spokeClass : V → V → Fin 3)
    (hrow : ∀ v ∈ S, ∀ b, row v b ⊆ G.neighborFinset v \ S)
    (hdis : ∀ v ∈ S, Disjoint (row v false) (row v true))
    (hroom : ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v,
      (demandGroup G S useCross v (useCross v w)).card < (row v (useCross v w)).card) :
    Nonempty (Atomization G S useCross row spokeClass) := by
  obtain ⟨R⟩ := exists_reservations G S useCross row hrow hdis hroom
  have hpair : ∀ v : S, ∃ P : Pairing (R.residual v.val), P.rest = ∅ ∧
      (P.pairs.filter fun p => spokeClass v.val p.1 ≠ spokeClass v.val p.2).card ≤ 1 := by
    intro v
    exact exists_three_class_pairing (R.residual v.val) (spokeClass v.val) (R.residual_even he v.property)
  choose P hP hm using hpair
  exact ⟨⟨R, P, hP, hm⟩⟩

end StarWindowAtom
