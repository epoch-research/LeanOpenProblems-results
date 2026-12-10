import Submission.Proof.CoreSelection
import Submission.Proof.ContextIncidence

/-! Actual spanning edge deletion on the original vertex type.
Only complete pre-existing 3×3 blocks survive. No missing corner is inserted. -/
open Finset
open scoped BigOperators

namespace TripleCore
namespace GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J : SimpleGraph V) [DecidableRel J.Adj]

/-- All nine edges already exist when both packets are triples. -/
def CompleteBlock (A B : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ B, J.Adj x y

instance (A B : Finset V) : Decidable (CompleteBlock J A B) := by
  unfold CompleteBlock
  exact @Finset.decidableDforallFinset V A _ (fun _ _ => Finset.decidableDforallFinset)

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
theorem completeBlock_symm {A B : Finset V} (h : CompleteBlock J A B) : CompleteBlock J B A :=
  fun y hy x hx => (h x hx y hy).symm

variable {J}

omit [Fintype V] in
/-- Selected packets identify each of their actual vertices uniquely. -/
theorem packet_eq_of_mem {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {A B : Finset V}
    (hA : A ∈ P) (hB : B ∈ P) {x : V} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  exact disjoint_left.mp (hdis hA hB hne) hxA hxB

/-- The actual repaired graph, not a weighted or clone graph. -/
def repair (J : SimpleGraph V) [DecidableRel J.Adj] (P : Finset (Finset V))
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) : SimpleGraph V where
  Adj x y := ∃ A ∈ P, ∃ B ∈ P, x ∈ A ∧ y ∈ B ∧ A ≠ B ∧ CompleteBlock J A B
  symm := ⟨by
    intro x y
    rintro ⟨A, hA, B, hB, hx, hy, hn, hc⟩
    exact ⟨B, hB, A, hA, hy, hx, hn.symm, completeBlock_symm J hc⟩⟩
  loopless := ⟨by
    intro x
    rintro ⟨A, hA, B, hB, hx, hy, hn, _⟩
    exact hn (packet_eq_of_mem hdis hA hB hx hy)⟩

instance (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id) :
    DecidableRel (repair J P hdis).Adj := fun _ _ =>
  @Finset.decidableExistsAndFinset (Finset V) P _ (fun _ => Finset.decidableExistsAndFinset)

omit [Fintype V] in
theorem repair_le (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id) :
    repair J P hdis ≤ J := by
  intro x y
  rintro ⟨A, _, B, _, hx, hy, _, hc⟩
  exact hc x hx y hy

omit [Fintype V] in
theorem repair_iff {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    {A B : Finset V} (hA : A ∈ P) (hB : B ∈ P) {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    (repair J P hdis).Adj x y ↔ A ≠ B ∧ CompleteBlock J A B := by
  constructor
  · rintro ⟨C, hC, D, hD, hxC, hyD, hn, hc⟩
    have eC := packet_eq_of_mem hdis hC hA hxC hx
    have eD := packet_eq_of_mem hdis hD hB hyD hy
    subst C
    subst D
    exact ⟨hn, hc⟩
  · rintro ⟨hn, hc⟩
    exact ⟨A, hA, B, hB, hx, hy, hn, hc⟩

theorem uncovered_isolate {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {x : V} (hx : x ∈ uncovered P) (y : V) :
    ¬ (repair J P hdis).Adj x y := by
  rintro ⟨A, hA, _, _, hxA, _⟩
  exact (mem_sdiff.mp hx).2 (mem_covered.mpr ⟨A, hA, hxA⟩)

omit [Fintype V] in
theorem no_internal_edges {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {A : Finset V} (hA : A ∈ P)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ (repair J P hdis).Adj x y := by
  rw [repair_iff hdis hA hA hx hy]
  simp

omit [Fintype V] in
/-- Completeness of retained blocks follows from the deletion definition. -/
theorem retained_block_complete {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {A B : Finset V}
    (hA : A ∈ P) (hB : B ∈ P) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (he : (repair J P hdis).Adj x y) : CompleteBlock (repair J P hdis) A B := by
  have hh := (repair_iff hdis hA hB hx hy).mp he
  intro a ha b hb
  exact (repair_iff hdis hA hB ha hb).mpr hh

/-- The incidence at x is good precisely when its entire selected packet is adjacent to y. -/
def GoodIncidence (J : SimpleGraph V) [DecidableRel J.Adj] (P : Finset (Finset V)) (x y : V) : Prop :=
  ∃ T ∈ P, x ∈ T ∧ T ⊆ J.neighborFinset y

instance (P : Finset (Finset V)) (x y : V) : Decidable (GoodIncidence J P x y) := by
  unfold GoodIncidence
  exact Finset.decidableExistsAndFinset

def BadIncidence (J : SimpleGraph V) [DecidableRel J.Adj] (P : Finset (Finset V)) (x y : V) : Prop :=
  J.Adj x y ∧ ¬ GoodIncidence J P x y

instance (P : Finset (Finset V)) : DecidableRel (BadIncidence J P) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem goodIncidence_iff {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {T : Finset V}
    (hT : T ∈ P) {x y : V} (hx : x ∈ T) :
    GoodIncidence J P x y ↔ T ⊆ J.neighborFinset y := by
  constructor
  · rintro ⟨U, hU, hxU, hu⟩
    exact packet_eq_of_mem hdis hU hT hxU hx ▸ hu
  · exact fun h => ⟨T, hT, hx, h⟩

/-- Original-vertex atoms: selected triples, plus singletons of uncovered vertices. -/
def atoms (P : Finset (Finset V)) : Finset (Finset V) :=
  P ∪ (uncovered P).image singleton

@[simp] theorem mem_atoms {P : Finset (Finset V)} {A : Finset V} :
    A ∈ atoms P ↔ A ∈ P ∨ ∃ x ∈ uncovered P, {x} = A := by simp [atoms]

theorem atoms_cover (P : Finset (Finset V)) : (atoms P).biUnion id = univ := by
  ext x
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  by_cases hx : x ∈ covered P
  · obtain ⟨T, hT, hxT⟩ := mem_covered.mp hx
    exact ⟨T, mem_atoms.mpr (Or.inl hT), hxT⟩
  · have hu : x ∈ uncovered P := mem_sdiff.mpr ⟨mem_univ _, hx⟩
    exact ⟨{x}, mem_atoms.mpr (Or.inr ⟨x, hu, rfl⟩), mem_singleton_self _⟩

theorem atoms_disjoint {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) :
    (atoms P : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  apply disjoint_left.mpr
  intro z hzA hzB
  rcases mem_atoms.mp hA with hA | ⟨x, hx, rfl⟩
  · rcases mem_atoms.mp hB with hB | ⟨y, hy, rfl⟩
    · exact disjoint_left.mp (hdis hA hB hne) hzA hzB
    · have hz : z = y := mem_singleton.mp hzB
      subst z
      exact (mem_sdiff.mp hy).2 (mem_covered.mpr ⟨A, hA, hzA⟩)
  · have hz : z = x := mem_singleton.mp hzA
    subst z
    rcases mem_atoms.mp hB with hB | ⟨y, _, rfl⟩
    · exact (mem_sdiff.mp hx).2 (mem_covered.mpr ⟨B, hB, hzB⟩)
    · exact hne (congrArg singleton (mem_singleton.mp hzB))

theorem atom_card_le {P : Finset (Finset V)} (hthree : ∀ T ∈ P, T.card = 3)
    {A : Finset V} (hA : A ∈ atoms P) : A.card ≤ 3 := by
  rcases mem_atoms.mp hA with hA | ⟨_, _, rfl⟩
  · rw [hthree _ hA]
  · simp

/-- A good incidence forces its atom to be a selected packet. -/
theorem atom_selected_of_good {P : Finset (Finset V)} {A : Finset V} (hA : A ∈ atoms P)
    {x y : V} (hx : x ∈ A) (hg : GoodIncidence J P x y) : A ∈ P := by
  rcases mem_atoms.mp hA with hA | ⟨z, hz, rfl⟩
  · exact hA
  · have hxz : x = z := mem_singleton.mp hx
    subst x
    obtain ⟨T, hT, hzT, _⟩ := hg
    exact ((mem_sdiff.mp hz).2 (mem_covered.mpr ⟨T, hT, hzT⟩)).elim

/-- All-good existing edges force block completeness, by actual edge propagation. -/
theorem complete_of_good_edges {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {A B : Finset V}
    (hA : A ∈ P) (hB : B ∈ P) {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxy : J.Adj x y)
    (hgood : ∀ a ∈ A, ∀ b ∈ B, J.Adj a b → GoodIncidence J P a b ∧ GoodIncidence J P b a) :
    CompleteBlock J A B := by
  have hyA := (goodIncidence_iff hdis hA hx).mp (hgood x hx y hy hxy).1
  intro a ha b hb
  have hay : J.Adj a y := ((SimpleGraph.mem_neighborFinset _ _ _).mp (hyA ha)).symm
  have haB := (goodIncidence_iff hdis hB hy).mp (hgood a ha y hy hay).2
  exact (SimpleGraph.mem_neighborFinset _ _ _).mp (haB hb)

/-- A deleted nonempty atom block contains an actual bad directed incidence in one orientation. -/
theorem deleted_block_has_bad {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {A B : Finset V}
    (hA : A ∈ atoms P) (hB : B ∈ atoms P) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (he : J.Adj x y) (hdel : ¬ (repair J P hdis).Adj x y) :
    (∃ a ∈ A, ∃ b ∈ B, BadIncidence J P a b) ∨
      ∃ b ∈ B, ∃ a ∈ A, BadIncidence J P b a := by
  classical
  by_contra hn
  have hgood : ∀ a ∈ A, ∀ b ∈ B, J.Adj a b → GoodIncidence J P a b ∧ GoodIncidence J P b a := by
    intro a ha b hb hab
    constructor
    · by_contra hh
      exact hn (Or.inl ⟨a, ha, b, hb, hab, hh⟩)
    · by_contra hh
      exact hn (Or.inr ⟨b, hb, a, ha, hab.symm, hh⟩)
  have hAs := atom_selected_of_good hA hx (hgood x hx y hy he).1
  have hBs := atom_selected_of_good hB hy (hgood x hx y hy he).2
  have hc := complete_of_good_edges hdis hAs hBs hx hy he hgood
  have hne : A ≠ B := by
    intro hh
    subst B
    exact J.irrefl (hc x hx x hx)
  exact hdel ⟨A, hAs, B, hBs, hx, hy, hne, hc⟩

/-- Counting actual ordered pairs in a rectangle; no clone capacity. -/
def relPairs (r : V → V → Prop) [DecidableRel r] (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter (fun p => r p.1 p.2)

def relCount (r : V → V → Prop) [DecidableRel r] (A B : Finset V) : ℕ := (relPairs r A B).card

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_relPairs {r : V → V → Prop} [DecidableRel r] {A B : Finset V} {p : V × V} :
    p ∈ relPairs r A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ r p.1 p.2 := by
  simp [relPairs, and_assoc]

omit [Fintype V] [DecidableEq V] in
theorem relCount_eq_sum (r : V → V → Prop) [DecidableRel r] (A B : Finset V) :
    relCount r A B = ∑ x ∈ A, ∑ y ∈ B, if r x y then 1 else 0 := by
  rw [relCount, relPairs, card_eq_sum_ones, sum_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
theorem relCount_le (r : V → V → Prop) [DecidableRel r] (A B : Finset V) :
    relCount r A B ≤ A.card * B.card := by
  exact (card_filter_le _ _).trans_eq (card_product A B)

/-- Exact partition Fubini for arbitrary directed relations. -/
theorem sum_relCount_atoms {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (r : V → V → Prop) [DecidableRel r] :
    (∑ A ∈ atoms P, ∑ B ∈ atoms P, relCount r A B) = relCount r univ univ := by
  simp_rw [relCount_eq_sum]
  calc
    _ = ∑ A ∈ atoms P, ∑ x ∈ A, ∑ B ∈ atoms P, ∑ y ∈ B, if r x y then 1 else 0 := by
      apply sum_congr rfl
      intro A _
      rw [sum_comm]
    _ = ∑ x ∈ (atoms P).biUnion id, ∑ y ∈ (atoms P).biUnion id, if r x y then 1 else 0 := by
      simp_rw [sum_biUnion (atoms_disjoint hdis)]
      rfl
    _ = _ := by rw [atoms_cover]

/-- At most eight existing directed edges of any atom block are deleted. -/
theorem deleted_block_le_eight {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    {A B : Finset V} (hA : A ∈ atoms P) (hB : B ∈ atoms P) :
    relCount (fun x y => J.Adj x y ∧ ¬ (repair J P hdis).Adj x y) A B ≤ 8 := by
  let r := fun x y => J.Adj x y ∧ ¬ (repair J P hdis).Adj x y
  change relCount r A B ≤ 8
  have ha := atom_card_le hthree hA
  have hb := atom_card_le hthree hB
  rcases mem_atoms.mp hA with hAs | ⟨x, _, rfl⟩
  · rcases mem_atoms.mp hB with hBs | ⟨y, _, rfl⟩
    · have hprod : (A ×ˢ B).card = 9 := by rw [card_product, hthree _ hAs, hthree _ hBs]
      by_contra hn
      have heq : relPairs r A B = A ×ˢ B := eq_of_subset_of_card_le (filter_subset _ _)
        (by change _ ≤ relCount r A B; omega)
      have hall : ∀ a ∈ A, ∀ b ∈ B, r a b := by
        intro a ha b hb
        have hh : (a, b) ∈ relPairs r A B := heq ▸ mem_product.mpr ⟨ha, hb⟩
        exact (mem_relPairs.mp hh).2.2
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by rw [hthree _ hAs]; norm_num)
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by rw [hthree _ hBs]; norm_num)
      have hc : CompleteBlock J A B := fun x hx y hy => (hall x hx y hy).1
      have hne : A ≠ B := by
        intro hh
        subst B
        exact J.irrefl (hc a ha a ha)
      exact (hall a ha b hb).2 ⟨A, hAs, B, hBs, ha, hb, hne, hc⟩
    · have hh := relCount_le r A {y}
      simp only [card_singleton, mul_one] at hh
      exact hh.trans (by omega)
  · have hh := relCount_le r {x} B
    simp only [card_singleton, one_mul] at hh
    exact hh.trans (by omega)

/-- A single atom-block charge, counting both possible bad orientations. -/
theorem deleted_block_charge {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    {A B : Finset V} (hA : A ∈ atoms P) (hB : B ∈ atoms P) :
    relCount (fun x y => J.Adj x y ∧ ¬ (repair J P hdis).Adj x y) A B ≤
      8 * (relCount (BadIncidence J P) A B + relCount (BadIncidence J P) B A) := by
  by_cases hz : relCount (fun x y => J.Adj x y ∧ ¬ (repair J P hdis).Adj x y) A B = 0
  · omega
  · obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hx, hy, he, hd⟩ := mem_relPairs.mp hxy
    have hbad := deleted_block_has_bad hdis hA hB hx hy he hd
    have hh : 1 ≤ relCount (BadIncidence J P) A B + relCount (BadIncidence J P) B A := by
      rcases hbad with ⟨a, ha, b, hb, hab⟩ | ⟨b, hb, a, ha, hba⟩
      · have := card_pos.mpr ⟨(a,b), mem_relPairs.mpr ⟨ha, hb, hab⟩⟩
        change 0 < relCount (BadIncidence J P) A B at this
        omega
      · have := card_pos.mpr ⟨(b,a), mem_relPairs.mpr ⟨hb, ha, hba⟩⟩
        change 0 < relCount (BadIncidence J P) B A at this
        omega
    have h8 := deleted_block_le_eight hdis hthree hA hB (J := J)
    omega

/-- Total deleted directed edges ≤16 times bad directed incidences. -/
theorem deleted_directed_bound {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    relCount (fun x y => J.Adj x y ∧ ¬ (repair J P hdis).Adj x y) univ univ ≤
      16 * relCount (BadIncidence J P) univ univ := by
  rw [← sum_relCount_atoms hdis, ← sum_relCount_atoms hdis]
  calc
    _ ≤ ∑ A ∈ atoms P, ∑ B ∈ atoms P,
        8 * (relCount (BadIncidence J P) A B + relCount (BadIncidence J P) B A) := by
      apply sum_le_sum
      intro A hA
      exact sum_le_sum (fun B hB => deleted_block_charge hdis hthree hA hB)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun A B => relCount (BadIncidence J P) B A)]
      ring

omit [DecidableEq V] in
/-- Handshake for the actual ordered edge relation. -/
theorem relCount_adj (J : SimpleGraph V) [DecidableRel J.Adj] :
    relCount J.Adj univ univ = 2 * J.edgeFinset.card := by
  simpa only [relCount, relPairs, univ_product_univ] using J.two_mul_card_edgeFinset.symm

/-- Actual spanning deletion bill: every incomplete 3×3 block loses at most eight edges. -/
theorem deletion_bound {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    J.edgeFinset.card - (repair J P hdis).edgeFinset.card ≤
      8 * relCount (BadIncidence J P) univ univ := by
  have hh := deleted_directed_bound hdis hthree (J := J)
  have he : relCount (fun x y => J.Adj x y ∧ ¬ (repair J P hdis).Adj x y) univ univ =
      2 * (J.edgeFinset.card - (repair J P hdis).edgeFinset.card) := by
    change relCount (J \ repair J P hdis).Adj univ univ = _
    rw [relCount_adj]
    congr 1
    calc
      _ = (J.edgeFinset \ (repair J P hdis).edgeFinset).card := by
        congr 1
        ext e
        simp
      _ = _ := card_sdiff_of_subset (SimpleGraph.edgeFinset_mono (repair_le P hdis))
  rw [he] at hh
  omega

end GraphRepair
end TripleCore
