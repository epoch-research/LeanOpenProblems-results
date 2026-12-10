import Submission.Graph

/-!
# Packetting finite families of objects

An index `i` occupies the vertices of its footprint `F i`. Packet membership is a
`Finpartition` of the **indices**, so even objects with identical data are not lost.
`Finpartition.existsUnique_mem` gives exact coverage; `P.part i` is a packet label.
There is no finiteness assumption on the ambient index or vertex type.

* `footprint_packets`: maximum conflict degree `M` gives at most `M + 1 + I.card / B`
  packets of positive capacity `B`. `cherry_packets`, `edge_packets`, and
  `matching_packets` specialize this to common vertex loads.
* `pair_neighbors` pairs each `nb E A b`, retaining the odd singleton label.
  `cut_edge_representations` counts each original undirected cut edge exactly once;
  `cut_endLoad` and `count_cut` give the endpoint and total incidence identities.
* `cluster_packets` packets the resulting cherries using only a cut degree bound
  on the cluster side. All divisions and remainders here are natural-number ones.
-/

namespace EG.Packets

open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- The other objects meeting `i` at at least one vertex. -/
def conflicts (I : Finset ι) (F : ι → Finset V) (i : ι) : Finset ι :=
  I.filter fun j => j ≠ i ∧ ¬ Disjoint (F i) (F j)

/-- Each part fits the capacity and is internally vertex-disjoint. `P` itself
ensures that the packets are nonempty and partition the entire input. -/
structure IsPacketting {I : Finset ι} (P : Finpartition I) (F : ι → Finset V) (B : ℕ) : Prop where
  size : ∀ p ∈ P.parts, p.card ≤ B
  independent : ∀ p ∈ P.parts, (p : Set ι).PairwiseDisjoint F

/-- Greedy coloring of the conflict graph. Only degrees **inside** `I` matter. -/
theorem greedy_coloring (I : Finset ι) (F : ι → Finset V) {M : ℕ}
    (hM : ∀ i ∈ I, (conflicts I F i).card ≤ M) :
    ∃ c : ι → Fin (M + 1), ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → Disjoint (F i) (F j) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a I ha ih =>
    have sub (i : ι) : conflicts I F i ⊆ conflicts (insert a I) F i :=
      filter_subset_filter _ (subset_insert _ _)
    obtain ⟨c, hc⟩ := ih fun i hi => (card_le_card (sub i)).trans (hM i (mem_insert_of_mem hi))
    let bad := (conflicts I F a).image c
    have hcard : bad.card ≤ M := card_image_le.trans <|
      (card_le_card (sub a)).trans (hM a (mem_insert_self ..))
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card
      (t := (univ : Finset (Fin (M + 1)))) (s := bad) (by simpa using Nat.lt_succ_of_le hcard)
    have fresh {j : ι} (hj : j ∈ I) (he : c j = k) : Disjoint (F a) (F j) := by
      by_contra h
      exact hk (he ▸ mem_image_of_mem c (mem_filter.mpr ⟨hj, ne_of_mem_of_not_mem hj ha, h⟩))
    refine ⟨fun i => if i = a then k else c i, ?_⟩
    intro i hi j hj hij he
    rcases mem_insert.mp hi with rfl | hiI
    · exact fresh (mem_of_mem_insert_of_ne hj hij.symm) (by simpa [hij.symm] using he.symm)
    rcases mem_insert.mp hj with rfl | hjI
    · exact (fresh hiI (by simpa [hij] using he)).symm
    · exact hc i hiI j hjI hij (by
        simpa [ne_of_mem_of_not_mem hiI ha, ne_of_mem_of_not_mem hjI ha] using he)

/-- Divide a finite set into full blocks and a separate remainder. Their sizes and
counts are exact, including when the input is empty or `B` divides its size. -/
theorem full_blocks (I : Finset ι) {B : ℕ} (hB : 0 < B) :
    ∃ (r : Finset ι) (_ : r ⊆ I) (P : Finpartition (I \ r)),
      r.card = I.card % B ∧ P.parts.card = I.card / B ∧ ∀ p ∈ P.parts, p.card = B := by
  obtain ⟨r, hr, hrc⟩ := exists_subset_card_eq (Nat.mod_le I.card B)
  let T : Finpartition (I \ r) := ⊥
  have eqn : I.card / B * B + 0 * (B + 1) = (I \ r).card := by
    rw [card_sdiff_of_subset hr, hrc, zero_mul, add_zero, Nat.mul_comm]
    have := Nat.mod_add_div I.card B
    omega
  refine ⟨r, hr, T.equitabilise eqn, hrc, by simpa using T.card_parts_equitabilise eqn hB.ne', ?_⟩
  intro p hp
  refine (Finpartition.card_eq_of_mem_parts_equitabilise hp).resolve_right fun h => ?_
  exact (card_filter_eq_zero_iff.mp (T.card_filter_equitabilise_big eqn) p hp) h

/-- Chop one class, making no empty packet for a zero remainder. -/
theorem chop (I : Finset ι) {B : ℕ} (hB : 0 < B) :
    ∃ P : Finpartition I, (∀ p ∈ P.parts, p.card ≤ B) ∧
      P.parts.card = I.card / B + (if I.card % B = 0 then 0 else 1) := by
  obtain ⟨r, hr, P, hrc, hc, hs⟩ := full_blocks I hB
  by_cases he : r = ∅
  · refine ⟨P.copy (by simp [he]), fun p hp => (hs p hp).le, ?_⟩
    simpa [← hrc, he] using hc
  · have hn : r.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
    refine ⟨P.extend he sdiff_disjoint (sdiff_sup_cancel hr), ?_, ?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hrc.le.trans (Nat.mod_lt _ hB).le
      · exact (hs p hp).le
    · rw [Finpartition.card_extend, hc, if_neg (hrc ▸ hn)]

/-- Simultaneous chopping: the rounding losses add at most one per old part,
not one per object. `Q ≤ P` means that every new packet lies in an old part. -/
theorem chop_partition {I : Finset ι} (P : Finpartition I) {B : ℕ} (hB : 0 < B) :
    ∃ Q : Finpartition I, Q ≤ P ∧ (∀ p ∈ Q.parts, p.card ≤ B) ∧
      Q.parts.card ≤ P.parts.card + I.card / B := by
  classical
  choose C hs hc using fun t : Finset ι => chop t hB
  refine ⟨P.bind (fun t _ => C t), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, ht, hp⟩ := Finpartition.mem_bind.mp hp
    exact ⟨t, ht, (C t).le hp⟩
  · intro p hp
    obtain ⟨t, _, hp⟩ := Finpartition.mem_bind.mp hp
    exact hs t p hp
  · have hdiv : (∑ t ∈ P.parts, t.card / B) ≤ I.card / B := by
      apply (Nat.le_div_iff_mul_le hB).mpr
      rw [sum_mul, ← P.sum_card_parts]
      exact sum_le_sum fun t _ => Nat.div_mul_le_self t.card B
    rw [Finpartition.card_bind]
    calc
      _ = ∑ t ∈ P.parts, (C t).parts.card := sum_attach _ _
      _ ≤ ∑ t ∈ P.parts, (1 + t.card / B) := sum_le_sum fun t _ => by rw [hc]; split <;> omega
      _ = P.parts.card + ∑ t ∈ P.parts, t.card / B := by simp [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_left hdiv _

/-- Main footprint theorem: greedy colors followed by chopping each color class. -/
theorem footprint_packets (I : Finset ι) (F : ι → Finset V) {M B : ℕ} (hB : 0 < B)
    (hM : ∀ i ∈ I, (conflicts I F i).card ≤ M) :
    ∃ P : Finpartition I, IsPacketting P F B ∧ P.parts.card ≤ M + 1 + I.card / B := by
  classical
  obtain ⟨c, hc⟩ := greedy_coloring I F hM
  let P := Finpartition.ofSetSetoid (Setoid.ker c) I
  let fiber (k : Fin (M + 1)) := I.filter (fun j => k = c j)
  have parts : P.parts = (I.image c).image fiber := by
    dsimp only [P]
    rw [Finpartition.ofSetSetoid_parts, image_image]
    apply image_congr
    intro i _
    ext j
    simp [fiber]
  have hcard : P.parts.card ≤ M + 1 := by
    rw [parts]
    exact card_image_le.trans (by simpa using (I.image c).card_le_univ)
  obtain ⟨Q, hQP, hsize, hn⟩ := chop_partition P hB
  refine ⟨Q, ⟨hsize, ?_⟩, hn.trans (Nat.add_le_add_right hcard _)⟩
  intro p hp
  obtain ⟨t, ht, hpt⟩ := hQP hp
  rw [parts] at ht
  obtain ⟨k, _, rfl⟩ := mem_image.mp ht
  intro i hi j hj hij
  obtain ⟨hiI, hki⟩ := mem_filter.mp (hpt hi)
  obtain ⟨hjI, hkj⟩ := mem_filter.mp (hpt hj)
  exact hc i hiI j hjI hij (hki.symm.trans hkj)

/- From vertex loads to conflict degrees. -/

/-- Incidences are sets of **indices**, not sets of footprints. -/
def incident (I : Finset ι) (F : ι → Finset V) (x : V) : Finset ι :=
  I.filter fun i => x ∈ F i

theorem conflicts_subset (I : Finset ι) (F : ι → Finset V) (i : ι) :
    conflicts I F i ⊆ (F i).biUnion (incident I F) := by
  intro j hj
  obtain ⟨hjI, _, h⟩ := mem_filter.mp hj
  obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp h
  exact mem_biUnion.mpr ⟨x, hxi, mem_filter.mpr ⟨hjI, hxj⟩⟩

theorem card_conflicts_le_sum (I : Finset ι) (F : ι → Finset V) (i : ι) :
    (conflicts I F i).card ≤ ∑ x ∈ F i, (incident I F x).card :=
  (card_le_card (conflicts_subset I F i)).trans card_biUnion_le

/-- Rank `R`, maximum vertex load `D`. No simplicity assumption on the family. -/
theorem packets_of_load (I : Finset ι) (F : ι → Finset V) {B R D : ℕ} (hB : 0 < B)
    (hR : ∀ i ∈ I, (F i).card ≤ R) (hD : ∀ x ∈ I.biUnion F, (incident I F x).card ≤ D) :
    ∃ P : Finpartition I, IsPacketting P F B ∧ P.parts.card ≤ R * D + 1 + I.card / B := by
  apply footprint_packets I F hB
  intro i hi
  calc
    _ ≤ _ := card_conflicts_le_sum I F i
    _ ≤ ∑ _x ∈ F i, D := sum_le_sum fun x hx => hD x (mem_biUnion.mpr ⟨i, hi, hx⟩)
    _ = (F i).card * D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hR i hi)

omit [DecidableEq V] in
/-- No coloring overhead for an already independent family (e.g. a matching). -/
theorem matching_packets (I : Finset ι) (F : ι → Finset V) {B : ℕ} (hB : 0 < B)
    (hm : (I : Set ι).PairwiseDisjoint F) :
    ∃ P : Finpartition I, IsPacketting P F B ∧
      P.parts.card = I.card / B + (if I.card % B = 0 then 0 else 1) := by
  obtain ⟨P, hs, hn⟩ := chop I hB
  exact ⟨P, ⟨hs, fun _ hp => hm.subset (P.subset hp)⟩, hn⟩

/-- In particular this applies to `EG.Edges`; unordered edges need not be oriented. -/
theorem edge_packets (E : Finset (Sym2 V)) {D B : ℕ} (hB : 0 < B)
    (hD : ∀ x, (E.filter fun e => x ∈ e).card ≤ D) :
    ∃ P : Finpartition E, IsPacketting P Sym2.toFinset B ∧
      P.parts.card ≤ 2 * D + 1 + E.card / B := by
  apply packets_of_load E _ hB
  · intro e _
    rw [Sym2.card_toFinset]
    split <;> decide
  · intro x _
    simpa [incident, Sym2.mem_toFinset] using hD x

/-- Count each object having `x` at either end. For distinct ends this is exactly
its number of endpoint occurrences, without any orientation convention. -/
def endLoad (I : Finset ι) (u v : ι → V) (x : V) : ℕ :=
  (I.filter fun i => u i = x ∨ v i = x).card

/-- Two named ends, allowing e.g. parallel edges with different indices. -/
theorem indexed_edge_packets (I : Finset ι) (u v : ι → V) {D B : ℕ} (hB : 0 < B)
    (hD : ∀ x, endLoad I u v x ≤ D) :
    ∃ P : Finpartition I, IsPacketting P (fun i => {u i, v i}) B ∧
      P.parts.card ≤ 2 * D + 1 + I.card / B := by
  apply packets_of_load I _ hB (fun _ _ => card_le_two)
  intro x _
  simpa [endLoad, incident, eq_comm] using hD x

/-- The occupied vertices of an oriented length-two path `u i, b i, v i`. -/
def cherryFootprint (u b v : ι → V) (i : ι) : Finset V := {u i, b i, v i}

/-- Count the cherries at one center. -/
def centerLoad (I : Finset ι) (b : ι → V) (x : V) : ℕ := (I.filter fun i => b i = x).card

/-- Packet cherries with ends in `A`, centers in `C`. For literal triples take
`ι = V × V × V` and the three projections. Distinct ends need not be supplied:
the degree estimate remains true even for a repeated end. -/
theorem cherry_packets (I : Finset ι) (u b v : ι → V) {A C : Finset V} {D s B : ℕ}
    (hB : 0 < B) (hAC : Disjoint A C) (hpools : ∀ i ∈ I, u i ∈ A ∧ b i ∈ C ∧ v i ∈ A)
    (hD : ∀ x ∈ A, endLoad I u v x ≤ D) (hs : ∀ x ∈ C, centerLoad I b x ≤ s) :
    ∃ P : Finpartition I, IsPacketting P (cherryFootprint u b v) B ∧
      P.parts.card ≤ 2 * D + s + 1 + I.card / B := by
  let F := cherryFootprint u b v
  let atV := incident I F
  have hend (x : V) (hx : x ∈ A) : (atV x).card ≤ D := by
    refine (card_le_card ?_).trans (hD x hx)
    intro j hj
    obtain ⟨hjI, h⟩ := mem_filter.mp hj
    rcases (show x = u j ∨ x = b j ∨ x = v j by simpa [F, cherryFootprint] using h) with h | h | h
    · exact mem_filter.mpr ⟨hjI, Or.inl h.symm⟩
    · exact (Finset.disjoint_left.mp hAC hx (h ▸ (hpools j hjI).2.1)).elim
    · exact mem_filter.mpr ⟨hjI, Or.inr h.symm⟩
  have hmid (x : V) (hx : x ∈ C) : (atV x).card ≤ s := by
    refine (card_le_card ?_).trans (hs x hx)
    intro j hj
    obtain ⟨hjI, h⟩ := mem_filter.mp hj
    rcases (show x = u j ∨ x = b j ∨ x = v j by simpa [F, cherryFootprint] using h) with h | h | h
    · exact (Finset.disjoint_left.mp hAC (h ▸ (hpools j hjI).1) hx).elim
    · exact mem_filter.mpr ⟨hjI, h.symm⟩
    · exact (Finset.disjoint_left.mp hAC (h ▸ (hpools j hjI).2.2) hx).elim
  apply footprint_packets I F hB
  intro i hi
  have sub := conflicts_subset I F i
  change conflicts I F i ⊆ ({u i, b i, v i} : Finset V).biUnion atV at sub
  rw [biUnion_insert, biUnion_insert, singleton_biUnion] at sub
  have hu := hend _ (hpools i hi).1
  have hb := hmid _ (hpools i hi).2.1
  have hv := hend _ (hpools i hi).2.2
  have h₁ := card_union_le (atV (u i)) (atV (b i) ∪ atV (v i))
  have h₂ := card_union_le (atV (b i)) (atV (v i))
  have := card_le_card sub
  omega

/- Pairing a neighbor set. -/

/-- The two vertices of an oriented pair, forgetting their order. -/
def pairEnds (p : V × V) : Finset V := {p.1, p.2}

/-- Pair a finite neighbor set `N`. The pairs are oriented for later routing,
but their footprints partition `N \\ single`; `single` is empty or a singleton. -/
structure NeighborPairing (N : Finset V) where
  pairs : Finset (V × V)
  single : Finset V
  distinct : ∀ p ∈ pairs, p.1 ≠ p.2
  independent : (pairs : Set (V × V)).PairwiseDisjoint pairEnds
  single_subset : single ⊆ N
  cover : pairs.biUnion pairEnds = N \ single
  card_single : single.card = N.card % 2

/-- Arbitrarily orient the full two-element blocks. Orientation does not change
which original neighbors (equivalently, incident edges) are represented. -/
theorem exists_neighbor_pairing (N : Finset V) : Nonempty (NeighborPairing N) := by
  classical
  obtain ⟨r, hr, P, hrc, _, hs⟩ := full_blocks N (B := 2) (by decide)
  have orient (t : P.parts) : ∃ p : V × V, p.1 ≠ p.2 ∧ pairEnds p = t.val := by
    obtain ⟨x, y, hxy, ht⟩ := card_eq_two.mp (hs t t.property)
    exact ⟨(x, y), hxy, ht.symm⟩
  choose f hne hf using orient
  refine ⟨⟨P.parts.attach.image f, r, ?_, ?_, hr, ?_, hrc⟩⟩
  · intro p hp
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp
    exact hne t
  · intro p hp q hq hpq
    obtain ⟨t, _, rfl⟩ := mem_image.mp hp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hq
    change Disjoint (pairEnds (f t)) (pairEnds (f u))
    rw [hf, hf]
    exact P.disjoint t.property u.property fun h => hpq (congrArg f (Subtype.ext h))
  · apply Eq.trans _ P.biUnion_parts
    ext x
    simp only [mem_biUnion, mem_image, mem_attach, true_and, id_eq]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, hx⟩
      exact ⟨t.val, t.property, hf t ▸ hx⟩
    · rintro ⟨t, ht, hx⟩
      let a : P.parts := ⟨t, ht⟩
      exact ⟨f a, ⟨a, rfl⟩, (hf a).symm ▸ hx⟩

/-- Choose pairings independently at every center, for example with `A` the
cluster after removing exceptions. No simplicity assumption outside `A` is needed. -/
noncomputable def pair_neighbors (E : Edges) (A : Vert) (b : ℕ) : NeighborPairing (nb E A b) :=
  (exists_neighbor_pairing _).some

namespace NeighborPairing

variable {N : Finset V} (q : NeighborPairing N)

theorem single_le_one : q.single.card ≤ 1 := by rw [q.card_single]; omega

theorem ends_subset {p : V × V} (hp : p ∈ q.pairs) : pairEnds p ⊆ N := by
  have h := subset_biUnion_of_mem pairEnds hp
  rw [q.cover] at h
  exact h.trans sdiff_subset

/-- Counts both edges of each cherry and the possible unpaired edge. -/
theorem count : 2 * q.pairs.card + q.single.card = N.card := by
  have h := card_biUnion q.independent
  rw [q.cover, card_sdiff_of_subset q.single_subset,
    sum_const_nat (f := fun p => (pairEnds p).card) (m := 2) (fun p hp => card_pair (q.distinct p hp))] at h
  have := card_le_card q.single_subset
  omega

theorem card_pairs : q.pairs.card = N.card / 2 := by
  have := q.count
  have := q.single_le_one
  omega

/-- Pointwise multiplicity, including non-neighbors: each neighbor is represented
*once*, either in an oriented pair or by the odd singleton, and nothing else is used. -/
theorem representations (x : V) :
    endLoad q.pairs Prod.fst Prod.snd x + (if x ∈ q.single then 1 else 0) =
      (if x ∈ N then 1 else 0) := by
  let S := incident q.pairs pairEnds x
  have he : endLoad q.pairs Prod.fst Prod.snd x = S.card := by
    simp [S, endLoad, incident, pairEnds, eq_comm]
  have hpos : 0 < S.card ↔ x ∈ N ∧ x ∉ q.single := by
    rw [← mem_sdiff, ← q.cover, card_pos]
    simp only [S, Finset.Nonempty, incident, mem_filter, mem_biUnion]
  have hle : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp t ht
    obtain ⟨hp, hxp⟩ := mem_filter.mp hp
    obtain ⟨ht, hxt⟩ := mem_filter.mp ht
    by_contra h
    exact Finset.disjoint_left.mp (q.independent hp ht h) hxp hxt
  rw [he]
  by_cases hx : x ∈ q.single
  · simp [hx, q.single_subset hx] at hpos ⊢
    exact hpos
  · by_cases hn : x ∈ N
    · have := hpos.mpr ⟨hn, hx⟩
      simp only [if_neg hx, if_pos hn, add_zero]
      omega
    · have : ¬ 0 < S.card := fun h => hn (hpos.mp h).1
      simp only [if_neg hx, if_neg hn, add_zero]
      omega

end NeighborPairing

/- Assemble independently paired stars into one family of cherries. -/

/-- A cherry is written in path order. The data type does not impose simplicity;
`pairedCherries_spec` gives distinct ends and the pools keep the center separate. -/
structure Cherry (V : Type*) where
  left : V
  center : V
  right : V
  deriving DecidableEq

/-- Put an oriented neighbor pair at center `b`, without identifying any pairs. -/
def Cherry.atCenter (b : V) : (V × V) ↪ Cherry V where
  toFun p := ⟨p.1, b, p.2⟩
  inj' := fun _ _ h => Prod.ext (congrArg Cherry.left h) (congrArg Cherry.right h)

omit [DecidableEq V] in
@[simp] theorem Cherry.mem_map_atCenter {b : V} {T : Finset (V × V)} {c : Cherry V} :
    c ∈ T.map (Cherry.atCenter b) ↔ c.center = b ∧ (c.left, c.right) ∈ T := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_map.mp h
    exact ⟨rfl, hp⟩
  · rintro ⟨hc, hp⟩
    exact mem_map.mpr ⟨_, hp, by cases c; cases hc; rfl⟩

section Family

variable (C : Finset V) {N : V → Finset V} (q : ∀ b, NeighborPairing (N b))

/-- All paired cut incidences, with the original center retained in each index. -/
def pairedCherries : Finset (Cherry V) := C.biUnion fun b => (q b).pairs.map (Cherry.atCenter b)

@[simp] theorem mem_pairedCherries {c : Cherry V} :
    c ∈ pairedCherries C q ↔ c.center ∈ C ∧ (c.left, c.right) ∈ (q c.center).pairs := by
  simp only [pairedCherries, mem_biUnion, Cherry.mem_map_atCenter]
  constructor
  · rintro ⟨b, hb, rfl, hp⟩
    exact ⟨hb, hp⟩
  · rintro ⟨hb, hp⟩
    exact ⟨_, hb, rfl, hp⟩

theorem pairedCherries_spec {c : Cherry V} (hc : c ∈ pairedCherries C q) :
    c.left ∈ N c.center ∧ c.center ∈ C ∧ c.right ∈ N c.center ∧ c.left ≠ c.right := by
  obtain ⟨hb, hp⟩ := (mem_pairedCherries C q).mp hc
  have h := (q c.center).ends_subset hp
  exact ⟨h (by simp [pairEnds]), hb, h (by simp [pairEnds]), (q _).distinct _ hp⟩

/-- The fiber at a fixed center is a copy of its oriented pairs. -/
theorem center_fiber {b : V} (hb : b ∈ C) :
    ((pairedCherries C q).filter fun c => c.center = b) = (q b).pairs.map (Cherry.atCenter b) := by
  ext c
  simp only [mem_filter, mem_pairedCherries, Cherry.mem_map_atCenter]
  constructor
  · rintro ⟨⟨_, hp⟩, rfl⟩
    exact ⟨rfl, hp⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨⟨hb, hp⟩, rfl⟩

theorem centerLoad_pairedCherries {b : V} (hb : b ∈ C) :
    centerLoad (pairedCherries C q) Cherry.center b = (N b).card / 2 := by
  rw [centerLoad, center_fiber C q hb, card_map, (q b).card_pairs]

theorem card_pairedCherries : (pairedCherries C q).card = ∑ b ∈ C, (N b).card / 2 := by
  calc
    _ = ∑ b ∈ C, centerLoad (pairedCherries C q) Cherry.center b :=
      card_eq_sum_card_fiberwise (fun _ hc => ((mem_pairedCherries C q).mp hc).1)
    _ = _ := sum_congr rfl fun _ hb => centerLoad_pairedCherries C q hb

/-- The singleton labels are exactly one per odd center. -/
theorem count_singles : ∑ b ∈ C, (q b).single.card = (C.filter fun b => (N b).card % 2 = 1).card := by
  rw [card_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [(q b).card_single]
  split <;> omega

/-- Exact accounting over all centers, counting paired incidences twice per cherry. -/
theorem count_pairedCherries :
    2 * (pairedCherries C q).card + (C.filter fun b => (N b).card % 2 = 1).card =
      ∑ b ∈ C, (N b).card := by
  rw [card_pairedCherries, ← count_singles C q, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun b _ => (q b).card_pairs ▸ (q b).count

/-- Multiplicity at a specified `(center, neighbor)` after assembling the stars. -/
theorem cherry_representations {b : V} (hb : b ∈ C) (x : V) :
    endLoad ((pairedCherries C q).filter fun c => c.center = b) Cherry.left Cherry.right x +
      (if x ∈ (q b).single then 1 else 0) = (if x ∈ N b then 1 else 0) := by
  rw [center_fiber C q hb, endLoad, filter_map, card_map]
  exact (q b).representations x

/-- Endpoint charges, including singleton labels. Thus the end load of the cherries
alone is bounded by the number of original neighbors on the center side. -/
theorem endLoad_add_singles (x : V) :
    endLoad (pairedCherries C q) Cherry.left Cherry.right x + (C.filter fun b => x ∈ (q b).single).card =
      (C.filter fun b => x ∈ N b).card := by
  let J := (pairedCherries C q).filter fun c => c.left = x ∨ c.right = x
  have byCenter : J.card = ∑ b ∈ C, endLoad (q b).pairs Prod.fst Prod.snd x := by
    calc
      _ = ∑ b ∈ C, (J.filter fun c => c.center = b).card :=
        card_eq_sum_card_fiberwise fun _ hc => ((mem_pairedCherries C q).mp (mem_filter.mp hc).1).1
      _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        dsimp only [J]
        rw [filter_comm, center_fiber C q hb, filter_map, card_map]
        rfl
  change J.card + _ = _
  rw [byCenter]
  simp only [card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun b _ => (q b).representations x

end Family

/- Specialization to the `Submission.Graph` cut and neighborhood conventions. -/

/-- The two undirected edges traversed by the cherry. -/
def Cherry.edges (c : Cherry V) : Finset (Sym2 V) := {s(c.center, c.left), s(c.center, c.right)}

/-- If `x` is not the center, the possible swap in `Sym2` does not yield a second
interpretation of the edge. -/
theorem Cherry.mem_edges_iff {c : Cherry V} {b x : V} (hx : x ≠ c.center) :
    s(b, x) ∈ c.edges ↔ c.center = b ∧ (c.left = x ∨ c.right = x) := by
  simp only [Cherry.edges, mem_insert, mem_singleton, Sym2.eq_iff, hx, and_false, or_false]
  grind

/-- The pairs produced on a disjoint cut are genuine simple length-two paths. -/
theorem cut_cherry_valid {E : Edges} {A C : Vert} (q : ∀ b, NeighborPairing (nb E A b))
    (hAC : Disjoint A C) {c : Cherry ℕ} (hc : c ∈ pairedCherries C q) :
    (cherryFootprint Cherry.left Cherry.center Cherry.right c).card = 3 ∧
      c.edges ⊆ E ∧ c.edges.card = 2 := by
  obtain ⟨hu, hb, hv, huv⟩ := pairedCherries_spec C q hc
  obtain ⟨huA, hue⟩ := mem_filter.mp hu
  obtain ⟨hvA, hve⟩ := mem_filter.mp hv
  have hub : c.left ≠ c.center := fun h => Finset.disjoint_left.mp hAC huA (h ▸ hb)
  have hbv : c.center ≠ c.right := fun h => Finset.disjoint_left.mp hAC hvA (h ▸ hb)
  have hne : s(c.center, c.left) ≠ s(c.center, c.right) :=
    fun h => huv ((Sym2.mkEmbedding c.center).injective h)
  refine ⟨by simp [cherryFootprint, hub, huv, hbv], ?_, card_pair hne⟩
  exact insert_subset hue (singleton_subset_iff.mpr hve)

/-- Count representations of an actual `Sym2` cut edge across *all* cherries, not
merely the pairs chosen at `b`. The possible odd label at `b` pays for exactly
the incidence that is missing from the cherries. -/
theorem cut_edge_representations {E : Edges} {A C : Vert} (q : ∀ b, NeighborPairing (nb E A b))
    (hAC : Disjoint A C) {b x : ℕ} (hb : b ∈ C) (hx : x ∈ A) :
    ((pairedCherries C q).filter fun c => s(b, x) ∈ c.edges).card +
      (if x ∈ (q b).single then 1 else 0) = (if s(b, x) ∈ E then 1 else 0) := by
  have hf : ((pairedCherries C q).filter fun c => s(b, x) ∈ c.edges) =
      (((pairedCherries C q).filter fun c => c.center = b).filter fun c => c.left = x ∨ c.right = x) := by
    ext c
    simp only [mem_filter, and_assoc, and_congr_right_iff]
    intro hc
    apply Cherry.mem_edges_iff
    intro h
    exact Finset.disjoint_left.mp hAC hx (h ▸ ((mem_pairedCherries C q).mp hc).1)
  rw [hf]
  simpa only [endLoad, nb, mem_filter, hx, true_and] using cherry_representations C q hb x

/-- For `x ∈ A`, its cut degree pays for all its cherry ends and all its singleton
labels, with equality. No global degree bound on the graph is required. -/
theorem cut_endLoad {E : Edges} {A C : Vert} (q : ∀ b, NeighborPairing (nb E A b))
    {x : ℕ} (hx : x ∈ A) :
    endLoad (pairedCherries C q) Cherry.left Cherry.right x + (C.filter fun b => x ∈ (q b).single).card =
      (nb E C x).card := by
  rw [endLoad_add_singles]
  congr 1
  ext b
  simp [nb, hx, Sym2.eq_swap (a := b) (b := x)]

/-- Two cut edges per cherry and one per odd outsider, exactly. If `A` and `C` are
disjoint then `ec E C A` counts distinct undirected edges. -/
theorem count_cut {E : Edges} {A C : Vert} (q : ∀ b, NeighborPairing (nb E A b)) :
    2 * (pairedCherries C q).card + (C.filter fun b => (nb E A b).card % 2 = 1).card = ec E C A :=
  count_pairedCherries C q

/-- Ready-to-use cluster packetting. Take `q := pair_neighbors E A` to choose the
pairing, or supply any previous pairing and keep its singleton labels unchanged. -/
theorem cluster_packets {E : Edges} {A C : Vert} (q : ∀ b, NeighborPairing (nb E A b))
    {B D : ℕ} (hB : 0 < B) (hAC : Disjoint A C) (hD : ∀ x ∈ A, (nb E C x).card ≤ D) :
    ∃ P : Finpartition (pairedCherries C q),
      IsPacketting P (cherryFootprint Cherry.left Cherry.center Cherry.right) B ∧
        P.parts.card ≤ 2 * D + A.card / 2 + 1 + (pairedCherries C q).card / B := by
  apply cherry_packets _ _ _ _ hB hAC
  · intro c hc
    obtain ⟨hu, hb, hv, _⟩ := pairedCherries_spec C q hc
    exact ⟨(filter_subset _ _) hu, hb, (filter_subset _ _) hv⟩
  · intro x hx
    have := cut_endLoad (C := C) q hx
    have := hD x hx
    omega
  · intro b hb
    rw [centerLoad_pairedCherries C q hb]
    exact Nat.div_le_div_right (card_le_card (filter_subset _ _))

end EG.Packets
