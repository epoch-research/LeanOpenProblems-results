import Submission.LocalDefs

/-! # Capped bridge packings

A packing is local to an ordered pair of class indices. A maximum-cardinality
packing subject to the two caps in particular cannot accept another bridge.
If it misses the size target, its saturated vertices and used edges therefore
block every bridge of that pair. Reversal transports the whole packing to the
opposite orientation without changing the loads or the underlying edges.
-/

namespace EG184.Local.StocksBuild

variable {t : ℕ} {A S : Finset ℕ} {E : Edges}

/-- Only length-one edges and length-two paths through the independent side
are tested. Both ends are active, even in stocks subsequently used in reverse. -/
inductive Bridge (C : Classes t A S E) (i j : ℕ) : Word → Prop
  | direct {x y : ℕ} (hx : x ∈ S \ C.hubs) (hy : y ∈ S \ C.hubs)
      (hi : C.idx x = i) (hj : C.idx y = j) (hne : x ≠ y) (he : s(x,y) ∈ E) :
      Bridge C i j [x,y]
  | viaLow {x z y : ℕ} (hx : x ∈ S \ C.hubs) (hy : y ∈ S \ C.hubs) (hz : z ∈ A \ S)
      (hi : C.idx x = i) (hj : C.idx y = j) (hne : x ≠ y)
      (he₁ : s(x,z) ∈ E) (he₂ : s(z,y) ∈ E) : Bridge C i j [x,z,y]

variable {C : Classes t A S E} {i j : ℕ} {w : Word} {B : Finset Word}

lemma edges_pair (x y : ℕ) : edgeSet [x,y] = {s(x,y)} := by
  change [s(x,y)].toFinset = _
  simp

lemma edges_triple (x z y : ℕ) : edgeSet [x,z,y] = {s(x,z), s(z,y)} := by
  change [s(x,z), s(z,y)].toFinset = _
  simp

lemma Bridge.valid (h : Bridge C i j w) (hSA : S ⊆ A) :
    (2 ≤ w.length ∧ w.length ≤ 3) ∧ w.Nodup ∧ w.toFinset ⊆ A \ C.hubs ∧ edgeSet w ⊆ E ∧
      w.headD 0 ∈ S \ C.hubs ∧ w.getLastD 0 ∈ S \ C.hubs ∧
      C.idx (w.headD 0) = i ∧ C.idx (w.getLastD 0) = j := by
  have active {x : ℕ} (hx : x ∈ S \ C.hubs) : x ∈ A \ C.hubs :=
    Finset.mem_sdiff.mpr ⟨hSA (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  cases h with
  | direct hx hy hi hj hne he =>
    exact ⟨by simp, by simp [hne], by simp [Finset.insert_subset_iff, active hx, active hy],
      by simp [edges_pair, he], hx, hy, hi, hj⟩
  | @viaLow x z y hx hy hz hi hj hne he₁ he₂ =>
    have hzS := (Finset.mem_sdiff.mp hz).2
    have hxz : x ≠ z := fun h => hzS (h ▸ (Finset.mem_sdiff.mp hx).1)
    have hzy : z ≠ y := fun h => hzS (h ▸ (Finset.mem_sdiff.mp hy).1)
    have low : z ∈ A \ C.hubs := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h => hzS (C.hubs_sub h)⟩
    exact ⟨by simp, by simp [hne, hxz, hzy], by simp [Finset.insert_subset_iff, active hx, active hy, low],
      by simp [edges_triple, Finset.insert_subset_iff, he₁, he₂], hx, hy, hi, hj⟩

lemma Bridge.reverse (h : Bridge C i j w) : Bridge C j i w.reverse := by
  cases h with
  | @direct x y hx hy hi hj hne he =>
    exact .direct hy hx hj hi hne.symm (Sym2.eq_swap ▸ he)
  | @viaLow x z y hx hy hz hi hj hne he₁ he₂ =>
    exact .viaLow hy hx hz hj hi hne.symm (Sym2.eq_swap ▸ he₂) (Sym2.eq_swap ▸ he₁)

lemma Bridge.edges_reverse (h : Bridge C i j w) : edgeSet w.reverse = edgeSet w := by
  cases h with
  | @direct x y =>
    change edgeSet [y,x] = edgeSet [x,y]
    rw [edges_pair, edges_pair, Sym2.eq_swap (a := y)]
  | @viaLow x z y =>
    change edgeSet [y,z,x] = edgeSet [x,z,y]
    rw [edges_triple, edges_triple, Sym2.eq_swap (a := y) (b := z), Sym2.eq_swap (a := z) (b := x)]
    exact Finset.pair_comm ..

lemma Bridge.edge_nonempty (h : Bridge C i j w) : (edgeSet w).Nonempty := by
  cases h <;> simp [edges_pair, edges_triple]

lemma Bridge.edge_card (h : Bridge C i j w) : (edgeSet w).card ≤ 2 := by
  cases h with
  | direct => simp [edges_pair]
  | viaLow => rw [edges_triple]; exact Finset.card_le_two

/-- Visits count words, not occurrences of a letter. -/
def visits (B : Finset Word) (z : ℕ) := (B.filter fun w => z ∈ w).card

def used (B : Finset Word) : Edges := B.biUnion edgeSet

def saturated (t : ℕ) (A : Finset ℕ) (B : Finset Word) :=
  A.filter fun z => t^930 ≤ visits B z

structure Packed (C : Classes t A S E) (i j : ℕ) (B : Finset Word) : Prop where
  card_le : B.card ≤ t^1025
  load : ∀ z, visits B z ≤ t^930
  disj : (B : Set Word).PairwiseDisjoint edgeSet
  bridge : ∀ w ∈ B, Bridge C i j w

lemma Packed.ok (h : Packed C i j B) (hSA : S ⊆ A) (hfull : t^1025 ≤ B.card) :
    StockOK t A S E C i j B :=
  ⟨hfull, h.card_le, h.load, h.disj, fun w hw => (h.bridge w hw).valid hSA⟩

def reversed (B : Finset Word) := B.image List.reverse

lemma card_reversed (B : Finset Word) : (reversed B).card = B.card :=
  Finset.card_image_of_injective _ List.reverse_injective

lemma Packed.reverse (h : Packed C i j B) : Packed C j i (reversed B) := by
  refine ⟨(card_reversed _).le.trans h.card_le, ?_, ?_, ?_⟩
  · intro z
    simpa only [visits, reversed, Finset.filter_image, List.mem_reverse,
      Finset.card_image_of_injective _ List.reverse_injective] using h.load z
  · intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (edgeSet u.reverse) (edgeSet v.reverse)
    rw [(h.bridge u hu).edges_reverse, (h.bridge v hv).edges_reverse]
    exact h.disj hu hv (fun eq => hab (congrArg _ eq))
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact (h.bridge u hu).reverse

private lemma packed_empty (C : Classes t A S E) (i j : ℕ) : Packed C i j ∅ :=
  ⟨by simp, by simp [visits], by simp, by simp⟩

/-- Maximize over the finite interval of possible *cardinalities*, so that
no enumeration of all words is required. -/
private lemma exists_max_packed (C : Classes t A S E) (i j : ℕ) :
    ∃ B, Packed C i j B ∧ ∀ B', Packed C i j B' → B'.card ≤ B.card := by
  classical
  let N := (Finset.range (t^1025+1)).filter (fun n => ∃ B, Packed C i j B ∧ B.card = n)
  have mem (B : Finset Word) (h : Packed C i j B) : B.card ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.card_le), B, h, rfl⟩
  obtain ⟨n, hn, hmax⟩ := N.exists_max_image id ⟨_, mem _ (packed_empty C i j)⟩
  obtain ⟨B, hB, rfl⟩ := (Finset.mem_filter.mp hn).2
  exact ⟨B, hB, fun B' hB' => hmax _ (mem B' hB')⟩

noncomputable def raw (C : Classes t A S E) (i j : ℕ) : Finset Word :=
  Classical.choose (exists_max_packed C i j)

lemma raw_packed (C : Classes t A S E) (i j : ℕ) : Packed C i j (raw C i j) :=
  (Classical.choose_spec (exists_max_packed C i j)).1

/-- A weak maximum packing blocks every bridge, at a saturated vertex or at a
used edge. Equivalently, an unblocked bridge certifies fullness. -/
lemma full_of_fresh (hSA : S ⊆ A) (hw : Bridge C i j w)
    (hv : ∀ z ∈ w, z ∉ saturated t A (raw C i j))
    (he : Disjoint (edgeSet w) (used (raw C i j))) : t^1025 ≤ (raw C i j).card := by
  classical
  let B := raw C i j
  have pack : Packed C i j B := raw_packed C i j
  have hdis : ∀ u ∈ B, Disjoint (edgeSet w) (edgeSet u) :=
    (Finset.disjoint_biUnion_right _ _ _).mp he
  have fresh : w ∉ B := by
    intro hwB
    obtain ⟨e, h⟩ := hw.edge_nonempty
    exact Finset.disjoint_left.mp (hdis w hwB) h h
  have hvisit {z : ℕ} (hz : z ∈ w) : visits B z < t^930 := by
    have hza := (hw.valid hSA).2.2.1 (List.mem_toFinset.mpr hz)
    exact lt_of_not_ge (fun hn => hv z hz (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hza).1, hn⟩))
  by_contra! hlt
  have enlarged : Packed C i j (insert w B) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh]; exact hlt
    · intro z
      by_cases hz : z ∈ w
      · rw [visits, Finset.filter_insert, if_pos hz]
        exact (Finset.card_insert_le ..).trans (hvisit hz)
      · simpa [visits, Finset.filter_insert, hz] using pack.load z
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨pack.disj, fun u hu _ => hdis u hu⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hw
      · exact pack.bridge _ hu
  have hn := (Classical.choose_spec (exists_max_packed C i j)).2 _ enlarged
  change (insert w B).card ≤ B.card at hn
  rw [Finset.card_insert_of_notMem fresh] at hn
  omega

lemma Packed.used_sub (h : Packed C i j B) (hSA : S ⊆ A) : used B ⊆ E := by
  intro e he
  obtain ⟨w, hw, hwe⟩ := Finset.mem_biUnion.mp he
  exact ((h.bridge w hw).valid hSA).2.2.2.1 hwe

lemma Packed.used_card (h : Packed C i j B) : (used B).card ≤ t^1025 * 2 :=
  (Finset.card_biUnion_le_card_mul B edgeSet 2 (fun w hw => (h.bridge w hw).edge_card)).trans
    (Nat.mul_le_mul_right 2 h.card_le)

/-- Double-count incidences between saturated vertices and packed bridges. -/
lemma Packed.saturated_card (h : Packed C i j B) (ht : 0 < t) (hSA : S ⊆ A) :
    (saturated t A B).card ≤ t^95 * 3 := by
  have hcount : (saturated t A B).card * t^930 ≤ B.card * 3 := by
    apply Finset.card_mul_le_card_mul (fun (z : ℕ) (w : Word) => z ∈ w)
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · intro w hw
      have sub : Finset.bipartiteBelow (fun (z : ℕ) (v : Word) => z ∈ v) (saturated t A B) w ⊆ w.toFinset :=
        fun z hz => List.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
      exact (Finset.card_le_card sub).trans ((List.toFinset_card_le w).trans ((h.bridge w hw).valid hSA).1.2)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 930)
  calc
    _ ≤ B.card * 3 := hcount
    _ ≤ t^1025 * 3 := Nat.mul_le_mul_right _ h.card_le
    _ = (t^95 * 3) * t^930 := by rw [Nat.mul_right_comm, ← pow_add]

end EG184.Local.StocksBuild
