import Submission.TriplePartition

/-!
# Canonical labels for a three-block restriction

The eleven labels consist of two hole vertices followed by three ordered blocks
of size three.  In an arbitrary `TriplePartition.Frame` the chosen blocks need
not be intervals, so the labeling is increasing *within* each zone, not globally.
-/

namespace Erdos1020.TripleLabels
open Finset TriplePartition Shifts
open scoped FinsetFamily

/-- Zone zero is the hole. The three blocks have zones `1`, `2`, and `3`. -/
def zone (x : Fin 11) : ℕ := if x.val < 2 then 0 else 1 + (x.val - 2) / 3

def hole : Finset (Fin 11) := {0, 1}

def block (i : Fin 3) : Finset (Fin 11) := ![{2,3,4}, {5,6,7}, {8,9,10}] i

/-- The canonical zone coordinates: two hole positions, or a block and a position. -/
private def layout : (Fin 2 ⊕ Fin 3 × Fin 3) ≃ Fin 11 :=
  ((Equiv.refl (Fin 2)).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Position `a` of the canonical hole. -/
def holePos : Fin 2 ↪ Fin 11 := Function.Embedding.inl.trans layout.toEmbedding

/-- Position `a` of canonical block `i` has label `2 + 3*i + a`. -/
def blockPos (i : Fin 3) : Fin 3 ↪ Fin 11 :=
  ⟨fun a ↦ layout (.inr (i, a)), fun _ _ h ↦ congrArg Prod.snd (Sum.inr.inj (layout.injective h))⟩

/-- First position of a canonical block. -/
def arm (i : Fin 3) : Fin 11 := ![2,5,8] i

theorem arm_eq_blockPos (i : Fin 3) : arm i = blockPos i 0 := by revert i; decide

/-- The ordinary canonical blocks met by an edge (the hole is not counted). -/
def support (e : Finset (Fin 11)) : Finset (Fin 3) := univ.filter fun i ↦ ¬ Disjoint (block i) e

/-- The number of ordinary blocks met by an edge. -/
def width (e : Finset (Fin 11)) : ℕ := (support e).card

@[simp] theorem mem_support {e : Finset (Fin 11)} {i : Fin 3} :
    i ∈ support e ↔ ¬ Disjoint (block i) e := by simp [support]

@[simp] theorem holePos_val (a : Fin 2) : (holePos a).val = a.val := rfl

@[simp] theorem blockPos_val (i a : Fin 3) : (blockPos i a).val = 2 + 3*i.val + a.val := by
  change 2 + (a.val + 3*i.val) = _
  omega

@[simp] theorem arm_val (i : Fin 3) : (arm i).val = 2 + 3*i.val := by simp [arm_eq_blockPos]

@[simp] theorem zone_holePos (a : Fin 2) : zone (holePos a) = 0 := by simp [zone, a.isLt]

@[simp] theorem zone_blockPos (i a : Fin 3) : zone (blockPos i a) = i.val + 1 := by
  simp only [zone, blockPos_val]; split <;> omega

@[simp] theorem mem_hole {x : Fin 11} : x ∈ hole ↔ zone x = 0 := by revert x; decide

@[simp] theorem mem_block {x : Fin 11} {i : Fin 3} : x ∈ block i ↔ zone x = i.val + 1 := by
  revert x i; decide

theorem map_holePos_univ : univ.map holePos = hole := by decide

theorem map_blockPos_univ (i : Fin 3) : univ.map (blockPos i) = block i := by revert i; decide

private theorem label_cases (x : Fin 11) :
    (∃ a, x = holePos a) ∨ ∃ i a, x = blockPos i a := by
  obtain ⟨p, rfl⟩ := layout.surjective x
  rcases p with a | ⟨i, a⟩
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨i, a, rfl⟩

variable {s : ℕ} {L F : Finset (Finset (Fin (3*s+2)))}

/-- Increasing enumeration of the three chosen block indices. -/
def j (J : Finset (Fin s)) (hJ : J.card = 3) : Fin 3 ↪ Fin s :=
  (J.orderEmbOfFin hJ).toEmbedding

@[simp] theorem j_mem (J : Finset (Fin s)) (hJ : J.card = 3) (i : Fin 3) : j J hJ i ∈ J :=
  J.orderEmbOfFin_mem hJ i

theorem j_strictMono (J : Finset (Fin s)) (hJ : J.card = 3) : StrictMono (j J hJ) :=
  (J.orderEmbOfFin hJ).strictMono

@[simp] theorem map_j_univ (J : Finset (Fin s)) (hJ : J.card = 3) :
    univ.map (j J hJ) = J := J.map_orderEmbOfFin_univ hJ

section Labeling

variable (fr : Frame L F) (J : Finset (Fin s)) (hJ : J.card = 3)

/-- Place each zone independently using its increasing enumeration. Disjointness
of the frame pieces gives injectivity despite arbitrary interleaving of the zones. -/
private def place : (Fin 2 ⊕ Fin 3 × Fin 3) ↪ Fin (3*s+2) := by
  let H := fr.hole.orderEmbOfFin fr.hole_card
  let B (i : Fin 3) := (fr.block (j J hJ i)).orderEmbOfFin (fr.block_card _)
  let g (p : Fin 3 × Fin 3) := B p.1 p.2
  have memB (i a : Fin 3) : B i a ∈ fr.block (j J hJ i) := orderEmbOfFin_mem ..
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨k,b⟩ h
    change B i a = B k b at h
    have hik : i = k := by
      by_contra hn
      exact disjoint_left.mp (fr.block_disjoint ((j J hJ).injective.ne hn))
        (memB i a) (h ▸ memB k b)
    subst k
    exact congrArg (i, ·) ((B i).injective h)
  refine ⟨Sum.elim H g, H.injective.sumElim hg ?_⟩
  rintro a ⟨i,b⟩ h
  change H a = B i b at h
  exact disjoint_left.mp (fr.hole_disjoint _) (fr.hole.orderEmbOfFin_mem fr.hole_card a)
    (h ▸ memB i b)

/-- Embed the eleven labels as the hole and the increasing enumerations of the
three blocks of `J` (also listed in increasing order of their indices). -/
def t : Fin 11 ↪ Fin (3*s+2) := layout.symm.toEmbedding.trans (place fr J hJ)

@[simp] theorem t_holePos (a : Fin 2) :
    t fr J hJ (holePos a) = fr.hole.orderEmbOfFin fr.hole_card a := by
  change place fr J hJ (layout.symm (layout (.inl a))) = _
  rw [layout.symm_apply_apply]; rfl

@[simp] theorem t_blockPos (i a : Fin 3) :
    t fr J hJ (blockPos i a) = (fr.block (j J hJ i)).orderEmbOfFin (fr.block_card _) a := by
  change place fr J hJ (layout.symm (layout (.inr (i, a)))) = _
  rw [layout.symm_apply_apply]; rfl

/-- The order on each zone agrees with the ambient vertex order. -/
theorem lt_of_zone_eq {x y : Fin 11} (hz : zone x = zone y) (hxy : x < y) :
    t fr J hJ x < t fr J hJ y := by
  rcases label_cases x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩ <;>
      rcases label_cases y with ⟨b,rfl⟩ | ⟨k,b,rfl⟩
  · simpa only [t_holePos] using (fr.hole.orderEmbOfFin fr.hole_card).strictMono
      (show a < b from hxy)
  · simp at hz
  · simp at hz
  · have hik : i = k := Fin.ext (by simpa only [zone_blockPos, Nat.add_left_inj] using hz)
    subst k
    rw [t_blockPos, t_blockPos]
    apply ((fr.block (j J hJ i)).orderEmbOfFin (fr.block_card _)).strictMono
    change (blockPos i a).val < (blockPos i b).val at hxy
    simpa only [blockPos_val, Nat.add_lt_add_iff_left, Fin.lt_def] using hxy

@[simp] theorem map_hole : hole.map (t fr J hJ) = fr.hole := by
  rw [← map_holePos_univ, map_map]
  convert fr.hole.map_orderEmbOfFin_univ fr.hole_card using 2
  ext1 a; exact t_holePos fr J hJ a

@[simp] theorem map_block (i : Fin 3) : (block i).map (t fr J hJ) = fr.block (j J hJ i) := by
  rw [← map_blockPos_univ, map_map]
  convert (fr.block (j J hJ i)).map_orderEmbOfFin_univ (fr.block_card _) using 2
  ext1 a; exact t_blockPos fr J hJ i a

@[simp] theorem map_arm (i : Fin 3) : t fr J hJ (arm i) = fr.arm (j J hJ i) := by
  rw [arm_eq_blockPos, t_blockPos]
  let k := j J hJ i
  let B := (fr.block k).orderEmbOfFin (fr.block_card k)
  change B 0 = fr.arm k
  apply le_antisymm _ (fr.arm_min k _ (orderEmbOfFin_mem ..))
  obtain ⟨a, _, ha⟩ := mem_map.mp ((fr.block k).map_orderEmbOfFin_univ (fr.block_card k) ▸
    fr.arm_mem k : fr.arm k ∈ univ.map B.toEmbedding)
  exact (B.monotone (Fin.zero_le a)).trans_eq ha

/-- The entire canonical universe maps *onto* the desired restriction. -/
@[simp] theorem map_univ : univ.map (t fr J hJ) = fr.hole ∪ J.biUnion fr.block := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, _, rfl⟩ := mem_map.mp hy
    rcases label_cases x with ⟨a, rfl⟩ | ⟨i, a, rfl⟩
    · exact mem_union_left _ (by simp)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_, j_mem J hJ i, by simp⟩)
  · intro hy
    rcases mem_union.mp hy with h | h
    · rw [← map_hole fr J hJ] at h
      exact map_subset_map.mpr (subset_univ _) h
    · obtain ⟨k, hk, hy⟩ := mem_biUnion.mp h
      rw [← map_j_univ J hJ] at hk
      obtain ⟨i, _, rfl⟩ := mem_map.mp hk
      rw [← map_block fr J hJ i] at hy
      exact map_subset_map.mpr (subset_univ _) hy

/-- An arbitrary canonical edge maps entirely into the restriction. -/
theorem map_subset_region (e : Finset (Fin 11)) :
    e.map (t fr J hJ) ⊆ fr.hole ∪ J.biUnion fr.block := by
  rw [← map_univ fr J hJ]
  exact map_subset_map.mpr (subset_univ _)

theorem range_t : Set.range (t fr J hJ) = ↑(fr.hole ∪ J.biUnion fr.block) := by
  rw [← map_univ fr J hJ, coe_map, coe_univ, Set.image_univ]

/-- Any ambient edge in the restriction has a canonical preimage. The preimage
is unique by `Finset.map_injective`. -/
theorem subset_region_iff_exists_map (f : Finset (Fin (3*s+2))) :
    f ⊆ fr.hole ∪ J.biUnion fr.block ↔ ∃ e : Finset (Fin 11), e.map (t fr J hJ) = f := by
  rw [← map_univ fr J hJ, subset_map_iff]; simp [eq_comm]

@[simp] theorem t_mem_hole {x : Fin 11} : t fr J hJ x ∈ fr.hole ↔ x ∈ hole := by
  rw [← map_hole fr J hJ, mem_map']

@[simp] theorem t_mem_block {x : Fin 11} (i : Fin 3) :
    t fr J hJ x ∈ fr.block (j J hJ i) ↔ x ∈ block i := by
  rw [← map_block fr J hJ i, mem_map']

/-- No canonical image edge meets any unchosen block. -/
theorem disjoint_of_notMem (e : Finset (Fin 11)) {k : Fin s} (hk : k ∉ J) :
    Disjoint (e.map (t fr J hJ)) (fr.block k) := by
  apply Disjoint.mono_left (map_subset_region fr J hJ e)
  exact disjoint_union_left.mpr ⟨fr.hole_disjoint _, (disjoint_biUnion_left ..).mpr
    (fun i hi ↦ fr.block_disjoint (fun h ↦ hk (h ▸ hi)))⟩

/-- The edge-first version matches the convention of `TripleAverage.support`. -/
theorem map_support (e : Finset (Fin 11)) :
    (support e).map (j J hJ) = univ.filter fun i ↦ ¬ Disjoint (e.map (t fr J hJ)) (fr.block i) := by
  ext k
  by_cases hk : k ∈ J
  · rw [← map_j_univ J hJ] at hk
    obtain ⟨i, _, rfl⟩ := mem_map.mp hk
    simp only [mem_map', mem_support, mem_filter, mem_univ, true_and]
    rw [← map_block fr J hJ i, disjoint_map, disjoint_comm]
  · constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact (hk (j_mem J hJ i)).elim
    · intro h
      exact ((mem_filter.mp h).2 (disjoint_of_notMem fr J hJ e hk)).elim

/-- Equivalently, the ordinary blocks met are unchanged in block-first convention. -/
theorem map_support' (e : Finset (Fin 11)) :
    (support e).map (j J hJ) = univ.filter fun i ↦ ¬ Disjoint (fr.block i) (e.map (t fr J hJ)) := by
  simpa only [disjoint_comm] using map_support fr J hJ e

theorem width_map (e : Finset (Fin 11)) :
    width e = (univ.filter fun i ↦ ¬ Disjoint (e.map (t fr J hJ)) (fr.block i)).card := by
  rw [← map_support fr J hJ, card_map, width]

theorem width_map' (e : Finset (Fin 11)) :
    width e = (univ.filter fun i ↦ ¬ Disjoint (fr.block i) (e.map (t fr J hJ))).card := by
  rw [← map_support' fr J hJ, card_map, width]

end Labeling

section Pull

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The local family consists of full preimages of ambient edges, not traces
of ambient edges which could also use vertices outside the image. -/
def pull (T : α ↪ β) (A : Finset (Finset β)) : Finset (Finset α) :=
  univ.filter fun e ↦ e.map T ∈ A

@[simp] theorem mem_pull {T : α ↪ β} {A : Finset (Finset β)} {e : Finset α} :
    e ∈ pull T A ↔ e.map T ∈ A := by simp [pull]

@[simp] theorem pull_union [DecidableEq α] (T : α ↪ β) (A B : Finset (Finset β)) :
    pull T (A ∪ B) = pull T A ∪ pull T B := by ext; simp

@[simp] theorem pull_sdiff [DecidableEq α] (T : α ↪ β) (A B : Finset (Finset β)) :
    pull T (A \ B) = pull T A \ pull T B := by ext; simp

@[simp] theorem pull_powersetCard_univ [Fintype β] (T : α ↪ β) (r : ℕ) :
    pull T ((univ : Finset β).powersetCard r) = (univ : Finset α).powersetCard r := by
  ext; simp

/-- Image of a pulled family, with no multiplicities. -/
theorem map_pull (T : α ↪ β) (A : Finset (Finset β)) :
    (pull T A).map (mapEmbedding T).toEmbedding = A.filter (· ⊆ univ.map T) := by
  ext f
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_pull.mp he, map_subset_map.mpr (subset_univ _)⟩
  · intro h
    obtain ⟨hA, hf⟩ := mem_filter.mp h
    obtain ⟨e, _, rfl⟩ := subset_map_iff.mp hf
    exact mem_map.mpr ⟨e, mem_pull.mpr hA, rfl⟩

/-- Sum of arbitrary weights on the restricted ambient family. -/
theorem sum_pull {M : Type*} [AddCommMonoid M] (T : α ↪ β) (A : Finset (Finset β)) (w : Finset β → M) :
    (∑ e ∈ pull T A, w (e.map T)) = ∑ e ∈ A.filter (· ⊆ univ.map T), w e := by
  rw [← map_pull, sum_map]; rfl

theorem pull_sized (T : α ↪ β) {A : Finset (Finset β)} {r : ℕ} (hA : (A : Set (Finset β)).Sized r) :
    (pull T A : Set (Finset α)).Sized r := by
  intro e he
  simpa only [card_map] using hA (mem_pull.mp he)

/-- One-vertex extensions in a nested family pull back to one-vertex extensions. -/
theorem insert_mem_pull [DecidableEq α] [Fintype β] (T : α ↪ β) {A B : Finset (Finset β)} (h : ∂⁺ A ⊆ B)
    {e : Finset α} (he : e ∈ pull T A) {x : α} (hx : x ∉ e) : insert x e ∈ pull T B := by
  rw [mem_pull, map_insert]
  exact h (insert_mem_upShadow (mem_pull.mp he) (by simpa only [mem_map'] using hx))

theorem pull_nested [DecidableEq α] [Fintype β] (T : α ↪ β) {A B : Finset (Finset β)} (h : ∂⁺ A ⊆ B) :
    ∂⁺ (pull T A) ⊆ pull T B := by
  intro f hf
  obtain ⟨e, he, x, hx, rfl⟩ := mem_upShadow_iff.mp hf
  exact insert_mem_pull T h he hx

end Pull

section Matching

variable {α β : Type*}

/-- Embedding the vertices of every edge preserves and reflects matching size. -/
theorem hasMatching_map_iff (T : α ↪ β) (A : Finset (Finset α)) (k : ℕ) :
    HasMatching (A.map (mapEmbedding T).toEmbedding) k ↔ HasMatching A k := by
  constructor
  · rintro ⟨M, hM, hc, hd⟩
    obtain ⟨N, hN, rfl⟩ := subset_map_iff.mp hM
    refine ⟨N, hN, by simpa only [card_map] using hc, ?_⟩
    intro a ha b hb hab
    exact (disjoint_map T).mp (hd (mem_map_of_mem _ ha) (mem_map_of_mem _ hb)
      ((mapEmbedding T).injective.ne hab))
  · rintro ⟨M, hM, hc, hd⟩
    refine ⟨M.map (mapEmbedding T).toEmbedding, map_subset_map.mpr hM, by simpa only [card_map], ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    obtain ⟨f, hf, rfl⟩ := mem_map.mp hb
    exact (disjoint_map T).mpr (hd he hf (fun h ↦ hab (congrArg _ h)))

/-- Restricting before relabeling gives exactly the same matching predicate. -/
theorem hasMatching_pull_iff [Fintype α] [DecidableEq β] (T : α ↪ β) (A : Finset (Finset β)) (k : ℕ) :
    HasMatching (pull T A) k ↔ HasMatching (A.filter (· ⊆ univ.map T)) k := by
  rw [← map_pull, hasMatching_map_iff]

/-- A pairwise disjoint list of nonempty edges yields a matching of its full
length. Nonemptiness is essential: an empty edge might repeat in the list. -/
theorem hasMatching_of_list [DecidableEq α] {A : Finset (Finset α)} {l : List (Finset α)}
    (hA : ∀ e ∈ l, e ∈ A) (hne : ∀ e ∈ l, e.Nonempty) (hd : l.Pairwise Disjoint) :
    HasMatching A l.length := by
  have hn : l.Nodup := by
    apply hd.imp_of_mem
    rintro a b ha _ hab rfl
    exact (hne a ha).ne_empty (disjoint_self.mp hab)
  exact ⟨l.toFinset, fun _ he ↦ hA _ (List.mem_toFinset.mp he), List.toFinset_card_of_nodup hn,
    (List.pairwiseDisjoint_iff_coe_toFinset_pairwise_disjoint hn).mpr hd⟩

end Matching

section Transport

variable (fr : Frame L F) (J : Finset (Fin s)) (hJ : J.card = 3)

/-- Left shifts induce downward single-vertex replacements within each local zone. -/
theorem shift_mem_pull {A : Finset (Finset (Fin (3*s+2)))} (hs : LeftShifted A)
    {e : Finset (Fin 11)} (he : e ∈ pull (t fr J hJ) A) {x y : Fin 11} (hx : x ∈ e) (hy : y ∉ e)
    (hlt : y < x) (hz : zone y = zone x) : insert y (e.erase x) ∈ pull (t fr J hJ) A := by
  rw [mem_pull, map_insert, map_erase]
  exact leftShifted_iff.mp hs _ (mem_pull.mp he) _ _ (lt_of_zone_eq fr J hJ hz hlt)
    (mem_map_of_mem _ hx) (fun h ↦ hy ((mem_map' _).mp h))

/-- A triple disjoint from the canonical hole inherits an arm witness at one
of its vertices. No assertion about the order *between* zones is used. -/
theorem edge_arm_pull {e : Finset (Fin 11)} (he : e ∈ pull (t fr J hJ) F) (hd : Disjoint e hole) :
    ∃ x ∈ e, insert x hole ∈ pull (t fr J hJ) F := by
  obtain ⟨b, hb, _, hbF⟩ := fr.edge_arm _ (mem_pull.mp he)
    (by rw [← map_hole fr J hJ]; exact (disjoint_map _).mpr hd.symm)
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hb
  exact ⟨x, hx, by simpa only [mem_pull, map_insert, map_hole] using hbF⟩

/-- The exact three-block restriction has no four-edge matching: a fourth
edge would contradict `Frame.noMatching_restrict` after relabeling. -/
theorem noMatching_pull (ha : Admissible (s+1) L F) :
    ¬ HasMatching (pull (t fr J hJ) L ∪ pull (t fr J hJ) F) 4 := by
  rw [← pull_union, hasMatching_pull_iff, map_univ]
  simpa only [hJ] using fr.noMatching_restrict ha J

/-- The list formulation, with one local pair and three local triples. -/
theorem noPartition_pull (ha : Admissible (s+1) L F) {a b c d : Finset (Fin 11)}
    (ha' : a ∈ pull (t fr J hJ) L) (hb : b ∈ pull (t fr J hJ) F)
    (hc : c ∈ pull (t fr J hJ) F) (hd : d ∈ pull (t fr J hJ) F) : ¬ [a,b,c,d].Pairwise Disjoint := by
  intro hp
  let T := t fr J hJ
  have hm : ∀ e ∈ [a,b,c,d], e ∈ pull T L ∪ pull T F := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_union_left _ ha'
    · exact mem_union_right _ hb
    · exact mem_union_right _ hc
    · exact mem_union_right _ hd
  apply noMatching_pull fr J hJ ha
  apply hasMatching_of_list hm _ hp
  intro e he
  apply card_pos.mp
  rcases mem_union.mp (hm e he) with h | h
  · rw [pull_sized T ha.pairs h]; decide
  · rw [pull_sized T ha.triples h]; decide

/-- Reindex a sum of arbitrary width-dependent weights over the canonical
family. The right side is the actual restriction of the ambient family. -/
theorem sum_pull_width {M : Type*} [AddCommMonoid M] (A : Finset (Finset (Fin (3*s+2)))) (w : ℕ → M) :
    (∑ e ∈ pull (t fr J hJ) A, w (width e)) = ∑ e ∈ A.filter (· ⊆ fr.hole ∪ J.biUnion fr.block),
      w ((univ.filter fun i ↦ ¬ Disjoint e (fr.block i)).card) := by
  simp_rw [width_map fr J hJ]
  simpa only [map_univ] using sum_pull (t fr J hJ) A
    (fun e ↦ w ((univ.filter fun i ↦ ¬ Disjoint e (fr.block i)).card))

/-- Block-first version of `sum_pull_width`. -/
theorem sum_pull_width' {M : Type*} [AddCommMonoid M] (A : Finset (Finset (Fin (3*s+2)))) (w : ℕ → M) :
    (∑ e ∈ pull (t fr J hJ) A, w (width e)) = ∑ e ∈ A.filter (· ⊆ fr.hole ∪ J.biUnion fr.block),
      w ((univ.filter fun i ↦ ¬ Disjoint (fr.block i) e).card) := by
  simpa only [disjoint_comm] using sum_pull_width fr J hJ A w

end Transport

end Erdos1020.TripleLabels
