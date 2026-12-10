import Submission.Stages

/-! Maximal disjoint rich groups in the still-unmarked vertices, and an independent
application of `HubPool` at each level. Codegrees are always taken in `E`. -/
namespace EG184.Marking
open Finset

/-- A one-level packing in the available vertex set `D`. -/
structure Packing (E : ES) (D : Block) (t M : ℕ) (J : Family) : Prop where
  sub : J.biUnion id ⊆ D
  dis : (J : Set Block).PairwiseDisjoint id
  group : ∀ B ∈ J, B.card = t ∧ Rich E M B
  maximal : ∀ B ⊆ D \ J.biUnion id, Rich E M B → B.card < t

private theorem exists_packing (E : ES) (D : Block) (t M : ℕ) (ht : 0 < t) :
    ∃ J, Packing E D t M J := by
  classical
  let C := (powersetCard t D).filter (Rich E M)
  let P := C.powerset.filter fun (J : Family) => (J : Set Block).PairwiseDisjoint id
  have h0 : (∅ : Family) ∈ P := by simp [P]
  obtain ⟨J, hJ, hmax⟩ := P.exists_max_image Finset.card ⟨∅, h0⟩
  obtain ⟨hJC, hdis⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hJC
  have hB {B : Block} (h : B ∈ J) : B ⊆ D ∧ B.card = t ∧ Rich E M B := by
    obtain ⟨hc, hr⟩ := mem_filter.mp (hsub h)
    exact ⟨(mem_powersetCard.mp hc).1, (mem_powersetCard.mp hc).2, hr⟩
  refine ⟨J, biUnion_subset.mpr (fun B h => (hB h).1), hdis, fun B h => (hB h).2, ?_⟩
  intro B hBD hr
  by_contra! hlarge
  -- Richness is hereditary: even a larger rich set would supply one more t-set.
  obtain ⟨F, hFB, hFt⟩ := exists_subset_card_eq hlarge
  have hF := hFB.trans hBD
  have hFC : F ∈ C := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hF.trans sdiff_subset, hFt⟩,
    fun x hx y hy hxy => hr x (hFB hx) y (hFB hy) hxy⟩
  have hfresh (x : ℕ) (hx : x ∈ F) : x ∉ J.biUnion id := (mem_sdiff.mp (hF hx)).2
  have hn : F ∉ J := by
    intro h
    obtain ⟨x, hx⟩ := card_pos.mp (ht.trans_eq hFt.symm)
    exact hfresh x hx (mem_biUnion.mpr ⟨F, h, hx⟩)
  have hP : insert F J ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hFC hsub), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hdis, fun B hB _ => disjoint_left.mpr fun x hx hxB =>
      hfresh x hx (mem_biUnion.mpr ⟨B, hB, hxB⟩)⟩
  have := hmax _ hP
  simp [card_insert_of_notMem hn] at this

/-- Feed each packing function the complement of the union at strictly earlier levels. -/
private noncomputable def packSeq {l : ℕ} (f : Fin l → Block → Family) (A : Block)
    (i : Fin l) : Family :=
  f i (A \ (Iio i).attach.biUnion fun j => (packSeq f A j.1).biUnion id)
termination_by i.val
decreasing_by exact (mem_Iio.mp j.2 : j.1 < i)

private theorem packed_levels {l b : ℕ} (s : Scales l b) (E : ES) (A : Block)
    (hp : ∀ i, 0 < s.p i) : ∃ gr : Fin l → Family, ∀ i,
      Packing E (A \ (Iio i).biUnion fun j => (gr j).biUnion id) ((s.p i)^16) ((s.p i)^100) (gr i) := by
  choose f hf using fun (i : Fin l) (D : Block) =>
    exists_packing E D ((s.p i)^16) ((s.p i)^100) (pow_pos (hp i) _)
  let gr := packSeq f A
  refine ⟨gr, fun i => ?_⟩
  have hi : gr i = f i (A \ (Iio i).biUnion fun j => (gr j).biUnion id) := by
    change packSeq f A i = _
    rw [packSeq]
    exact congrArg (fun U : Block => f i (A \ U)) (attach_biUnion (f := fun j => (gr j).biUnion id))
  rw [hi]
  exact hf i _

/-- Marks before adding the outgoing lists and their reserve. -/
structure Prepared {l b : ℕ} (s : Scales l b) (m : Marks l) (E : ES) (A : Block) : Prop where
  packed : ∀ i, Packing E (A \ (Iio i).biUnion m.U) ((s.p i)^16) ((s.p i)^100) (m.gr i)
  poolSub : ∀ i, m.pool i ⊆ A
  badSub : ∀ i, m.bad i ⊆ A
  poolSize : ∀ i, (m.pool i).card * (s.p i)^60 ≤ A.card
  badSize : ∀ i, (m.bad i).card * (s.p i)^4 ≤ A.card
  good : ∀ i B, B ∈ m.gr i → B ⊆ m.bad i ∨ ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
    16*(s.p i)^4 ≤ ((nb E x ∩ nb E y) ∩ m.pool i).card

variable {l b : ℕ} {s : Scales l b} {m : Marks l} {E : ES} {A : Block}

lemma Prepared.subU (h : Prepared s m E A) (i : Fin l) : m.U i ⊆ A :=
  (h.packed i).sub.trans sdiff_subset

lemma Prepared.disU (h : Prepared s m E A) : Set.univ.PairwiseDisjoint m.U := by
  have apart {i j : Fin l} (hij : i < j) : Disjoint (m.U i) (m.U j) :=
    disjoint_left.mpr fun x hxi hxj => (mem_sdiff.mp ((h.packed j).sub hxj)).2
      (mem_biUnion.mpr ⟨i, mem_Iio.mpr hij, hxi⟩)
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  exacts [apart hlt, (apart hgt).symm]

lemma Prepared.maximal (h : Prepared s m E A) (i : Fin l) (B : Block) (hB : B ⊆ A \ m.Z i)
    (hr : Rich E ((s.p i)^100) B) : B.card < (s.p i)^16 := by
  apply (h.packed i).maximal B _ hr
  intro x hx
  obtain ⟨hxA, hxZ⟩ := mem_sdiff.mp (hB hx)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxA, fun hold => hxZ ?_⟩, fun hnow => hxZ ?_⟩
  · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hold
    exact mem_biUnion.mpr ⟨j, mem_Iic.mpr (mem_Iio.mp hj).le, hxj⟩
  · exact mem_biUnion.mpr ⟨i, mem_Iic.mpr le_rfl, hnow⟩

/-- The pool threshold is also sufficient for preparation: apply `HubPool` separately
at every scale, after choosing all groups. Unused fields will be filled by the lift. -/
theorem prepare_of_pool (pool : HubPool) : ∃ b0, ∀ {l b : ℕ} (s : Scales l b) (E : ES) (A : Block),
    b0 ≤ b → 64 ≤ b → verts E ⊆ A → ∃ m, Prepared s m E A := by
  classical
  obtain ⟨b0, hpool⟩ := pool
  refine ⟨b0, ?_⟩
  intro l b s E A hb hb64 hA
  have htwo (i : Fin l) : 2 ≤ s.p i := (show 2 ≤ b by omega).trans (s.low i)
  obtain ⟨gr, hg⟩ := packed_levels s E A (fun i => lt_of_lt_of_le (by decide : 0 < 2) (htwo i))
  have hit (i : Fin l) := hpool E A (gr i) (s.p i) hA (hb.trans (s.low i)) (htwo i)
    ((hg i).sub.trans sdiff_subset) (hg i).dis (hg i).group
  choose R W hR hW hcR hcW hgood using hit
  exact ⟨⟨gr, R, W, fun _ => ∅, fun _ => ∅⟩, hg, hR, hW, hcR, hcW, hgood⟩

end EG184.Marking
