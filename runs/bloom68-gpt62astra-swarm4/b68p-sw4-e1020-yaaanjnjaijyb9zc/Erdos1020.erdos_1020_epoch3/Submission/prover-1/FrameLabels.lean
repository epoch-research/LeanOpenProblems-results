import Submission.Frames
import Submission.TripleLabels
import Submission.Width

/-!
# Block-first labels and width transfer for minimum-gap frames

Pulling back to `m` blocks in rank `r` uses labels `0,...,m*r-1` in ordinary
blocks, followed by `r-1` hole labels. The embedding is increasing on each
piece, not necessarily on the whole label set. In the one-arm case we also
transport the **global** inequalities from every hole or center to every
noncenter outside the hole. `Panel` packages the local structural hypotheses.
`twoLayer_of_local` is the certificate-independent interface to width averaging.
-/

namespace Erdos1020.FrameLabels
open Finset Frames Shifts
open scoped FinsetFamily

-- Use the existing rank-independent pullback API (full preimages, not traces).
export TripleLabels (pull mem_pull pull_union pull_sdiff pull_powersetCard_univ
  map_pull sum_pull pull_sized insert_mem_pull pull_nested hasMatching_map_iff
  hasMatching_pull_iff hasMatching_of_list)

/-- Block labels first, hole last. In rank four on four blocks this is `Fin 19`. -/
abbrev Label (r m : ℕ) := Fin (m*r+(r-1))

private def layout (r m : ℕ) : ((Fin m × Fin r) ⊕ Fin (r-1)) ≃ Label r m :=
  (finProdFinEquiv.sumCongr (Equiv.refl (Fin (r-1)))).trans finSumFinEquiv

/-- Position `a` in block `i` has label `r*i + a`. -/
def blockPos {r m : ℕ} (i : Fin m) : Fin r ↪ Label r m :=
  ⟨fun a ↦ layout r m (.inl (i,a)),
    fun _ _ h ↦ congrArg Prod.snd (Sum.inl.inj ((layout r m).injective h))⟩

/-- Position `a` in the hole has label `m*r + a`. -/
def holePos (r m : ℕ) : Fin (r-1) ↪ Label r m := Function.Embedding.inr.trans (layout r m).toEmbedding

@[simp] theorem blockPos_val {r m : ℕ} (i : Fin m) (a : Fin r) :
    (blockPos i a).val = r*i.val+a.val := by change a.val+r*i.val = _; omega

@[simp] theorem holePos_val {r m : ℕ} (a : Fin (r-1)) : (holePos r m a).val = m*r+a.val := rfl

/-- Ordinary zones `0,...,m-1`, and zone `m` for the hole. -/
def zone {r m : ℕ} (x : Label r m) : ℕ := x.val / r

@[simp] theorem zone_blockPos {r m : ℕ} (i : Fin m) (a : Fin r) :
    zone (blockPos i a) = i.val := by
  rw [zone, blockPos_val, Nat.mul_add_div (Nat.zero_lt_of_lt a.isLt), Nat.div_eq_of_lt a.isLt, Nat.add_zero]

@[simp] theorem zone_holePos {r m : ℕ} (a : Fin (r-1)) : zone (holePos r m a) = m := by
  have ha := a.isLt
  rw [zone, holePos_val, Nat.mul_comm m r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- The ordinary block indexed by `i`. -/
def block (r : ℕ) {m : ℕ} (i : Fin m) : Finset (Label r m) := univ.map (blockPos i)

def hole (r m : ℕ) : Finset (Label r m) := univ.map (holePos r m)

def arm (r : ℕ) [NeZero r] {m : ℕ} (i : Fin m) : Label r m := blockPos i 0

@[simp] theorem arm_val (r : ℕ) [NeZero r] {m : ℕ} (i : Fin m) : (arm r i).val = r*i.val := by simp [arm]

/-- Full local support vector, not counting the hole as a block. -/
def support {r m : ℕ} (e : Finset (Label r m)) : Finset (Fin m) := Width.blockSupport (block r) e

def width {r m : ℕ} (e : Finset (Label r m)) : ℕ := (support e).card

/-- Exhaustion by the displayed positions (in particular there are no unused labels). -/
theorem label_cases {r m : ℕ} (x : Label r m) :
    (∃ a, x = holePos r m a) ∨ ∃ i a, x = blockPos i a := by
  obtain ⟨p,rfl⟩ := (layout r m).surjective x
  rcases p with ⟨i,a⟩ | a
  · exact Or.inr ⟨i,a,rfl⟩
  · exact Or.inl ⟨a,rfl⟩

@[simp] theorem mem_block_iff_zone {r m : ℕ} {i : Fin m} {x : Label r m} :
    x ∈ block r i ↔ zone x = i.val := by
  constructor
  · intro h; obtain ⟨a,-,rfl⟩ := mem_map.mp h; exact zone_blockPos i a
  · intro hz
    rcases label_cases x with ⟨a,rfl⟩ | ⟨j,a,rfl⟩
    · rw [zone_holePos] at hz; omega
    · rw [zone_blockPos] at hz; obtain rfl := Fin.ext hz
      exact mem_map.mpr ⟨a,mem_univ _,rfl⟩

@[simp] theorem mem_hole_iff_zone {r m : ℕ} {x : Label r m} :
    x ∈ hole r m ↔ zone x = m := by
  constructor
  · intro h; obtain ⟨a,-,rfl⟩ := mem_map.mp h; exact zone_holePos a
  · intro hz
    rcases label_cases x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩
    · exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
    · rw [zone_blockPos] at hz; omega

/-- Increasing enumeration of the chosen block indices. -/
def j {s m : ℕ} (J : Finset (Fin s)) (hJ : J.card = m) : Fin m ↪ Fin s :=
  (J.orderEmbOfFin hJ).toEmbedding

@[simp] theorem j_mem {s m : ℕ} (J : Finset (Fin s)) (hJ : J.card = m) (i : Fin m) : j J hJ i ∈ J :=
  J.orderEmbOfFin_mem hJ i

theorem j_strictMono {s m : ℕ} (J : Finset (Fin s)) (hJ : J.card = m) : StrictMono (j J hJ) :=
  (J.orderEmbOfFin hJ).strictMono

@[simp] theorem map_j_univ {s m : ℕ} (J : Finset (Fin s)) (hJ : J.card = m) :
    univ.map (j J hJ) = J := J.map_orderEmbOfFin_univ hJ

section Labeling
variable {r s m : ℕ} {L F : Finset (Finset (V r s))}
variable (fr : Frame r s L F) (J : Finset (Fin s)) (hJ : J.card = m)

private def place : ((Fin m × Fin r) ⊕ Fin (r-1)) ↪ V r s := by
  let H := fr.hole.orderEmbOfFin fr.hole_card
  let B (i : Fin m) := (fr.block (j J hJ i)).orderEmbOfFin (fr.block_card _)
  let g (p : Fin m × Fin r) := B p.1 p.2
  have memB (i : Fin m) (a : Fin r) : B i a ∈ fr.block (j J hJ i) := orderEmbOfFin_mem ..
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨k,b⟩ h
    change B i a = B k b at h
    have hik : i = k := by
      by_contra hn
      exact disjoint_left.mp (fr.block_disjoint ((j J hJ).injective.ne hn))
        (memB i a) (h ▸ memB k b)
    subst k
    exact congrArg (i, ·) ((B i).injective h)
  refine ⟨Sum.elim g H, hg.sumElim H.injective ?_⟩
  rintro ⟨i,b⟩ a h
  change B i b = H a at h
  exact disjoint_left.mp (fr.hole_disjoint _) (fr.hole.orderEmbOfFin_mem fr.hole_card a)
    (h ▸ memB i b)

/-- The zonewise increasing embedding of the block-first local labels. -/
def emb : Label r m ↪ V r s := (layout r m).symm.toEmbedding.trans (place fr J hJ)

@[simp] theorem emb_holePos (a : Fin (r-1)) :
    emb fr J hJ (holePos r m a) = fr.hole.orderEmbOfFin fr.hole_card a := by
  change place fr J hJ ((layout r m).symm (layout r m (.inr a))) = _
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem emb_blockPos (i : Fin m) (a : Fin r) :
    emb fr J hJ (blockPos i a) = (fr.block (j J hJ i)).orderEmbOfFin (fr.block_card _) a := by
  change place fr J hJ ((layout r m).symm (layout r m (.inl (i,a)))) = _
  rw [Equiv.symm_apply_apply]; rfl

/-- Indices agree with the ambient order on each zone, including the hole. -/
theorem lt_of_zone_eq {x y : Label r m} (hz : zone x = zone y) (hxy : x < y) :
    emb fr J hJ x < emb fr J hJ y := by
  rcases label_cases x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩ <;>
      rcases label_cases y with ⟨b,rfl⟩ | ⟨k,b,rfl⟩
  · simp only [emb_holePos]
    apply (fr.hole.orderEmbOfFin fr.hole_card).strictMono
    simpa only [Fin.lt_def, holePos_val, Nat.add_lt_add_iff_left] using hxy
  · rw [zone_holePos,zone_blockPos] at hz; omega
  · rw [zone_blockPos,zone_holePos] at hz; omega
  · have hik : i = k := Fin.ext (by simpa only [zone_blockPos] using hz)
    subst k
    rw [emb_blockPos,emb_blockPos]
    apply ((fr.block (j J hJ i)).orderEmbOfFin (fr.block_card _)).strictMono
    simpa only [Fin.lt_def,blockPos_val,Nat.add_lt_add_iff_left] using hxy

@[simp] theorem map_hole : (hole r m).map (emb fr J hJ) = fr.hole := by
  rw [hole, map_map]
  convert fr.hole.map_orderEmbOfFin_univ fr.hole_card using 2
  ext1 a; exact emb_holePos fr J hJ a

@[simp] theorem map_block (i : Fin m) : (block r i).map (emb fr J hJ) = fr.block (j J hJ i) := by
  rw [block, map_map]
  convert (fr.block (j J hJ i)).map_orderEmbOfFin_univ (fr.block_card _) using 2
  ext1 a; exact emb_blockPos fr J hJ i a

@[simp] theorem emb_arm [NeZero r] (i : Fin m) : emb fr J hJ (arm r i) = fr.arm (j J hJ i) := by
  rw [arm, emb_blockPos]
  let k := j J hJ i
  let B := (fr.block k).orderEmbOfFin (fr.block_card k)
  change B 0 = fr.arm k
  apply le_antisymm _ (fr.arm_min k _ (orderEmbOfFin_mem ..))
  obtain ⟨a, _, ha⟩ := mem_map.mp ((fr.block k).map_orderEmbOfFin_univ (fr.block_card k) ▸
    fr.arm_mem k : fr.arm k ∈ univ.map B.toEmbedding)
  exact (B.monotone (Fin.zero_le a)).trans_eq ha

/-- All labels map *onto* the panel; the embedding does not include any other vertices. -/
@[simp] theorem map_univ : univ.map (emb fr J hJ) = fr.hole ∪ J.biUnion fr.block := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, _, rfl⟩ := mem_map.mp hy
    rcases label_cases x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩
    · exact mem_union_left _ (by simp)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,j_mem J hJ i,by simp⟩)
  · intro hy
    rcases mem_union.mp hy with h | h
    · rw [← map_hole fr J hJ] at h
      exact map_subset_map.mpr (subset_univ _) h
    · obtain ⟨k,hk,hy⟩ := mem_biUnion.mp h
      rw [← map_j_univ J hJ] at hk
      obtain ⟨i,_,rfl⟩ := mem_map.mp hk
      rw [← map_block fr J hJ i] at hy
      exact map_subset_map.mpr (subset_univ _) hy

theorem map_subset_region (e : Finset (Label r m)) :
    e.map (emb fr J hJ) ⊆ fr.hole ∪ J.biUnion fr.block := by
  rw [← map_univ fr J hJ]
  exact map_subset_map.mpr (subset_univ _)

@[simp] theorem emb_mem_hole {x : Label r m} : emb fr J hJ x ∈ fr.hole ↔ x ∈ hole r m := by
  rw [← map_hole fr J hJ, mem_map']

@[simp] theorem emb_mem_block {x : Label r m} (i : Fin m) :
    emb fr J hJ x ∈ fr.block (j J hJ i) ↔ x ∈ block r i := by
  rw [← map_block fr J hJ i, mem_map']

/-- The local edge avoids every omitted block. -/
theorem disjoint_of_notMem (e : Finset (Label r m)) {k : Fin s} (hk : k ∉ J) :
    Disjoint (e.map (emb fr J hJ)) (fr.block k) := by
  apply Disjoint.mono_left (map_subset_region fr J hJ e)
  exact disjoint_union_left.mpr ⟨fr.hole_disjoint _, (disjoint_biUnion_left ..).mpr
    (fun i hi ↦ fr.block_disjoint (fun h ↦ hk (h ▸ hi)))⟩

/-- The whole support is transported, not just its width. -/
theorem map_support (e : Finset (Label r m)) :
    (support e).map (j J hJ) = Width.blockSupport fr.block (e.map (emb fr J hJ)) := by
  ext k
  by_cases hk : k ∈ J
  · rw [← map_j_univ J hJ] at hk
    obtain ⟨i,_,rfl⟩ := mem_map.mp hk
    simp only [mem_map',support,Width.blockSupport,mem_filter,mem_univ,true_and]
    rw [← map_block fr J hJ i,disjoint_map]
  · constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (hk (j_mem J hJ i)).elim
    · intro h
      exact ((mem_filter.mp h).2 (disjoint_of_notMem fr J hJ e hk)).elim

theorem width_map (e : Finset (Label r m)) :
    width e = (Width.blockSupport fr.block (e.map (emb fr J hJ))).card := by
  rw [← map_support fr J hJ, card_map, width]

/-- Direct interface to `Width.restrict` and hence `Width.transfer`. The
weight function and additive monoid are arbitrary. -/
theorem sum_pull_restrict {M : Type*} [AddCommMonoid M] (A : Finset (Finset (V r s))) (w : ℕ → M) :
    (∑ e ∈ pull (emb fr J hJ) A, w (width e)) =
      ∑ e ∈ Width.restrict A (Width.blockSupport fr.block) J, w (Width.blockSupport fr.block e).card := by
  rw [Width.restrict_blockSupport fr.block_disjoint fr.cover]
  simp_rw [width_map fr J hJ]
  simpa only [map_univ] using sum_pull (emb fr J hJ) A (fun e ↦ w (Width.blockSupport fr.block e).card)

/-- Padding in local coordinates. At `r=m=4` this is precisely no five on `Fin 19`. -/
theorem noMatching_pull (ha : Admissible r (s+1) L F) :
    ¬ HasMatching (pull (emb fr J hJ) L ∪ pull (emb fr J hJ) F) (m+1) := by
  rw [← pull_union, hasMatching_pull_iff, map_univ]
  simpa only [hJ] using fr.noMatching_restrict ha J

end Labeling

/-- Outside link in *local* coordinates. -/
def IsLink {r m : ℕ} (R : Finset (Finset (Label r m))) (x : Label r m) : Prop :=
  x ∉ hole r m ∧ insert x (hole r m) ∈ R

/-- Comparisons known without knowing the interleaving of the block enumerations:
within-piece order, or a hole/linker to a nonhole nonlinker. Not the ordinary
order on labels! -/
def Before {r m : ℕ} (R : Finset (Finset (Label r m))) (x y : Label r m) : Prop :=
  (zone x = zone y ∧ x < y) ∨ ((x ∈ hole r m ∨ IsLink R x) ∧ y ∉ hole r m ∧ ¬ IsLink R y)

/-- Closure under the known ambient comparisons, expressed solely on the labels. -/
def Closed {r m : ℕ} (R E : Finset (Finset (Label r m))) : Prop :=
  ∀ e ∈ E, ∀ x ∈ e, ∀ y ∉ e, Before R y x → insert y (e.erase x) ∈ E

/-- Structural interface available to a local proof, with no reference to `s`
or the embedding. It includes padding/no-matching, all zonewise left shifts,
the cross-zone lowerings warranted by the minimum gap, and a linker in *each*
positive row (whether or not it meets the hole). -/
structure Panel (r m : ℕ) [NeZero r] (L R : Finset (Finset (Label r m))) : Prop
    extends Admissible r (m+1) L R where
  noHole : hole r m ∉ L
  hasBlock : ∀ i : Fin m, block r i ∈ R
  hasArm : ∀ i : Fin m, insert (arm r i) (hole r m) ∈ R
  shiftShort : Closed R L
  shiftFull : Closed R R
  hitsLink : ∀ e ∈ L ∪ R, ∃ x ∈ e, IsLink R x

/-- The profile is all ones if and only if each block's minimum is its only
possible linker. At rank and panel size four this is `u = 1111`. -/
def Canonical (r m : ℕ) [NeZero r] (R : Finset (Finset (Label r m))) : Prop :=
  ∀ i : Fin m, ∀ x ∈ block r i, insert x (hole r m) ∈ R → x = arm r i

/-- The star centers on the local panel are the first ordinary block positions. -/
def centers (r m : ℕ) [NeZero r] : Finset (Label r m) := univ.image (arm r)

section Canonical
variable {r m : ℕ} [NeZero r] {L R : Finset (Finset (Label r m))}

@[simp] theorem arm_mem_block (i : Fin m) : arm r i ∈ block r i := by simp [arm]

@[simp] theorem arm_notMem_hole (i : Fin m) : arm r i ∉ hole r m := by simp [arm, i.isLt.ne]

@[simp] theorem mem_centers {x : Label r m} : x ∈ centers r m ↔ ∃ i, arm r i = x := by simp [centers]

/-- A profile checker can equivalently count the full extensions block by block. -/
theorem Panel.canonical_iff_card (p : Panel r m L R) : Canonical r m R ↔
    ∀ i : Fin m, ((block r i).filter (fun x ↦ insert x (hole r m) ∈ R)).card = 1 := by
  have hmem (i : Fin m) : arm r i ∈ (block r i).filter (fun x ↦ insert x (hole r m) ∈ R) :=
    mem_filter.mpr ⟨arm_mem_block i,p.hasArm i⟩
  constructor
  · intro h i
    have hsing : (block r i).filter (fun x ↦ insert x (hole r m) ∈ R) = {arm r i} := by
      ext x
      exact ⟨fun hx ↦ mem_singleton.mpr (h i x (mem_filter.mp hx).1 (mem_filter.mp hx).2),
        fun hx ↦ mem_singleton.mp hx ▸ hmem i⟩
    rw [hsing,card_singleton]
  · intro h i x hx hh
    obtain ⟨z,hz⟩ := card_eq_one.mp (h i)
    have h₁ := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨hx,hh⟩ : x ∈ {z})
    have h₂ := mem_singleton.mp (hz ▸ hmem i : arm r i ∈ {z})
    exact h₁.trans h₂.symm

private theorem center_of_link (hc : Canonical r m R) {x : Label r m} (hl : IsLink R x) :
    x ∈ centers r m := by
  rcases label_cases x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩
  · exact (hl.1 (mem_map.mpr ⟨a,mem_univ _,rfl⟩)).elim
  · exact mem_centers.mpr ⟨i,(hc i _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩) hl.2).symm⟩

/-- In the all-ones case the positive families are contained in the star
through the panel centers, not just on the transversal rows. -/
theorem Panel.hits_center (p : Panel r m L R) (hc : Canonical r m R) {e : Finset (Label r m)}
    (he : e ∈ L ∪ R) : ∃ x ∈ e, x ∈ centers r m := by
  obtain ⟨x,hxe,hx⟩ := p.hitsLink e he
  exact ⟨x,hxe,center_of_link hc hx⟩

/-- Every center or hole to every outside noncenter is a valid direction for
`shiftShort` and `shiftFull`, including across different ordinary blocks. -/
theorem Panel.before_of_canonical (p : Panel r m L R) (hc : Canonical r m R) {x y : Label r m}
    (hx : x ∈ hole r m ∪ centers r m) (hy : y ∉ hole r m ∪ centers r m) : Before R x y := by
  apply Or.inr
  refine ⟨(mem_union.mp hx).imp_right ?_,fun hh ↦ hy (mem_union_left _ hh),
    fun hl ↦ hy (mem_union_right _ (center_of_link hc hl))⟩
  intro h
  obtain ⟨i,rfl⟩ := mem_centers.mp h
  exact ⟨arm_notMem_hole i,p.hasArm i⟩

/-- The list version of the padded exclusion; it allows any mixture of short
and full rows. The local no-five rule is its `r=m=4` instance. -/
theorem Panel.noPartition (p : Panel r m L R) (hr : 2 ≤ r) {l : List (Finset (Label r m))}
    (hlen : l.length = m+1) (hmem : ∀ e ∈ l, e ∈ L ∪ R) : ¬ l.Pairwise Disjoint := by
  intro hd
  apply p.noMatching
  rw [← hlen]
  apply hasMatching_of_list hmem _ hd
  intro e he
  apply card_pos.mp
  rcases mem_union.mp (hmem e he) with he | he
  · rw [p.short he]; omega
  · rw [p.full he]; omega

end Canonical

section PanelPull
variable {r s m : ℕ} {L F : Finset (Finset (V r s))}
variable (fr : Frame r s L F) (J : Finset (Fin s)) (hJ : J.card = m)

/-- Pullback respects the outside link exactly. -/
@[simp] theorem link_pull_iff {x : Label r m} :
    IsLink (pull (emb fr J hJ) F) x ↔ fr.IsLink (emb fr J hJ x) := by
  simp only [IsLink,Frames.Frame.IsLink,mem_pull,map_insert,map_hole,emb_mem_hole]

/-- `Before` records genuine strict comparisons of the global vertices. -/
theorem emb_lt_of_before (ha : Admissible r (s+1) L F) (hsF : LeftShifted F) {x y : Label r m}
    (hlt : Before (pull (emb fr J hJ) F) x y) : emb fr J hJ x < emb fr J hJ y := by
  rcases hlt with ⟨hz,hle⟩ | ⟨hx,hy,hn⟩
  · exact lt_of_zone_eq fr J hJ hz hle
  · exact fr.lt_of_not_link ha hsF (hx.imp (emb_mem_hole fr J hJ).mpr (link_pull_iff fr J hJ).mp)
      (fun h ↦ hy ((emb_mem_hole fr J hJ).mp h)) (fun h ↦ hn ((link_pull_iff fr J hJ).mpr h))

/-- Transport shiftedness in every direction whose ambient order is known. -/
theorem closed_pull (ha : Admissible r (s+1) L F) (hsF : LeftShifted F)
    {A : Finset (Finset (V r s))} (hsA : LeftShifted A) :
    Closed (pull (emb fr J hJ) F) (pull (emb fr J hJ) A) := by
  intro e he x hx y hy hlo
  rw [mem_pull,map_insert,map_erase]
  exact TriplePartition.leftShifted_iff.mp hsA _ (mem_pull.mp he) _ _
    (emb_lt_of_before fr J hJ ha hsF hlo) (mem_map_of_mem _ hx) (fun h ↦ hy ((mem_map' _).mp h))

/-- An ambient-minimum linker in any disjoint local full row. There is no
claim that this minimum is the smallest *label* when the row crosses blocks. -/
theorem edge_min_pull {e : Finset (Label r m)} (he : e ∈ pull (emb fr J hJ) F) (hd : Disjoint (hole r m) e) :
    ∃ x ∈ e, (∀ y ∈ e, emb fr J hJ x ≤ emb fr J hJ y) ∧ insert x (hole r m) ∈ pull (emb fr J hJ) F := by
  obtain ⟨b,hb,hmin,hh⟩ := fr.edge_arm _ (mem_pull.mp he)
    (by rw [← map_hole fr J hJ]; exact (disjoint_map _).mpr hd)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
  exact ⟨x,hx,fun y hy ↦ hmin _ (mem_map_of_mem _ hy),by simpa only [mem_pull,map_insert,map_hole] using hh⟩

/-- All local hypotheses, on precisely the requested labels. -/
theorem pull_panel [NeZero r] (ha : Admissible r (s+1) L F) (hsL : LeftShifted L) (hsF : LeftShifted F) :
    Panel r m (pull (emb fr J hJ) L) (pull (emb fr J hJ) F) where
  short := pull_sized _ ha.short
  full := pull_sized _ ha.full
  nested := pull_nested _ ha.nested
  noMatching := noMatching_pull fr J hJ ha
  noHole := by simpa only [mem_pull,map_hole] using fr.hole_notMem
  hasBlock := fun i ↦ by simpa only [mem_pull,map_block] using fr.block_mem (j J hJ i)
  hasArm := fun i ↦ by simpa only [mem_pull,map_insert,emb_arm,map_hole] using fr.arm_edge (j J hJ i)
  shiftShort := closed_pull fr J hJ ha hsF hsL
  shiftFull := closed_pull fr J hJ ha hsF hsF
  hitsLink := by
    intro e he
    rw [← pull_union,mem_pull] at he
    obtain ⟨b,hb,hh⟩ := fr.hits_link ha hsL hsF he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
    exact ⟨x,hx,(link_pull_iff fr J hJ).mpr hh⟩

/-- A statement of the canonical separation directly in the **global order**,
conditioned just on the profile on the chosen `m` blocks. -/
theorem emb_lt_canonical [NeZero r] (ha : Admissible r (s+1) L F) (hsL : LeftShifted L)
    (hsF : LeftShifted F) (hc : Canonical r m (pull (emb fr J hJ) F)) {x y : Label r m}
    (hx : x ∈ hole r m ∪ centers r m) (hy : y ∉ hole r m ∪ centers r m) : emb fr J hJ x < emb fr J hJ y :=
  emb_lt_of_before fr J hJ ha hsF ((pull_panel fr J hJ ha hsL hsF).before_of_canonical hc hx hy)

end PanelPull

/-- Arbitrary coefficients, with support bounds on the two ambient families.
The hypotheses are already on the local labels; the actual summation is `Width.transfer`. -/
theorem transfer {r s m C D : ℕ} {L F : Finset (Finset (V r s))} (fr : Frame r s L F)
    (hms : m ≤ s) (A B : Finset (Finset (V r s)))
    (hA : ∀ e ∈ A, (Width.blockSupport fr.block e).card ≤ m)
    (hB : ∀ e ∈ B, (Width.blockSupport fr.block e).card ≤ m)
    (hloc : ∀ J : Finset (Fin s), ∀ hJ : J.card = m,
      C * (∑ e ∈ pull (emb fr J hJ) A, Width.weight s m (width e)) ≤
        D * (∑ e ∈ pull (emb fr J hJ) B, Width.weight s m (width e))) : C * A.card ≤ D * B.card := by
  apply Width.transfer hms hA hB
  intro J hJ
  have hc := (mem_powersetCard.mp hJ).2
  simpa only [sum_pull_restrict] using hloc J hc

/-- The weighted local `TwoLayer` goal for one `m`-block panel in an `s`-block system. -/
def Goal (r m s : ℕ) (A R : Finset (Finset (Label r m))) : Prop :=
  (r*s+(r-1)-s).choose r * (∑ e ∈ A, Width.weight s m (width e)) ≤
    Interpolate.B (r*s+(r-1)) s (r-1) *
      (∑ e ∈ (univ : Finset (Label r m)).powersetCard r \ R, Width.weight s m (width e))

/-- Certificate-independent and rank-independent. No structural hypotheses
need to be proved by the user of the local numerical inequality. Different
values of `s` may use different numerical arguments. -/
theorem twoLayer_of_local {r m s : ℕ} [NeZero r] (hr : 2 ≤ r) (hrm : r ≤ m) (hms : m ≤ s)
    (hloc : ∀ A R, Panel r m A R → Goal r m s A R) : LayerReduction.TwoLayer r (s+1) := by
  apply (twoLayer_iff_frameBound r s hr).mpr
  intro L F ha hsL hsF fr
  let D := (univ : Finset (V r s)).powersetCard r \ F
  have wd := Width.card_blockSupport_le fr.block fr.block_disjoint
  have hbound : (r*s+(r-1)-s).choose r * L.card ≤ Interpolate.B (r*s+(r-1)) s (r-1) * D.card := by
    apply transfer fr hms L D
    · intro e he; exact (wd e).trans ((ha.short he).le.trans ((Nat.sub_le _ _).trans hrm))
    · intro e he; exact (wd e).trans ((mem_powersetCard.mp (mem_sdiff.mp he).1).2.le.trans hrm)
    · intro J hc
      simpa only [D,pull_sdiff,pull_powersetCard_univ,Goal] using hloc _ _ (pull_panel fr J hc ha hsL hsF)
  have hcard : D.card = (r*s+(r-1)).choose r - F.card := by
    simp only [D,card_sdiff_of_subset (subset_powersetCard_univ_iff.mpr ha.full),card_powersetCard,card_univ,
      Fintype.card_fin]
  rwa [hcard,mul_comm (Interpolate.B _ _ _)] at hbound


section Star
variable {r m s : ℕ} {L F : Finset (Finset (V r s))}

/-- A family having the same labeled restriction on every `m`-panel has local
weighted size exactly `m!` times its unweighted global size. This is the
constant-restriction form of the width identity; no numerical certificate is needed. -/
theorem mass_of_constant_pull (fr : Frame r s L F) (hms : m ≤ s) (A : Finset (Finset (V r s)))
    (K : Finset (Finset (Label r m))) (hw : ∀ e ∈ A, (Width.blockSupport fr.block e).card ≤ m)
    (hc : ∀ J : Finset (Fin s), ∀ hJ : J.card = m, pull (emb fr J hJ) A = K) :
    (∑ e ∈ K, Width.weight s m (width e)) = m.factorial * A.card := by
  have h := Width.sum_weight A (Width.blockSupport fr.block) hw
  have each J (hJ : J ∈ (univ : Finset (Fin s)).powersetCard m) :
      (∑ e ∈ Width.restrict A (Width.blockSupport fr.block) J,
        Width.weight s m (Width.blockSupport fr.block e).card) = ∑ e ∈ K, Width.weight s m (width e) := by
    have hj := (mem_powersetCard.mp hJ).2
    rw [← sum_pull_restrict fr J hj, hc J hj]
  rw [sum_congr rfl each, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hms) h

variable [NeZero r]

/-- Even for noncanonical panels, the distinguished global star restricts to
the same labeled star on *every* choice of blocks. -/
@[simp] theorem emb_mem_centers (fr : Frame r s L F) (J : Finset (Fin s)) (hJ : J.card = m)
    {x : Label r m} : emb fr J hJ x ∈ fr.centers ↔ x ∈ centers r m := by
  constructor
  · intro hx
    obtain ⟨i,-,hi⟩ := mem_image.mp hx
    by_cases h : i ∈ J
    · rw [← map_j_univ J hJ] at h
      obtain ⟨a,-,rfl⟩ := mem_map.mp h
      exact mem_centers.mpr ⟨a,(emb fr J hJ).injective ((emb_arm fr J hJ a).trans hi)⟩
    · have h₁ : emb fr J hJ x ∈ univ.map (emb fr J hJ) := mem_map_of_mem _ (mem_univ _)
      exact (disjoint_left.mp (disjoint_of_notMem fr J hJ univ h) h₁ (hi ▸ fr.arm_mem i)).elim
  · intro hx
    obtain ⟨i,rfl⟩ := mem_centers.mp hx
    rw [emb_arm]
    exact mem_image_of_mem _ (mem_univ _)

/-- Full pullback commutes with taking a uniform layer avoiding all centers. -/
theorem pull_avoiding (fr : Frame r s L F) (J : Finset (Fin s)) (hJ : J.card = m) (d : ℕ) :
    pull (emb fr J hJ) (fr.centersᶜ.powersetCard d) = (centers r m)ᶜ.powersetCard d := by
  ext e
  simp only [mem_pull,mem_powersetCard,card_map]
  apply and_congr_left'
  constructor
  · intro h x hx
    exact mem_compl.mpr (fun hc ↦ mem_compl.mp (h (mem_map_of_mem _ hx)) ((emb_mem_centers fr J hJ).mpr hc))
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_compl.mpr (fun hc ↦ mem_compl.mp (h hx) ((emb_mem_centers fr J hJ).mp hc))

/-- Exact weighted census of the center-avoiding and center-hitting `d`-sets
on a labeled panel. The global `s`-center star is just a counting device:
there is no assumption that the ambient family equals this star. -/
theorem center_masses (fr : Frame r s L F) {d : ℕ} (hd : d ≤ m) (hms : m ≤ s) :
    (∑ e ∈ (centers r m)ᶜ.powersetCard d, Width.weight s m (width e)) =
        m.factorial * (r*s+(r-1)-s).choose d ∧
    (∑ e ∈ (univ : Finset (Label r m)).powersetCard d \ (centers r m)ᶜ.powersetCard d,
      Width.weight s m (width e)) = m.factorial * Interpolate.B (r*s+(r-1)) s d := by
  let U := (univ : Finset (V r s)).powersetCard d
  let D := fr.centersᶜ.powersetCard d
  have hD : D ⊆ U := powersetCard_mono (subset_univ _)
  have wd {e : Finset (V r s)} (he : e ∈ U) : (Width.blockSupport fr.block e).card ≤ m :=
    (Width.card_blockSupport_le _ fr.block_disjoint e).trans ((mem_powersetCard.mp he).2.le.trans hd)
  have h₁ := mass_of_constant_pull fr hms D _ (fun _ he ↦ wd (hD he)) (fun J hj ↦ pull_avoiding fr J hj d)
  have h₂ := mass_of_constant_pull fr hms (U \ D) _ (fun _ he ↦ wd (mem_sdiff.mp he).1)
    (fun J hj ↦ by rw [pull_sdiff,show U = _ from rfl,pull_powersetCard_univ,
      show D = _ from rfl,pull_avoiding fr J hj])
  have cD : D.card = (r*s+(r-1)-s).choose d := by
    simp only [D,card_powersetCard,card_compl,Fintype.card_fin,fr.centers_card]
  have cU : U.card = (r*s+(r-1)).choose d := by simp [U]
  exact ⟨by rwa [cD] at h₁,by simpa only [card_sdiff_of_subset hD,cD,cU,Interpolate.B] using h₂⟩

/-- **All-ones panels need no certificate.** Both positive layers lie in the
local center star; the sharp weighted comparison for that star itself follows
from its constant restrictions. This applies to one canonical panel even if
no other panel of the original family is canonical. -/
theorem Panel.goal_of_canonical {A R : Finset (Finset (Label r m))} (p : Panel r m A R)
    (hc : Canonical r m R) (hr : 2 ≤ r) (hrm : r ≤ m) (hms : m ≤ s) : Goal r m s A R := by
  -- Use any ambient frame of the correct dimensions solely to count the reference star.
  have emp : Admissible r (s+1) (∅ : Finset (Finset (V r s))) ∅ := by
    refine ⟨fun _ h ↦ (notMem_empty _ h).elim,fun _ h ↦ (notMem_empty _ h).elim,by simp,?_⟩
    rintro ⟨M,hM,hcM,-⟩
    have h : M = ∅ := by simpa using hM
    simp [h] at hcM
  obtain ⟨_,_,-,-,-,-,-,⟨fr⟩⟩ := exists_frame hr emp
  have hshort := (center_masses fr ((Nat.sub_le r 1).trans hrm) hms).2
  have hfull := (center_masses fr hrm hms).1
  have hA : A ⊆ (univ : Finset (Label r m)).powersetCard (r-1) \ (centers r m)ᶜ.powersetCard (r-1) := by
    intro e he
    obtain ⟨x,hx,hc'⟩ := p.hits_center hc (mem_union_left R he)
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,p.short he⟩,
      fun h ↦ mem_compl.mp ((mem_powersetCard.mp h).1 hx) hc'⟩
  have hD : (centers r m)ᶜ.powersetCard r ⊆ (univ : Finset (Label r m)).powersetCard r \ R := by
    intro e he
    refine mem_sdiff.mpr ⟨powersetCard_mono (subset_univ _) he,?_⟩
    intro h
    obtain ⟨x,hx,hc'⟩ := p.hits_center hc (mem_union_right A h)
    exact mem_compl.mp ((mem_powersetCard.mp he).1 hx) hc'
  have h₁ := (sum_le_sum_of_subset (f := fun e ↦ Width.weight s m (width e)) hA).trans_eq hshort
  have h₂ := hfull.symm.trans_le (sum_le_sum_of_subset (f := fun e ↦ Width.weight s m (width e)) hD)
  unfold Goal
  calc _ ≤ _ := Nat.mul_le_mul_left _ h₁
       _ = Interpolate.B (r*s+(r-1)) s (r-1) * (m.factorial * (r*s+(r-1)-s).choose r) := by ac_rfl
       _ ≤ _ := Nat.mul_le_mul_left _ h₂

/-- It suffices to prove the weighted inequality in the noncanonical profiles. -/
theorem twoLayer_of_noncanonical (hr : 2 ≤ r) (hrm : r ≤ m) (hms : m ≤ s)
    (h : ∀ A R, Panel r m A R → ¬ Canonical r m R → Goal r m s A R) : LayerReduction.TwoLayer r (s+1) :=
  twoLayer_of_local hr hrm hms fun A R p ↦ by
    by_cases hc : Canonical r m R
    · exact p.goal_of_canonical hc hr hrm hms
    · exact h A R p hc

end Star

section Rename
variable {r m : ℕ}

/-- Reorder the ordinary blocks, preserving every within-block position and
fixing the hole pointwise. This is not a global left shift. -/
def blockPerm (r : ℕ) {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Label r m) :=
  ((layout r m).symm.trans ((π.prodCongr (Equiv.refl (Fin r))).sumCongr (Equiv.refl (Fin (r-1))))).trans
    (layout r m)

@[simp] theorem perm_holePos (π : Equiv.Perm (Fin m)) (a : Fin (r-1)) :
    blockPerm r π (holePos r m a) = holePos r m a := by
  simp [blockPerm,holePos,Function.Embedding.trans_apply]

@[simp] theorem perm_blockPos (π : Equiv.Perm (Fin m)) (i : Fin m) (a : Fin r) :
    blockPerm r π (blockPos i a) = blockPos (π i) a := by
  change layout r m (((π.prodCongr (Equiv.refl (Fin r))).sumCongr (Equiv.refl (Fin (r-1))))
    ((layout r m).symm (layout r m (.inl (i,a))))) = _
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem perm_arm [NeZero r] (π : Equiv.Perm (Fin m)) (i : Fin m) :
    blockPerm r π (arm r i) = arm r (π i) := perm_blockPos π i 0

@[simp] theorem map_hole_perm (π : Equiv.Perm (Fin m)) :
    (hole r m).map (blockPerm r π).toEmbedding = hole r m := by
  rw [hole,map_map]
  congr 1; ext1 a; exact perm_holePos π a

@[simp] theorem map_block_perm (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (block r i).map (blockPerm r π).toEmbedding = block r (π i) := by
  rw [block,block,map_map]
  congr 1; ext1 a; exact perm_blockPos π i a

private theorem perm_mem_hole (π : Equiv.Perm (Fin m)) {x : Label r m} :
    blockPerm r π x ∈ hole r m ↔ x ∈ hole r m := by
  nth_rw 1 [← map_hole_perm (r:=r) π]
  exact mem_map' _

private theorem link_perm_iff (π : Equiv.Perm (Fin m)) (R : Finset (Finset (Label r m))) {x : Label r m} :
    IsLink (pull (blockPerm r π).toEmbedding R) x ↔ IsLink R (blockPerm r π x) := by
  simp only [IsLink,mem_pull,map_insert,map_hole_perm,Equiv.coe_toEmbedding,perm_mem_hole]

private theorem before_perm (π : Equiv.Perm (Fin m)) {R : Finset (Finset (Label r m))} {x y : Label r m}
    (h : Before (pull (blockPerm r π).toEmbedding R) x y) : Before R (blockPerm r π x) (blockPerm r π y) := by
  rcases h with ⟨hz,hxy⟩ | ⟨hx,hy,hn⟩
  · left
    rcases label_cases x with ⟨a,rfl⟩ | ⟨i,a,rfl⟩ <;> rcases label_cases y with ⟨b,rfl⟩ | ⟨k,b,rfl⟩
    · simpa only [perm_holePos] using And.intro hz hxy
    · rw [zone_holePos,zone_blockPos] at hz; omega
    · rw [zone_blockPos,zone_holePos] at hz; omega
    · have hik : i = k := Fin.ext (by simpa only [zone_blockPos] using hz)
      subst k
      simpa only [perm_blockPos,zone_blockPos,true_and,Fin.lt_def,blockPos_val,Nat.add_lt_add_iff_left] using
        (show a < b by simpa only [Fin.lt_def,blockPos_val,Nat.add_lt_add_iff_left] using hxy)
  · right
    exact ⟨hx.imp (perm_mem_hole π).mpr (link_perm_iff π R).mp,fun h ↦ hy ((perm_mem_hole π).mp h),
      fun h ↦ hn ((link_perm_iff π R).mpr h)⟩

private theorem Closed.rename (π : Equiv.Perm (Fin m)) {R E : Finset (Finset (Label r m))} (h : Closed R E) :
    Closed (pull (blockPerm r π).toEmbedding R) (pull (blockPerm r π).toEmbedding E) := by
  intro e he x hx y hy hlt
  rw [mem_pull,map_insert,map_erase]
  exact h _ (mem_pull.mp he) _ (mem_map_of_mem _ hx) _ (fun h ↦ hy ((mem_map' _).mp h)) (before_perm π hlt)

/-- The numerical interface is invariant under every block permutation. -/
theorem Panel.rename [NeZero r] {L R : Finset (Finset (Label r m))} (p : Panel r m L R) (π : Equiv.Perm (Fin m)) :
    Panel r m (pull (blockPerm r π).toEmbedding L) (pull (blockPerm r π).toEmbedding R) where
  short := pull_sized _ p.short
  full := pull_sized _ p.full
  nested := pull_nested _ p.nested
  noMatching := by rw [← pull_union,hasMatching_pull_iff,univ_map_equiv_to_embedding]; simpa using p.noMatching
  noHole := by simpa only [mem_pull,map_hole_perm] using p.noHole
  hasBlock := fun i ↦ by simpa only [mem_pull,map_block_perm] using p.hasBlock (π i)
  hasArm := fun i ↦ by simpa only [mem_pull,map_insert,map_hole_perm,Equiv.coe_toEmbedding,perm_arm] using p.hasArm (π i)
  shiftShort := p.shiftShort.rename π
  shiftFull := p.shiftFull.rename π
  hitsLink := by
    intro e he
    rw [← pull_union,mem_pull] at he
    obtain ⟨y,hy,hh⟩ := p.hitsLink _ he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact ⟨x,hx,(link_perm_iff π R).mpr hh⟩

/-- No loss in width or row weight under a block renaming. -/
theorem width_map_perm (π : Equiv.Perm (Fin m)) (e : Finset (Label r m)) :
    width (e.map (blockPerm r π).toEmbedding) = width e := by
  have h : (support e).map π.toEmbedding = support (e.map (blockPerm r π).toEmbedding) := by
    ext j; obtain ⟨i,rfl⟩ := π.surjective j
    change π.toEmbedding i ∈ _ ↔ _
    rw [mem_map']
    simp only [support,Width.blockSupport,mem_filter,mem_univ,true_and]
    rw [← map_block_perm (r:=r) π i,disjoint_map]
  rw [width,width,← h,card_map]

theorem sum_pull_perm {M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin m)) (A : Finset (Finset (Label r m)))
    (w : ℕ → M) : (∑ e ∈ pull (blockPerm r π).toEmbedding A, w (width e)) = ∑ e ∈ A, w (width e) := by
  simpa [width_map_perm] using sum_pull (blockPerm r π).toEmbedding A (fun e ↦ w (width e))

theorem goal_rename_iff (s : ℕ) (π : Equiv.Perm (Fin m)) (A R : Finset (Finset (Label r m))) :
    Goal r m s (pull (blockPerm r π).toEmbedding A) (pull (blockPerm r π).toEmbedding R) ↔ Goal r m s A R := by
  unfold Goal
  have hh : (univ : Finset (Label r m)).powersetCard r \ pull (blockPerm r π).toEmbedding R =
      pull (blockPerm r π).toEmbedding ((univ : Finset (Label r m)).powersetCard r \ R) := by simp
  rw [hh,sum_pull_perm,sum_pull_perm]

/-- Every noncanonical profile has its second position linked in at least one
block. This conclusion uses only the mandatory block minimum and within-block shifting. -/
theorem Panel.exists_second_of_not_canonical [NeZero r] {L R : Finset (Finset (Label r m))}
    (p : Panel r m L R) (hr : 2 ≤ r) (hn : ¬ Canonical r m R) :
    ∃ i : Fin m, insert (blockPos i (⟨1,hr⟩ : Fin r)) (hole r m) ∈ R := by
  unfold Canonical at hn
  push Not at hn
  obtain ⟨i,x,hxi,hf,hne⟩ := hn
  obtain ⟨a,-,rfl⟩ := mem_map.mp hxi
  refine ⟨i,?_⟩
  let b : Fin r := ⟨1,hr⟩
  by_cases hab : a = b
  · simpa only [hab] using hf
  have ha0 : a.val ≠ 0 := fun h ↦ hne (congrArg (blockPos i) (Fin.ext h : a=0))
  have hab' : a.val ≠ 1 := fun h ↦ hab (Fin.ext h)
  have hba : b < a := by change 1 < a.val; omega
  have hlt : blockPos i b < blockPos i a := by simpa only [Fin.lt_def,blockPos_val,Nat.add_lt_add_iff_left] using hba
  have he (u : Fin r) : blockPos i u ∉ hole r m := by simp [i.isLt.ne]
  have h := p.shiftFull _ hf _ (mem_insert_self ..) _ (by simp [he,hlt.ne]) (Or.inl ⟨by simp,hlt⟩)
  rwa [erase_insert (he a)] at h

end Rename

/- Concrete interface for four blocks in rank four. -/
namespace Four
abbrev Edge := Finset (Fin 19)
abbrev block (i : Fin 4) : Edge := FrameLabels.block 4 i
abbrev arm (i : Fin 4) : Fin 19 := FrameLabels.arm 4 i
abbrev hole : Edge := FrameLabels.hole 4 4
abbrev centers : Edge := FrameLabels.centers 4 4
abbrev zone (x : Fin 19) := FrameLabels.zone (r:=4) (m:=4) x
abbrev width (e : Edge) := FrameLabels.width (r:=4) (m:=4) e
abbrev Panel := FrameLabels.Panel 4 4
abbrev Canonical := FrameLabels.Canonical 4 4
abbrev Goal (s : ℕ) := FrameLabels.Goal 4 4 s

theorem block_eq (i : Fin 4) : block i = ![{0,1,2,3},{4,5,6,7},{8,9,10,11},{12,13,14,15}] i := by
  revert i; decide

theorem hole_eq : hole = {16,17,18} := by decide

theorem centers_eq : centers = {0,4,8,12} := by decide

theorem arm_eq (i : Fin 4) : arm i = ![0,4,8,12] i := by revert i; decide

theorem mem_block {x : Fin 19} {i : Fin 4} : x ∈ block i ↔ x.val / 4 = i.val :=
  mem_block_iff_zone

theorem mem_hole {x : Fin 19} : x ∈ hole ↔ 16 ≤ x.val := by revert x; decide

/-- The integral weights used here are `24 * C(s,v)/C(4,v)`. -/
theorem weights (s : ℕ) : Width.weight s 4 0 = 24 ∧ Width.weight s 4 1 = 6*s ∧
    Width.weight s 4 2 = 2*s*(s-1) ∧ Width.weight s 4 3 = s*(s-1)*(s-2) ∧
    Width.weight s 4 4 = s*(s-1)*(s-2)*(s-3) := by
  have hw (v : ℕ) : Width.weight s 4 v = s.descFactorial v * (4-v).factorial := by
    rw [Width.weight,Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
  simp [hw,Nat.factorial,Nat.descFactorial,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

/-- The usual numerical target, with the ordinary four-block widths and hole last. -/
theorem goal_iff (s : ℕ) (A R : Finset Edge) : Goal s A R ↔
    (3*s+3).choose 4 * (∑ e ∈ A, Width.weight s 4 (width e)) ≤
    ((4*s+3).choose 3 - (3*s+3).choose 3) *
      (∑ e ∈ (univ : Edge).powersetCard 4 \ R, Width.weight s 4 (width e)) := by
  simp only [Goal,FrameLabels.Goal,Interpolate.B,Nat.reduceSub,show 4*s+3-s = 3*s+3 by omega]

/-- The only local input still needed at a chosen `s ≥ 4`. In particular this
is a conditional reduction, **not** a claim that the input holds for every `s`. -/
theorem twoLayer (s : ℕ) (hs : 4 ≤ s)
    (h : ∀ A R : Finset Edge, Panel A R → ¬ Canonical R → Goal s A R) :
    LayerReduction.TwoLayer 4 (s+1) := twoLayer_of_noncanonical (by decide) le_rfl hs h

/-- Fixed `1112` gate: by a block permutation the extra mandatory extension
in any noncanonical panel can be assumed to be `H ∪ {13}` in the last block.
This does **not** prescribe any of the other extension multiplicities. -/
theorem twoLayer_1112 (s : ℕ) (hs : 4 ≤ s)
    (h : ∀ A R : Finset Edge, Panel A R → insert 13 hole ∈ R → Goal s A R) :
    LayerReduction.TwoLayer 4 (s+1) := by
  apply twoLayer s hs
  intro A R p hn
  obtain ⟨i,hi⟩ := p.exists_second_of_not_canonical (by decide) hn
  let π := Equiv.swap (3 : Fin 4) i
  apply (goal_rename_iff (r:=4) s π A R).mp
  apply h _ _ (p.rename π)
  change insert (blockPos (3 : Fin 4) (⟨1,by decide⟩ : Fin 4)) (FrameLabels.hole 4 4) ∈ pull (blockPerm 4 π).toEmbedding R
  simpa only [mem_pull,map_insert,map_hole_perm,Equiv.coe_toEmbedding,perm_blockPos,π,Equiv.swap_apply_left] using hi

end Four
end Erdos1020.FrameLabels
