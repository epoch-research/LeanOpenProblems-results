import Submission.E66MixedBad
import Submission.E66NearClass

/-! # From the actual two-sided bad clip to coarse flags

Only unread native slots can witness a guard failure. Their native link is not
`Raw`, hence the frame puts it in the actual inactive intersection. In particular
we do not round any native slot outwards, or flag a fine sub-slot of an unrelated
coarse window. Bad rows are charged to a deterministic wide residue projection.
-/
noncomputable section
namespace E66MixedBad
open E66Layout E66NearRow E66NearMeta E66NearKey Finset
open scoped E66NearRow

variable {P : SitePlan} {L : Layout} {s t M n a b J : ℕ}

/-- Project the protected links and their sixteen possible pairs of carry poses
onto the actual wide residue. This finite set is independent of the shift table. -/
def badWide (P : SitePlan) (s t M n : ℕ) := open Classical in (range M).filter fun z ↦
  ∃ e ∈ protect P s, ∃ qx qy : Pose, ownCollision P e (ltag P s z) (rtag P t M n z)
    (targetX P e n qx) (targetY P e n qy)

theorem badWide_sub : badWide P s t M n ⊆ range M := by classical exact filter_subset ..

/-- Only literal slots in both the coarse chart and the native layout which
are *not* read by this endpoint. Most applications may bound by all coarse slots. -/
def unread (P : SitePlan) (L : Layout) (s : ℕ) := open Classical in
  L.slots.filter fun u ↦ u ∈ (P.layout s).slots ∧ ¬CoveredBy (P.extra s) u

def clipFlags (P : SitePlan) (L : Layout) (s t M n : ℕ) : Flags L where
  tags := badWide P s t M n
  repeats := unread P L s
  pads := ∅
  repeatSlots := by classical exact filter_subset ..
  padSlots := empty_subset _
  repAt u := P.rep u n
  padAt u := P.pad u n

theorem clipFlags_cost : (clipFlags P L s t M n).cost P M =
    (badWide P s t M n).card/(M:ℝ) + ∑ u ∈ unread P L s, repCost P u := by simp [Flags.cost,clipFlags]

/-- Witness on a failed guard. In contrast with replacing `native.slots` by all
coarse slots, the two frame inclusions certify that this exact link is common. -/
theorem unguarded_link (fr : Frame P s t) (h : ¬Guarded P s n a) :
    ∃ e ∈ protect P s, e ∈ inactive P s ∧ e ∈ inactive P t ∧
      ∃ u ∈ (P.layout s).slots, (u=e.xs ∨ u=e.ys) ∧ ¬CoveredBy (P.extra s) u ∧ P.rep u a=P.rep u n := by
  classical
  unfold Guarded at h; push Not at h
  obtain ⟨u,hm,hh,hc⟩ := h
  have finish (e : Link) (he : e ∈ (P.layout s).links) (hxy : u=e.xs ∨ u=e.ys) : e ∈ protect P s := by
    apply mem_protect.mpr ⟨he,?_⟩; intro hr
    rcases hxy with rfl|rfl
    · exact hc hr.1
    · exact hc hr.2
  rcases mem_union.mp hm with hx|hy
  · obtain ⟨e,he,eq⟩ := mem_image.mp hx; have hxy := Or.inl (b := u=e.ys) eq.symm
    have hp := finish e he hxy
    exact ⟨e,hp,fr.left hp,fr.right hp,u,hm,hxy,hc,hh⟩
  · obtain ⟨e,he,eq⟩ := mem_image.mp hy; have hxy := Or.inr (a := u=e.xs) eq.symm
    have hp := finish e he hxy
    exact ⟨e,hp,fr.left hp,fr.right hp,u,hm,hxy,hc,hh⟩

theorem hit_of_not_side (g : Geometry P L s t M) (fr : Frame P s t) (ha : P.era a=s) (hb : P.era b=t)
    (hn : a+b=n) (h : ¬Side P n a b) : (clipFlags P L s t M n).Hit P M a := by
  classical
  rw [Side,ha,hb] at h
  by_cases hg : Guarded P s n a
  · left; apply mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ g.pos),?_⟩
    by_contra! hn'
    apply h; refine ⟨hg,?_⟩; intro e he
    have ht := g.tags hn
    simpa only [collisionAt,ht.1,ht.2] using hn' e he (pose P e.xs a b) (pose P e.ys a b)
  · obtain ⟨e,_,hL,_,u,hu,hxy,hc,htie⟩ := unguarded_link fr hg
    have he := g.left hL
    have hm : u ∈ L.slots := by
      rcases hxy with rfl|rfl
      · exact mem_union_left _ (mem_image_of_mem _ he)
      · exact mem_union_right _ (mem_image_of_mem _ he)
    exact Or.inr (Or.inl ⟨u,mem_filter.mpr ⟨hm,hu,hc⟩,htie⟩)

/-- Discharges the bad-event premise of `block_normalized_le` using the literal,
pre-gate `badClip`; in particular no flat graph or carrier pass is assumed here. -/
theorem badClip_hit (g : Geometry P L s t M) (fl : Frame P s t) (fr : Frame P t s) {S : Finset ℕ}
    (ha : a ∈ badClip P n S) (below : a ≤ n) (eras : P.era a=s ∧ P.era (n-a)=t) :
    (clipFlags P L s t M n).Hit P M a ∨ (clipFlags P L t s M n).Hit P M (n-a) := by
  have hh := (mem_badClip.mp ha).2
  by_cases hl : Side P n a (n-a)
  · exact Or.inr (hit_of_not_side g.swap fr eras.2 eras.1 (Nat.sub_add_cancel below) (fun hr ↦ hh ⟨hl,hr⟩))
  · exact Or.inl (hit_of_not_side g fl eras.1 eras.2 (Nat.add_sub_of_le below) hl)

/-- On fixed *actual* eras, even the entire bad part of a cut block is small. -/
theorem badClip_block_le (g : Geometry P L s t M) (hu : Units P s t M n) (fl : Frame P s t) (fr : Frame P t s)
    (S : Finset ℕ) (below : ∀ a ∈ S, a≤n) (block : ∀ a ∈ S, a/L.period=J)
    (eras : ∀ a ∈ S, P.era a=s ∧ P.era (n-a)=t) :
    ∑ a ∈ badClip P n S, normalized P s a * normalized P t (n-a) ≤ L.period * overhead L *
      ((clipFlags P L s t M n).cost P M + 2*(clipFlags P L t s M n).cost P M) :=
  block_normalized_le g hu _ _ badWide_sub badWide_sub _ (fun a ha ↦ below a (mem_badClip.mp ha).1)
    (fun a ha ↦ block a (mem_badClip.mp ha).1) fun a ha ↦ badClip_hit g fl fr ha
      (below a (mem_badClip.mp ha).1) (eras a (mem_badClip.mp ha).1)

end E66MixedBad
