import Submission.Reroute16

/-! # Per-page retained labels and restoration of an omitted label

`frame` is the footprint passed to a trimming lemma. Distinct pages of one separated
palette have disjoint frames. Each retained label is either diffuse or rigid, the anchor is
diffuse, and every frame can be extended to an entire legal page off any blocker of size ≤T
avoiding that frame. -/

namespace Erdos713.Reroute

open Finset Fintype SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {r : ℕ} (G : SimpleGraph V) (T : ℕ) (P : Raw V r)

/-- The initially fixed endpoints. Either the whole page-interior or just one of its legs. -/
noncomputable def frame (j : Fin r) : Finset V :=
  (univ.filter fun b : Bool ↦ j ∉ marked G T P b).image fun b ↦ P.port b j

@[simp] theorem mem_frame_iff {w : V} {j : Fin r} :
    w ∈ frame G T P j ↔ ∃ b, j ∉ marked G T P b ∧ P.port b j = w := by
  classical
  simp [frame]

theorem frames_disjoint (h : P.Separated) {j j' : Fin r} (hne : j ≠ j') :
    Disjoint (frame G T P j) (frame G T P j') := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨b,_,he⟩ := (mem_frame_iff ..).mp hw
  obtain ⟨b',_,he'⟩ := (mem_frame_iff ..).mp hw'
  have hij := h (show P.label (.inr (b,j)) = P.label (.inr (b',j')) from he.trans he'.symm)
  exact hne (congrArg Prod.snd (Sum.inr.inj hij))

theorem frame_subset (b : Bool) (j : Fin r) :
    frame G T P j ⊆ diffuse G T P b ∪ rigid G T P b := by
  classical
  intro w h
  obtain ⟨c,hc,rfl⟩ := (mem_frame_iff ..).mp h
  exact retained_port G T P hc

theorem anchor_mem_diffuse (b : Bool) : P.root (!b) ∈ diffuse G T P b := by
  classical simp [diffuse]

/-- Total number of fixed labels for comparing against other palettes, not including the
start vertex but including its variable anchor. -/
theorem card_diffuse_union_rigid_le (b : Bool) :
    #(diffuse G T P b ∪ rigid G T P b) ≤ 2*r+1 := by
  classical
  let portSet := univ.image (fun q : Bool × Fin r ↦ P.port q.1 q.2)
  have hp (c : Bool) (j : Fin r) : P.port c j ∈ portSet :=
    mem_image.mpr ⟨(c,j),mem_univ _,rfl⟩
  have h : diffuse G T P b ∪ rigid G T P b ⊆ insert (P.root (!b)) portSet := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · rcases mem_insert.mp hw with eq | hw
      · exact mem_insert.mpr (.inl eq)
      rcases mem_union.mp hw with h1 | h1
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h1
        exact mem_insert_of_mem (hp _ _)
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h1
        exact mem_insert_of_mem (hp _ _)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      exact mem_insert_of_mem (hp _ _)
  have hcard : #portSet ≤ 2*r := Finset.card_image_le.trans (by simp)
  exact (card_le_card h).trans <| (card_insert_le ..).trans (by omega)

/-- Restoration off a blocker set. After one page endpoint has been released, the other
one is still in the frame; it and the appropriate central vertex have more than `T`
common neighbors. No random rerouting of discarded endpoints is needed. -/
theorem restore_frame (hG : P.Legal G) (b : Bool) (j : Fin r) (B : Finset V)
    (hB : #B ≤ T) (hdis : Disjoint B (frame G T P j)) :
    ∃ s t, G.Adj (P.root b) s ∧ G.Adj s t ∧ G.Adj t (P.root (!b)) ∧
      s ∉ B ∧ t ∉ B ∧ frame G T P j ⊆ {s,t} := by
  classical
  have ha (c : Bool) (h : j ∉ marked G T P c) : P.port c j ∉ B :=
    fun hz ↦ Finset.disjoint_left.mp hdis hz ((mem_frame_iff ..).mpr ⟨c,h,rfl⟩)
  by_cases h : j ∈ marked G T P b
  · obtain ⟨s,hs,hsB⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt (many_of_mem_marked G T P h))
    have h' : j ∉ marked G T P (!b) := fun h' ↦ Finset.disjoint_left.mp (marked_disjoint G T P b) h h'
    obtain ⟨hs1,hs2⟩ := mem_cn.mp hs
    refine ⟨s,P.port (!b) j,hs1,hs2.symm,(hG.2.1 _ j).symm,hsB,ha _ h',?_⟩
    intro w hw
    obtain ⟨c,hc,rfl⟩ := (mem_frame_iff ..).mp hw
    have hc' : c ≠ b := fun eq ↦ hc (eq ▸ h)
    rw [Bool.eq_not_iff.mpr hc']
    simp
  · by_cases h' : j ∈ marked G T P (!b)
    · have hs := many_of_mem_marked G T P h'
      rw [Bool.not_not] at hs
      obtain ⟨t,ht,htB⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt hs)
      obtain ⟨ht1,ht2⟩ := mem_cn.mp ht
      refine ⟨P.port b j,t,hG.2.1 _ j,ht2,ht1.symm,ha _ h,htB,?_⟩
      intro w hw
      obtain ⟨c,hc,rfl⟩ := (mem_frame_iff ..).mp hw
      have hc' : c = b := Classical.byContradiction (fun hn ↦ hc ((Bool.eq_not_iff.mpr hn) ▸ h'))
      simp [hc']
    · refine ⟨P.port b j,P.port (!b) j,hG.2.1 _ _, hG.2.2 _ _,(hG.2.1 _ _).symm,
        ha _ h,ha _ h',?_⟩
      intro w hw
      obtain ⟨c,_,rfl⟩ := (mem_frame_iff ..).mp hw
      by_cases he : c = b
      · simp [he]
      · simp [Bool.eq_not_iff.mpr he]

/-- `count_diffuse` for anchor options already indexed by an injective vertex labelling,
without manufacturing palettes for non-options. -/
theorem count_diffuse_options {C : Type*} [Fintype C] (p : C → Raw V r) (b : C → Bool)
    (x : V) (L : ℕ) (hx : ∀ c, (p c).root (b c) = x)
    (hinj : Function.Injective (fun c ↦ (p c).root (!(b c))))
    (hg : ∀ c, (p c).Legal G)
    (hload : ∀ w, #(univ.filter fun c ↦ s(x,w) ∈ (p c).edges) ≤ L) (w : V) :
    #(univ.filter fun c ↦ w ∈ diffuse G T (p c) (b c)) ≤ L+T := by
  classical
  let a := fun c ↦ (p c).root (!(b c))
  let E := univ.filter fun c ↦ s(x,w) ∈ (p c).edges
  let D := univ.filter fun c ↦ #(cn G x w) ≤ T ∧ a c ∈ cn G x w
  have hD : #D ≤ T := by
    by_cases h : #(cn G x w) ≤ T
    · exact (card_le_card_of_injOn (t := cn G x w) a
        (fun c hc ↦ (mem_filter.mp hc).2.2) hinj.injOn).trans h
    · simp [D,h]
  apply le_trans (card_le_card (t := E ∪ D) ?_) ((card_union_le ..).trans (Nat.add_le_add (hload w) hD))
  intro c hc
  obtain ⟨_,hc⟩ := mem_filter.mp hc
  rcases mem_insert.mp hc with he | hc
  · apply mem_union_left
    apply mem_filter.mpr ∘ And.intro (mem_univ c)
    simpa only [hx c, ← he] using (p c).root_root_mem_edges (b c)
  rcases mem_union.mp hc with hc | hc
  · obtain ⟨j,_,he⟩ := mem_image.mp hc
    apply mem_union_left
    apply mem_filter.mpr ∘ And.intro (mem_univ c)
    simpa only [hx c,he] using (p c).root_port_mem_edges (b c) j
  · obtain ⟨j,hj,he⟩ := mem_image.mp hc
    apply mem_union_right
    apply mem_filter.mpr ∘ And.intro (mem_univ c)
    have hs := small_of_unclaimed G T (p c) (mem_filter.mp hj).2 (b c)
    refine ⟨by simpa only [hx c,he] using hs, mem_cn.mpr ⟨?_,?_⟩⟩
    · simpa only [hx c] using (hg c).1 (b c)
    · simpa only [he] using ((hg c).2.1 (!(b c)) j).symm

end Erdos713.Reroute
