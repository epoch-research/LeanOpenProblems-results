import Submission.Window
import Submission.Paired

/-!
# Separating the last two strokes

The last stroke of each wing reuses the labels from its first stroke. To
rule out a collision in a proper prefix, resample the *shared middle* of
the two wings, fixing both first strokes' labels and endpoints. A collision
would now also hold in the resampled pair of paths. The two observations
would recover a label of rank two at the cost of just one extra point.
-/
namespace EP713.Duet
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {F : Canvas V} {w t : Wing V}

private def base (w t : Wing V) := insert (w.a.p 0) (w.a.colors ∪ t.a.colors)
private def fixed (w t : Wing V) := base w t ∪ {w.a.p 12,t.a.p 12}

private lemma leaves (h : Duet F w t) : Knows F.d (base w t) {w.a.p 12,t.a.p 12} := by
  refine Knows.pair ?_ F.D ?_
  · exact ((h.left.ha.trace.path (Nat.zero_le 12)).get F.D (w.a.p_mem le_rfl)).up F.D
      (insert_subset_insert _ subset_union_left)
  · exact ((h.right.ha.trace.path (Nat.zero_le 12)).get F.D (t.a.p_mem le_rfl)).up F.D
      (by rw [h.source]; exact insert_subset_insert _ subset_union_right)

private lemma base_rank (h : Duet F w t) : F.d (base w t) = 25 ∧
    F.d (base w t ∪ w.mid) = 61 := by
  have hb : F.d (base w t ∪ w.mid) = 61 := by
    have g := h.gen
    unfold Wing.seed at g
    unfold base
    dcalc [g]
  refine ⟨le_antisymm ?_ ?_,hb⟩
  · unfold base
    dcalc [F.D.sub (insert (w.a.p 0) w.a.colors) t.a.colors,
      h.left.ha.gen (Nat.zero_le 12),h.right.ha.colors]
  · linarith only [hb,h.left.mid_rank,F.D.sub (base w t) w.mid]

private lemma fixed_rank (h : Duet F w t) : F.d (fixed w t) = 25 ∧
    F.d (fixed w t ∪ w.mid) = 61 ∧ F.d (insert (w.e.p 0) (fixed w t)) = 26 := by
  have D := F.D
  obtain ⟨b,g⟩ := h.base_rank
  have eq (U : Finset V) : F.d (fixed w t ∪ U) = F.d (base w t ∪ U) := by
    unfold fixed
    dcalc [(h.leaves.up D (show base w t ⊆ base w t ∪ U from subset_union_left)).eq]
  refine ⟨h.leaves.eq.trans b,(eq _).trans g,?_⟩
  have hu : Knows F.d w.seed {w.e.p 0} := h.left.guided 4 (Nat.zero_le 12)
  have hk : Knows F.d w.seed ({w.a.p 0,w.e.p 0} ∪ w.a.colors) := by
    refine (Knows.pair (Knows.mem (mem_insert_self ..)) D hu).union D ?_
    exact Knows.sub (subset_union_left.trans (subset_insert ..))
  have hi := hk.add D (C:=t.a.colors) (by rw [h.gen,h.left.gen,h.right.ha.colors]; norm_num)
  have e := eq {w.e.p 0}
  unfold base at e
  dcalc [e,h.left.outer.full,hi,h.right.ha.colors]

private lemma fixed_ink (h : Duet F w t) : w.e.colors ⊆ fixed w t ∧ t.e.colors ⊆ fixed w t := by
  rw [Stroke.same_colors h.left.ea,Stroke.same_colors h.right.ea]
  exact ⟨(subset_union_left.trans (subset_insert ..)).trans subset_union_left,
    (subset_union_right.trans (subset_insert ..)).trans subset_union_left⟩

/-- Pair the last path with its copy in which the middle labels have been
resampled. The two copies together have 97 degrees of freedom. -/
private lemma duplicate (h : Duet F w t) :
    ∃ f, CopyOver F.G F.d (fixed w t) w.mid f ∧ Maps F.a f ∧
      Stroke.Paired F w.e (w.e.map f) ∧
      F.d (fixed w t ∪ w.mid ∪ w.mid.image f) = 97 := by
  have D := F.D
  obtain ⟨f,hf,hm⟩ := F.copy (fixed w t) w.mid
  obtain ⟨b,g,u⟩ := h.fixed_rank
  refine ⟨f,hf,hm,⟨h.left.he,h.left.he.map hf hm,?_,?_⟩,?_⟩
  · exact funext fun a => hf.fix _ (h.fixed_ink.1 (w.e.label_mem a))
  · have hu : Knows F.d (fixed w t ∪ w.mid) {w.e.p 0} := by
      apply h.left.middle.up D
      exact insert_subset (mem_union_left _ (mem_union_right _ (mem_insert_self ..))) subset_union_right
    have hk := hu.cons D (Knows.sub (h.fixed_ink.1.trans (subset_union_left (s₂:=w.mid))))
    have h1 : F.d {f (w.e.p 0)} = 1 := (h.left.he.map hf hm).unit (Nat.zero_le _)
    have hi := hk.add D (C:={f (w.e.p 0)}) (by dcalc [hf.fresh1 (w.e.p 0),b,u,h1])
    rw [Stroke.map_p]
    dcalc [hi,h.left.he.gen (Nat.zero_le _),h1]
  · dcalc [hf.fresh w.mid,g,b]

private def report (w t : Wing V) (f : V → V) :=
  {w.a.p 12,t.a.p 12} ∪ (w.mid ∪ w.mid.image f) ∪ t.a.colors

private lemma report_bound (h : Duet F w t) {f : V → V}
    (hf : CopyOver F.G F.d (fixed w t) w.mid f) : F.d (report w t f) ≤ 86 := by
  have D := F.D
  have h0 : F.d {w.a.p 12,t.a.p 12} ≤ 2 := by
    linarith only [D.add1 (w.a.p 12) {t.a.p 12},h.left.ha.unit (i:=12) le_rfl,
      h.right.ha.unit (i:=12) le_rfl]
  unfold report
  linarith only [h0,h.right.ha.colors,h.left.mid_rank,hf.dim w.mid,D.sub w.mid (w.mid.image f),
    D.sub {w.a.p 12,t.a.p 12} (w.mid ∪ w.mid.image f),
    D.sub ({w.a.p 12,t.a.p 12} ∪ (w.mid ∪ w.mid.image f)) t.a.colors]

private lemma report_knows (h : Duet F w t) {f : V → V}
    (hf : CopyOver F.G F.d (fixed w t) w.mid f) (hm : Maps F.a f)
    {j : ℕ} (hj : j ≤ 12) : Knows F.d (report w t f)
      {w.e.p 0,(w.e.map f).p 0,t.e.p j,(t.e.map f).p j} := by
  have D := F.D
  let K := report w t f
  have hz : {w.a.p 12,t.a.p 12} ⊆ K := subset_union_left.trans subset_union_left
  have hz₁ := hz (mem_insert_self ..)
  have hz₂ := hz (mem_insert_of_mem (mem_singleton_self _))
  have hT : w.mid ∪ w.mid.image f ⊆ K := subset_union_right.trans subset_union_left
  have hm₁ := subset_union_left.trans hT
  have hm₂ := subset_union_right.trans hT
  have hL : Knows F.d K {w.e.p 0} := h.left.middle.up D (insert_subset hz₁ hm₁)
  have hR : Knows F.d K {t.e.p 0} := h.right.middle.up D
    (by rw [h.mid]; exact insert_subset hz₂ hm₁)
  have hL' : Knows F.d K {(w.e.map f).p 0} := by
    apply (h.left.map hf hm).middle.up D
    rw [Wing.map_mid]
    have e : (w.map f).a.p 12 = w.a.p 12 := hf.fix _ (mem_union_right _ (mem_insert_self ..))
    rw [e]; exact insert_subset hz₁ hm₂
  have hR' : Knows F.d K {(t.e.map f).p 0} := by
    apply (h.right.map hf hm).middle.up D
    rw [Wing.map_mid,h.mid]
    have e : (t.map f).a.p 12 = t.a.p 12 := hf.fix _ (mem_union_right _ (by simp))
    rw [e]; exact insert_subset hz₂ hm₂
  have hc : Knows F.d K t.e.colors := by
    rw [Stroke.same_colors h.right.ea]
    exact Knows.sub subset_union_right
  have hc' : Knows F.d K (t.e.map f).colors := by
    rw [Stroke.map_colors,hf.fix_image h.fixed_ink.2]; exact hc
  have q := h.right.he.trace.walk (Nat.zero_le _) hj hR hc
  have q' := (h.right.he.map hf hm).trace.walk (Nat.zero_le _) hj hR' hc'
  exact hL.cons D (hL'.cons D (q.pair D q'))

private lemma report_finish (h : Duet F w t) {f : V → V} {K : Finset V}
    (hr : report w t f ⊆ K) (ha : Knows F.d K w.e.colors) :
    Knows F.d K (fixed w t ∪ w.mid ∪ w.mid.image f) := by
  rw [Stroke.same_colors h.left.ea] at ha
  have hz : {w.a.p 12,t.a.p 12} ⊆ K := (subset_union_left.trans subset_union_left).trans hr
  have hT : w.mid ∪ w.mid.image f ⊆ K := (subset_union_right.trans subset_union_left).trans hr
  have he : t.a.colors ⊆ K := subset_union_right.trans hr
  have hx := h.left.ha.trace.walk le_rfl (Nat.zero_le 12) (Knows.mem (hz (mem_insert_self ..))) ha
  have hb : Knows F.d K (base w t) := hx.cons F.D (ha.union F.D (Knows.sub he))
  rw [union_assoc]
  exact (hb.union F.D (Knows.sub hz)).union F.D (Knows.sub hT)

/-- If positions in the repeated strokes coincide, neither index can be
interior to its stroke. -/
theorem proper_end (h : Duet F w t) {i j : ℕ} (hi : 0 < i) (hi' : i < 12) (hj : j ≤ 12) :
    w.e.p i ≠ t.e.p j := by
  intro e
  obtain ⟨f,hf,hm,hp,h97⟩ := h.duplicate
  obtain ⟨a,hc⟩ := hp.prefix hi hi'
  let K := report w t f ∪ w.e.rest a
  have hm' := h.report_knows hf hm hj
  have e' : (w.e.map f).p i = (t.e.map f).p j := congrArg f e
  rw [e,e'] at hc
  have hA : Knows F.d K w.e.colors := by
    rw [← w.e.restore a]
    exact ((hm'.append F.D (w.e.rest a)).trans F.D hc).cons F.D (Knows.sub subset_union_right)
  have h₁ := (h.report_finish (f:=f) subset_union_left hA).le F.D
  have h₂ : F.d K ≤ 96 := by
    unfold K
    linarith only [h.report_bound hf,h.left.he.rest_le a,F.D.sub (report w t f) (w.e.rest a)]
  linarith only [h₁,h₂,h97]

end
end EP713.Duet
