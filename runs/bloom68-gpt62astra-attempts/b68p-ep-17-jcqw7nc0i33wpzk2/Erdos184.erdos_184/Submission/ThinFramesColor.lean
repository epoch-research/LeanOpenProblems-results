import Submission.ThinFramesLedger
import Submission.TripleFramesBatches

/-! # Greedy edge colors off the bad vertices

Even counting the edge itself, the union of its two incident stars has size
at most `2*D-1`. Hence a palette of size `2*D` suffices.
-/

namespace EG184.ThinFrames

/-- On any subset of the clean thin edges this counts actual incidents. At a
bad vertex it is zero; elsewhere it is bounded by the defining degree test. -/
theorem clean_incidence (g : Region) {S : Finset Edge} (hs : S ⊆ g.thinClean) (w : ℕ) :
    incidence w S.val ≤ g.D := by
  classical
  rw [incidence_val]
  by_cases hw : w ∈ g.clean
  · have hbad := (Finset.mem_sdiff.mp hw).2
    have deg : (N g.thin g.W w).card ≤ g.D := Nat.le_of_not_gt fun h =>
      hbad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩))
    apply le_trans _ deg
    apply le_trans _ (Finset.card_image_le (f := ed w) (s := N g.thin g.W w))
    apply Finset.card_le_card
    intro e he
    obtain ⟨hes, hwe⟩ := Finset.mem_filter.mp he
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hwe
    obtain ⟨hoff, ht⟩ := Finset.mem_inter.mp (hs hes)
    have hu := (Finset.mem_filter.mp hoff).2 _ (Sym2.mem_mk_right ..)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, ht⟩, rfl⟩
  · have hempty : (S.filter fun e => w ∈ e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
      obtain ⟨hes, hw'⟩ := Finset.mem_filter.mp he
      exact hw ((Finset.mem_filter.mp (Finset.mem_inter.mp (hs hes)).1).2 w hw')
    simp [hempty]

/-- Partition into at most `2*d` matchings; the colors are defined on all
edges, with properness required only on `S`. -/
theorem matching_colors (S : Finset Edge) {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ w, incidence w S.val ≤ d) :
    ∃ c : Edge → Fin (2*d), ∀ i, Matching (S.filter fun e => c e = i) := by
  classical
  let star (w : ℕ) := S.filter fun e => w ∈ e
  have size (w : ℕ) : (star w).card ≤ d := (incidence_val w S).symm ▸ hdeg w
  have hmeet (e : Edge) (he : e ∈ S) : (S.filter (Meets e)).card ≤ 2*d-1 := by
    obtain ⟨x,y⟩ := e
    have sub : S.filter (Meets (ed x y)) ⊆ star x ∪ star y := by
      intro f hf; obtain ⟨hs,w,hw,hwf⟩ := Finset.mem_filter.mp hf
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hwf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hwf⟩)
    have hpos : 0 < (star x ∩ star y).card := Finset.card_pos.mpr ⟨ed x y,
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left ..⟩,
        Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right ..⟩⟩⟩
    apply (Finset.card_le_card sub).trans
    have := Finset.card_union_add_card_inter (star x) (star y)
    have := size x; have := size y; omega
  obtain ⟨c, hc⟩ := Batching.greedy_color S Meets (fun ⦃_ _⦄ h => ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩) hmeet
  have eq : 2*d-1+1 = 2*d := by omega
  refine ⟨fun e => Fin.cast eq (c e), ?_⟩
  intro i a ha b hb hn hab
  obtain ⟨has, ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbs, eb⟩ := Finset.mem_filter.mp hb
  exact hc a has b hbs hn hab (Fin.ext (congrArg (Fin.val (n := 2*d)) (ea.trans eb.symm)))

end EG184.ThinFrames
