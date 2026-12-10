import Mathlib
import Submission.HNDraft.Physical

namespace HN11

open Set Metric

/-- In a product-metric ball (an open square), join all the good vertical segments
by one good horizontal segment. The resulting comb is dense in the square. -/
private theorem preconnected_sdiff_square {K : Set (ℝ × ℝ)}
    (h1 : Dense (Prod.fst '' K)ᶜ) (h2 : Dense (Prod.snd '' K)ᶜ)
    (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball p r \ K) := by
  let I := ball p.1 r
  let J := ball p.2 r
  rw [show ball p r = I ×ˢ J from (ball_prod_same p.1 p.2 r).symm]
  obtain ⟨b, hb, hbJ⟩ := h2.exists_mem_open (U := J) isOpen_ball ⟨p.2, mem_ball_self hr⟩
  let A := I ∩ (Prod.fst '' K)ᶜ
  let row := I ×ˢ {b}
  let tooth (x : A) := row ∪ ({(x : ℝ)} ×ˢ J)
  have hrow : IsPreconnected row := isPreconnected_ball.prod isPreconnected_singleton
  have hcomb : IsPreconnected (⋃ x, tooth x) := by
    apply isPreconnected_iUnion ⟨(p.1, b), mem_iInter.2 fun _ => Or.inl ⟨mem_ball_self hr, rfl⟩⟩
    intro x
    exact hrow.union (x.val, b) ⟨x.property.1, rfl⟩ ⟨rfl, hbJ⟩
      (isPreconnected_singleton.prod isPreconnected_ball)
  refine hcomb.subset_closure (iUnion_subset ?_) ?_
  · rintro x ⟨u, v⟩ (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · change v = b at hv
      subst v
      exact ⟨⟨hu, hbJ⟩, fun hK => hb ⟨_, hK, rfl⟩⟩
    · change u = x.val at hu
      subst u
      exact ⟨⟨x.property.1, hv⟩, fun hK => x.property.2 ⟨_, hK, rfl⟩⟩
  · have hcols : A ×ˢ J ⊆ ⋃ x, tooth x := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      exact mem_iUnion_of_mem (⟨u, hu⟩ : A) (Or.inr ⟨rfl, hv⟩)
    apply Subset.trans _ (closure_mono hcols)
    rw [closure_prod_eq]
    exact fun _ h => ⟨h1.open_subset_closure_inter isOpen_ball h.1.1, subset_closure h.1.2⟩

/-- Cover the open set by squares. Any two intersecting squares still intersect
after removing `K`, since `Kᶜ` meets every nonempty open set. -/
private theorem preconnected_sdiff_prod {K U : Set (ℝ × ℝ)}
    (h1 : Dense (Prod.fst '' K)ᶜ) (h2 : Dense (Prod.snd '' K)ᶜ)
    (huo : IsOpen U) (huc : IsPreconnected U) : IsPreconnected (U \ K) := by
  choose r hr hsub using fun x : U => Metric.isOpen_iff.mp huo x.val x.property
  let B (x : U) := ball x.val (r x)
  have hmem (x : U) : x.val ∈ B x := mem_ball_self (hr x)
  have hopen (x : U) : IsOpen (B x) := isOpen_ball
  have hcover : (⋃ x, B x) = U := by
    refine Subset.antisymm (iUnion_subset hsub) fun p hp => ?_
    exact mem_iUnion_of_mem (⟨p, hp⟩ : U) (hmem _)
  have hconn : IsPreconnected (⋃ x, B x) := by rwa [hcover]
  have hd : Dense Kᶜ := (h1.prod h2).mono fun p hp hK => hp.1 ⟨p, hK, rfl⟩
  rw [← hcover, iUnion_sdiff]
  apply IsPreconnected.iUnion_of_reflTransGen (fun x => preconnected_sdiff_square h1 h2 _ (hr x))
  intro i j
  have chain := hconn.transGen_of_iUnion hopen i j ⟨i.val, hmem i⟩ ⟨j.val, hmem j⟩
  refine Relation.ReflTransGen.mono ?_ i j chain.to_reflTransGen
  intro a b hab
  obtain ⟨p, hp, hK⟩ := hd.inter_open_nonempty _ ((hopen a).inter (hopen b)) hab
  exact ⟨p, ⟨hp.1, hK⟩, hp.2, hK⟩

/-- Removing `K` preserves preconnectedness of an open set if, in some product
coordinates, both coordinate projections of `K` have dense complement. -/
theorem preconnected_sdiff_grid {K U : Set ℂ} (e : ℂ ≃ₜ ℝ × ℝ)
    (h1 : Dense (Prod.fst '' (e '' K))ᶜ) (h2 : Dense (Prod.snd '' (e '' K))ᶜ)
    (huo : IsOpen U) (huc : IsPreconnected U) : IsPreconnected (U \ K) := by
  apply e.isPreconnected_image.mp
  rw [image_sdiff e.injective]
  exact preconnected_sdiff_prod h1 h2 (e.isOpenMap U huo) (e.isPreconnected_image.mpr huc)

end HN11
