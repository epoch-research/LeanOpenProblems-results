import Submission.A.Vector

/-! A positive fraction of the edges can be bracketed in their middle fibers,
with the first and last coordinates of the two witnesses fixed globally. -/

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace BracketAux
open Finset

private def Cluster (R c : ℝ) : Prop :=
  ∀ (p : Edge → Pt) (S : System) (a : Pt) (r : ℝ), 0 < r → S.Nonempty →
    (∀ e ∈ S, len (p e - a) ≤ r) →
    ∃ T ⊆ S, c * (S.card : ℝ) ≤ T.card ∧
      ∀ f ∈ T, ∀ g ∈ T, R * len (p f - p g) ≤ r/2

/-- Normalize the enclosing ball, and pigeonhole into a fixed finite cover. -/
private lemma cluster {R : ℝ} (hR : 0 < R) : ∃ c : ℝ, 0 < c ∧ Cluster R c := by
  classical
  let u := 1 / (8 * R)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨Z, _, hz, cover⟩ := (isCompact_closedBall (0 : Pt) 1).finite_cover_balls hu
  let W := hz.toFinset
  let c := ((W.card : ℝ) + 1)⁻¹
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro p S a r hr hs hball
  let q := fun e => r⁻¹ • (p e - a)
  have chooseCenter (e) (he : e ∈ S) : ∃ y ∈ W, dist (q e) y < u := by
    have hq : q e ∈ Metric.closedBall (0 : Pt) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, show q e = r⁻¹ • (p e - a) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact (len_norm _).1.trans (hball e he)
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (cover hq)
    exact ⟨y, hz.mem_toFinset.mpr hy, Metric.mem_ball.mp h⟩
  choose! z hzW close using chooseCenter
  have hW : W.Nonempty := by
    obtain ⟨e, he⟩ := hs
    exact ⟨_, hzW e he⟩
  have hb : W.card • (c * (S.card : ℝ)) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    unfold c
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨y, _, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hzW hW hb
  refine ⟨_, filter_subset _ _, hy, ?_⟩
  intro f hf g hg
  obtain ⟨hf, hf'⟩ := mem_filter.mp hf
  obtain ⟨hg, hg'⟩ := mem_filter.mp hg
  have d : dist (q f) (q g) ≤ u + u := by
    apply (dist_triangle_right _ _ y).trans
    exact add_le_add (hf' ▸ (close f hf).le) (hg' ▸ (close g hg).le)
  unfold q at d
  rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr] at d
  calc
    _ ≤ R * (2 * (r * (u + u))) := by
      apply mul_le_mul_of_nonneg_left _ hR.le
      exact (len_norm _).2.trans (mul_le_mul_of_nonneg_left d (by norm_num))
    _ = r/2 := by unfold u; field_simp; ring

/-- Minimize the radius of a centered ball containing a strict majority.
For each center, at least half the points are at least that far away. -/
private lemma majority {p : Edge → Pt} {S : System} (ip : Set.InjOn p ↑S) (hm : 1 < S.card) :
    ∃ (a : Pt) (r : ℝ), 0 < r ∧
      (∃ B ⊆ S, S.card < 2 * B.card ∧ ∀ e ∈ B, len (p e - a) ≤ r) ∧
      ∀ f ∈ S, ∃ A ⊆ S, S.card ≤ 2 * A.card ∧ ∀ e ∈ A, r ≤ len (p e - p f) := by
  let v (x : Edge × Edge) := len (p x.2 - p x.1)
  let ball (x : Edge × Edge) := S.filter fun e => len (p e - p x.1) ≤ v x
  let V := (S ×ˢ S).filter fun x => S.card < 2 * (ball x).card
  have large (f) (hf : f ∈ S) (C : System) (hC : C ⊆ S) (hc : S.card < 2 * C.card) :
      ∃ x ∈ V, ∃ e ∈ C, v x = len (p e - p f) := by
    obtain ⟨e, he, hmax⟩ := C.exists_max_image (fun e => len (p e - p f))
      (card_pos.mp (by omega))
    have hb : C ⊆ ball (f, e) := fun y hy => mem_filter.mpr ⟨hC hy, hmax y hy⟩
    refine ⟨(f,e), mem_filter.mpr ⟨mem_product.mpr ⟨hf, hC he⟩, ?_⟩, e, he, rfl⟩
    exact hc.trans_le (Nat.mul_le_mul_left _ (card_le_card hb))
  obtain ⟨f, hf⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x, hx, _⟩ := large f hf S (Finset.Subset.refl _) (by omega)
  obtain ⟨y, hy, hmin⟩ := V.exists_min_image v ⟨x, hx⟩
  obtain ⟨hy, hB⟩ := mem_filter.mp hy
  refine ⟨p y.1, v y, ?_, ⟨ball y, filter_subset _ _, hB, fun _ h => (mem_filter.mp h).2⟩, ?_⟩
  · by_contra! h
    have hb : ball y ⊆ {y.1} := by
      intro e he
      obtain ⟨he, hle⟩ := mem_filter.mp he
      apply mem_singleton.mpr
      exact ip he (mem_product.mp hy).1 (sub_eq_zero.mp
        (len_eq_zero.mp (le_antisymm (hle.trans h) (len_nn _))))
    have := (card_le_card hb).trans (card_singleton _).le
    omega
  · intro g hg
    let near := fun e => len (p e - p g) < v y
    have hc : 2 * (S.filter near).card ≤ S.card := by
      by_contra! h
      obtain ⟨u, hu, e, he, heq⟩ := large g hg _ (filter_subset _ _) h
      exact (not_lt_of_ge ((hmin u hu).trans_eq heq)) (mem_filter.mp he).2
    refine ⟨S.filter (fun e => ¬near e), filter_subset _ _, ?_,
      fun _ h => le_of_not_gt (mem_filter.mp h).2⟩
    have := card_filter_add_card_filter_not (s := S) near
    omega

private abbrev Row := Edge × Edge × Edge

private def triples (d : Draw) (R : ℝ) (E : System) : Finset Row :=
  (E ×ˢ E ×ˢ E).filter fun t =>
    mid t.2.1 = mid t.1 ∧ mid t.2.2 = mid t.1 ∧ t.1 ≠ t.2.1 ∧
      R * len (d.p t.2.1 - d.p t.2.2) ≤ len (d.p t.1 - d.p t.2.1)

private lemma mem_triples {d : Draw} {E : System} {R : ℝ} {t : Row} :
    t ∈ triples d R E ↔ t.1 ∈ E ∧ t.2.1 ∈ E ∧ t.2.2 ∈ E ∧
    mid t.2.1 = mid t.1 ∧ mid t.2.2 = mid t.1 ∧ t.1 ≠ t.2.1 ∧
      R * len (d.p t.2.1 - d.p t.2.2) ≤ len (d.p t.1 - d.p t.2.1) := by
  simp only [triples, mem_filter, mem_product, and_assoc]

/-- In a fiber of size above `x`, take a tight cluster `T` and half a fiber `A`
far from a fixed member of `T`. All of `A × T × T` works. The linear bound in
the fiber size allows us to include the smaller fibers as well. -/
private lemma fiber_bound {R c x : ℝ} (hr : 1 ≤ R) (hc : 0 < c) (cl : Cluster R c)
    {d : Draw} {E : System} (hd : Good d E) (hx : 1 ≤ x) (b : ℕ) :
    (c*x/2)^2 / 2 * (((E.filter fun e => mid e = b).card : ℝ) - x) ≤
      ((triples d R E).filter fun t => mid t.1 = b).card := by
  let S := E.filter fun e => mid e = b
  rcases le_or_gt (S.card : ℝ) x with hsmall | hbig
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsmall)).trans
      (Nat.cast_nonneg _)
  have hm : 1 < S.card := by exact_mod_cast hx.trans_lt hbig
  obtain ⟨a, r, hpos, ⟨B, hB, hb, hball⟩, far⟩ :=
    majority (S := S) (hd.ip.mono (filter_subset _ _)) hm
  have hbpos : 0 < B.card := by omega
  obtain ⟨T, hT, ht, close⟩ := cl d.p B a r hpos (card_pos.mp hbpos) hball
  have htpos := (mul_pos hc (Nat.cast_pos.mpr hbpos)).trans_le ht
  obtain ⟨u, hu⟩ := card_pos.mp (Nat.cast_pos.mp htpos)
  obtain ⟨A, hA, ha, hfar⟩ := far u (hB (hT hu))
  have hsub : A ×ˢ T ×ˢ T ⊆ (triples d R E).filter fun t => mid t.1 = b := by
    rintro ⟨e,f,g⟩ h
    simp only [mem_product] at h
    obtain ⟨he, hf, hg⟩ := h
    obtain ⟨heE, hem⟩ := mem_filter.mp (hA he)
    obtain ⟨hfE, hfm⟩ := mem_filter.mp (hB (hT hf))
    obtain ⟨hgE, hgm⟩ := mem_filter.mp (hB (hT hg))
    have hdist : r/2 ≤ len (d.p e - d.p f) := by
      have hfu := (le_mul_of_one_le_left (len_nn _) hr).trans (close f hf u hu)
      linarith only [hfu, hfar e he, tri (d.p e) (d.p f) (d.p u)]
    have hne : e ≠ f := by
      rintro rfl
      rw [sub_self, len_zero] at hdist
      linarith only [hdist, hpos]
    exact mem_filter.mpr ⟨mem_triples.mpr ⟨heE, hfE, hgE, hfm.trans hem.symm,
      hgm.trans hem.symm, hne, (close f hf g hg).trans hdist⟩, hem⟩
  have hsizeT : c*x/2 ≤ (T.card : ℝ) := by
    have h' : (S.card : ℝ) < 2 * (B.card : ℝ) := by exact_mod_cast hb
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hbig, h']) hc.le).trans ht
  have hsizeA : ((S.card : ℝ) - x)/2 ≤ (A.card : ℝ) := by
    have h' : (S.card : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast ha
    linarith only [h', hx]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    _ = ((S.card : ℝ) - x)/2 * (c*x/2 * (c*x/2)) := by ring
    _ ≤ (A.card : ℝ) * (T.card * (T.card : ℝ)) := by gcongr
    _ ≤ _ := by
      have := card_le_card hsub
      rw [card_product, card_product] at this
      exact_mod_cast this

/-- Sum over middle vertices with threshold half the lower bound on average degree. -/
private lemma triples_many {R c δ : ℝ} (hr : 1 ≤ R) (hc : 0 < c) (cl : Cluster R c)
    {d : Draw} {E : System} (hd : Good d E) (hl : Large δ E) (hn : 2 ≤ δ * (N E : ℝ)) :
    (N E : ℝ)^2 * (c^2 * δ^2 / 64 * (E.card : ℝ)) ≤ (triples d R E).card := by
  let x := δ * (N E : ℝ) / 2
  have hx : 1 ≤ x := by unfold x; linarith only [hn]
  have hm : ((E.image mid).card : ℝ) * x ≤ (E.card : ℝ)/2 := calc
    _ ≤ (N E : ℝ) * x := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_max_of_le_right (le_max_left _ _))) (zero_le_one.trans hx)
    _ = δ * (N E : ℝ)^2 / 2 := by unfold x; ring
    _ ≤ _ := div_le_div_of_nonneg_right hl (by norm_num)
  have hmap : Set.MapsTo (fun t : Row => mid t.1) ↑(triples d R E) ↑(E.image mid) := by
    intro t ht
    exact mem_image_of_mem mid (mem_triples.mp ht).1
  calc
    _ = (c*x/2)^2 / 2 * ((E.card : ℝ)/2) := by unfold x; ring
    _ ≤ (c*x/2)^2 / 2 * ((E.card : ℝ) - (E.image mid).card * x) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm]) (by positivity)
    _ ≤ _ := by
      rw [card_eq_sum_card_fiberwise hmap, card_eq_sum_card_image mid E,
        Nat.cast_sum, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum]
      exact sum_le_sum fun b _ => fiber_bound hr hc cl hd hx b

/-- Fix the two requested labels. With the first edge known, slimness recovers
both remaining edges from these labels and the common middle coordinate. -/
private lemma extract {d : Draw} {E : System} {R r : ℝ} (hd : Good d E) (he : E.Nonempty)
    (hr : 0 < r) (hc : (N E : ℝ)^2 * (r * (E.card : ℝ)) ≤ (triples d R E).card) :
    ∃ F ⊆ E, r * (E.card : ℝ) ≤ F.card ∧ ∃ i j : ℕ,
      ∀ e ∈ F, ∃ f ∈ E, ∃ g ∈ E, mid f = mid e ∧ mid g = mid e ∧
        fst f = i ∧ lst g = j ∧ e ≠ f ∧ R * len (d.p f - d.p g) ≤ len (d.p e - d.p f) := by
  let W := E.image fst ×ˢ E.image lst
  let q (t : Row) := (fst t.2.1, lst t.2.2)
  have hm : ∀ t ∈ triples d R E, q t ∈ W := by
    intro t ht
    obtain ⟨_, hf, hg, _⟩ := mem_triples.mp ht
    exact mem_product.mpr ⟨mem_image_of_mem fst hf, mem_image_of_mem lst hg⟩
  have hsize : W.card • (r * (E.card : ℝ)) ≤ ((triples d R E).card : ℝ) := by
    rw [nsmul_eq_mul]
    apply le_trans _ hc
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold W
    rw [card_product, pow_two]
    exact_mod_cast Nat.mul_le_mul (le_max_left _ _) (le_max_of_le_right (le_max_right _ _))
  obtain ⟨⟨i,j⟩, _, hsize⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    hm ((he.image fst).product (he.image lst)) hsize
  let U := (triples d R E).filter fun t => q t = (i,j)
  have inj : Set.InjOn (Prod.fst : Row → Edge) ↑U := by
    intro s hs t ht eq
    obtain ⟨hs, qs⟩ := mem_filter.mp hs
    obtain ⟨ht, qt⟩ := mem_filter.mp ht
    obtain ⟨_, hsf, hsg, msf, msg, _⟩ := mem_triples.mp hs
    obtain ⟨_, htf, htg, mtf, mtg, _⟩ := mem_triples.mp ht
    obtain ⟨hq₁, hq₂⟩ := Prod.mk.inj (qs.trans qt.symm)
    have em := congrArg mid eq
    exact Prod.ext eq (Prod.ext
      (hd.slim.1 hsf htf (Prod.ext hq₁ (msf.trans (em.trans mtf.symm))))
      (hd.slim.2.1 hsg htg (Prod.ext (msg.trans (em.trans mtg.symm)) hq₂)))
  refine ⟨U.image Prod.fst, ?_, ?_, i, j, ?_⟩
  · intro e h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    exact (mem_triples.mp (mem_filter.mp hs).1).1
  · rw [card_image_of_injOn inj]
    exact hsize
  · intro e h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    obtain ⟨hs, qs⟩ := mem_filter.mp hs
    obtain ⟨_, hf, hg, hfm, hgm, hne, hdist⟩ := mem_triples.mp hs
    exact ⟨_, hf, _, hg, hfm, hgm, congrArg Prod.fst qs, congrArg Prod.snd qs, hne, hdist⟩

end BracketAux

open BracketAux in
theorem bracket {P : Draw → System → Prop} (h : Dense P) (R : ℝ) (hr : 1 ≤ R) :
  Dense (fun d E => ∃ (E₀ : System) (i j : ℕ), Good d E₀ ∧ P d E₀ ∧ E ⊆ E₀ ∧
    ∀ e ∈ E, ∃ f ∈ E₀, ∃ g ∈ E₀, mid f = mid e ∧ mid g = mid e ∧
      fst f = i ∧ lst g = j ∧ e ≠ f ∧ R * len (d.p f - d.p g) ≤ len (d.p e - d.p f)) := by
  obtain ⟨δ, hδ, many⟩ := h
  obtain ⟨c, hc, cl⟩ := cluster (zero_lt_one.trans_le hr)
  let r := c^2 * δ^2 / 64
  have hpos : 0 < r := by unfold r; positivity
  refine ⟨r * δ, mul_pos hpos hδ, fun L => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2/δ) ((L : ℝ)^2 / (r * δ)))
  obtain ⟨d, E, hd, hp, hn, hl⟩ := many M
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (hM.trans_le (Nat.cast_le.mpr hn))
  rw [div_lt_iff₀ hδ, mul_comm] at h₁
  rw [div_lt_iff₀ (mul_pos hpos hδ), mul_comm] at h₂
  have he : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with hE | hE
    · norm_num [hE, N] at h₁
    · exact hE
  obtain ⟨F, hs, hsize, i, j, hbr⟩ :=
    extract hd he hpos (triples_many hr hc cl hd hl h₁.le)
  have hF : r * δ * (N E : ℝ)^2 ≤ F.card := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hpos.le).trans hsize
  refine ⟨d, F, hd.sub hs, ⟨E, i, j, hd, hp, hs, hbr⟩, ?_, ?_⟩
  · have hb := ratio_bounds (hd.slim.sub hs)
    have hL : (L : ℝ)^2 ≤ (N F : ℝ)^2 := calc
      _ ≤ r * δ * (N E : ℝ) := h₂.le
      _ ≤ r * δ * (N E : ℝ)^2 := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (N E)) (by positivity)
      _ ≤ F.card := hF
      _ ≤ _ := hb.1.trans hb.2
    exact_mod_cast le_of_sq_le_sq hL (by positivity)
  · have hn' : N F ≤ N E := by unfold N; gcongr
    unfold Large
    exact le_trans (by gcongr) hF

end Erdos104.A
