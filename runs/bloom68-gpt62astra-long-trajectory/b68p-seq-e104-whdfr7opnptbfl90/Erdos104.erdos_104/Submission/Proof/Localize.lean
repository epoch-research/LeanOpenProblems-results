import Submission.Proof.Patterns
import Submission.Proof.Times
import Submission.Proof.Wires
import Submission.Proof.Bands

/-! # An elementary sweep reduction for three-rich unit circles

The sweep cuts the arrangement into groups whose *entire* conflict list has size at most
`7*k`. It only needs the order variations of continuous graphs at finitely many abscissas;
the graphs need not be transverse, nor need all their ordinates be distinct. -/

open scoped EuclideanGeometry Classical
open Finset

namespace Audit104.Localize
noncomputable section

private theorem split_goods {T k U : ℕ} (w : Fin T → ℕ) (hk : 0 < k)
    (hw : ∑ i, w i ≤ U) : T ≤ U / k + (univ.filter (fun i => w i ≤ k)).card := by
  let bad := univ.filter (fun i => ¬w i ≤ k)
  have hbad : bad.card ≤ U / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    have hl := bad.card_nsmul_le_sum w k (fun i hi => by
      have h := (mem_filter.mp hi).2; omega)
    exact hl.trans ((sum_le_sum_of_subset (subset_univ bad)).trans hw)
  have h := card_filter_add_card_filter_not (s := univ) (fun i => w i ≤ k)
  rw [card_univ, Fintype.card_fin] at h
  change _ + bad.card = _ at h
  omega

/-- One bounded-width group captures many centers, with no condition on the
separation of the directions or on multiplicities of intersections. -/
theorem cutting : Patterns.Cutting := by
  classical
  intro P H k L loX loY hn hk hL hr hxy
  obtain ⟨e, he⟩ := Times.sorted H
  let z : Fin H.card → ℝ² := fun t => (e t).val
  have hz (t : Fin H.card) : z t ∈ H := (e t).property
  have hzXY (t : Fin H.card) := hxy (z t) (hz t)
  let x (t : ℕ) : ℝ := if h : t < H.card then (z ⟨t,h⟩) 0 else loX + 1
  have hxt (t : Fin H.card) : x t.val = z t 0 := by simp [x, t.isLt]
  have hxmono : Monotone x := by
    intro t s hts
    by_cases hs : s < H.card
    · have ht := lt_of_le_of_lt hts hs
      simp only [x, dif_pos hs, dif_pos ht]
      exact he (show (⟨t,ht⟩ : Fin H.card) ≤ ⟨s,hs⟩ from hts)
    · rw [show x s = loX + 1 by simp [x, hs]]
      by_cases ht : t < H.card
      · simpa [x, ht] using (hzXY ⟨t,ht⟩).1.2.le
      · simp [x, ht]
  obtain ⟨sl, hsl, hslx⟩ := Times.slabs hL (fun t => z t 0) loX he (fun t => (hzXY t).1)
  let W := Wires.wire P loY
  let v (t : ℕ) (i : Fin (3 * P.card)) := (W i).val (x t)
  let π (t : Fin H.card) := Ranks.rankEquiv v t.val
  have hm : Bands.movement π ≤ 12*(3*P.card)^2 := by
    have hh := Ranks.total_rank_movement_le_of_value_flips v (H.card-1) 12
      (fun i j => (W i).lt_flip_bound (W j) x _ (hxmono.monotoneOn _))
      (fun i j => (W i).le_flip_bound (W j) x _ (hxmono.monotoneOn _))
    rw [← Fin.sum_univ_eq_sum_range] at hh
    exact hh
  have hex (t : Fin H.card) : ∃ a, v t.val a = z t 1 := by
    have h := hr _ (hz t)
    obtain ⟨p,hp⟩ := card_pos.mp ((by decide : 0 < 3).trans_le h)
    obtain ⟨i, _, hiy⟩ := Wires.cover_pin loY hp
    exact ⟨i, by simpa only [v, W, hxt] using hiy⟩
  choose label hlabel using hex
  let y := fun (t : Fin H.card) => π t (label t)
  let w (t : Fin H.card) := (Ranks.ties v t.val (z t 1)).card
  let good := univ.filter (fun t => w t ≤ k)
  have htotal : H.card ≤ 10*P.card^2/k + good.card := by
    apply split_goods w hk
    let counts (h : ℝ²) := (univ.filter fun i => (W i).val (h 0) = h 1).card
    calc
      ∑ t, w t = ∑ t, counts (e t) := sum_congr rfl fun t _ => by
        simp only [w, Ranks.ties, counts, v, hxt]; rfl
      _ = ∑ h : H, counts h := e.sum_comp fun h => counts h.val
      _ = ∑ h ∈ H, counts h := sum_coe_sort H counts
      _ ≤ 10*P.card^2 := Wires.sum_ties hr loY
  let G := Bands.sweepGroups π y sl good k
  have hPart := Bands.sweepGroups_isBandPartition π y sl good hk hsl
  have hcount : G.card ≤ (3*P.card/k + 1)*L + 1512*P.card^2/k^2 := by
    have h := Bands.card_sweepGroups_le π y sl good hk hm
    simpa only [show 14 * (12 * (3*P.card)^2) = 1512*P.card^2 by ring] using h
  rcases G.eq_empty_or_nonempty with hG | hG
  · have hsum : ∑ g ∈ G, g.card = good.card := hPart.sum_card
    rw [hG, sum_empty] at hsum
    refine ⟨∅, ∅, by simp, by simp, by simp [Square.RichCenters], by simp, ?_⟩
    simpa [← hsum] using htotal
  obtain ⟨g,hg,hmax⟩ := G.exists_max_image card hG
  let Q := (Bands.nearby π y k g).image (Wires.pin P)
  let S := g.image z
  have hzg : S.card = g.card := card_image_of_injective _ (Subtype.val_injective.comp e.injective)
  have hQ : Q.card ≤ 7*k := card_image_le.trans (hPart.labels_le g hg)
  refine ⟨Q,S,hQ,?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun t _ => hz t
  · intro h hS
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hS
    apply (hr _ (hz t)).trans
    apply card_le_card
    intro p hp
    obtain ⟨i, hip, hiy⟩ := Wires.cover_pin loY hp
    have heq : v t.val i = v t.val (label t) := by
      rw [hlabel]; simpa only [v, W, hxt] using hiy
    have hd := Ranks.rank_dist_lt_tie_card heq
    rw [heq, hlabel] at hd
    have hk' : w t ≤ k := (mem_filter.mp (hPart.inside g hg ht)).2
    have hin := Bands.mem_nearby.mpr (show ∃ u ∈ g, Nat.dist (π u i).val (y u).val ≤ k from
      ⟨t, ht, hd.le.trans hk'⟩)
    exact Square.mem_pins.mpr ⟨mem_image.mpr ⟨i,hin,hip⟩, (Square.mem_pins.mp hp).2⟩
  · intro h hh a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    have hdx := hslx t s (hPart.same_slab g hg t ht s hs)
    apply (Times.dist_le_coords _ _).trans
    have hgrid : Ranks.HasDummyGrid v t.val s.val loY (loY+1) P.card := by
      intro j _ hj
      obtain ⟨i,hi⟩ := Wires.dummy loY (⟨j,hj⟩ : Fin P.card)
      exact ⟨i, by simp [v,W,hi,Arcs.Wire.val], by simp [v,W,hi,Arcs.Wire.val]⟩
    have hmove (i : Fin (3*P.card)) : |v t.val i - v s.val i| ≤ Real.sqrt (2/(L:ℝ)) := by
      apply ((W i).val_holder _ _).trans
      apply Real.sqrt_le_sqrt
      rw [hxt, hxt]
      calc
        2 * |z t 0 - z s 0| ≤ 2 * (1 / (L:ℝ)) :=
          mul_le_mul_of_nonneg_left hdx (by norm_num)
        _ = 2 / (L:ℝ) := by ring
    have h1 : v t.val (label t) ∈ Set.Icc loY (loY+1) := (hlabel t) ▸ ⟨(hzXY t).2.1,(hzXY t).2.2.le⟩
    have h2 : v s.val (label s) ∈ Set.Icc loY (loY+1) := (hlabel s) ▸ ⟨(hzXY s).2.1,(hzXY s).2.2.le⟩
    have hdy := Ranks.abs_sub_le_of_rank_dist hn hgrid hmove h1 h2 (hPart.mark_dist g hg t ht s hs).le
    rw [hlabel, hlabel, add_sub_cancel_left, one_mul] at hdy
    linarith
  · have hs : ∑ a ∈ G, a.card ≤ G.card * g.card := G.sum_le_card_nsmul _ _ hmax
    rw [show ∑ a ∈ G, a.card = good.card from hPart.sum_card] at hs
    exact htotal.trans (Nat.add_le_add_left (hs.trans (hzg.symm ▸ Nat.mul_le_mul_right g.card hcount)) _)

/-- Failure is equivalent to fixed, dense, finite templates realizable with their centers
inside arbitrarily small disks. -/
theorem erdos104_iff_exclusion : Audit104.Counting.Subquadratic ↔ ¬ Patterns.DenseCollapsingTemplates :=
  Patterns.erdos104_iff_no_denseCollapsingTemplates cutting

end
end Audit104.Localize
