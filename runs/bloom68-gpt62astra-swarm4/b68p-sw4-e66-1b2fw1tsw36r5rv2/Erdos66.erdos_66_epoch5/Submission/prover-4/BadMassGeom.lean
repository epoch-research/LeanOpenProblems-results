import Submission.BadMassBlock
import Submission.DesignLoopCost

/-! # Named geometric pools and the actual maximum rare degree

This companion uses the full graph API: the stage fibers are exactly the
original `badEdges` minus equal-key `loops`. The amplification can be taken at
the finite maximum degree of the true ordered multigraph, with no degree premise.
-/
noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology NearMean Schedule
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

theorem rareFiber_eq_badEdges_sdiff_loops {s t : ℕ} (hst : Adj s t) (n : ℕ) :
    W.rareFiber s t n = W.lay.badEdges s t n \ W.lay.loops s t n := by
  classical
  ext z; rw [W.mem_rareFiber]
  constructor
  · rintro ⟨_,hg,hk⟩; obtain ⟨he,hng⟩ := mem_sdiff.mp hg
    obtain ⟨_,hs,ht,_,_⟩ := W.lay.mem_edges.mp he
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,fun h ↦ hng (W.lay.mem_goodEdges.mpr ⟨he,h⟩)⟩,
      fun hl ↦ hk (by simpa only [Geom.Layout.key,hs,ht] using (mem_filter.mp hl).2)⟩
  · intro h; obtain ⟨hbad,hloop⟩ := mem_sdiff.mp h; obtain ⟨he,hng⟩ := mem_filter.mp hbad
    obtain ⟨_,hs,ht,_,_⟩ := W.lay.mem_edges.mp he
    exact ⟨hst,mem_sdiff.mpr ⟨he,fun hg ↦ hng (W.lay.mem_goodEdges.mp hg).2⟩,
      fun hk ↦ hloop (mem_filter.mpr ⟨he,by simpa only [Geom.Layout.key,hs,ht] using hk⟩)⟩

/-- For adjacent scheduled windows the full label prefix divides the smaller
physical bottom (in either order). -/
lemma rare_near_of_adj {s t : ℕ} (h : Adj s t) : W.lay.Near s t := by
  have lob {a b : ℕ} (hab : a ≤ b+1) : W.S.start a ≤ W.S.start b+1 := by
    change W.S.W.b a+1 ≤ W.S.W.b b+1+1
    have := (W.S.W.bottom_mono hab).trans (W.S.W.bottom_step b).2; omega
  refine ⟨W.aligned.lo_le_hi _,W.aligned.lo_le_hi _,lob h.1,lob h.2,Nat.succ_le_succ h.1,Nat.succ_le_succ h.2,?_⟩
  have eh : Monotone W.lay.hi := fun _ _ ht ↦ Nat.succ_le_succ ht
  have el : Monotone W.lay.lo := fun _ _ ht ↦ Nat.succ_le_succ (W.S.W.bottom_mono ht)
  rw [←eh.map_max,←el.map_min,W.aligned.labels,W.aligned.bottom]; exact W.mid_dvd h

open Classical in
/-- The finite star uses natural edge names, with the global keys at either end. -/
def rareStar (n : ℕ) (v : Geom.Layout.Key) := (W.rareEdges n).filter fun z ↦ W.lay.key z.1=v ∨ W.lay.key z.2=v

open Classical in
def rareVertices (n : ℕ) := ((W.rareEdges n).image (fun z ↦ W.lay.key z.1)) ∪
  ((W.rareEdges n).image (fun z ↦ W.lay.key z.2))

/-- Maximum incidence degree of the actual ordered rare pool (zero if empty). -/
def rareMaxDegree (n : ℕ) := (W.rareVertices n).sup fun v ↦ (W.rareStar n v).card

lemma rareStar_card_le_max (n : ℕ) (v : Geom.Layout.Key) : (W.rareStar n v).card ≤ W.rareMaxDegree n := by
  classical
  by_cases h : (W.rareStar n v).Nonempty
  · obtain ⟨z,hz⟩ := h; obtain ⟨he,hv⟩ := mem_filter.mp hz; apply le_sup (f := fun u ↦ (W.rareStar n u).card)
    exact mem_union.mpr (hv.imp (fun e ↦ mem_image.mpr ⟨z,he,e⟩) (fun e ↦ mem_image.mpr ⟨z,he,e⟩))
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- At most nine pairs of stages; full ordered incidence (both sides) costs
at most two directional degrees per stage pair. No assumption on `charge`. -/
theorem eventually_rareMaxDegree_le : ∀ᶠ n : ℕ in atTop,
    W.rareMaxDegree n ≤ 18*4^(W.S.W.m (W.S.occ 32 n)) := by
  classical
  filter_upwards [eventually_near_window W.aligned (by decide),eventually_card_nearPairs W.aligned (by decide)]
    with n hw hnum
  let j := W.S.occ 32 n; let g := fun z : ℕ × ℕ ↦ (W.lay.stage z.1,W.lay.stage z.2)
  unfold rareMaxDegree; apply Finset.sup_le; intro v _
  have hm : Set.MapsTo g ↑(W.rareStar n v) ↑(nearPairs W.lay n) := by
    intro z hz; obtain ⟨he,_⟩ := mem_filter.mp hz
    obtain ⟨hs,hst,_,_⟩ := mem_nearEdges.mp (W.mem_rareEdges.mp he).1
    apply mem_nearPairs.mpr; refine ⟨hst,z.1,mem_slice.mpr ⟨by omega,rfl,?_⟩⟩
    rw [show n-z.1 = z.2 by omega]
  rw [card_eq_sum_card_fiberwise hm]
  calc _ ≤ ∑ _ ∈ nearPairs W.lay n, 2*4^(W.S.W.m j) := by
         apply sum_le_sum; intro p hp
         have hj := (hw p hp).2
         have he := W.near_pair_key_degree_le (n := n) ((le_max_left ..).trans hj) ((le_max_right ..).trans hj)
           (W.rare_near_of_adj (mem_nearPairs.mp hp).1) ((W.rareFiber_subset p.1 p.2 n).trans sdiff_subset) v
         apply (card_le_card ?_).trans he
         intro z hz; obtain ⟨hstar,hp'⟩ := mem_filter.mp hz; obtain ⟨hr,hv⟩ := mem_filter.mp hstar
         exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hp'⟩,hv⟩
       _ = (nearPairs W.lay n).card*(2*4^(W.S.W.m j)) := by simp
       _ ≤ 9*(2*4^(W.S.W.m j)) := Nat.mul_le_mul_right _ hnum
       _ = _ := by dsimp only [j]; ring

/-- The actual maximum can be used in the exponential. Only the two local
precision payments remain. -/
theorem tendsto_scaled_rareMaxDegree (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k) :
    Tendsto (fun n : ℕ ↦ Real.exp ((2*W.rareMaxDegree n+1:ℕ):ℝ)*W.rareMass n / Real.log n) atTop (𝓝 0) := by
  apply W.tendsto_scaled_rareMass hE hr
  filter_upwards [W.eventually_rareMaxDegree_le] with n h
  exact h.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))

/-- Uniform bound on the maximum over *any finite collection* of targets in
one half-target block. The collection need not contain the target being tested. -/
theorem rareBlockDegree_le : ∀ᶠ j in atTop, ∀ T : Finset ℕ,
    (∀ i ∈ T, W.S.occ 32 (i/2) = j) → T.sup W.rareMaxDegree ≤ 18*4^(W.S.W.m (j+1)) := by
  filter_upwards [W.eventually_above_rareBlock (W.eventually_half_block.and W.eventually_rareMaxDegree_le)]
    with j h T hT
  apply Finset.sup_le; intro i hi
  have hj := hT i hi
  have hj' : j ≤ W.S.occ 32 i := hj ▸ W.S.occ_mono 32 (Nat.div_le_self ..)
  have hd := h i hj'; have hu := hd.1.2; rw [hj] at hu
  exact hd.2.trans (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) (W.S.W.length_mono hu)))

/-- Amplification by a *block maximum*, not just the degree of the current
target. Apart from precision, only membership in the same block is required. -/
theorem tendsto_scaled_rareBlockMax (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
    (T : ℕ → Finset ℕ) (hT : ∀ᶠ n : ℕ in atTop, ∀ i ∈ T n, W.S.occ 32 (i/2) = W.S.occ 32 (n/2)) :
    Tendsto (fun n : ℕ ↦ Real.exp ((2*(T n).sup W.rareMaxDegree+1:ℕ):ℝ)*W.rareMass n / Real.log n)
      atTop (𝓝 0) := by
  apply W.tendsto_scaled_rareMass_of_cap hE hr
  have hh := (W.S.tendsto_occ 32).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  filter_upwards [hh.eventually W.rareBlockDegree_le,(W.S.tendsto_occ 32).eventually W.eventually_degree_covered,hT]
    with n hm hd ht
  let j := W.S.occ 32 (n/2)
  have hj : j ≤ W.S.occ 32 n := W.S.occ_mono 32 (Nat.div_le_self ..)
  exact (hm (T n) ht).trans ((Nat.mul_le_mul (by decide : 18 ≤ 32)
    (Nat.pow_le_pow_right (by decide : 0<4) (Nat.le_add_right (W.S.W.m (j+1)) 4))).trans (hd (j+1) (by omega)))

/-- One cutoff works for all representative sets and all targets in their block. -/
theorem rareBlockMax_small (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
    (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ T : Finset ℕ,
    (∀ i ∈ T, W.S.occ 32 (i/2)=j) → ∀ n : ℕ, W.S.occ 32 (n/2)=j →
    (Real.exp ((2*T.sup W.rareMaxDegree+1:ℕ):ℝ)-1)*W.rareMass n ≤ η*W.S.L j := by
  filter_upwards [W.rareBlockDegree_le,W.rareMass_half_block_small hE hr η hη] with j h h' T ht n hn
  have hm := W.S.W.length_mono (show j+1 ≤ j+34 by omega)
  exact h' n hn _ ((h T ht).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by decide) (hm.trans (Nat.le_add_right ..)))))

end Erdos66.Assembly.Design
