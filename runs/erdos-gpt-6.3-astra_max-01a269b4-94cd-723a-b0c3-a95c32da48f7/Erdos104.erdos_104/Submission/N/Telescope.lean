import Submission.N.Base

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {w : Crop z} {D f : Pay} {l : Line z} {x r : ℝ}

private lemma crop_row (i : ℕ) (b : Pair → ℝ) {ε L : ℝ}
    (hr : 0 < r) (he : 0 < ε) (hL : 0 < L)
    (hd : ∀ p ∈ (w.B.s i).P, 1 ≤ D i p)
    (hb : ∀ p ∈ (w.B.s i).P, |b p| ≤ L ∧ f i p ≤ b p - b ((w.B.s i).step p) + ε * D i p)
    (hi : ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 → p ∈ w.pulse.A i) :
    ∑ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) * f i p ≤
      ε*r * (∑ p ∈ row (w.B.s i).P (l.seq i), D i p) + 4*r*L := by
  have hsub : row (w.B.s i).P (l.seq i) ⊆ row (z.atI i).P (l.seq i) := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_row.mp hp
    exact mem_row.mpr ⟨(w.inside i).2 hp,hl⟩
  rw [← Finset.sum_subset hsub]
  · let v := z.atI i
    let X := fun y : ℝ => v.r⁻¹ * (y - (v.page.n.p v.e).1)
    have hx : Monotone X := fun _ _ h =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (inv_pos.mpr v.pos).le
    have h := row_estimate (w.B.p i).rows (l.seq i) (fun p => ε * D i p) b X hx x hr hL
      (fun p hp => (hb p hp).1)
    simp only [w.chart i] at h
    calc
      _ ≤ ∑ p ∈ row (w.B.s i).P (l.seq i), tent x r (v.X p) *
          (ε * D i p + b p - b ((w.B.s i).step p)) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
        rw [add_sub_assoc, add_comm]
        exact (hb p (mem_row.mp hp).1).2
      _ ≤ (∑ p ∈ row (w.B.s i).P (l.seq i), tent x r (v.X p) * (ε * D i p)) + 4*r*L := h
      _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← mul_assoc, mul_comm ε r]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (max_le hr.le (sub_le_self _ (abs_nonneg _))) he.le)
          (zero_le_one.trans (hd p (mem_row.mp hp).1))
  · intro p hp hn
    have hz : tent x r ((z.atI i).X p) = 0 := by_contra fun h =>
      hn (mem_row.mpr ⟨(w.inside i).1 (Finset.mem_inter.mp (hi p hp h)).2,(mem_row.mp hp).2⟩)
    rw [hz, zero_mul]

private lemma capped_upper (hb : Budget w.pulse.s D) (hp : coreCost w D l)
    (hq : Capped w.pulse.s D f) (hr : 0 < r)
    (hi : ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 →
      p ∈ w.pulse.A i) (u : ℝ) (hu : 0 < u) : ∀ᶠ i in z.U, frameSum l x r f i < u := by
  let cost := fun i => (∑ p ∈ row (w.pulse.s i).P (l.seq i), D i p) / (k i : ℝ)
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun ε : ℝ => ε*r*limU z.time cost) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (h0.mul_const r).mul_const (limU z.time cost)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,hs⟩ := (hpos.and (hz.eventually (gt_mem_nhds hu))).exists
  obtain ⟨L,hL,hb'⟩ := hq ε he
  obtain ⟨_,_,hd⟩ := hb
  have eq : w.pulse.s.U = z.U := w.Ueq
  rw [eq] at hd hb'
  have ht := (hp.tend.const_mul (ε*r)).add
    ((tendsto_const_nhds (x := 4*r*L)).div_atTop Y.t.big)
  rw [add_zero] at ht
  filter_upwards [hi, hd, hb', ht.eventually (gt_mem_nhds hs)] with i hi hdi hbi ht'
  obtain ⟨b,hb⟩ := hbi
  refine lt_of_le_of_lt ?_ ht'
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (crop_row i b hr he hL hdi.2 hb hi) (Nat.cast_nonneg _)

theorem quiet_row (hb : Budget w.pulse.s D) (hp : coreCost w D l) (hq : Quiet w.pulse.s D f)
    (hr : 0 < r) (hi : ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 →
      p ∈ w.pulse.A i) : Tendsto (frameSum l x r f) z.U (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => ?_, capped_upper hb hp hq.1 hr hi⟩
  simpa only [frameSum, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div, neg_lt_neg_iff]
    using capped_upper hb hp hq.2 hr hi (-u) (neg_pos.mpr hu)

private lemma tiny_capped {s : Stream} (h : Tiny s D f) : Capped s D f := by
  intro ε he
  refine ⟨1, one_pos, (h ε he).mono fun i hi => ⟨fun _ => 0, fun p hp => ?_⟩⟩
  simpa using (le_abs_self _).trans (hi p hp)

theorem tiny_row (hb : Budget w.pulse.s D) (hp : coreCost w D l) (hq : Tiny w.pulse.s D (masked w.pulse f))
    (hr : 0 < r) (hi : ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 →
      p ∈ w.pulse.A i) : Tendsto (frameSum l x r f) z.U (𝓝 0) := by
  have hn : Tiny w.pulse.s D (-(masked w.pulse f)) := by
    simpa only [Tiny, Pi.neg_apply, abs_neg] using hq
  refine (quiet_row hb hp ⟨tiny_capped hq,tiny_capped hn⟩ hr hi).congr' ?_
  filter_upwards [hi] with i hi
  unfold frameSum
  refine congrArg (· / (k i : ℝ)) (Finset.sum_congr rfl fun p hp => ?_)
  by_cases h : tent x r ((z.atI i).X p) = 0
  · rw [h,zero_mul,zero_mul]
  · simp [masked, Pulse.z, flag, hi p hp h]

end Erdos104.N
