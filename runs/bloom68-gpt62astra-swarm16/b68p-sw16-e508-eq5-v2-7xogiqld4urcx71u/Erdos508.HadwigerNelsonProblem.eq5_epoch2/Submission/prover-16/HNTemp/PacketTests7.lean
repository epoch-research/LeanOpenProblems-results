import Submission.HNTemp.PacketDefs7
import Submission.HNTemp.RibbonTuning

/-! Strict distance tests for the rotated, truncated arcs of `StrictPacket`. -/
namespace Erdos508.Contact
open Filter Set
open scoped Topology

/-- A fixed negative test angle eventually stays in the truncated parameter interval. -/
theorem Scales.fixed_mem_cut {s cut : ℕ → ℝ} (sc : Scales s cut) {lo t : ℝ}
    (ht : t ∈ Ioo lo 0) : ∀ᶠ n in atTop, t ∈ Ioo lo (cut n) :=
  (sc.tendsto_cut.eventually (eventually_gt_nhds ht.2)).mono fun _ hn => ⟨ht.1, hn⟩

private theorem rotated_lt (k : Fin 6) {z w : ℂ} (hn : F z w < 0) :
    dist (q k * z) (q k * w) < 1 := by
  rwa [← F_lt_zero_iff_dist_lt_one, F_q]

private theorem rotated_gt (k : Fin 6) {z w : ℂ} (hp : 0 < F z w) :
    1 < dist (q k * z) (q k * w) := by
  rwa [← F_pos_iff_one_lt_dist, F_q]

/-- The `oo` field. Fix `w` on the successor arc; the two tests on the old arc
are a moving ray and a fixed angle. The threshold for `m` can depend on `n`. -/
theorem packet_oo {L : ℝ} (hL : 0 < L) {s cut : ℕ → ℝ} (sc : Scales s cut) (k : Fin 6) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      (∃ t ∈ Ioo (-L) (cut n), cross (rotO s n k t) (-L) (cut m) (rotO s m (k+1))) ∨
      ∃ t ∈ Ioo (-L) (cut m), cross (rotO s m (k+1) t) (-L) (cut n) (rotO s n k) := by
  obtain ⟨k₀, hk₀, w, hw, t₂, ht₂, htests⟩ := neighbor_OO_fixed_ratio hL
  filter_upwards [sc.tendsto_s.eventually htests, sc.ray_cut k₀ hk₀, sc.fixed_mem_cut ht₂]
    with n ⟨hray, hinner⟩ hcut ht₂n
  filter_upwards [sc.tendsto_s.eventually hinner, sc.fixed_mem_cut hw] with m ⟨hn, hp⟩ hwm
  refine Or.inr ⟨w, hwm, -k₀ * s n, ⟨hray.1, hcut⟩, t₂, ht₂n, ?_, ?_⟩
  · rw [dist_comm]
    simpa only [rotO, q_succ, mul_assoc] using rotated_lt k hn
  · rw [dist_comm]
    simpa only [rotO, q_succ, mul_assoc] using rotated_gt k hp

/-- The `oi` field. All three angles are chosen before the scale index. -/
theorem packet_oi {L : ℝ} (hL : 0 < L) {s cut : ℕ → ℝ} (sc : Scales s cut) (k : Fin 6) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioo (-L) (cut n),
      cross (rotO s n k t) (-L) (cut n) (rotI s n (k+1)) := by
  obtain ⟨t, ht, d₁, hd₁, d₂, hd₂, htests⟩ := neighbor_OI_fixed hL
  filter_upwards [sc.tendsto_s.eventually htests, sc.fixed_mem_cut ht,
    sc.fixed_mem_cut hd₁, sc.fixed_mem_cut hd₂] with n ⟨hn, hp⟩ htn hd₁n hd₂n
  refine ⟨t, htn, d₁, hd₁n, d₂, hd₂n, ?_, ?_⟩
  · simpa only [rotO, rotI, q_succ, mul_assoc] using rotated_lt k hn
  · simpa only [rotO, rotI, q_succ, mul_assoc] using rotated_gt k hp

private theorem fixed_tip_cross {s cut : ℕ → ℝ} (sc : Scales s cut)
    {lo θ : ℝ} {Z : ℝ → ℝ → ℂ}
    (htests : ∃ u ∈ Ioo lo 0, ∃ v ∈ Ioo lo 0, ∀ᶠ x in 𝓝[>] (0 : ℝ),
      F (Q θ) (Z x u) < 0 ∧ 0 < F (Q θ) (Z x v)) (j : Fin 3) :
    let k : Fin 6 := ⟨2*j.val, by omega⟩
    ∀ᶠ n in atTop, cross (T j.val θ) lo (cut n) (fun t => q k * Z (s n) t) := by
  intro k
  have hT : T j.val θ = q k * Q θ := T_eq_rotate _ _
  obtain ⟨u, hu, v, hv, hsign⟩ := htests
  rw [hT]
  filter_upwards [sc.tendsto_s.eventually hsign, sc.fixed_mem_cut hu, sc.fixed_mem_cut hv]
    with n ⟨hn, hp⟩ hun hvn
  exact ⟨u, hun, v, hvn, rotated_lt k hn, rotated_gt k hp⟩

/-- The `tip_cross` field holds at every sufficiently small nonzero seam angle:
negative angles use the inner arc, positive angles the outer arc. -/
theorem packet_tip_cross {L : ℝ} (hL : 0 < L) {s cut : ℕ → ℝ} (sc : Scales s cut) :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ∀ j : Fin 3, let k : Fin 6 := ⟨2*j.val, by omega⟩
      ∀ᶠ n in atTop, cross (T j.val θ) (-L) (cut n) (rotO s n k) ∨
        cross (T j.val θ) (-L) (cut n) (rotI s n k) := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · filter_upwards [seam_I_fixed hL] with θ hθ
    intro j
    exact (fixed_tip_cross sc hθ j).mono fun _ hc => Or.inr hc
  · filter_upwards [seam_O_fixed hL] with θ hθ
    intro j
    exact (fixed_tip_cross sc hθ j).mono fun _ hc => Or.inl hc

/-- The `tips_unit` field needs no smallness or sign assumption on `θ`. -/
theorem packet_tips_unit (θ : ℝ) :
    Pairwise fun a b : Fin 3 => dist (T a.val θ) (T b.val θ) = 1 := by
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := seam_triangle_dist θ
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | exact (hab rfl).elim | assumption | rwa [dist_comm]

/-- Quadratic truncation satisfies `Scales` for any real coefficient. -/
theorem Scales.quadratic {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0)) (C : ℝ) :
    Scales s (fun n => -C * (s n)^2) where
  tendsto_s := hs
  tendsto_cut := by simpa using ((tendsto_nhds_of_tendsto_nhdsWithin hs).pow 2).const_mul (-C)
  ray_cut k hk := hs.eventually (ray_lt_cutoff hk C)

/-- Dividing the negative scale by `n+1` also clears every negative ray. -/
theorem Scales.div_succ {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0)) :
    Scales s (fun n => -s n / ((n : ℝ) + 1)) := by
  have hrec : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hs₀, hspos⟩ := tendsto_nhdsWithin_iff.mp hs
  refine ⟨hs, ?_, ?_⟩
  · simpa only [neg_zero, zero_mul, mul_one_div] using hs₀.neg.mul hrec
  · intro k hk
    filter_upwards [hspos, hrec.eventually (eventually_lt_nhds hk)] with n hn hlt
    simpa only [neg_mul, mul_comm k (s n), neg_div, mul_one_div] using
      neg_lt_neg (mul_lt_mul_of_pos_left hlt (show 0 < s n from hn))

#print axioms Scales.fixed_mem_cut
#print axioms packet_oo
#print axioms packet_oi
#print axioms packet_tip_cross
#print axioms packet_tips_unit
#print axioms Scales.quadratic
#print axioms Scales.div_succ

end Erdos508.Contact
