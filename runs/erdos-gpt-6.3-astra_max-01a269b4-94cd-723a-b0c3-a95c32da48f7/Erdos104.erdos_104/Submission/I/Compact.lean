import Submission.I.Base

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

private lemma bounded_tags (h : Lab Y ι) : ∃ K : Set (TrioV ι), IsCompact K ∧
    ∀ᶠ i in Y.U, ∀ e ∈ Y.E i, h.tag i e ∈ K := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨_, isCompact_closedBall 0 B, ?_⟩
  filter_upwards [hb] with i hi e he
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hB.le).mpr fun j => hi _ ?_
  exact (T.dotted (Y.p i).marks).1 (Finset.mem_biUnion.mpr ⟨e,he,in_dots e j⟩)

theorem compact (h : Lab Y ι) : IsCompact (loci h) := by
  obtain ⟨K,hc,hb⟩ := bounded_tags h
  refine hc.of_isClosed_subset (isClosed_of_closure_subset ?_) ?_
  · intro x hx ε he
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos he)
    obtain ⟨δ,hδ,hm⟩ := hy (ε / 2) (half_pos he)
    have hs : Metric.ball y (ε / 2) ⊆ Metric.ball x ε :=
      Metric.ball_subset_ball' (by rw [dist_comm]; linarith)
    exact ⟨δ,hδ,hm.mono fun i hi => hi.trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ hy => hs hy)))⟩
  · intro x hx
    rw [← hc.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε he
    obtain ⟨δ,hδ,hm⟩ := hx ε he
    obtain ⟨i,hi,hi'⟩ := (hm.and hb).exists
    obtain ⟨e,he'⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hδ (sq_pos_of_pos (Y.pos i))).trans_le hi))
    obtain ⟨he,hd⟩ := Finset.mem_filter.mp he'
    exact ⟨_,hi' e he, Metric.mem_ball'.mp hd⟩

theorem hit {K : Set (TrioV ι)} (hc : IsCompact K) {δ : ℝ} (hd : 0 < δ) (hk : mass h K δ) :
    ∃ x ∈ K, x ∈ loci h := by
  by_contra hn
  simp only [loci, Set.mem_ofPred_eq, not_exists, not_and, not_forall] at hn
  choose ε he hbad using fun x : K => hn x x.property
  let U (x : K) := Metric.ball x.val (ε x)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (he _)⟩
  let u := δ / ((t.card : ℝ) + 1)
  have hu : 0 < u := by unfold u; positivity
  have hall : ∀ᶠ i in Y.U, ∀ x ∈ t, ¬ u * Y.size i ^ 2 ≤ (labelsAt h (U x) i).card :=
    (eventually_all_finset t).mpr fun x _ => Ultrafilter.eventually_not.mpr (hbad x u hu)
  obtain ⟨i,hi,hi'⟩ := (hk.and hall).exists
  have hs : labelsAt h K i ⊆ t.biUnion (fun x => labelsAt h (U x) i) := by
    intro e he
    obtain ⟨he,hK⟩ := Finset.mem_filter.mp he
    obtain ⟨x,hx,hU⟩ := Set.mem_iUnion₂.mp (ht hK)
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨he,hU⟩⟩
  apply not_lt_of_ge hi
  calc
    _ ≤ ((∑ x ∈ t, (labelsAt h (U x) i).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ ≤ ∑ _x ∈ t, u * Y.size i ^ 2 := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun x hx => (lt_of_not_ge (hi' x hx)).le
    _ < _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos (Y.pos i))
      unfold u
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith

theorem exists_loc (h : Lab Y ι) : (loci h).Nonempty := by
  obtain ⟨K,hc,hb⟩ := bounded_tags h
  obtain ⟨δ,hδ,hm⟩ := Y.live.freq
  have hm' : mass h K δ := by
    filter_upwards [hm,hb] with i hi hi'
    rw [labelsAt, Finset.filter_true_of_mem hi']
    exact hi
  obtain ⟨x,_,hx⟩ := hit hc hδ hm'
  exact ⟨x,hx⟩

omit [Fintype ι] in
private lemma mem_labels {S : Set (TrioV ι)} {i : ℕ} {e : Edge} :
    e ∈ labelsAt h S i ↔ e ∈ Y.E i ∧ h.tag i e ∈ S := Finset.mem_filter

theorem low (h : Lab Y ι) : Low Y (cost h) := by
  obtain ⟨K,hc,hb⟩ := bounded_tags h
  obtain ⟨D,hD,hP⟩ := Y.lim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let u := ε / 2 / D
  have hu : 0 < u := by unfold u; positivity
  let S := K ∩ {x | u ≤ Metric.infDist x (loci h)}
  have hs : IsCompact S := hc.inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have hn : ¬ mass h S (ε / 2) := by
    intro hm
    obtain ⟨x,⟨_,hx⟩,hl⟩ := hit hs (half_pos he) hm
    exact hu.not_ge (hx.trans_eq (Metric.infDist_zero_of_mem hl))
  filter_upwards [Ultrafilter.eventually_not.mpr hn,hb,hP] with i hi hi' hp
  have h0 := sq_pos_of_pos (Y.pos i)
  have hE : ((Y.E i).card : ℝ) ≤ D * Y.size i ^ 2 :=
    (Nat.cast_le.mpr (T.PruneAux.card_le (Y.p i).marks)).trans hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) h0.le), div_lt_iff₀ h0]
  calc
    _ ≤ ∑ e ∈ Y.E i, (u + if e ∈ labelsAt h S i then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [abs_of_nonneg (show 0 ≤ cost h i e from le_min zero_le_one Metric.infDist_nonneg)]
      split_ifs with hm
      · exact (min_le_left _ _).trans (le_add_of_nonneg_left hu.le)
      · rw [add_zero]
        refine (min_le_right _ _).trans (le_of_not_ge fun hl => hm ?_)
        exact mem_labels.mpr ⟨he,hi' e he,hl⟩
    _ = ((Y.E i).card : ℝ) * u + (labelsAt h S i).card := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (show labelsAt h S i ⊆ Y.E i from
          fun _ hE => (mem_labels.mp hE).1),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    _ < D * Y.size i ^ 2 * u + ε / 2 * Y.size i ^ 2 :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hE hu.le) (lt_of_not_ge hi)
    _ = _ := by
      rw [mul_right_comm D, show D * u = ε / 2 from mul_div_cancel₀ _ hD.ne',
        ← add_mul, add_halves]

theorem col {x : TrioV ι} (hx : x ∈ loci h) : Col h.m x := by
  intro k
  let f (y : TrioV ι) := L.rel (fun j => y j h.m) (fun j => y j k)
  have hc : Continuous f := by unfold f L.rel; fun_prop
  change f x = 0
  by_contra hn
  let u := |f x| / 2
  have hu : 0 < u := half_pos (abs_pos.mpr hn)
  obtain ⟨ε,he,hs⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := u)) hc.abs) x (half_lt_self (abs_pos.mpr hn))
  obtain ⟨δ,hδ,hm⟩ := hx ε he
  have ht := (h.ok k).fits
  unfold Low at ht
  obtain ⟨i,hi,hsub,hno,hsmall⟩ := (hm.and (Y.live.sub.and (h.normed.and
    (ht.eventually (gt_mem_nhds (mul_pos hδ hu)))))).exists
  apply not_le_of_gt ((div_lt_iff₀ (sq_pos_of_pos (Y.pos i))).mp hsmall)
  let E := labelsAt h (Metric.ball x ε) i
  calc
    _ = δ * Y.size i ^ 2 * u := mul_right_comm _ _ _
    _ ≤ (E.card : ℝ) * u := mul_le_mul_of_nonneg_right hi hu.le
    _ = ∑ _e ∈ E, u := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ E, |err Y (h.h k) i e| := by
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨he,hball⟩ := Finset.mem_filter.mp he
      have hread : (fun j => h.tag i e j h.m) = read (slope Y) i e :=
        funext fun j => (hno _ (hsub.1 (Finset.mem_biUnion.mpr ⟨e,he,in_dots e j⟩))).2
      have hlt : u < |f (h.tag i e)| := hs hball
      unfold f at hlt
      rw [hread] at hlt
      exact hlt.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)

end Erdos104.I
