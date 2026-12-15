import Submission.H.Base

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

-- Split the finite population at half radius. One side retains at least half
-- the mass, and the gap in radii allows the observation to pass to the limit.
private lemma thick_dist {X : Type} [MetricSpace X] {g : Line z → X} (ho : Observed g)
    {P : Line z → Prop} (hs : Thick P) (x : X) {ε : ℝ} (he : 0 < ε) :
    Thick (fun l => P l ∧ dist (g l) x < ε) ∨
      Thick (fun l => P l ∧ ε / 2 ≤ dist (g l) x) := by
  obtain ⟨s, ⟨⟨δ, hd, hm⟩, H, hz⟩, hP⟩ := hs
  obtain ⟨f, hf⟩ := ho
  let p (i : ℕ) (v : V) := dist (f i v) x < ε / 2
  by_cases h : ∀ᶠ i in z.U, δ / 2 * (k i : ℝ) ≤ ((s i).filter (p i)).card
  · left
    refine ⟨fun i => (s i).filter (p i), ⟨⟨δ / 2, half_pos hd, h⟩, H, ?_⟩, ?_⟩
    · exact hz.mono fun i hi => (Finset.filter_subset _ _).trans hi
    · intro l hl
      have ht := hl.mono fun _ hi => Finset.mem_filter.mp hi
      refine ⟨hP l (ht.mono fun _ hi => hi.1), lt_of_le_of_lt ?_ (half_lt_self he)⟩
      exact le_of_tendsto ((hf l).dist tendsto_const_nhds) (ht.mono fun _ hi => hi.2.le)
  · right
    refine ⟨fun i => (s i).filter fun v => ¬ p i v, ⟨⟨δ / 2, half_pos hd, ?_⟩, H, ?_⟩, ?_⟩
    · filter_upwards [hm, Ultrafilter.eventually_not.mpr h] with i hi hsmall
      rw [← Finset.card_filter_add_card_filter_not (s := s i) (p i),
        Nat.cast_add ((s i).filter (p i)).card _] at hi
      linarith only [hi, lt_of_not_ge hsmall]
    · exact hz.mono fun i hi => (Finset.filter_subset _ _).trans hi
    · intro l hl
      have ht := hl.mono fun _ hi => Finset.mem_filter.mp hi
      refine ⟨hP l (ht.mono fun _ hi => hi.1), ?_⟩
      exact ge_of_tendsto ((hf l).dist tendsto_const_nhds) (ht.mono fun _ hi => le_of_not_gt hi.2)

theorem locate {X : Type} [MetricSpace X] {g : Line z → X} (ho : Observed g) {P : Line z → Prop}
    (hs : Thick P) {S : Set X} (hc : IsCompact S) (hp : ∀ l, P l → g l ∈ S) :
    ∃ x ∈ S, ∀ ε : ℝ, 0 < ε → Thick (fun l => P l ∧ dist (g l) x < ε) := by
  classical
  by_contra! hn
  choose ε he hbad using fun x : S => hn x x.property
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x : S => Metric.ball x.val (ε x / 2))
    (fun _ => Metric.isOpen_ball) fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (he _))⟩
  have avoid (u : Finset S) : Thick (fun l => P l ∧ ∀ x ∈ u, ε x / 2 ≤ dist (g l) x.val) := by
    induction u using Finset.induction_on with
    | empty => exact hs.mono fun l hl => ⟨hl, by simp⟩
    | @insert x u _ ih =>
      rcases thick_dist ho ih x.val (he x) with hin | hout
      · exact (hbad x (hin.mono fun l hl => ⟨hl.1.1, hl.2⟩)).elim
      · exact hout.mono fun l hl => ⟨hl.1.1, (Finset.forall_mem_insert _ _ _).mpr ⟨hl.2, hl.1.2⟩⟩
  obtain ⟨l, hl, hu⟩ := (avoid t).witness
  obtain ⟨x, hx, hb⟩ := Set.mem_iUnion₂.mp (ht (hp l hl))
  exact (not_lt_of_ge (hu x hx)) (Metric.mem_ball.mp hb)

theorem sight (z : Lens Y C F) (i : R) : ∃ m, Seen z i m := by
  obtain ⟨_, _, h⟩ := diverse z
  have ho : Observed (fun l : Line z => l.m) := ⟨fun j => (z.atI j).m, fun l => l.slope⟩
  obtain ⟨m, _, hm⟩ := locate ho (h i 1 one_pos).1
    (show IsCompact (Set.Icc (-a.K) a.K) from isCompact_Icc) (fun l _ => abs_le.mp l.mag)
  refine ⟨m, 1, fun δ hd => (hm δ hd).mono ?_⟩
  rintro l ⟨⟨ha, hr, hb⟩, hs⟩
  refine ⟨ha, hr, ?_, ?_⟩
  · exact (show |l.b| < 1 by simpa [closedTo] using hb).le
  · simpa [Real.dist_eq] using hs

end Erdos104.H
