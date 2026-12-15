import Submission.H.Axis

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace TwoAux

theorem vertex_pt {w : View a} {e : Edge} (he : e ∈ w.E) {r s : R} (hrs : r ≠ s) :
    w.x (v e r, v e s) = w.pt e := by
  unfold View.pt View.x
  rw [w.page.marks.hit e he r s hrs]

theorem in_zone {w : View a} (hw : w.e ∈ w.E) {e : Edge} (he : e ∈ w.E)
    (hn : ‖w.pt e‖ ≤ 2) (r : R) : v e r ∈ w.zone (giant a * 2) := by
  obtain ⟨s,hs⟩ := exists_ne r
  refine View.mem_zone.mpr ⟨w.page.marks.line e he r,
    (View.line_bnd hw (w.page.marks.pair he hs.symm)).trans ?_⟩
  rw [vertex_pt he hs.symm]
  exact mul_le_mul_of_nonneg_left hn (zero_le_one.trans (giant_le a))

abbrev vertices (S : System) (r : R) := S.image (fun e => v e r)

/-- A mark is determined by its vertices in any two distinct roles. -/
theorem count {w : View a} (hw : w.e ∈ w.E) {S : System}
    (hS : ∀ e ∈ S, e ∈ w.E ∧ ‖w.pt e‖ ≤ 2) (r : R) :
    S.card ≤ (vertices S r).card * (w.zone (giant a * 2)).card := by
  obtain ⟨s,hs⟩ := exists_ne r
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun e => (v e r, v e s)) ?_ ?_
  · exact fun e he => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he,
      in_zone hw (hS e he).1 (hS e he).2 s⟩
  intro e he f hf h
  apply (dotted w.page.marks).2.2 e (hS e he).1 f (hS f hf).1 (v e r, v e s)
    (dots_iff.mpr ⟨r,s,hs.symm,rfl⟩)
  exact dots_iff.mpr ⟨r,s,hs.symm,h⟩

theorem population {S : ℕ → System} {B : ℝ} (hB : 0 < B)
    (hS : ∀ᶠ i in z.U, ∀ e ∈ S i, e ∈ (z.atI i).E ∧ ‖(z.atI i).pt e‖ ≤ 2)
    (hm : ∀ᶠ i in z.U, (k i : ℝ)^2 ≤ B * (S i).card) (r : R) :
    Pop z (fun i => vertices (S i) r) := by
  obtain ⟨L,hL,hz⟩ := z.lines (giant a * 2)
  have hL' := zero_lt_one.trans_le hL
  constructor
  · refine ⟨1 / (B*L), by positivity, ?_⟩
    filter_upwards [z.good,hS,hm,hz] with i hw hs hi hl
    have hk : 0 < (k i : ℝ) := by unfold k; positivity
    have hc : ((S i).card : ℝ) ≤ (vertices (S i) r).card *
        (((z.atI i).zone (giant a * 2)).card : ℝ) := by exact_mod_cast count hw hs r
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos hB hL')]
    apply le_of_mul_le_mul_right _ hk
    calc
      (k i : ℝ) * k i ≤ B * (S i).card := by simpa only [pow_two] using hi
      _ ≤ B * ((vertices (S i) r).card * (L * k i)) := mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_left hl (by positivity))) hB.le
      _ = _ := by ring
  · refine ⟨giant a * 2, ?_⟩
    filter_upwards [z.good,hS] with i hw hs l hl
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
    exact in_zone hw (hs e he).1 (hs e he).2 r

theorem close {l : Line z} {p q : Pt} {ε δ : ℝ} (h : q.2 = l.m * q.1 + l.b)
    (hd : dist q p ≤ ε) (hδ : (a.K + 1)*ε < δ) : closedTo l p δ := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
  unfold closedTo
  rw [show l.m * p.1 + l.b - p.2 = (q.2 - p.2) - l.m * (q.1 - p.1) by rw [h]; ring]
  apply lt_of_le_of_lt (abs_sub _ _) _
  rw [abs_mul]
  have hm := mul_le_mul l.mag hd.1 (abs_nonneg _) (zero_le_one.trans a.hk)
  linarith [hd.2]

/-- A sequence of marked vertices gives a probe; taking its limit preserves incidence. -/
theorem on_line {l : Line z} {e : ℕ → Edge} {r : R} {u : ℕ → Pt} {p : Pt} {ε δ : ℝ}
    (hu : Tendsto u z.U (𝓝 p)) (hδ : (a.K + 1)*ε < δ)
    (he : ∀ᶠ i in z.U, e i ∈ (z.atI i).E ∧ ‖(z.atI i).pt (e i)‖ ≤ 2 ∧
      dist ((z.atI i).pt (e i)) (u i) ≤ ε ∧ v (e i) r = l.seq i) :
    l.Active ∧ l.role = r ∧ closedTo l p δ := by
  obtain ⟨s,hs⟩ := exists_ne r
  let d : ℕ → Pair := fun i => (v (e i) r, v (e i) s)
  have hb : Bd z.time (fun i => (z.atI i).x (d i)) := by
    refine ⟨2, he.mono fun i hi => ?_⟩
    change ‖(z.atI i).x (d i)‖ ≤ 2
    rw [show (z.atI i).x (d i) = _ from vertex_pt hi.1 hs.symm]
    exact hi.2.1
  have hp : Probe l d := by
    refine ⟨he.mono fun i hi => mem_row.mpr ⟨?_,hi.2.2.2⟩,hb⟩
    exact (z.atI i).page.marks.pair hi.1 hs.symm
  refine ⟨hp.active.mp ?_, ?_, close (hp.inc hb.tend) (le_of_tendsto (hb.tend.dist hu) ?_) hδ⟩
  · filter_upwards [he,Y.t.inherit.eventually Y.live.sub] with i hi ha
    exact ha.1 (Finset.mem_biUnion.mpr ⟨e i,hi.1,dots_iff.mpr ⟨r,s,hs.symm,rfl⟩⟩)
  · obtain ⟨i,hi,hf⟩ := (he.and l.fixed).exists
    exact hf.symm.trans (congrArg Prod.fst hi.2.2.2.symm)
  · filter_upwards [he] with i hi
    rw [show (z.atI i).x (d i) = _ from vertex_pt hi.1 hs.symm]
    exact hi.2.2.1

/-- A cluster of many marked points at each fixed resolution gives thick sets
of active lines near the limiting center, separately in every role. -/
theorem cluster (z : Lens Y C F) (u : ℕ → Edge) {p : Pt}
    (hu : Tendsto (fun i => (z.atI i).pt (u i)) z.U (𝓝 p))
    (hb : ∀ᶠ i in z.U, ‖(z.atI i).pt (u i)‖ ≤ 1)
    (hm : ∀ j : ℕ, 1 ≤ j → ∀ᶠ i in z.U, (k i : ℝ)^2 ≤ z.bound j *
      hits (z.atI i).page.n (F (parent i)) (u i) (z.r i / j))
    (r : R) (δ : ℝ) (hδ : 0 < δ) :
    Thick fun l : Line z => l.Active ∧ l.role = r ∧ closedTo l p δ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max 1 ((a.K+1)/δ))
  have hj' := (le_max_left _ _).trans hj.le
  have jp := zero_lt_one.trans_le hj'
  have hδ' : (a.K + 1) * (1 / (j:ℝ)) < δ := by
    rw [mul_one_div, div_lt_iff₀ jp, mul_comm δ]
    exact (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hj)
  let S (i : ℕ) := cut (F (parent i)) (z.atI i).page.n.p
    (Metric.closedBall ((z.atI i).page.n.p (u i)) (z.r i / j))
  have hS : ∀ᶠ i in z.U, ∀ e ∈ S i, e ∈ (z.atI i).E ∧ ‖(z.atI i).pt e‖ ≤ 2 ∧
      dist ((z.atI i).pt e) ((z.atI i).pt (u i)) ≤ 1 / (j:ℝ) := by
    filter_upwards [z.check,hb] with i hi hi' e he
    obtain ⟨hf,hd⟩ := mem_cut.mp he
    have hx : dist ((z.atI i).pt e) ((z.atI i).pt (u i)) ≤ 1 / (j:ℝ) := by
      rw [View.pt_dist, div_le_iff₀ (z.pos i), div_mul_eq_mul_div, one_mul]
      exact Metric.mem_closedBall.mp hd
    refine ⟨hi.1 hf,?_,hx⟩
    have h1 := hx.trans (one_div_le_one_div_of_le zero_lt_one hj')
    rw [div_one] at h1
    have h2 := dist_triangle ((z.atI i).pt e) ((z.atI i).pt (u i)) 0
    rw [dist_zero_right,dist_zero_right] at h2
    linarith
  refine ⟨fun i => vertices (S i) r, population (zero_lt_one.trans_le (z.factor j))
    (hS.mono fun _ h e he => ⟨(h e he).1,(h e he).2.1⟩) (hm j (Nat.one_le_cast.mp hj')) r, ?_⟩
  intro l hl
  obtain ⟨e,he⟩ := Time.choose (t := z.time) (hl.mono fun _ h => Finset.mem_image.mp h)
  refine on_line (e := e) hu hδ' ?_
  filter_upwards [hS,he] with i hi hi'
  exact ⟨(hi _ hi'.1).1,(hi _ hi'.1).2.1,(hi _ hi'.1).2.2,hi'.2⟩

end TwoAux

theorem diverse (z : Lens Y C F) : Diverse z := by
  have he (i : ℕ) : (z.atI i).pt (z.e i) = 0 := by
    change (z.r i)⁻¹ • ((z.atI i).page.n.p (z.e i) - (z.atI i).page.n.p (z.e i)) = 0
    rw [sub_self, smul_zero]
  have hf : ∀ᶠ i in z.U, ‖(z.atI i).pt (z.f i)‖ = 1 := by
    filter_upwards [z.check] with i hi
    rw [← dist_zero_left, ← he i, View.pt_dist, hi.2.2.2.1, div_self (z.pos i).ne']
  have hb : Bd z.time (fun i => (z.atI i).pt (z.f i)) := ⟨1,hf.mono fun _ h => h.le⟩
  refine ⟨_, tendsto_nhds_unique hb.tend.norm (tendsto_const_nhds.congr' (hf.mono fun _ h => h.symm)), ?_⟩
  intro r δ hδ
  constructor
  · apply TwoAux.cluster z z.e (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he i).symm))
      (Eventually.of_forall fun i => by rw [he,norm_zero]; exact zero_le_one) _ r δ hδ
    exact fun j hj => z.check.mono fun _ hi => (hi.2.2.2.2.1 j hj).1
  · apply TwoAux.cluster z z.f hb.tend (hf.mono fun _ h => h.le) _ r δ hδ
    exact fun j hj => z.check.mono fun _ hi => (hi.2.2.2.2.1 j hj).2

end Erdos104.H
