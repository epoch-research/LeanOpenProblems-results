import Submission.P.Box

noncomputable section
namespace Erdos104.P
open Erdos104 D A M W T Z H Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System}

lemma core_swap {w : View a} {l m : V} (h : (l,m) ∈ core w) : (m,l) ∈ core w := by
  obtain ⟨hp,hx⟩ := mem_cut.mp h
  obtain ⟨hl,hm,hne⟩ := mem_pairs.mp hp
  exact mem_cut.mpr ⟨mem_pairs.mpr ⟨hm,hl,hne.symm⟩, (w.turn l m) ▸ hx⟩

namespace CropAux
variable (w : View a)

lemma curves_sub : curves w ⊆ w.L := by
  intro l hl
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hl
  exact (mem_pairs.mp (mem_cut.mp h).1).1

lemma inside : core w ⊆ pairs (curves w) := by
  rintro ⟨l,m⟩ h
  exact mem_pairs.mpr ⟨Finset.mem_image_of_mem Prod.fst h,
    Finset.mem_image_of_mem Prod.fst (core_swap h), (mem_pairs.mp (mem_cut.mp h).1).2.2⟩

lemma pairs_sub : pairs (curves w) ⊆ w.P := by
  rintro ⟨l,m⟩ h
  obtain ⟨hl,hm,hne⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨curves_sub w hl,curves_sub w hm,hne⟩

lemma incident {e : Edge} (he : e ∈ body w) {i j : R} (hij : i ≠ j) :
    (M.v e i,M.v e j) ∈ core w := by
  obtain ⟨he,hx⟩ := mem_cut.mp he
  refine mem_cut.mpr ⟨w.page.marks.pair he hij, ?_⟩
  rw [View.x, w.page.marks.hit e he i j hij]
  exact hx

def page : Page a where
  b := w.page.b
  small := w.page.small
  n := ⟨curves w,w.page.n.x,w.page.n.symm,fun l t m d h g =>
    w.page.n.cross l t m d (pairs_sub w h) (pairs_sub w g)⟩
  E := body w
  rows := (w.page.rows.restrict (pairs_sub w)).choose
  sub := fun _ he => w.page.sub (mem_cut.mp he).1
  marks := by
    have hm := w.page.marks.sub (show body w ⊆ w.E from fun _ he => (mem_cut.mp he).1)
    refine ⟨hm.slim,?_,hm.hit,hm.unique⟩
    intro e he i
    obtain ⟨j,hj⟩ := exists_ne i
    exact Finset.mem_image_of_mem Prod.fst (incident w he hj.symm)
  hit := fun e he => w.page.hit e (mem_cut.mp he).1
  line := fun _ h => w.page.line (curves_sub w h)
  slope := fun l c d h g => w.page.slope l c d (pairs_sub w h) (pairs_sub w g)

lemma step : ∀ p ∈ (page w).n.P, w.page.rows.step p ∈ (page w).n.P →
    (page w).rows.step p = w.page.rows.step p :=
  (w.page.rows.restrict (pairs_sub w)).choose_spec

lemma zone (hw : w.e ∈ w.E) : curves w ⊆ w.zone (giant a * (a.K+3)) := by
  intro l hl
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨hp,hx⟩ := mem_cut.mp h
  exact View.mem_zone.mpr ⟨(mem_pairs.mp hp).1, (View.line_bnd hw hp).trans
    (mul_le_mul_of_nonneg_left (box_out hx) (by unfold giant; positivity))⟩

variable (z : Lens Y C F)

def book : Book a where
  t := z.time
  p := fun i => page (z.atI i)
  size := fun i => k i
  pos := by intro i; unfold k; positivity
  big := Y.t.big
  tiny := z.small
  count := by
    obtain ⟨L,hL,h⟩ := z.lines (giant a * (a.K+3))
    refine ⟨L,hL,?_⟩
    filter_upwards [z.good,h] with i hi hc
    exact (Nat.cast_le.mpr (Finset.card_le_card (zone (z.atI i) hi))).trans hc

lemma count : ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in z.U,
    (∑ p ∈ core (z.atI i), C (parent i) p) ≤ L * (k i:ℝ)^2 := by
  obtain ⟨L,hL,h⟩ := z.patch (a.K+3)
  refine ⟨L,zero_lt_one.trans_le hL,?_⟩
  filter_upwards [z.charge,h] with i hi hc
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hc
  · intro p hp
    obtain ⟨hp,hx⟩ := mem_cut.mp hp
    exact View.mem_patch.mpr ⟨hp,box_out hx⟩
  · exact fun p hp _ => zero_le_one.trans (hi p (View.mem_patch.mp hp).1)

lemma edges : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in z.U,
    δ * (k i:ℝ)^2 ≤ (body (z.atI i)).card := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (radius_pos a)
  let j := n+1
  have hj : 1 / (j:ℝ) ≤ radius a := by simpa [j] using hn.le
  have hb : 0 < z.bound j := zero_lt_one.trans_le (z.factor j)
  refine ⟨(z.bound j)⁻¹,inv_pos.mpr hb,?_⟩
  filter_upwards [z.check] with i hi
  obtain ⟨hs,_,_,_,low,_⟩ := hi
  apply (inv_mul_le_iff₀ hb).mpr
  refine (low j (Nat.succ_pos n)).1.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
  unfold hits mass
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hd⟩ := mem_cut.mp he
  refine mem_cut.mpr ⟨hs he,box_in ?_⟩
  apply (scaled (z.atI i) (M.v e 0,M.v e 1) (radius a)).mpr
  refine (Metric.mem_closedBall.mp hd).trans ?_
  change z.r i / (j:ℝ) ≤ radius a * z.r i
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hj (z.pos i).le

end CropAux

open CropAux in
theorem crop (z : Lens Y C F) : Nonempty (Crop z) := by
  exact ⟨⟨book z, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun i => ⟨inside (z.atI i),pairs_sub (z.atI i)⟩,
    fun i => step (z.atI i), count z, edges z⟩⟩

end Erdos104.P
