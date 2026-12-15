import Submission.B.Choose
import Submission.B.Reach

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {l : Line z}

private def others (w : View a) (J : ℝ) (q : R) :=
  (w.zone J).filter fun t => t.1 ≠ q

-- Sum the unit ray in its line indexing. Every transverse line in the zone
-- contributes at least one, since its crossing lies inside the tent by one.
private lemma other_bound (he : Equipped Y C) (hl : l.Active) {J r : ℝ}
    (hb : |l.b| ≤ J) (hr : 0 < r) (hR : giant a * (J + 1) + 1 ≤ r) :
    ∀ᶠ i in z.U, ((others (z.atI i) J l.role).card : ℝ) ≤
      (2 * r^2) * l.θ 0 1 * (k i : ℝ) := by
  obtain ⟨hθ,hflat⟩ := H.flat he z l hl
  have hlim := (Z.ray_loc l 0 r (Z.bounded_one Y.s)).tend
  have hupper : massL z (ray l 0 r Z.one) < (2 * r^2) * l.θ 0 1 := by
    change l.θ 0 r < _
    rw [hflat 0 r hr]
    linarith only [mul_pos hθ (sq_pos_of_pos hr)]
  have hlt : |l.b| < J + 1 := by linarith only [hb]
  filter_upwards [z.good,l.mem,l.fixed,l.intercept.abs.eventually (gt_mem_nhds hlt),
    hlim.eventually (gt_mem_nhds hupper)] with i hw hl hf hb hu
  have hk : 0 < (k i : ℝ) := by unfold k; positivity
  change tot z (ray l 0 r Z.one) i < _ at hu
  refine le_trans ?_ ((div_lt_iff₀ hk).mp hu).le
  calc
    _ = ∑ _t ∈ others (z.atI i) J l.role, (1:ℝ) := by simp
    _ ≤ ∑ t ∈ others (z.atI i) J l.role, ray l 0 r Z.one i t := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨ht,hne⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht,htb⟩ := View.mem_zone.mp ht
      rw [← hf] at hne
      have hp : (l.seq i,t) ∈ (z.atI i).P := mem_pairs.mpr ⟨hl,ht,hne.symm⟩
      have hx : |(z.atI i).X (l.seq i,t)| ≤ ‖(z.atI i).x (l.seq i,t)‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have hb' : |(z.atI i).b (l.seq i)| < J + 1 := hb
      have h := hx.trans (View.cross_bnd hw hp hb'.le (htb.trans (by linarith)))
      rw [ray, if_neg hne, Z.one, mul_one, tent, sub_zero]
      exact le_max_of_le_right (by linarith only [h,hR])
    _ ≤ ∑ t ∈ (z.atI i).L, ray l 0 r Z.one i t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht =>
        (View.mem_zone.mp (Finset.mem_filter.mp ht).1).1) ?_
      intro t _ _
      unfold ray
      split
      · exact le_rfl
      · exact mul_nonneg (le_max_left _ _) zero_le_one

-- A short star on b injects into the zone in a role avoiding both b and q.
private lemma arm_bound {w : View a} (hw : w.e ∈ w.E) {b : V} (hb : |w.b b| ≤ 2)
    (q : R) {J : ℝ} (hJ : giant a * (giant a * 2) ≤ J) :
    (star w b 0 1).card ≤ (others w J q).card := by
  have third : ∀ p q : R, ∃ j : R, p ≠ j ∧ j ≠ q := by decide
  obtain ⟨j,hj,hq⟩ := third b.1 q
  refine Finset.card_le_card_of_injOn (fun e => v e j) ?_ (arm_inj w b 0 1 hj)
  intro e he
  obtain ⟨he,ha,hx⟩ := mem_star.mp he
  rw [sub_zero] at hx
  have hpt : ‖w.pt e‖ ≤ giant a * 2 := by
    rw [← H.TwoAux.vertex_pt he hj]
    apply View.x_bnd hw (w.page.marks.pair he hj)
    · rwa [ha]
    · unfold View.X
      rw [H.TwoAux.vertex_pt he hj]
      exact hx.le.trans (by norm_num)
  refine Finset.mem_filter.mpr ⟨View.mem_zone.mpr ⟨w.page.marks.line e he j,?_⟩,hq⟩
  have h := View.line_bnd hw (w.page.marks.pair he hj.symm)
  rw [H.TwoAux.vertex_pt he hj.symm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hpt (zero_le_one.trans (giant_le a))).trans hJ)

private lemma zone_cover (w : View a) {H J : ℝ} (h : H ≤ J) {p q : R} (hne : p ≠ q) :
    (w.zone H).card ≤ (others w J p).card + (others w J q).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro t ht
  obtain ⟨ht,hb⟩ := View.mem_zone.mp ht
  have hj := View.mem_zone.mpr ⟨ht,hb.trans h⟩
  by_cases hp : t.1 = p
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hp ▸ hne⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hp⟩)

theorem major (a : Frame) {τ : ℝ} (ht : 0 < τ) (H : ℝ) (hH : 1 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Y : Pulse a τ} {C F} {z : Lens Y C F} {l : Line z},
      Equipped Y C → l.Active → |l.b| ≤ H →
      ∀ᶠ i in z.U, (((z.atI i).zone H).card:ℝ) ≤ D * l.θ 0 1 * (k i:ℝ) := by
  let J := max H (giant a * (giant a * 2))
  have hJ : H ≤ J := le_max_left _ _
  have hJ' : 0 < J := zero_lt_one.trans_le (hH.trans hJ)
  have hg : 0 < giant a := zero_lt_one.trans_le (giant_le a)
  let r := giant a * (J + 1) + 1
  have hr : 0 < r := by unfold r; positivity
  let M := 2 * r^2
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M + M * (4*M/τ), by positivity, ?_⟩
  intro Y C F z l he hl hb
  obtain ⟨p,hp⟩ := exists_ne l.role
  obtain ⟨_,_,hd⟩ := Erdos104.H.diverse z
  obtain ⟨b,ha,hp',hb'⟩ := (hd p 1 one_pos).1.witness
  have hne : l.role ≠ b.role := by rw [hp']; exact hp.symm
  have hsmall : |b.b| < 1 := by simpa [closedTo] using hb'
  have hbl := other_bound he hl (hb.trans hJ) hr le_rfl
  have hbb := other_bound he ha (hsmall.le.trans (hH.trans hJ)) hr le_rfl
  filter_upwards [hbl,hbb,reach ht he ha 0 one_pos,z.good,
    b.intercept.abs.eventually (gt_mem_nhds hsmall)] with i hl' hb' hs hw hi
  have hb2 : |(z.atI i).b (b.seq i)| ≤ 2 :=
    (show |(z.atI i).b (b.seq i)| < 1 from hi).le.trans (by norm_num)
  have harm : ((star (z.atI i) (b.seq i) 0 1).card : ℝ) ≤
      (others (z.atI i) J l.role).card := by
    exact_mod_cast arm_bound hw hb2 l.role (show giant a * (giant a * 2) ≤ J from le_max_right _ _)
  -- The third arm bounds the b-density at the same population scale.
  have hcomp : b.θ 0 1 * (k i : ℝ) ≤ (4*M/τ) * (l.θ 0 1 * (k i : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    calc
      _ = τ * b.θ 0 1 * 1 * (k i : ℝ) := by ring
      _ ≤ _ := hs
      _ ≤ 4 * (M * l.θ 0 1 * (k i : ℝ)) :=
        mul_le_mul_of_nonneg_left (harm.trans hl') (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ((others (z.atI i) J l.role).card : ℝ) + (others (z.atI i) J b.role).card := by
      exact_mod_cast zone_cover (z.atI i) hJ hne
    _ ≤ M * l.θ 0 1 * (k i : ℝ) + M * b.θ 0 1 * (k i : ℝ) := add_le_add hl' hb'
    _ ≤ M * l.θ 0 1 * (k i : ℝ) + M * ((4*M/τ) * (l.θ 0 1 * (k i : ℝ))) := by
      rw [mul_assoc M (b.θ 0 1)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcomp hM.le)
    _ = _ := by ring

end Erdos104.B
