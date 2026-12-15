import Submission.Z.Bounds

/-! A calm payment is asymptotically constant on bounded probes of a row. -/
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

private lemma rank_X {w : View a} {p q : Pair} (hp : p ∈ w.P) (hq : q ∈ w.P)
    (hl : p.1 = q.1) (hr : w.page.rows.r p ≤ w.page.rows.r q) : w.X p ≤ w.X q := by
  simp only [View.X, View.x, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (w.page.rows.inc p hp q hq hl hr) le_rfl)
    (inv_pos.mpr w.pos).le

lemma segment_error {w : View a} {v : V} {H d : ℝ} {f c : Pair → ℝ} {p q : Pair}
    (he : w.e ∈ w.E) (hb : |w.b v| ≤ H) (hc : ∀ t ∈ w.P, 1 ≤ c t) (hd : 0 ≤ d)
    (hstep : ∀ t ∈ w.P, |f (w.page.rows.step t) - f t| ≤ d * c t)
    (hp : p ∈ row w.P v) (hq : q ∈ row w.P v) (hxp : |w.X p| ≤ H) (hxq : |w.X q| ≤ H)
    (hr : w.page.rows.r p ≤ w.page.rows.r q) :
    |f p - f q| ≤ d * ∑ t ∈ w.patch (giant a * H), c t := by
  obtain ⟨hp,hpv⟩ := mem_row.mp hp
  obtain ⟨hq,hqv⟩ := mem_row.mp hq
  have hl := hpv.trans hqv.symm
  have hs : w.page.rows.segment p q ⊆ w.patch (giant a * H) := by
    intro t ht
    obtain ⟨ht,h₁,h₂⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht,htp⟩ := mem_row.mp ht
    have hx : |w.X t| ≤ H := abs_le.mpr
      ⟨(abs_le.mp hxp).1.trans (rank_X (w := w) hp ht htp.symm h₁),
       (rank_X (w := w) ht hq (htp.trans hl) h₂.le).trans (abs_le.mp hxq).2⟩
    have htB : |w.b t.1| ≤ H := by rwa [htp,hpv]
    exact View.mem_patch.mpr ⟨ht, View.x_bnd he ht htB hx⟩
  rw [← w.page.rows.step_sum f hp hq hl hr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ w.page.rows.segment p q, d * c t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [abs_sub_comm]
      exact hstep t (View.mem_patch.mp (hs ht)).1
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs ?_) hd
      exact fun t ht _ => zero_le_one.trans (hc t (View.mem_patch.mp ht).1)

variable {l : Line z} {p : ℕ → Pair} {f₁ : Pay}

private lemma probe_error (h : Probe l p) (hc : Calm Y.s C f₁) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in z.U, |f₁ (parent i) (p i) - f₁ (parent i) (l.home i)| ≤ ε := by
  obtain ⟨B,_,hb⟩ := l.b_abs
  obtain ⟨R,hp⟩ := h.loc
  obtain ⟨S,hq⟩ := l.home_probe.loc
  let H := max B (max R S)
  obtain ⟨L,hL,hpatch⟩ := z.patch (giant a * H)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  -- At each fixed population scale, choose a tolerance for the entire patch.
  have hstep := Y.t.before (P := fun j n => ∀ t ∈ (Y.s n).P,
      |f₁ n ((Y.s n).step t) - f₁ n t| ≤ ε / (L * (j:ℝ)^2) * C n t) (by
    intro j hj
    have : 0 < j := by omega
    exact hc (ε / (L * (j:ℝ)^2)) (by positivity))
  filter_upwards [z.good,z.charge,h.mem,l.home_probe.mem,hb,hp,hq,hpatch,hstep] with
    i he hcharge hi hj hiB hiR hiS hcost hinc
  have hB : |(z.atI i).b (l.seq i)| ≤ H := hiB.trans (le_max_left _ _)
  rw [Prod.norm_def, Real.norm_eq_abs] at hiR hiS
  have hR : |(z.atI i).X (p i)| ≤ H := (max_le_iff.mp hiR).1.trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hS : |(z.atI i).X (l.home i)| ≤ H := (max_le_iff.mp hiS).1.trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hk : 0 < k i := by unfold k; omega
  have hd : 0 < L * (k i:ℝ)^2 := by positivity
  have hd' := (div_pos hε hd).le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hcost hd').trans (div_mul_cancel₀ ε hd.ne').le)
  rcases le_total ((z.atI i).page.rows.r (p i)) ((z.atI i).page.rows.r (l.home i)) with hr | hr
  · exact segment_error he hB hcharge hd' hinc hi hj hR hS hr
  · rw [abs_sub_comm]
    exact segment_error he hB hcharge hd' hinc hj hi hS hR hr

theorem Probe.near (h : Probe l p) (hb : Bounded Y.s f₁) (hc : Calm Y.s C f₁) :
    Tendsto (fun i => f₁ (parent i) (p i)) z.U
      (𝓝 (limU z.time (fun i => f₁ (parent i) (l.home i)))) := by
  have home : Bd z.time (fun i => f₁ (parent i) (l.home i)) := by
    obtain ⟨B,_,hB⟩ := hb
    refine ⟨B, ?_⟩
    filter_upwards [Y.t.inherit.eventually hB,l.home_probe.mem] with i hi hj
    rw [Real.norm_eq_abs]
    exact hi _ (mem_row.mp hj).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [probe_error h hc _ (half_pos hε),
    Metric.tendsto_nhds.mp home.tend _ (half_pos hε)] with i hi hj
  rw [← Real.dist_eq] at hi
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hi hj).trans_eq (add_halves ε))

theorem Probe.active (h : Probe l p) : (∀ᶠ i in z.U, p i ∈ Y.A (parent i)) ↔ l.Active := by
  apply eventually_congr
  filter_upwards [probe_error h z.bank.onLine (1/2) (by norm_num)] with i hi
  by_cases hp : p i ∈ Y.A (parent i) <;> by_cases hq : l.home i ∈ Y.A (parent i) <;>
    simp [hp, hq] <;> norm_num [Pulse.z, flag, hp, hq] at hi

end Erdos104.Z
