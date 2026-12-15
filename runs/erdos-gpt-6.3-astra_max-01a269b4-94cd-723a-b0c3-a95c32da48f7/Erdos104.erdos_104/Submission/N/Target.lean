import Submission.N.Fields

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι} {D : Pay}

-- At least half the rows carry at most twice the average number of marks.
private def load (E : System) (q : V) := (E.filter fun e => v e 0 = q).card

private lemma half_load (E : System) (s : Finset V) :
    s.card ≤ 2 * (s.filter fun q => s.card * load E q ≤ 2 * E.card).card := by
  let P := fun q => s.card * load E q ≤ 2 * E.card
  let t := s.filter fun q => ¬ P q
  by_contra hn
  change ¬ s.card ≤ 2 * (s.filter P).card at hn
  have h : (s.filter P).card + t.card = s.card := Finset.card_filter_add_card_filter_not P
  have ht : s.card < 2 * t.card := by omega
  have hu : (∑ q ∈ t, load E q) ≤ E.card := by
    unfold load
    rw [Finset.sum_card_fiberwise_eq_card_filter E t (fun e => v e 0)]
    exact Finset.card_filter_le _ _
  apply lt_irrefl (s.card * E.card)
  calc
    _ ≤ 2 * t.card * E.card := Nat.mul_le_mul_right _ ht.le
    _ = ∑ _q ∈ t, 2 * E.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ < ∑ q ∈ t, s.card * load E q := Finset.sum_lt_sum_of_nonempty
      (Finset.card_pos.mp (by omega)) fun _ hq => lt_of_not_ge (Finset.mem_filter.mp hq).2
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hu

-- A counterexample to uniform inclusion gives a bounded probe on the limiting row.
private lemma star_near {l : Line z} (hj : l.role = 0) {p : Pt} {ρ r : ℝ}
    (hi : ∀ X : ℝ, |X-p.1| ≤ r → dist (l.point X) p < ρ) :
    ∀ᶠ i in z.U, ∀ e ∈ star (z.atI i) (l.seq i) p.1 r, dist ((z.atI i).pt e) p ≤ ρ := by
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall, not_le] at he
  obtain ⟨e,he⟩ := Time.choose (t := z.time) he
  let d := fun i => (v (e i) 0, v (e i) 1)
  have hm : ∀ᶠ i in z.U, d i ∈ row (z.atI i).P (l.seq i) := by
    filter_upwards [he,l.fixed] with i hi hf
    obtain ⟨hm,hv,_⟩ := mem_star.mp hi.1
    rw [hf,hj] at hv
    exact mem_row.mpr ⟨(z.atI i).page.marks.pair hm (by decide : (0:R) ≠ 1),hv⟩
  obtain ⟨H,hH⟩ := ray_support l p.1 r
  have hd : Probe l d := by
    refine ⟨hm,H,?_⟩
    filter_upwards [he,hm,hH] with i hi hm hh
    have ht : 0 < tent p.1 r ((z.atI i).X (d i)) :=
      lt_max_of_lt_right (sub_pos.mpr (mem_star.mp hi.1).2.2)
    exact (View.mem_patch.mp (hh _ hm ht.ne').1).2
  let q := limU z.time fun i => (z.atI i).pt (e i)
  have hq : Tendsto (fun i => (z.atI i).pt (e i)) z.U (𝓝 q) := hd.loc.tend
  have hx : |q.1-p.1| ≤ r := le_of_tendsto (hq.fst_nhds.sub_const p.1).abs
    (he.mono fun _ h => (mem_star.mp h.1).2.2.le)
  have hf := hi q.1 hx
  rw [show l.point q.1 = q from Prod.ext rfl (hd.inc hq).symm] at hf
  exact hf.not_ge (ge_of_tendsto (hq.dist tendsto_const_nhds) (he.mono fun _ h => h.2.le))

theorem target (ht : 0 < τ) (hh : EquippedLab h C) (w : Crop z) {p : Pt} (hp : ‖p‖ < radius a)
    {ε : ℝ} (he : 0 < ε) : ∃ F', smallTarget w F' p ε := by
  let ρ := min ε (radius a - ‖p‖)
  have hρ : 0 < ρ := lt_min he (sub_pos.mpr hp)
  let E := fun i => (z.atI i).E.filter fun e => dist ((z.atI i).pt e) p ≤ ρ
  obtain ⟨x,hx⟩ := Lab.inhabited hh z 0
  let b := p.2 - x h.m * p.1
  let Φ := fun u : ℝ × ℝ × ℝ => (u.1,u.2.1*u.1 + u.2.2)
  have hc : Continuous Φ := by unfold Φ; fun_prop
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (p.1,x h.m,b))) _ hρ
  obtain ⟨s,⟨⟨A,hA,hs⟩,J,hH⟩,hP⟩ := L.cover hh hx b hδ
  let t := fun i => (s i).filter fun q => (s i).card * load (E i) q ≤ 2 * (E i).card
  have hpop : Pop z t := by
    refine ⟨⟨A/2,half_pos hA,?_⟩,J,hH.mono fun _ hi => (Finset.filter_subset _ _).trans hi⟩
    filter_upwards [hs] with i hi
    have hhalf : ((s i).card : ℝ) ≤ 2 * (t i).card := by exact_mod_cast half_load (E i) (s i)
    linarith only [hi,hhalf]
  obtain ⟨l,hl⟩ := hpop.witness
  obtain ⟨ha,hj,hb,hx'⟩ := hP l (hl.mono fun _ h => (Finset.mem_filter.mp h).1)
  have hnear : ∀ X : ℝ, |X-p.1| ≤ δ/2 → dist (l.point X) p < ρ := by
    intro X hX
    have hm : dist l.m (x h.m) < δ := by
      rw [← (L.normed hh ha).2]
      exact (dist_le_pi_dist _ _ _).trans_lt hx'
    have heq : Φ (p.1,x h.m,b) = p := Prod.ext rfl (by dsimp [Φ,b]; ring)
    rw [← heq]
    exact hball (x := (X,l.m,l.b)) (by
      rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq l.b]
      exact max_lt (hX.trans_lt (half_lt_self hδ)) (max_lt hm hb))
  have hθ := (H.flat hh.equip z l ha).1
  refine ⟨E,⟨A * (τ * l.θ 0 1 * (δ/2)) / 8,by positivity,?_⟩,
    fun _ _ h => (Finset.mem_filter.mp h).2.trans (min_le_left _ _)⟩
  rw [w.Ueq]
  filter_upwards [hs,hl,l.fixed,star_near hj hnear,reach ht hh.equip ha p.1 (half_pos hδ)]
    with i hs hl hf hn hr
  change E i ⊆ w.B.E i ∧ _ * w.B.size i ^ 2 ≤ _
  rw [w.sub,w.size]
  constructor
  · intro e he
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp he
    refine mem_body.mpr ⟨hm,box_in ?_⟩
    rw [← dist_zero_right]
    refine (dist_triangle _ p 0).trans ?_
    rw [dist_zero_right]
    exact le_sub_iff_add_le.mp (hd.trans (min_le_right ε (radius a - ‖p‖)))
  · have hle : (star (z.atI i) (l.seq i) p.1 (δ/2)).card ≤ load (E i) (l.seq i) := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨hm,hv,_⟩ := mem_star.mp he
      rw [hf,hj] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hn e he⟩,hv⟩
    have hcnt : ((s i).card : ℝ) * (star (z.atI i) (l.seq i) p.1 (δ/2)).card ≤
        2 * (E i).card := by
      exact_mod_cast (Nat.mul_le_mul_left _ hle).trans (Finset.mem_filter.mp hl).2
    linarith only [hcnt,mul_le_mul hs hr (by positivity) (Nat.cast_nonneg _)]

theorem nearby {F' : ℕ → System} {p : Pt} {ε : ℝ} (he : 0 < ε) (hc : smallTarget w F' p ε)
    (u : Lens w.pulse D F') (l : Line u) (hb : |l.b| ≤ 1) :
    ∀ᶠ i in u.U, dist ((z.atI (parent i)).x (l.home i)) p ≤ precision a * ε := by
  have hk := a.hk
  have hg := giant_le a
  filter_upwards [u.check,u.good,l.mem,l.intercept.abs.eventually
    (gt_mem_nhds (show |l.b| < 2 by linarith))] with i hi hu hl hb'
  have hh : ‖(u.atI i).x (l.home i)‖ ≤ giant a * (4*a.K) := by
    have h2 : |(u.atI i).b (l.seq i)| ≤ 2 := hb'.le
    apply View.x_bnd hu (View.home_mem hu hl) (h2.trans (by linarith))
    refine (View.home_bnd hu hl).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*a.K by linarith)]
  let V := z.atI (parent i)
  have he' := hc.2 _ _ hi.2.1
  have hf := hc.2 _ _ hi.2.2.1
  have hr : dist (V.page.n.p (u.e i)) (V.page.n.p (u.f i)) = u.r i := by
    have h : dist ((w.B.p (parent i)).n.p (u.e i)) ((w.B.p (parent i)).n.p (u.f i)) =
        u.r i := hi.2.2.2.1
    simpa only [Net.p,w.chart] using h
  have hsmall : u.r i / V.r ≤ 2*ε := by
    rw [← hr,← View.pt_dist,two_mul]
    exact (dist_triangle_right _ _ p).trans (add_le_add he' hf)
  have hdist : dist (V.page.n.x (l.home i)) (V.page.n.p (u.e i)) ≤ giant a * (4*a.K) * u.r i := by
    have h : dist ((w.B.p (parent i)).n.x (l.home i)) ((w.B.p (parent i)).n.p (u.e i)) ≤
        giant a * (4*a.K) * u.r i := (Z.scaled (u.atI i) _ _).mp hh
    simpa only [Net.p,w.chart] using h
  have hnear : dist (V.x (l.home i)) (V.pt (u.e i)) ≤ giant a * (4*a.K) * (2*ε) := by
    rw [dist_eq_norm,View.pt,View.x,View.x,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos V.pos,inv_mul_eq_div,← dist_eq_norm]
    refine (div_le_div_of_nonneg_right hdist V.pos.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  refine (dist_triangle _ (V.pt (u.e i)) p).trans ((add_le_add hnear he').trans ?_)
  unfold precision
  linarith only [he,mul_le_mul_of_nonneg_right hg he.le,mul_nonneg
    (mul_nonneg (zero_le_one.trans hg) (zero_le_one.trans hk)) he.le]

end Erdos104.N
