import Submission.Z.View

/-! Local costs and line populations in a normalized view. -/
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System}

theorem Lens.good (z : Lens Y C F) : ∀ᶠ i in Y.t.zoom.U, z.e i ∈ (z.atI i).E := by
  exact z.check.mono fun _ hi => hi.1 hi.2.1

lemma scaled (w : View a) (p : Pair) (H : ℝ) :
    ‖w.x p‖ ≤ H ↔ dist (w.page.n.x p) (w.page.n.p w.e) ≤ H * w.r := by
  rw [View.x, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos w.pos,
    inv_mul_le_iff₀ w.pos, dist_eq_norm, mul_comm]

theorem Lens.patch (z : Lens Y C F) (H : ℝ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ i in Y.t.zoom.U,
    (∑ p ∈ (z.atI i).patch H, C (parent i) p) ≤ L * (k i:ℝ)^2 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max 1 H)
  have hj₁ : 1 ≤ j := Nat.one_le_cast.mp ((le_max_left _ _).trans hj.le)
  obtain ⟨_,_,hc⟩ := z.bank.pos
  refine ⟨z.bound j, z.factor j, ?_⟩
  filter_upwards [z.check, Y.t.inherit.eventually hc] with i hi hpos
  obtain ⟨_,_,_,_,_,high⟩ := hi
  refine le_trans ?_ (high j hj₁)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_cut.mp hp
    rw [Metric.mem_closedBall, dist_zero_right] at hd
    exact mem_cut.mpr ⟨hp, Metric.mem_closedBall.mpr (((scaled (z.atI i) p H).mp hd).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hj.le) (z.pos i).le))⟩
  · exact fun p hp _ => zero_le_one.trans (hpos.2 p (mem_cut.mp hp).1)

private lemma stage_norm (p : Page a) {e : Edge} (he : e ∈ p.E) :
    ‖p.n.p e‖ ≤ (1+a.s)*p.b.ε := by
  rw [p.hit e he]
  have h := p.b.arc.tiny e (p.sub he)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
  rw [Stage.p, M.pos, M.shear, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    add_mul, one_mul]
  refine max_le ((abs_add_le _ _).trans (add_le_add h.1 ?_))
    (h.2.trans (le_add_of_nonneg_right (mul_nonneg a.hs.le p.b.hε.le)))
  rw [abs_mul, abs_of_pos a.hs]
  exact mul_le_mul_of_nonneg_left h.2 a.hs.le

theorem Lens.tiny (z : Lens Y C F) : Tendsto z.r Y.t.zoom.U (𝓝 0) := by
  have ht : Tendsto (fun i => (1+a.s)*(Y.p (parent i)).b.ε) Y.t.zoom.U (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Y.tiny.comp Y.t.inherit).const_mul (1+a.s)
  have ht' := ht.add ht
  rw [add_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun i => (z.pos i).le) ?_
  filter_upwards [z.check] with i hi
  obtain ⟨hs,he,hf,hr,_⟩ := hi
  rw [← hr]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add
    (stage_norm (Y.p (parent i)) (hs he)) (stage_norm (Y.p (parent i)) (hs hf)))

namespace CountAux
open Finset

/-- For a fixed line, a mark in the unit ball gives two crossings on that line.
Intersecting the partners recovers the position of the mark. -/
private lemma fiber_bound {w : View a} (hw : w.e ∈ w.E) {G : System} (hs : G ⊆ w.E)
    {H : ℝ} {l : V} (hl : l ∈ w.zone H) :
    hits w.page.n G w.e w.r ≤
      (((w.patch (giant a * max H (giant a))).filter fun p => p.1 = l).card : ℝ)^2 := by
  classical
  let S := cut G w.page.n.p (Metric.closedBall (w.page.n.p w.e) w.r)
  let T := (w.patch (giant a * max H (giant a))).filter fun p => p.1 = l
  have hsub : S ⊆ w.E := fun _ he => hs (mem_cut.mp he).1
  let decode (p : Pair × Pair) := w.page.n.x (p.1.2,p.2.2)
  have hc : (S.image w.page.n.p).card ≤ (T ×ˢ T).card := by
    apply card_le_card_of_surjOn decode
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    have he := hsub hf
    have cross (i j : R) (hij : i ≠ j) (hi : l.1 ≠ i) : (l,M.v f i) ∈ T := by
      have hnear : ‖w.x (M.v f i,M.v f j)‖ ≤ 1 := by
        rw [scaled, w.page.marks.hit f he i j hij, one_mul]
        exact Metric.mem_closedBall.mp (mem_cut.mp hf).2
      have hb : |w.b (M.v f i)| ≤ giant a := by
        refine (View.line_bnd hw (w.page.marks.pair he hij)).trans ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hnear (zero_le_one.trans (giant_le a))
      obtain ⟨hl₁,hl₂⟩ := mem_filter.mp hl
      have hp : (l,M.v f i) ∈ w.P := mem_pairs.mpr ⟨hl₁,w.page.marks.line f he i,hi⟩
      refine mem_filter.mpr ⟨mem_cut.mpr ⟨hp,?_⟩,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact View.cross_bnd hw hp (hl₂.trans (le_max_left _ _)) (hb.trans (le_max_right _ _))
    obtain ⟨i,j,hij,hi,hj⟩ := SideAux.two_miss (fun i => l.1 = i)
      (fun _ _ h hi hj => h (hi.symm.trans hj))
    exact ⟨((l,M.v f i),(l,M.v f j)), mem_product.mpr ⟨cross i j hij hi,cross j i hij.symm hj⟩,
      w.page.marks.hit f he i j hij⟩
  rw [card_image_of_injOn (w.page.marks.unique.mono hsub), card_product] at hc
  change (S.card:ℝ) ≤ (T.card:ℝ)^2
  rw [pow_two]
  exact_mod_cast hc

/-- Taking square roots in each fiber before summing saves a factor of the scale. -/
lemma count_zone (w : View a) (hw : w.e ∈ w.E) {G : System} (hs : G ⊆ w.E)
    {A q : ℝ} (hA : 1 ≤ A) (hpop : q^2 ≤ A * hits w.page.n G w.e w.r) (H : ℝ) :
    ((w.zone H).card : ℝ) * q ≤ A * ((w.patch (giant a * max H (giant a))).card:ℝ) := by
  let T := w.patch (giant a * max H (giant a))
  have hAn := zero_le_one.trans hA
  calc
    _ = ∑ _l ∈ w.zone H, q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ w.zone H, A * ((T.filter fun p => p.1 = l).card : ℝ) := by
      refine sum_le_sum fun l hl => le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow]
      exact hpop.trans ((mul_le_mul_of_nonneg_left (fiber_bound hw hs hl) hAn).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by decide)) (sq_nonneg _)))
    _ ≤ _ := by
      rw [← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter T _ Prod.fst]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hAn

end CountAux

open CountAux in
theorem Lens.lines (z : Lens Y C F) (H : ℝ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ i in Y.t.zoom.U,
    (((z.atI i).zone H).card:ℝ) ≤ L * (k i:ℝ) := by
  obtain ⟨L,hL,hpatch⟩ := z.patch (giant a * max H (giant a))
  obtain ⟨_,_,hc⟩ := z.bank.pos
  refine ⟨z.bound 1 * L, one_le_mul_of_one_le_of_one_le (z.factor 1) hL, ?_⟩
  filter_upwards [z.check,hpatch,Y.t.inherit.eventually hc] with i hi hp hpos
  obtain ⟨hs,he,_,_,low,_⟩ := hi
  have hh := (low 1 le_rfl).1
  rw [Nat.cast_one, div_one] at hh
  let T := (z.atI i).patch (giant a * max H (giant a))
  have ht : (T.card:ℝ) ≤ L * (k i:ℝ)^2 := calc
    _ = ∑ _p ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ T, C (parent i) p := Finset.sum_le_sum fun p h => hpos.2 p (mem_cut.mp h).1
    _ ≤ _ := hp
  have hk : 0 < (k i:ℝ) := by unfold k; positivity
  apply (mul_le_mul_iff_left₀ hk).mp
  calc
    _ ≤ z.bound 1 * (T.card:ℝ) := count_zone (z.atI i) (hs he) hs (z.factor 1) hh H
    _ ≤ z.bound 1 * (L * (k i:ℝ)^2) := mul_le_mul_of_nonneg_left ht (zero_le_one.trans (z.factor 1))
    _ = _ := by ring

end Erdos104.Z
