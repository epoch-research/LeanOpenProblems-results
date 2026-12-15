import Submission.I.Tower

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

def formed (m : ι) (q : TrioV ι) (p : Pt) (j : R) : SeedV ι :=
  (q j,p.2-q j m * p.1)

abbrev proto (h : Lab Y ι) (z : Lens Y C F) (i : ℕ) (v : V) : SeedV ι :=
  (rep h z i v,(z.atI i).b v)

private lemma setup (hs : Sane h z) (H : ℝ) (hH : 0 < H) :
    Fast z fun i δ => ∀ e ∈ coreE z i, e ∈ boundedEdges z H i → ∃ x ∈ loci h,
      dist (tuple (proto h z i) e) (formed h.m x ((z.atI i).pt e)) ≤ δ := by
  intro δ hd
  let d := fun j => min (1/2) (δ j / (2+2*H+2*a.K*(a.K+1)))
  have hk := zero_lt_one.trans_le a.hk
  have hp (j) : 0 < d j := lt_min (by norm_num) (div_pos (hd _) (by positivity))
  have tiny := Y.t.before (P := fun j n => (Y.p n).b.ε ≤ d j)
    (fun j _ => Y.tiny.eventually_le_const (hp j))
  filter_upwards [paid_marks hs.fine z H d hp,fast_tags hs.eq z H d hp,tiny,
    Y.t.inherit.eventually (slots_exact h),z.good] with i hi hb ht hj hw e he hedge
  let X := (z.atI i).pt e
  have hem := (Finset.mem_filter.mp he).1
  have hc := (le_abs_self _).trans (hi _ hedge)
  have hlt := hc.trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1))
  have ha : Metric.infDist (h.tag (parent i) e) (loci h) ≤ d (k i) :=
    (min_le_iff.mp hc).resolve_left (not_le.mpr ((min_le_left _ _).trans_lt (by norm_num)))
  obtain ⟨x,hx,hxe⟩ := (I.compact h).exists_infDist_eq_dist (exists_loc h) (h.tag (parent i) e)
  rw [hxe] at ha
  have hd' : (2+2*H+2*a.K*(a.K+1))*d (k i) ≤ δ (k i) :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have hd0 := (hp (k i)).le
  refine ⟨_,hx,(dist_pi_le_iff (hd _).le).mpr fun j => ?_⟩
  have hj' := (dist_le_pi_dist _ _ j).trans ha
  refine max_le ?_ ?_
  · change dist (rep h z i (v e j)) (x j) ≤ _
    exact (dist_triangle_left _ _ _).trans ((add_le_add (hb e hedge j) hj').trans (by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2*a.K*(a.K+1)) hd0]))
  change dist ((z.atI i).b (v e j)) (X.2-x j h.m * X.1) ≤ _
  have hslope : |(z.atI i).m (v e j)-x j h.m| ≤ d (k i) := by
    simpa only [(hj e hem j).2,Real.dist_eq] using (dist_le_pi_dist _ _ h.m).trans hj'
  have hX : |X.1| ≤ H := by
    rw [← Real.norm_eq_abs];exact (norm_fst_le X).trans (Finset.mem_filter.mp hedge).2
  have hh := View.tiny hw ((z.atI i).page.marks.pair hem (L.diff j))
  change |((z.atI i).x (slot e j)).2 - (z.atI i).m (v e j) * ((z.atI i).x (slot e j)).1 - _| ≤
    (z.atI i).ε*(|((z.atI i).x (slot e j)).1| + 2*a.K*_) at hh
  have hq : (z.atI i).x (slot e j) = X := Erdos104.H.TwoAux.vertex_pt hem (L.diff j)
  rw [hq] at hh
  have hm := (View.mem_zone.mp (B.centers z i ((Finset.mem_filter.mp he).2 j))).2
  have hb₁ := hh.trans (mul_le_mul ht (add_le_add hX (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 2*a.K))) (by positivity) hd0)
  rw [dist_comm,Real.dist_eq,show X.2-x j h.m*X.1 - (z.atI i).b (v e j) =
      X.2 - (z.atI i).m (v e j)*X.1 - (z.atI i).b (v e j) +
      ((z.atI i).m (v e j)-x j h.m)*X.1 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  -- Account for slope change once more.
  exact (add_le_add hb₁ (mul_le_mul hslope hX (abs_nonneg _) hd0)).trans (by linarith)

theorem seed (hs : Sane h z) : Nonempty (Seed h z) := by
  obtain ⟨M,H,hH,hsize⟩ := core_small z
  let K := Function.uncurry (formed h.m) '' (loci h ×ˢ Metric.closedBall (0:Pt) H)
  have hc : IsCompact K := by
    apply ((I.compact h).prod (isCompact_closedBall _ _)).image
    apply continuous_pi;intro j; unfold Function.uncurry formed; fun_prop
  choose d hd hr using fun i => repair hc (M i) (N.small_pos i)
  have hp : ∀ᶠ i in z.U, ∃ g : V → SeedV ι,
      (∀ e ∈ coreE z i, Lifted h.m (loci h) (tuple g e)) ∧
      ∀ l, dist (g l) (proto h z i l) ≤ N.small (k i) := by
    filter_upwards [hsize, setup hs H hH d hd] with i hi hw
    obtain ⟨g,hg⟩ := hr (k i) _ hi.1 (tuple (proto h z i)) (fun e he => by
      obtain ⟨y,hy,ht⟩ := hw e he (hi.2 he)
      refine ⟨_,?_,ht⟩
      refine ⟨(y,(z.atI i).pt e),⟨hy, Metric.mem_closedBall.mpr ?_⟩,rfl⟩
      rw [dist_zero_right];exact (Finset.mem_filter.mp (hi.2 he)).2) (by
      intro e he f hf j hj; simp only [tuple,hj,dist_self,(hd (k i)).le])
    let g' : V → SeedV ι := fun l => if l ∈ verts (coreE z i) then g l else proto h z i l
    refine ⟨g',fun e he => ?_,fun l => ?_⟩
    · rw [show tuple g' e = tuple g e from funext fun j => if_pos (vertex he j)]
      obtain ⟨⟨x,p⟩,⟨hx,_⟩,heq⟩ := (hg e he).1
      rw [←heq];exact ⟨hx,p,fun _ => rfl⟩
    · unfold g';split
      next hv =>
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
        rw [dist_comm];exact (dist_le_pi_dist _ _ j).trans (hg e he).2
      · rw [dist_self];exact (N.small_pos _).le
  obtain ⟨g,hg⟩ := Time.choose (t := z.time) hp
  refine ⟨⟨g,hg.mono fun _ h => h.1,fun l _ => ?_⟩⟩
  have hv := (observe hs.eq l.home_probe).prodMk_nhds l.intercept
  have h0 : Tendsto (fun i => N.small (k i)) z.U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp Y.t.scale
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (show Tendsto _ z.U (𝓝 0) from
    (zero_add (0:ℝ)) ▸ (h0.add (tendsto_iff_dist_tendsto_zero.mp hv)))
  filter_upwards [hg] with i hi
  exact (dist_triangle _ _ _).trans (add_le_add (hi.2 _) le_rfl)
end Erdos104.I
