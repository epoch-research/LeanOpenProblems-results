import Submission.U.Base

noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

-- Apply the same counting estimate to errors on marks and then to loads on rows.
private lemma many_large {α : Type} (s : Finset α) (g : α → ℝ) {K B d x y : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hd : 0 < d) (hy : 0 < y)
    (hs : (s.card : ℝ) ≤ K*x) (hg : ∀ q ∈ s, g q ≤ B*y) (h : d*x*y ≤ ∑ q ∈ s, g q) :
    d/2/B*x ≤ ((s.filter fun q => d/2/K*y ≤ g q).card : ℝ) := by
  let u := d/2/K*y
  have hu : 0 ≤ u := by unfold u; positivity
  let T := s.filter fun q => u ≤ g q
  have hsum : d*x*y ≤ d/2*x*y + (T.card : ℝ)*(B*y) := by
    calc
      _ ≤ ∑ q ∈ s, g q := h
      _ ≤ ∑ q ∈ s, (u + if u ≤ g q then B*y else 0) := by
        refine Finset.sum_le_sum fun q hq => ?_
        split
        · exact (hg q hq).trans (le_add_of_nonneg_left hu)
        · rename_i hn
          rw [add_zero]; exact le_of_not_ge hn
      _ = (s.card : ℝ)*u + (T.card : ℝ)*(B*y) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ _ := by
        refine add_le_add ((mul_le_mul_of_nonneg_right hs hu).trans_eq ?_) le_rfl
        unfold u; field_simp
  change _ ≤ (T.card : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  apply le_of_mul_le_mul_right _ hy
  linarith only [hsum]

private lemma low_err {f : Pay} (hf : Bounded Y.s f)
    (h : ∀ ε : ℝ, 0 < ε → ¬ Target Y (fun i => (Y.E i).filter fun e => ε ≤ |err Y f i e|)) :
    Low Y (err Y f) := by
  obtain ⟨K,hK,hc⟩ := Y.lim
  obtain ⟨B,hB,hf⟩ := hf
  have hk := zero_lt_one.trans_le a.hk
  let D := (a.K+a.K)*B
  refine tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall fun i => hr.trans_le
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)),?_⟩
  intro ε hε
  by_contra hn
  apply h (ε/2/K*1) (by positivity)
  refine ⟨ε/2/(D+D+D),by unfold D; positivity,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr hn,hc,hf] with i hi hc hfi
  have hcard : ((Y.E i).card : ℝ) ≤ K * Y.size i ^ 2 :=
    (Nat.cast_le.mpr (PruneAux.card_le (Y.p i).marks)).trans hc
  refine ⟨Finset.filter_subset _ _, many_large (Y.E i) (fun e => |err Y f i e|)
    hK (by unfold D; positivity) hε one_pos hcard ?_ ?_⟩
  · intro e he
    rw [mul_one]
    have hm (j : R) : |L.read (L.slope Y) i e j| ≤ a.K :=
      (Y.p i).b.bd _ ((Y.p i).line ((Y.p i).marks.line e he j))
    have hv (j : R) : |L.read f i e j| ≤ B := hfi _ ((Y.p i).marks.pair he (L.diff j))
    have term (j k r : R) :
        |(L.read (L.slope Y) i e j - L.read (L.slope Y) i e k)*L.read f i e r| ≤ D := by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hm j) (hm k))) (hv r)
        (abs_nonneg _) (by positivity)
    unfold err L.rel
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (term 1 2 0) (term 2 0 1))) (term 0 1 2))
  · rw [mul_one]
    exact (le_div_iff₀ (sq_pos_of_pos (Y.pos i))).mp (le_of_not_gt hi)

-- Select a regular row with many target edges, then pay for the two other arms.
private lemma target_trio {w : Crop z} {S : ℕ → System} (h : Target w.pulse S) :
    ∃ t : Trio z, ∀ᶠ i in z.U, t.e i ∈ S i := by
  obtain ⟨d,hd,hs⟩ := h
  change ∀ᶠ i in w.pulse.U, S i ⊆ w.B.E i ∧ d * w.B.size i ^ 2 ≤ (S i).card at hs
  simp only [w.Ueq,w.size] at hs
  obtain ⟨K,hK,hc⟩ := w.B.count
  have hK' := zero_lt_one.trans_le hK
  rw [w.time] at hc
  let marks (i : ℕ) (q : V) := (S i).filter fun e => v e 0 = q
  let b := d/2/K
  have hb : 0 < b := by unfold b; positivity
  let T (i : ℕ) := (w.B.p i).n.L.filter fun q => b*(k i : ℝ) ≤ (marks i q).card
  have hm : Many z T := by
    refine ⟨b,hb,?_⟩
    filter_upwards [hs,hc] with i hi hci
    rw [w.size] at hci
    have m := (w.B.p i).marks.sub hi.1
    refine many_large (w.B.p i).n.L (fun q => (marks i q).card) hK' hK' hd
      (show 0 < (k i : ℝ) by unfold k; positivity) hci ?_ ?_
    · intro q _
      refine le_trans (Nat.cast_le.mpr ?_) hci
      refine Finset.card_le_card_of_injOn (fun e => v e 1)
        (fun e he => m.line e (Finset.mem_filter.mp he).1 1) ?_
      intro e he f hf heq
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
      obtain ⟨hf,hf'⟩ := Finset.mem_filter.mp hf
      exact m.unique he hf (congrArg (w.B.p i).n.x (Prod.ext (he'.trans hf'.symm) heq))
    · unfold marks
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter _ _ (fun e => v e 0),
        Finset.filter_true_of_mem (fun e he => m.line e he 0), mul_assoc, ← pow_two]
      exact hi.2
  have hz : ∀ᶠ i in z.U, T i ⊆ (z.atI i).zone (giant a * (a.K+3)) := by
    filter_upwards [z.good] with i hw
    refine (Finset.filter_subset _ _).trans ?_
    rw [w.curves]
    exact CropAux.zone _ hw
  obtain ⟨l,hl⟩ := pick_line hz hm
  have hh : ∀ᶠ i in z.U, marks i (l.seq i) ⊆ B.star (z.atI i) (l.seq i) 0 2 := by
    filter_upwards [hs] with i hi e he
    obtain ⟨he,hq⟩ := Finset.mem_filter.mp he
    have hbody := hi.1 he
    rw [w.sub] at hbody
    obtain ⟨hm,hx⟩ := mem_body.mp hbody
    refine mem_star.mpr ⟨hm,?_,?_⟩
    · rw [← hq]
    · rw [sub_zero]
      exact (abs_le.mpr ⟨hx.1.1.le,hx.1.2⟩).trans_lt (by norm_num)
  obtain ⟨t,_,ht,_⟩ := choose_trio hh hb (hl.mono fun _ hi => (Finset.mem_filter.mp hi).2)
  exact ⟨t,ht.mono fun _ hi => (Finset.mem_filter.mp hi).1⟩

-- Upgrade Watch to Scalar by exact collinearity at every Trio.
theorem shows {κ : Type} [Fintype κ] {Q : N.Film z κ} {w : Crop z} {f : Pay}
    (hf : Watch w.pulse.s f) (hv : ∀ {l : Line z} {p : ℕ → Pair}, Probe l p →
      (∀ᶠ i in z.U, p i ∈ w.pulse.A i) → ∀ {q : Pt}, Tendsto (fun i => (z.atI i).x (p i)) z.U (𝓝 q) →
      Tendsto (fun i => f i (p i)) z.U (𝓝 (Q.ev (Q.val l) q)))
    (he : ∀ t : Trio z, L.rel (fun j => (t.lines j).m) (fun j => Q.ev (Q.val (t.lines j)) t.pt) = 0) :
    N.Shows Q w f := by
  refine ⟨⟨hf.bound,hf.slow,low_err hf.bound ?_⟩,hv⟩
  intro ε hε hs
  obtain ⟨t,ht⟩ := target_trio hs
  have hm (j : R) : Tendsto (fun i => L.read (L.slope w.pulse) i (t.e i) j) z.U
      (𝓝 (t.lines j).m) := by
    refine (t.lines j).slope.congr' ?_
    filter_upwards [t.matchV] with i hi
    change (z.atI i).m ((t.lines j).seq i) = (w.B.p i).b.m (v (t.e i) j)
    rw [w.eq,hi j]
  have ha : ∀ᶠ i in z.U, T.marked (w.pulse.E i) ⊆ w.pulse.A i := by
    rw [← w.Ueq]
    exact w.pulse.live.sub.mono fun _ hi => hi.1
  have hval (j : R) : Tendsto (fun i => L.read f i (t.e i) j) z.U
      (𝓝 (Q.ev (Q.val (t.lines j)) t.pt)) := by
    have hx : ∀ᶠ i in z.U, (z.atI i).x (slot (t.e i) j) = (z.atI i).pt (t.e i) :=
      t.mem.mono fun _ hi => TwoAux.vertex_pt hi (L.diff j)
    have hp : Probe (t.lines j) (fun i => slot (t.e i) j) := by
      obtain ⟨H,hH⟩ := t.loc
      refine ⟨?_,H,?_⟩
      · filter_upwards [t.mem,t.matchV] with i hi hj
        exact mem_row.mpr ⟨(z.atI i).page.marks.pair hi (L.diff j),hj j⟩
      · filter_upwards [hH,hx] with i hi hj
        rwa [hj]
    refine hv hp ?_ (t.loc.tend.congr' (hx.mono fun _ hi => hi.symm))
    filter_upwards [ht,ha] with i hi hs
    exact hs (Finset.mem_biUnion.mpr ⟨t.e i,(Finset.mem_filter.mp hi).1,in_dots _ _⟩)
  have hz : Tendsto (fun i => err w.pulse f i (t.e i)) z.U (𝓝 0) := by
    rw [← he t]
    exact ((((hm 1).sub (hm 2)).mul (hval 0)).add (((hm 2).sub (hm 0)).mul (hval 1))).add
      (((hm 0).sub (hm 1)).mul (hval 2))
  have hle : ε ≤ |(0:ℝ)| := ge_of_tendsto hz.abs (ht.mono fun _ hi => (Finset.mem_filter.mp hi).2)
  exact hε.not_ge (hle.trans_eq abs_zero)

end Erdos104.U
