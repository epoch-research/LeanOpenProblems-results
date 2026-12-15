import Submission.Qdefs

/-!
# A triangle of links from a split next to a swap

The two arcs of the swap exclude colors on opposite sides of a second
circle through the split. The resulting four open regions force colors
on the arcs between them by closedness.
-/

open Set Filter Topology
noncomputable section
namespace HN

/-- At an equilateral intersection the two half-arcs run into opposite sides
of the other circle, by the nonzero derivative of the squared distance. -/
private lemma swap_sides {x y : ℂ} {t : ℝ} (hd : dist y (rim x t) = 1)
    (hy : dist y x = 1) :
    ∃ b : Bool, (∀ᶠ u in 𝓝[<] t, Side b (rim x u) y) ∧
      (∀ᶠ u in 𝓝[>] t, Side (!b) (rim x u) y) := by
  have hn := rim_deriv_ne hd (by simp [hy]) (by norm_num [hy])
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp (rim_deriv x y t)
  rcases hn.lt_or_gt with hn|hn
  · refine ⟨false, ?_, ?_⟩
    · filter_upwards [hl.eventually_lt_const hn, eventually_mem_nhdsWithin] with u hu (hut : u < t)
      rw [slope_comm] at hu
      rw [side_out, dist_comm]
      simpa only [hd, one_pow, one_lt_sq_iff₀ dist_nonneg] using (slope_neg_iff_of_le hut.le).mp hu
    · filter_upwards [hr.eventually_lt_const hn, eventually_mem_nhdsWithin] with u hu (htu : t < u)
      rw [Bool.not_false, side_in, dist_comm]
      simpa only [hd, one_pow, sq_lt_one_iff₀ dist_nonneg] using (slope_neg_iff_of_le htu.le).mp hu
  · refine ⟨true, ?_, ?_⟩
    · filter_upwards [hl.eventually_const_lt hn, eventually_mem_nhdsWithin] with u hu (hut : u < t)
      rw [slope_comm] at hu
      rw [side_in, dist_comm]
      simpa only [hd, one_pow, sq_lt_one_iff₀ dist_nonneg] using (slope_pos_iff_of_le hut.le).mp hu
    · filter_upwards [hr.eventually_const_lt hn, eventually_mem_nhdsWithin] with u hu (htu : t < u)
      rw [Bool.not_true, side_out, dist_comm]
      simpa only [hd, one_pow, one_lt_sq_iff₀ dist_nonneg] using (slope_pos_iff_of_le htu.le).mp hu

/-- Close a one-sided arc in `A` to include its endpoint, retaining a point
on the arc satisfying the extra condition `Q`. -/
private lemma swap_arc {x : ℂ} {t : ℝ} {A : Set ℂ} (hA : IsClosed A) {Q : ℂ → Prop}
    (h : (∀ᶠ u in 𝓝[<] t, rim x u ∈ A ∧ Q (rim x u)) ∨
         (∀ᶠ u in 𝓝[>] t, rim x u ∈ A ∧ Q (rim x u))) :
    ∃ K : Set ℂ, IsPreconnected K ∧ K ⊆ A ∧ rim x t ∈ K ∧ ∃ v ∈ K, Q v := by
  obtain ⟨I, hI, ⟨u, hu⟩, ht, hsub⟩ :
      ∃ I : Set ℝ, IsPreconnected I ∧ I.Nonempty ∧ t ∈ closure I ∧
        ∀ v ∈ I, rim x v ∈ A ∧ Q (rim x v) := by
    rcases h with h|h
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
      change l < t at hl
      refine ⟨Ico l t, isPreconnected_Ico, ⟨l, le_rfl, hl⟩, ?_, fun _ hv => hsub hv⟩
      rw [closure_Ico hl.ne]; exact right_mem_Icc.mpr hl.le
    · obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
      change t < r at hr
      refine ⟨Ioc t r, isPreconnected_Ioc, ⟨r, hr, le_rfl⟩, ?_, fun _ hv => hsub hv⟩
      rw [closure_Ioc hr.ne]; exact left_mem_Icc.mpr hr.le
  refine ⟨closure (rim x '' I), (hI.image _ (continuous_rim x).continuousOn).closure,
    closure_minimal ?_ hA, image_closure_subset_closure_image (continuous_rim x) (mem_image_of_mem _ ht),
    _, subset_closure (mem_image_of_mem _ hu), (hsub _ hu).2⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (hsub _ hv).1

/-- A single color on one of the arcs at `rim x s` is excluded across the
unit circle centered there, locally around `y`. -/
private lemma swap_block {S : Cover} (P : Paint S) {i : C} {x y : ℂ} {s : ℝ} {b : Bool}
    (h : (∀ᶠ u in 𝓝[<] s, i ∈ pal S (rim x u) ∧ Side b (rim x u) y) ∨
         (∀ᶠ u in 𝓝[>] s, i ∈ pal S (rim x u) ∧ Side b (rim x u) y)) :
    ∀ᶠ w in 𝓝 y, Side (!b) w (rim x s) → i ∉ pal S w := by
  obtain ⟨K, hk, hs, hz, v, hv, hvy⟩ := swap_arc (P.closed i) (Q := fun w => Side b w y) h
  have hyv : Side b y v := by rw [Side, dist_comm]; exact hvy
  filter_upwards [hyv.near] with w hw hwz
  cases b
  · exact P.crosses hk hs hz hv hwz hw
  · exact P.crosses hk hs hv hz hw hwz

private lemma swap_exclusions {S : Cover} (P : Paint S) {x y : ℂ} {s : ℝ} {e a c : C}
    (k : Swap S x s e a c) (hy : dist y x = 1) (hz : dist y (rim x s) = 1) :
    ∃ d : Bool, (∀ᶠ w in 𝓝 y, Side d w (rim x s) → e ∉ pal S w) ∧
      (∀ᶠ w in 𝓝 y, Side (!d) w (rim x s) → a ∉ pal S w) ∧
      (∀ᶠ w in 𝓝 y, Side (!d) w (rim x s) → c ∉ pal S w) := by
  obtain ⟨b, hl, hr⟩ := swap_sides hz hy
  have left {i : C} (h : ∀ᶠ u in 𝓝[<] s, i ∈ pal S (rim x u)) :
      ∀ᶠ w in 𝓝 y, Side (!b) w (rim x s) → i ∉ pal S w :=
    swap_block P (.inl (h.and hl))
  have right {i : C} (h : ∀ᶠ u in 𝓝[>] s, i ∈ pal S (rim x u)) :
      ∀ᶠ w in 𝓝 y, Side b w (rim x s) → i ∉ pal S w := by
    simpa only [Bool.not_not] using swap_block P (.inr (h.and hr))
  rcases k with ⟨he, hac⟩|⟨he, hac⟩
  · refine ⟨!b, left he, ?_⟩
    rw [Bool.not_not]
    exact ⟨right (hac.mono fun _ h => h.1), right (hac.mono fun _ h => h.2)⟩
  · exact ⟨b, right he, left (hac.mono fun _ h => h.1), left (hac.mono fun _ h => h.2)⟩

/-- Inside the chosen side of the circle about `z`, suppose `i` and `j`
are forced on opposite sides of the circle about `x`. Both colors then
hold on the separating arc, which extends back to `y`. -/
private lemma swap_link {S : Cover} (P : Paint S) {x y z : ℂ} {b d : Bool} {i j : C}
    (hyx : dist y x = 1) (hyz : dist y z = 1) (hzx : dist z x = 1)
    (h : ∀ᶠ w in 𝓝 y, Side d w z →
      (Side b w x → i ∈ pal S w) ∧ (Side (!b) w x → j ∈ pal S w)) :
    link S y i j := by
  have hboth : ∀ᶠ w in 𝓝 y, dist w x = 1 → Side d w z → w ∈ S i ∩ S j := by
    filter_upwards [eventually_eventually_nhds.mpr h] with w hw hx hz
    have hf := (P.shrink w).and (hz.near.and hw)
    obtain ⟨v, hv, hsv, hvz, hv'⟩ := ((freq_side b hx).and_eventually hf).exists
    obtain ⟨u, hu, hsu, huz, hu'⟩ := ((freq_side (!b) hx).and_eventually hf).exists
    exact ⟨hsv ((hv' hvz).1 hv), hsu ((hu' huz).2 hu)⟩
  obtain ⟨t, rfl⟩ := exists_rim hyx
  obtain ⟨g, hl, hr⟩ := swap_sides ((dist_comm z (rim x t)).trans hyz) hzx
  have hpar := (continuous_rim x).continuousAt.eventually hboth
  suffices ∃ K : Set ℂ, IsPreconnected K ∧ K ⊆ S i ∩ S j ∧ rim x t ∈ K ∧
      ∃ v ∈ K, Side d v z by
    obtain ⟨K, hk, hs, ht, v, hv, hvz⟩ := this
    refine ⟨K, hk, hs, ht, v, hv, ?_⟩
    rintro rfl
    cases d <;> simp [hyz] at hvz
  apply swap_arc ((P.closed i).inter (P.closed j)) (Q := fun v => Side d v z)
  rcases Bool.eq_or_eq_not d g with rfl|rfl
  · left
    filter_upwards [hl, hpar.filter_mono nhdsWithin_le_nhds] with u hu hup
    exact ⟨hup (dist_rim _ _) hu, hu⟩
  · right
    filter_upwards [hr, hpar.filter_mono nhdsWithin_le_nhds] with u hu hup
    exact ⟨hup (dist_rim _ _) hu, hu⟩

private lemma swap_pair {S : Cover} (P : Paint S) {w : ℂ} {i j : C}
    (h : pal S w ⊆ {i,j}) : i ∈ pal S w ∨ j ∈ pal S w := by
  obtain ⟨k, hk⟩ := P.covers w
  rcases (show k = i ∨ k = j from h hk) with rfl|rfl
  · exact .inl hk
  · exact .inr hk

/-- A split with a swap at an adjacent vertex gives three links at the
split: two along the new circle and one along the original circle. -/
theorem swap_triangle {S : Cover} (P : Paint S) {x : ℂ} {t s : ℝ} {e a c : C} :
    (hea : e ≠ a) → (hec : e ≠ c) → (hac : a ≠ c) → (hadj : s = t+1 ∨ t = s+1) →
    (h : Split S x t e a c) → (k : Swap S x s e a c) →
    link S (rim x t) e a ∧ link S (rim x t) a c ∧ link S (rim x t) c e := by
  -- Distinctness is needed only to read the three links as a triangle.
  intro _ _ _ hadj h k
  have hyz : dist (rim x t) (rim x s) = 1 := by
    rcases hadj with h'|h'
    · rw [h', dist_comm, dist_rim_next]
    · rw [h', dist_rim_next]
  obtain ⟨b, h⟩ := h
  obtain ⟨d, he, ha, hc⟩ := swap_exclusions P k (dist_rim x t) hyz
  refine ⟨swap_link P (b := !d) (d := b) hyz (dist_rim x t) (dist_rim' x s) ?_,
    swap_link P (b := b) (d := d) (dist_rim x t) hyz (dist_rim x s) ?_,
    swap_link P (b := d) (d := !b) hyz (dist_rim x t) (dist_rim' x s) ?_⟩
  · rw [Bool.not_not]
    filter_upwards [h, he, ha] with w hw hwe hwa hx
    have hp := swap_pair P (hw.1 hx)
    exact ⟨fun hz => hp.resolve_right (hwa hz), fun hz => hp.resolve_left (hwe hz)⟩
  · filter_upwards [h, he] with w hw hwe hz
    exact ⟨fun hx => (swap_pair P (hw.1 hx)).resolve_left (hwe hz),
      fun hx => (swap_pair P (hw.2 hx)).resolve_left (hwe hz)⟩
  · filter_upwards [h, he, hc] with w hw hwe hwc hx
    have hp := swap_pair P (hw.2 hx)
    exact ⟨fun hz => hp.resolve_left (hwe hz), fun hz => hp.resolve_right (hwc hz)⟩

end HN
