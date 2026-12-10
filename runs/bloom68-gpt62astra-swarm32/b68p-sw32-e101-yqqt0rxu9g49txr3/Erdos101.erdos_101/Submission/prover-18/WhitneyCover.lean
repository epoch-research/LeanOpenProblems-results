import FormalConjecturesUtil

/-!
# Mixed chord estimate in the finite Whitney disk argument

An arbitrary (possibly discontinuous) map on a connected chord is enclosed by known codomain
intervals on an open cover. Their union covers every value between the two endpoint data.
Testing this simultaneously along parallel chords gives a rectangular covering in the plane of
(source transversal coordinate, target projected coordinate). Thus the sum of the products
(rank radius times physical oscillation) is large, without any integration of the map.
-/

noncomputable section
namespace E101Whitney
open Set Filter Function MeasureTheory Metric Finset
open scoped BigOperators

/-- Intermediate-value theorem for enclosures of a possibly discontinuous map. Only sets
of the cover which actually meet the connected source set appear in the conclusion. -/
theorem ivt_of_enclosures {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (hc : IsPreconnected S) (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (cover : S ⊆ ⋃ i, U i) (f : X → ℝ) (lo hi : ι → ℝ)
    (hbox : ∀ i, ∀ x ∈ S, x ∈ U i → f x ∈ Icc (lo i) (hi i))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    Icc (f a) (f b) ⊆ ⋃ i, ⋃ (_ : (S ∩ U i).Nonempty), Icc (lo i) (hi i) := by
  intro t ht
  by_contra hn
  have miss (i : ι) (he : (S ∩ U i).Nonempty) : ¬(lo i ≤ t ∧ t ≤ hi i) := fun ht ↦
    hn (mem_iUnion_of_mem i (mem_iUnion_of_mem he ht))
  let V := ⋃ i, ⋃ (_ : lo i ≤ t), U i
  let W := ⋃ i, ⋃ (_ : t < lo i), U i
  have ov : IsOpen V := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hu i
  have ow : IsOpen W := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hu i
  have hv (x : X) (hx : x ∈ S) (h : x ∈ V) : f x < t := by
    obtain ⟨i,hi',hx'⟩ := mem_iUnion₂.mp h
    exact (hbox _ _ hx hx').2.trans_lt (lt_of_not_ge fun h' ↦ (miss i ⟨x,hx,hx'⟩) ⟨hi',h'⟩)
  have hw (x : X) (hx : x ∈ S) (h : x ∈ W) : t < f x := by
    obtain ⟨i,hi',hx'⟩ := mem_iUnion₂.mp h
    exact hi'.trans_le (hbox _ _ hx hx').1
  have hc' : S ⊆ V ∪ W := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    rcases le_or_gt (lo i) t with h | h
    · exact Or.inl (mem_iUnion_of_mem i (mem_iUnion_of_mem h hi))
    · exact Or.inr (mem_iUnion_of_mem i (mem_iUnion_of_mem h hi))
  have ha' : a ∈ V := (hc' ha).resolve_right fun h ↦ (hw a ha h).not_ge ht.1
  have hb' : b ∈ W := (hc' hb).resolve_left fun h ↦ (hv b hb h).not_ge ht.2
  obtain ⟨z,hz,hv',hw'⟩ := hc V W ov ow hc' ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  exact (hv z hz hv').not_gt (hw z hz hw')

/-- Rank cross-sections give a lower area bound on the boxes in (rank height, projected
physical displacement) coordinates. `f` and the dependence of `U` on `y` need not be measurable. -/
theorem area_of_chords {X ι : Type*} [TopologicalSpace X] [Fintype ι] {S : Set X}
    (hc : IsPreconnected S) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (U : ℝ → ι → Set X) (f : ℝ → X → ℝ) (k r v d : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hd : ∀ i, 0 ≤ d i) {l h p q : ℝ} (hl : l ≤ h) (hp : p ≤ q)
    (hu : ∀ y ∈ Icc l h, ∀ i, IsOpen (U y i)) (cov : ∀ y ∈ Icc l h, S ⊆ ⋃ i, U y i)
    (bounds : ∀ y ∈ Icc l h, ∀ x ∈ S, ∀ i, x ∈ U y i →
      |y-k i| ≤ r i ∧ |f y x - v i| ≤ d i)
    (chord : ∀ y ∈ Icc l h, f y a ≤ p ∧ q ≤ f y b) :
    (h-l)*(q-p) ≤ 4 * ∑ i, r i*d i := by
  classical
  let B (i : ι) := Icc (k i-r i) (k i+r i) ×ˢ Icc (v i-d i) (v i+d i)
  have hinterval {x c w : ℝ} (hB : |x-c| ≤ w) : x ∈ Icc (c-w) (c+w) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hB
    exact ⟨by linarith,by linarith⟩
  have incl : Icc l h ×ˢ Icc p q ⊆ ⋃ i, B i := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have hh := ivt_of_enclosures hc (U y) (hu _ hy) (cov _ hy) (f y)
      (fun i ↦ v i-d i) (fun i ↦ v i+d i) (fun i x hx hu ↦
        hinterval (bounds _ hy _ hx i hu).2) ha hb
    have ht' := hh ⟨(chord _ hy).1.trans ht.1, ht.2.trans (chord _ hy).2⟩
    obtain ⟨i,⟨x,hxS,hxi⟩,hti⟩ := mem_iUnion₂.mp ht'
    exact mem_iUnion_of_mem i ⟨hinterval (bounds _ hy _ hxS _ hxi).1,hti⟩
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hcompact : IsCompact (⋃ i, B i) := isCompact_iUnion fun i ↦ isCompact_Icc.prod isCompact_Icc
  have he := (measureReal_mono (μ := μ) incl hcompact.measure_lt_top.ne).trans
    (measureReal_iUnion_fintype_le B)
  have Bval (i : ι) : μ.real (B i) = 4*(r i*d i) := by
    simp only [μ,B,measureReal_prod_prod,Real.volume_real_Icc]
    rw [max_eq_left (by linarith [hr i]),max_eq_left (by linarith [hd i])]
    ring
  simpa only [μ,measureReal_prod_prod,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl),
    max_eq_left (sub_nonneg.mpr hp),Bval,← Finset.mul_sum] using he

/-- Chord estimate with only a uniform *difference* constraint. The individual target
endpoint values and even the projected-section centers `v` may depend on height in an
arbitrarily nonmeasurable way. The finite functions integrated below are sums of vertical
interval indicators, not the endpoint displacements. -/
theorem mixed_of_chords {X ι : Type*} [TopologicalSpace X] [Fintype ι] {S : Set X}
    (hc : IsPreconnected S) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (U : ℝ → ι → Set X) (f : ℝ → X → ℝ) (k r d : ι → ℝ) (v : ℝ → ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hd : ∀ i, 0 ≤ d i) {l h H : ℝ} (hl : l ≤ h)
    (hu : ∀ y ∈ Icc l h, ∀ i, IsOpen (U y i)) (cov : ∀ y ∈ Icc l h, S ⊆ ⋃ i, U y i)
    (bounds : ∀ y ∈ Icc l h, ∀ x ∈ S, ∀ i, x ∈ U y i →
      |y-k i| ≤ r i ∧ |f y x - v y i| ≤ d i)
    (chord : ∀ y ∈ Icc l h, H ≤ f y b - f y a) :
    (h-l)*H ≤ 4 * ∑ i, r i*d i := by
  classical
  let J (i : ι) := Icc (k i-r i) (k i+r i)
  let w (i : ι) : ℝ → ℝ := (J i).indicator fun _ ↦ 2*d i
  have hwi i : Integrable (w i) volume := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr; exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hw (y : ℝ) : 0 ≤ ∑ i, w i y := sum_nonneg fun i _ ↦ by
    by_cases e : y ∈ J i <;> simp [w,e,hd i]
  have hW : Integrable (fun y ↦ ∑ i, w i y) volume := integrable_finsetSum _ (fun i _ ↦ hwi i)
  have hinterval {x c w : ℝ} (hB : |x-c| ≤ w) : x ∈ Icc (c-w) (c+w) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hB
    exact ⟨by linarith,by linarith⟩
  have m (y : ℝ) (hy : y ∈ Icc l h) : H ≤ ∑ i, w i y := by
    let T := univ.filter fun i ↦ y ∈ J i
    let V i := Icc (v y i-d i) (v y i+d i)
    have H₁ := ivt_of_enclosures hc (U y) (hu _ hy) (cov _ hy) (f y) (fun i ↦ v y i-d i)
      (fun i ↦ v y i+d i) (fun i x hx hu ↦ hinterval (bounds _ hy _ hx i hu).2) ha hb
    have hsub : Icc (f y a) (f y b) ⊆ ⋃ i ∈ T, V i := by
      intro z hz
      obtain ⟨i,⟨x,hxS,hxi⟩,hti⟩ := mem_iUnion₂.mp (H₁ hz)
      exact mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hinterval (bounds _ hy _ hxS _ hxi).1⟩,hti⟩
    have ht' : IsCompact (⋃ i ∈ T, V i) := T.isCompact_biUnion fun _ _ ↦ isCompact_Icc
    have mh := (measureReal_mono (μ := volume) hsub ht'.measure_lt_top.ne).trans
      (measureReal_biUnion_finset_le T V)
    have hsize (i : ι) : volume.real (V i) = 2*d i := by
      rw [Real.volume_real_Icc,max_eq_left (by linarith [hd i])]; ring
    calc
      H ≤ f y b - f y a := chord _ hy
      _ ≤ volume.real (Icc (f y a) (f y b)) := by simp only [Real.volume_real_Icc,le_max_left]
      _ ≤ ∑ i ∈ T, volume.real (V i) := mh
      _ = ∑ i, w i y := by simp only [hsize,T,sum_filter,w,Set.indicator_apply]
  have hval (i : ι) : ∫ y, w i y = 4*(r i*d i) := by
    rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,
      max_eq_left (by linarith [hr i]),smul_eq_mul]; ring
  calc
    (h-l)*H = ∫ _y in Icc l h, H := by simp [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl)]
    _ ≤ ∫ y in Icc l h, ∑ i, w i y := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) hW.integrableOn measurableSet_Icc m
    _ ≤ ∫ y, ∑ i, w i y := setIntegral_le_integral hW (Eventually.of_forall hw)
    _ = _ := by rw [integral_finsetSum _ fun i _ ↦ hwi i]; simp only [hval,mul_sum]

/-- A Whitney family with a finite set of centers, extracted directly over a compact patch.
There are no measurability or continuity assumptions on the radii. -/
theorem finite_cover {X : Type*} [PseudoMetricSpace X] {S : Set X} (hc : IsCompact S)
    (r : X → ℝ) {R : ℝ} (hr : ∀ z ∈ S, 0 < r z) (hb : ∀ z ∈ S, r z ≤ R) :
    ∃ s : Finset X, (↑s : Set X) ⊆ S ∧
      (↑s : Set X).PairwiseDisjoint (fun z ↦ ball z (2 * r z)) ∧
      S ⊆ ⋃ z ∈ s, ball z (5 * r z) := by
  classical
  obtain ⟨T,hT,hd,hc'⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun z ↦ ball z (2*r z)) S r (3/2) (by norm_num) (fun z hz ↦ (hr z hz).le) R hb
    (fun z hz ↦ ⟨z,mem_ball_self (by linarith [hr z hz])⟩)
  have hh : S ⊆ ⋃ z : T, ball (z:X) (5*r z) := by
    intro x hx
    obtain ⟨z,hz,h,hr'⟩ := hc' x hx
    have hn := dist_lt_add_of_nonempty_ball_inter_ball h
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, show dist x z < 5*r z by linarith⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover _ (fun _ ↦ isOpen_ball) hh
  let s' := s.image (fun z : T ↦ (z : X))
  have hss : (↑s' : Set X) ⊆ T := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact w.2
  refine ⟨s',hss.trans hT,hd.subset hss,?_⟩
  intro z hz
  obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hs hz)
  exact mem_iUnion₂.mpr ⟨w.1,mem_image_of_mem _ hw,he⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma area_ball (z : Plane) (r : ℝ) (hr : 0 ≤ r) : volume.real (ball z r) = r^2*Real.pi := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Sum of the squared radii is controlled by the measure of a single containing region. -/
theorem packing_sq_of_area {ι : Type*} (s : Finset ι) (z : ι → Plane) (r : ι → ℝ)
    {E : Set Plane} (hE : volume E ≠ ⊤)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hd : (↑s : Set ι).PairwiseDisjoint (fun i ↦ ball (z i) (r i)))
    (hin : ∀ i ∈ s, ball (z i) (r i) ⊆ E) : (∑ i ∈ s, (r i)^2)*Real.pi ≤ volume.real E := by
  have ht := measureReal_mono (μ := volume) (Set.iUnion₂_subset hin) hE
  rw [measureReal_biUnion_finset hd (fun i _ ↦ measurableSet_ball) (fun i _ ↦ measure_ball_lt_top.ne)] at ht
  rw [sum_mul]
  exact (Finset.sum_congr rfl fun i hi ↦ (area_ball _ _ (hr i hi)).symm).le.trans ht

lemma packing_sq {ι : Type*} (s : Finset ι) (z : ι → Plane) (r : ι → ℝ)
    (b : Plane) {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hd : (↑s : Set ι).PairwiseDisjoint (fun i ↦ ball (z i) (r i)))
    (hin : ∀ i ∈ s, ball (z i) (r i) ⊆ ball b R) : ∑ i ∈ s, (r i)^2 ≤ R^2 := by
  have h := packing_sq_of_area s z r (E := ball b R) measure_ball_lt_top.ne hr hd hin
  rw [area_ball _ _ hR] at h
  exact le_of_mul_le_mul_right h Real.pi_pos

/-- Pull back disjoint test neighborhoods along an arbitrary rank map; no equality on
walls or invertibility is required. -/
lemma pairwiseDisjoint_of_contained {X Y ι : Type*} {s : Set ι} {u : ι → Set X} {v : ι → Set Y}
    (F : X → Y) (hd : s.PairwiseDisjoint v) (h : ∀ i ∈ s, MapsTo F (u i) (v i)) :
    s.PairwiseDisjoint u := by
  rw [Set.pairwiseDisjoint_iff] at hd ⊢
  rintro i hi j hj ⟨x,hx,hx'⟩
  exact hd hi hj ⟨F x,h i hi hx,h j hj hx'⟩

/-- Counting the bins responsible for the mixed lower bound. Normalize rank radii by the
rank patch radius and physical radii by the physical patch scale, to obtain `x,y`.  The
total normalized second moments are `≤ C`, the mixed first moment is `≥ c`. If bins with
rank radius larger than `k` occupy small total normalized area, many bins of moderate rank
size have both positive lower and finite upper bounds on the physical/rank size ratio. -/
theorem many_moderate {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    {C c k : ℝ} (hC : 0 < C) (hc : 0 < c) (_hk : 0 ≤ k)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxx : ∑ i ∈ s, (x i)^2 ≤ C) (hyy : ∑ i ∈ s, (y i)^2 ≤ C)
    (hxy : c ≤ ∑ i ∈ s, x i*y i)
    (hbig : ∑ i ∈ s.filter (k < x ·), (x i)^2 ≤ c^2/(16*C)) :
    ∃ t : Finset ι, t ⊆ s ∧
      (∀ i ∈ t, x i ≤ k ∧ c*x i ≤ (8*C)*y i ∧ c*y i ≤ (8*C)*x i) ∧
      c^2 ≤ 16*C*k^2*t.card := by
  classical
  let D := s.filter (k < x ·)
  let η := c/(8*C)
  have hη : 0 < η := by dsimp [η]; positivity
  have heta : η*(8*C)=c := div_mul_cancel₀ _ (by positivity)
  let good i := x i ≤ k ∧ η*x i ≤ y i ∧ η*y i ≤ x i
  let T := s.filter good
  have hDY : ∑ i ∈ D, (y i)^2 ≤ C := (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun i _ _ ↦ sq_nonneg (y i))).trans hyy
  have hdx0 : 0 ≤ ∑ i ∈ D, (x i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD : ∑ i ∈ D, x i*y i ≤ c/4 := by
    have h' := sum_mul_sq_le_sq_mul_sq D x y
    have ht : (∑ i ∈ D, x i*y i)^2 ≤ c^2/16 := by
      calc
        _ ≤ (∑ i ∈ D, (x i)^2)*(∑ i ∈ D, (y i)^2) := h'
        _ ≤ (∑ i ∈ D, (x i)^2)*C := mul_le_mul_of_nonneg_left hDY hdx0
        _ ≤ (c^2/(16*C))*C := mul_le_mul_of_nonneg_right hbig hC.le
        _ = _ := by field_simp
    nlinarith [sq_nonneg ((∑ i ∈ D, x i*y i)-c/4), hc.le]
  have htot : ∑ i ∈ s, x i*y i ≤ (∑ i ∈ D, x i*y i) +
      η*(∑ i ∈ s, (x i)^2) + η*(∑ i ∈ s, (y i)^2) + (∑ i ∈ T, x i*y i) := by
    simp only [D,T,Finset.sum_filter,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hxi := hx i hi
    have hyi := hy i hi
    have ex := mul_nonneg hη.le (sq_nonneg (x i))
    have ey := mul_nonneg hη.le (sq_nonneg (y i))
    by_cases h : k < x i
    · simp [good,h,not_le.mpr h]; linarith
    · have hik := le_of_not_gt h
      by_cases h1 : η*x i ≤ y i
      · by_cases h2 : η*y i ≤ x i
        · simp [good,h,hik,h1,h2]; linarith
        · simp [good,h,h2]
          nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h2) hyi]
      · simp [good,h,h1]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h1) hxi]
  have ht : c/2 ≤ ∑ i ∈ T, x i*y i := by
    have := mul_le_mul_of_nonneg_left hxx hη.le
    have := mul_le_mul_of_nonneg_left hyy hη.le
    linarith only [hxy,htot,hD,‹η*(∑ i ∈ s, (x i)^2) ≤ η*C›,‹η*(∑ i ∈ s, (y i)^2) ≤ η*C›,heta]
  have hscaled : η * (∑ i ∈ T, x i*y i) ≤ T.card*k^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ T, k^2 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨his,hik,h₁,h₂⟩ := mem_filter.mp hi
        calc
          _ = x i*(η*y i) := by ring
          _ ≤ x i*x i := mul_le_mul_of_nonneg_left h₂ (hx i his)
          _ ≤ k^2 := by rw [← sq]; exact pow_le_pow_left₀ (hx i his) hik 2
      _ = _ := by simp
  refine ⟨T, filter_subset .., ?_, ?_⟩
  · intro i hi
    obtain ⟨_,hik,h₁,h₂⟩ := mem_filter.mp hi
    constructor
    · exact hik
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 8*C by positivity),
        congrArg (· * x i) heta]
    · nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*C by positivity),
        congrArg (· * y i) heta]
  · have H := mul_le_mul_of_nonneg_left ht hη.le
    nlinarith only [mul_le_mul_of_nonneg_left (H.trans hscaled) (show 0 ≤ 16*C by positivity),
      congrArg (· * c) heta]

theorem scaled_moderate {ι : Type*} (s : Finset ι) (h d : ι → ℝ)
    {R H c K : ℝ} (hR : 0 < R) (hH : 0 < H) (hc : 0 < c) (hK : 0 ≤ K)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (d0 : ∀ i ∈ s, 0 ≤ d i)
    (hh : ∑ i ∈ s, (h i)^2 ≤ R^2) (dd : ∑ i ∈ s, (d i)^2 ≤ H^2)
    (hd : c*R*H ≤ ∑ i ∈ s, h i*d i)
    (hbig : ∑ i ∈ s.filter (K < h ·), (h i)^2 ≤ c^2/16*R^2) :
    ∃ t : Finset ι, t ⊆ s ∧
      (∀ i ∈ t, h i ≤ K ∧ c*H*h i ≤ 8*R*d i ∧ c*R*d i ≤ 8*H*h i) ∧
      c^2*R^2 ≤ 16*K^2*t.card := by
  have xx : ∑ i ∈ s, (h i/R)^2 ≤ 1 := by
    simp_rw [div_pow,← sum_div]
    exact (div_le_one (by positivity)).mpr hh
  have yy : ∑ i ∈ s, (d i/H)^2 ≤ 1 := by
    simp_rw [div_pow,← sum_div]
    exact (div_le_one (by positivity)).mpr dd
  have xy : c ≤ ∑ i ∈ s, (h i/R)*(d i/H) := by
    simp_rw [div_mul_div_comm,← sum_div]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_assoc] using hd)
  have small : ∑ i ∈ s.filter (fun i ↦ K/R < h i/R), (h i/R)^2 ≤ c^2/(16*1) := by
    simp only [div_lt_div_iff_of_pos_right hR,div_pow,← sum_div,mul_one]
    exact (div_le_iff₀ (by positivity)).mpr hbig
  obtain ⟨t,ht,hsize,hcard⟩ := many_moderate s (fun i ↦ h i/R) (fun i ↦ d i/H) one_pos hc
    (div_nonneg hK hR.le) (fun i hi ↦ div_nonneg (h0 i hi) hR.le)
    (fun i hi ↦ div_nonneg (d0 i hi) hH.le) xx yy xy small
  refine ⟨t,ht,?_,?_⟩
  · intro i hi
    obtain ⟨e,a,b⟩ := hsize i hi
    have hr := ne_of_gt hR
    have hs := ne_of_gt hH
    field_simp [hr,hs] at a b
    exact ⟨(div_le_div_iff_of_pos_right hR).mp e,by linarith only [a],by linarith only [b]⟩
  · field_simp [ne_of_gt hR] at hcard
    linarith only [hcard]

/-- From compact Whitney patch data and a slab of long-image chords, select the regular
physical centers. Here `R` and `H` are radii containing the rank disks and the associated
physical disks, `h` and `d` are their scale functions. `e z` is an actual physical mark
near the rank center `z`. The only smallness condition involves the area of rank disks
where `h` exceeds the fixed cutoff `K`. The rank map `F` need not be continuous.
All constants are explicit, with `0<c≤κ*(hgt₂-hgt₁)/(20DRH)` from the chord data. -/
theorem regular_core
    {S : Set Plane} (hS : IsCompact S) (h d proj : Plane → ℝ) (e F : Plane → Plane)
    (rank₀ phys₀ : Plane) {R H K c D hmin : ℝ}
    (hR : 0 < R) (hH : 0 < H) (hK : 0 ≤ K) (hc : 0 < c) (hD : 0 < D) (hm : 0 < hmin)
    (hlo : ∀ i ∈ S, hmin ≤ h i) (hib : ∀ i ∈ S, h i ≤ R) (d0 : ∀ i ∈ S, 0 ≤ d i)
    (rankDisk : ∀ i ∈ S, ball i (h i) ⊆ ball rank₀ R)
    (physDisk : ∀ i ∈ S, ball (e i) (d i) ⊆ ball phys₀ H)
    (contain : ∀ i ∈ S, MapsTo F (ball (e i) (d i)) (ball i (2*h i)))
    {bad : Set Plane} (meBad : volume bad ≠ ⊤)
    (large : ∀ i ∈ S, K < h i → ball i (h i) ⊆ bad)
    (small : volume.real bad ≤ (c^2/16*R^2)*Real.pi)
    (γ : ℝ → ℝ → Plane) {l g κ : ℝ} (hl : l ≤ g) (cont : ∀ y ∈ Icc l g, Continuous (γ y))
    (mγ : ∀ y ∈ Icc l g, ∀ t ∈ Icc (0:ℝ) 1, γ y t ∈ S)
    (vRank : Plane → ℝ)
    (vertical : ∀ y ∈ Icc l g, ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ S, |y-vRank z| ≤ dist (γ y t) z)
    (vPhys : Plane → ℝ)
    (osc : ∀ z ∈ S, ∀ w ∈ S, w ∈ ball z (5*h z) → |proj w - vPhys z| ≤ D*d z)
    (chords : ∀ y ∈ Icc l g, κ ≤ proj (γ y 1) - proj (γ y 0))
    (coef : (c*R*H)*(20*D) ≤ (g-l)*κ) :
    ∃ t : Finset Plane, (t : Set Plane) ⊆ S ∧ c^2*R^2 ≤ 16*K^2*t.card ∧
      (∀ i ∈ t, h i ≤ K ∧ c*H*h i ≤ 8*R*d i ∧ c*R*d i ≤ 8*H*h i ∧ e i ∈ ball phys₀ H) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → (c*H*hmin)/(8*R) ≤ dist (e i) (e j)) := by
  classical
  obtain ⟨s,hs,ds,cover⟩ := finite_cover hS h (fun i hi ↦ lt_of_lt_of_le hm (hlo i hi)) hib
  have pos i (hi : i ∈ s) := (hm.trans_le (hlo i (hs hi)))
  have inc : ∀ i ∈ s, ball i (h i) ⊆ ball i (2*h i) := fun i hi ↦
    ball_subset_ball (by linarith [pos i hi])
  have dis : (↑s : Set Plane).PairwiseDisjoint (fun i ↦ ball i (h i)) :=
    fun i hi j hj ne ↦ (ds hi hj ne).mono (inc i hi) (inc j hj)
  have dep : (↑s : Set Plane).PairwiseDisjoint (fun i ↦ ball (e i) (d i)) :=
    pairwiseDisjoint_of_contained F ds (fun i hi ↦ contain i (hs hi))
  have X := packing_sq s id h rank₀ hR.le (fun i hi ↦ (pos i hi).le) dis
    (fun i hi ↦ rankDisk i (hs hi))
  have Y := packing_sq s e d phys₀ hH.le (fun i hi ↦ d0 i (hs hi)) dep
    (fun i hi ↦ physDisk i (hs hi))
  let big := s.filter (K < h ·)
  have Z : (∑ i ∈ big, h i^2)*Real.pi ≤ volume.real bad :=
    packing_sq_of_area big id h meBad (fun _ hi ↦ (pos _ (mem_filter.mp hi).1).le)
      (dis.subset (show (↑big : Set Plane) ⊆ s by exact_mod_cast filter_subset ..))
      (fun i hi ↦ large _ (hs (mem_filter.mp hi).1) (mem_filter.mp hi).2)
  have hZ := le_of_mul_le_mul_right (Z.trans small) Real.pi_pos
  let U (y : ℝ) (i : s) := (γ y) ⁻¹' ball (i:Plane) (5 * h i)
  have m := mixed_of_chords (S := Icc (0:ℝ) 1) isPreconnected_Icc (a := 0) (b := 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    U (fun y t ↦ proj (γ y t)) (fun (i : s) ↦ vRank i) (fun (i : s) ↦ 5*h i)
    (fun (i : s) ↦ D*d i) (fun _ (i : s) ↦ vPhys i)
    (fun i ↦ by linarith [pos _ i.2]) (fun i ↦ mul_nonneg hD.le (d0 _ (hs i.2))) hl
    (fun y hy _ ↦ isOpen_ball.preimage (cont y hy)) (fun y hy p hp ↦ by
      obtain ⟨u,hu,hp⟩ := mem_iUnion₂.mp (cover (mγ _ hy _ hp))
      exact mem_iUnion.mpr ⟨⟨u,hu⟩,hp⟩) (fun y hy t ht i hi ↦
        ⟨(vertical y hy _ ht _ (hs i.2)).trans (show dist (γ y t) i < _ from hi).le,
          osc _ (hs i.2) _ (mγ _ hy _ ht) hi⟩) chords
  have m' : c*R*H ≤ ∑ i ∈ s, h i*d i := by
    have aux : ∑ i : s, 5*h i*(D*d i) = (5*D) * ∑ i ∈ s, h i*d i := by
      rw [← sum_attach s (fun i ↦ h i*d i), mul_sum]
      apply sum_congr (by simp) (fun i _ ↦ by ring)
    rw [aux] at m
    have hp : 0 < 20*D := by positivity
    exact (mul_le_mul_iff_left₀ hp).mp (by nlinarith only [m,coef])
  obtain ⟨t,hsub,hmod,hN⟩ := scaled_moderate s h d hR hH hc hK (fun i hi ↦ (pos i hi).le)
    (fun i hi ↦ d0 i (hs hi)) X Y m' hZ
  have rpos i (hi : i ∈ t) : 0 < d i := by
    have h₁ := (hmod i hi).2.1
    have h0 := pos i (hsub hi)
    by_contra! he
    exact (mul_pos (mul_pos hc hH) h0).not_ge (h₁.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he))
  refine ⟨t, (show (↑t : Set Plane) ⊆ s from hsub).trans hs, hN, ?_, ?_⟩
  · intro i hi
    exact ⟨(hmod i hi).1,(hmod i hi).2.1,(hmod i hi).2.2,
      physDisk _ (hs (hsub hi)) (mem_ball_self (rpos i hi))⟩
  · intro i hi j hj hij
    have hd' : d i ≤ dist (e j) (e i) := by
      by_contra! he'
      exact Set.disjoint_left.mp (dep (hsub hi) (hsub hj) hij) he' (mem_ball_self (rpos j hj))
    rw [dist_comm] at hd'
    apply le_trans _ hd'
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [(hmod i hi).2.1,mul_le_mul_of_nonneg_left (hlo i (hs (hsub hi)))
      (show 0 ≤ c*H by positivity)]

end E101Whitney
