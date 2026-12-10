import Submission.HN.ResearchDense4.Base
import Submission.HN.ResearchDense4.GeometryCone
import Submission.HN.ResearchDense4.GeometryLune

/-! Continuous two-name and connected-shadow obstructions for dense proper charts. -/
namespace HN4
open Set Filter
open scoped Topology
noncomputable section

namespace Chart
variable (C : Chart)

private theorem geo_nonempty (x : Plane) : (C.L x).Nonempty := by
  have hx := C.dense x
  rw [closure_iUnion_of_finite] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ⟨i,C.mem_L.mpr hi⟩

private theorem geo_local (x : Plane) : ∀ᶠ z in 𝓝 x, C.L z ⊆ C.L x := by
  have H : ∀ i : Label, ∀ᶠ z in 𝓝 x, i ∈ C.L z → i ∈ C.L x := by
    intro i
    by_cases h : i ∈ C.L x
    · exact Eventually.of_forall fun _ _ => h
    · have hi : x ∉ C.F i := fun hx => h (C.mem_L.mpr hx)
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hi] with z hz
      exact fun h' => False.elim (hz (C.mem_L.mp h'))
  filter_upwards [eventually_all.mpr H] with z hz
  exact fun {i} hi => hz i hi

private theorem geo_singleton {i : Label} {x : Plane} (h : C.L x ⊆ {i}) : C.L x = {i} := by
  rcases Finset.subset_singleton_iff.mp h with he | he
  · exact ((geo_nonempty C x).ne_empty he).elim
  · exact he

private theorem geo_core {i : Label} {x : Plane} (h : C.L x ⊆ {i}) : x ∈ C.U i := by
  rw [← C.regular i, mem_interior_iff_mem_nhds]
  filter_upwards [geo_local C x] with z hz
  obtain ⟨j,hj⟩ := geo_nonempty C z
  have he : j = i := Finset.mem_singleton.mp (h (hz hj))
  exact C.mem_L.mp (he ▸ hj)

private theorem geo_edge {i : Label} {x y : Plane} (hx : x ∈ C.U i) (hy : y ∈ C.F i) :
    dist x y ≠ 1 := by
  intro he
  have hc : ContinuousAt (fun z : Plane => x+(z-y)) y := by fun_prop
  have hnear : ∀ᶠ z in 𝓝 y, x+(z-y) ∈ C.U i :=
    hc.preimage_mem_nhds ((C.opened i).mem_nhds (by simpa using hx))
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually hnear).exists
  apply C.proper hz' hz
  simpa only [Complex.dist_eq,show x+(z-y)-z=x-y by abel] using he

/-- A two-name patch cannot see its two closed names in *transverse* unit directions.
The centres are perturbed independently into their open cores, not assumed open. -/
theorem not_pair_of_unit_incidence {q y z : Plane} {a b : Label}
    (hy : y ∈ C.F a) (hz : z ∈ C.F b) (hqy : dist q y = 1) (hqz : dist q z = 1)
    (hyz : y ≠ z) (hlt : dist y z < 2) : ¬ C.L q ⊆ {a,b} := by
  intro hq
  have hN : {v | C.L v ⊆ {a,b}} ∈ 𝓝 q :=
    (geo_local C q).mono fun _ h => h.trans hq
  have hp : (y,z) ∈ closure (C.U a ×ˢ C.U b) := by
    rw [closure_prod_eq]; exact ⟨hy,hz⟩
  obtain ⟨⟨s,t⟩, ⟨hs,ht⟩, v, hv, hvs, hvt⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
    (eventually_common_unit_neighbor hqy hqz hyz hlt hN)).exists
  obtain ⟨i,hi⟩ := geo_nonempty C v
  change C.L v ⊆ {a,b} at hv
  have hi' := hv hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
  rcases hi' with rfl | rfl
  · exact geo_edge C hs (C.mem_L.mp hi) ((dist_comm ..).trans hvs)
  · exact geo_edge C ht (C.mem_L.mp hi) ((dist_comm ..).trans hvt)

/-- At an exact double, opposite-name unit contacts coincide or are antipodal. More
generally the conclusion needs only list inclusion. -/
theorem exact_double_incidence {q y z : Plane} {a b : Label} (hL : C.L q ⊆ {a,b})
    (hy : y ∈ C.F a) (hz : z ∈ C.F b) (hqy : dist q y = 1) (hqz : dist q z = 1) :
    y = z ∨ dist y z = 2 := by
  by_cases he : y = z
  · exact Or.inl he
  right
  have hle := dist_triangle y q z
  rw [dist_comm y q,hqy,hqz] at hle
  exact le_antisymm (by linarith) (le_of_not_gt fun h =>
    not_pair_of_unit_incidence C hy hz hqy hqz he h hL)

private lemma dropLeft {S : Finset Label} {a b : Label} (h : S ⊆ {a,b}) (ha : a ∉ S) :
    S ⊆ {b} := by
  intro i hi
  rcases Finset.mem_insert.mp (h hi) with rfl | hb
  · exact (ha hi).elim
  · exact hb

private lemma dropRight {S : Finset Label} {a b : Label} (h : S ⊆ {a,b}) (hb : b ∉ S) :
    S ⊆ {a} := by
  apply dropLeft (a := b) _ hb
  simpa only [Finset.pair_comm b a] using h

/-- Two-name transport: at unit neighbours whose lists are contained in the same pair,
the first list (and, by symmetry, the second) is a singleton. Finiteness and closedness
supply the two requisite *ambient* patches. If `x` had both names, so would every nearby
neighbour on the rim (else that site is open). Two such rim sites give transverse incidence.
This repackages the even unit walk via its two middle circles. -/
theorem two_name_transport {x y : Plane} {a b : Label} (hxy : dist x y = 1)
    (hx : C.L x ⊆ {a,b}) (hy : C.L y ⊆ {a,b}) : ∃ i, C.L x = {i} := by
  by_cases ha : a ∈ C.L x
  · by_cases hb : b ∈ C.L x
    · exfalso
      have rim {v : Plane} (hv : dist x v = 1) (hL : C.L v ⊆ {a,b}) :
          a ∈ C.L v ∧ b ∈ C.L v := by
        constructor
        · by_contra h
          exact geo_edge C (geo_core C (dropLeft hL h)) (C.mem_L.mp hb) ((dist_comm ..).trans hv)
        · by_contra h
          exact geo_edge C (geo_core C (dropRight hL h)) (C.mem_L.mp ha) ((dist_comm ..).trans hv)
      have hN : {z | C.L z ⊆ {a,b}} ∈ 𝓝 y := (geo_local C y).mono fun _ h => h.trans hy
      obtain ⟨z,hz,hxz,hyz,hlt⟩ := unit_neighbor_perturb hxy hN
      exact not_pair_of_unit_incidence C (C.mem_L.mp (rim hxy hy).1)
        (C.mem_L.mp (rim hxz hz).2) hxy hxz hyz hlt hx
    · exact ⟨a, geo_singleton C (dropRight hx hb)⟩
  · exact ⟨b, geo_singleton C (dropLeft hx ha)⟩

/-- Unit-separated exact doubles of the same pair cannot occur. -/
theorem exact_doubles_not_unit {x y : Plane} {a b : Label} (hab : a ≠ b)
    (hx : C.L x = {a,b}) (hy : C.L y ⊆ {a,b}) : dist x y ≠ 1 := by
  intro he
  obtain ⟨i,hi⟩ := two_name_transport C he hx.subset hy
  have h := congrArg Finset.card (hi.symm.trans hx)
  simp [Finset.card_insert_of_notMem,hab] at h

/-- Every point in a strict lune cut out by two members of a connected set sees a member
of that set at exactly distance one. No path-connectedness or compactness is needed. -/
theorem _root_.HN4.preconnected_unit_straddle {K : Set Plane} (hK : IsPreconnected K)
    {p q z : Plane} (hp : p ∈ K) (hq : q ∈ K) (hlo : dist z p ≤ 1) (hhi : 1 ≤ dist z q) :
    ∃ w ∈ K, dist z w = 1 := hK.intermediate_value (f := dist z) hp hq
      (continuous_const.dist continuous_id).continuousOn ⟨hlo,hhi⟩

/-- Stable strict straddling by a connected support excludes the *closed* colour at `z`.
Only the perturbed centres in the proof are open-colour points. -/
theorem not_mem_support_of_straddle {K : Set Plane} (hK : IsPreconnected K) {i : Label}
    (hs : K ⊆ C.F i) {p q z : Plane} (hp : p ∈ K) (hq : q ∈ K)
    (hlo : dist z p < 1) (hhi : 1 < dist z q) : z ∉ C.F i := by
  intro hz
  have H₀ : ∀ᶠ v in 𝓝 z, dist v p < 1 :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).eventually_mem hlo
  have H₁ : ∀ᶠ v in 𝓝 z, 1 < dist v q :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).eventually_mem hhi
  obtain ⟨v,hv,hvp,hvq⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually (H₀.and H₁)).exists
  obtain ⟨w,hw,he⟩ := preconnected_unit_straddle hK hp hq hvp.le hvq.le
  exact geo_edge C hv (hs hw) he

/-- Pairwise-distance form of the one-colour connected-shadow bound. -/
theorem dist_le_one_of_preconnected {K : Set Plane} (hK : IsPreconnected K) {i : Label}
    (hs : K ⊆ C.F i) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  by_contra! h
  exact not_mem_support_of_straddle C hK hs hx hy (by simp) h (hs hx)

/-- The actual metric diameter of every preconnected subset of one closed support is ≤ 1. -/
theorem diam_le_one_of_preconnected {K : Set Plane} (hK : IsPreconnected K) {i : Label}
    (hs : K ⊆ C.F i) : Metric.diam K ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun _ hx _ hy =>
    dist_le_one_of_preconnected C hK hs hx hy

/-- Open-colour conclusion of two-name transport. -/
theorem two_name_transport_open {x y : Plane} {a b : Label} (hxy : dist x y = 1)
    (hx : C.L x ⊆ {a,b}) (hy : C.L y ⊆ {a,b}) : x ∈ C.U a ∨ x ∈ C.U b := by
  obtain ⟨i,hi⟩ := two_name_transport C hxy hx hy
  have hmem : i ∈ C.L x := by simp [hi]
  have hpair := hx hmem
  have hcore := geo_core C hi.subset
  simp only [Finset.mem_insert,Finset.mem_singleton] at hpair
  rcases hpair with rfl | rfl
  · exact Or.inl hcore
  · exact Or.inr hcore

/-- A connected two-name locus, every site of which sees some two-name patch (possibly
outside the locus), is monochrome **in an open core**. -/
theorem preconnected_monochrome_of_transport {K : Set Plane} (hK : IsPreconnected K)
    {a b : Label} (hL : ∀ z ∈ K, C.L z ⊆ {a,b})
    (hu : ∀ z ∈ K, ∃ w, dist z w = 1 ∧ C.L w ⊆ {a,b}) : K ⊆ C.U a ∨ K ⊆ C.U b := by
  have hcov : K ⊆ C.U a ∪ C.U b := by
    intro z hz
    obtain ⟨w,he,hw⟩ := hu z hz
    exact two_name_transport_open C he (hL z hz) hw
  by_cases he : a = b
  · subst b; exact Or.inl (by simpa using hcov)
  apply isPreconnected_iff_subset_of_disjoint.mp hK _ _ (C.opened a) (C.opened b) hcov
  rw [(C.disj a b he).inter_eq,inter_empty]

/-- An arbitrary nonempty connected locus with a unit neighbour inside it at each site
cannot use just two names. The locus need not itself be open. -/
theorem no_two_name_unit_linked {K : Set Plane} (hK : IsPreconnected K) (hne : K.Nonempty)
    {a b : Label} (hL : ∀ z ∈ K, C.L z ⊆ {a,b}) (hu : ∀ z ∈ K, ∃ w ∈ K, dist z w = 1) : False := by
  have hor := preconnected_monochrome_of_transport C hK hL fun z hz => by
    obtain ⟨w,hw,he⟩ := hu z hz; exact ⟨w,he,hL w hw⟩
  obtain ⟨v,hv⟩ := hne
  obtain ⟨w,hw,he⟩ := hu v hv
  rcases hor with h | h <;> exact C.proper (h hv) (h hw) he

/-- The strict lune between distinct centres cannot be a two-name region. -/
theorem no_two_name_lune {p q : Plane} (hpq : p ≠ q) {a b : Label}
    (hL : ∀ z, dist z q < 1 → 1 < dist z p → C.L z ⊆ {a,b}) : False := by
  obtain ⟨K,hne,hK,hsub,hu⟩ := exists_unit_linked_lune_subset hpq
  exact no_two_name_unit_linked C hK hne (fun z hz => hL z (hsub z hz).1 (hsub z hz).2) hu

private lemma subsingleton_of_three_excluded {K : Set Plane} {a b c : Label}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hex : ∀ p ∈ K, ∀ q ∈ K, ∀ z, dist z q < 1 → 1 < dist z p →
      z ∉ C.F a ∧ z ∉ C.F b ∧ z ∉ C.F c) : K.Subsingleton := by
  let T : Finset Label := {a,b,c}
  have hcard : Tᶜ.card = 2 := by
    simp [T,Finset.card_compl,hab,hac,hbc,Label]
  obtain ⟨d,e,_,hde⟩ := Finset.card_eq_two.mp hcard
  intro p hp q hq
  by_contra hpq
  apply no_two_name_lune C hpq (a := d) (b := e)
  intro z hlo hhi i hi
  rw [← hde,Finset.mem_compl]; simp only [T,Finset.mem_insert,Finset.mem_singleton]
  obtain ⟨ha,hb,hc⟩ := hex p hp q hq z hlo hhi
  rintro (rfl|rfl|rfl)
  · exact ha (C.mem_L.mp hi)
  · exact hb (C.mem_L.mp hi)
  · exact hc (C.mem_L.mp hi)

/-- No triple intersection of distinct closed supports has a nontrivial preconnected
subset. In particular no such intersection can contain a nonconstant arc. -/
theorem triple_preconnected_subsingleton {K : Set Plane} (hK : IsPreconnected K)
    {a b c : Label} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : K ⊆ C.F a) (hb : K ⊆ C.F b) (hc : K ⊆ C.F c) : K.Subsingleton := by
  apply subsingleton_of_three_excluded C hab hac hbc
  intro p hp q hq z hlo hhi
  exact ⟨not_mem_support_of_straddle C hK ha hq hp hlo hhi,
    not_mem_support_of_straddle C hK hb hq hp hlo hhi,
    not_mem_support_of_straddle C hK hc hq hp hlo hhi⟩

/-- Variant needed for safe-triple surgery. A connected subset of two closed colours
has at most one point if its whole unit shadow misses a third distinct closed colour. -/
theorem double_preconnected_subsingleton_of_safe_shadow {K : Set Plane} (hK : IsPreconnected K)
    {a b c : Label} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : K ⊆ C.F a) (hb : K ⊆ C.F b)
    (hsafe : ∀ w ∈ K, ∀ z, dist z w = 1 → z ∉ C.F c) : K.Subsingleton := by
  apply subsingleton_of_three_excluded C hab hac hbc
  intro p hp q hq z hlo hhi
  obtain ⟨w,hw,he⟩ := preconnected_unit_straddle hK hq hp hlo.le hhi.le
  exact ⟨not_mem_support_of_straddle C hK ha hq hp hlo hhi,
    not_mem_support_of_straddle C hK hb hq hp hlo hhi,hsafe w hw z he⟩

/-- Any point approximable by same-colour open centres is incompatible with an entire
neighbourhood of centres seeing that closed colour. -/
theorem not_mem_support_of_eventual_unit_neighbor {i : Label} {p : Plane}
    (h : ∀ᶠ v in 𝓝 p, ∃ w ∈ C.F i, dist v w = 1) : p ∉ C.F i := by
  intro hp
  obtain ⟨v,hv,w,hw,he⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually h).exists
  exact geo_edge C hv hw he

/-- Transverse exclusion for an arc on a circle of *any* radius. A neighbourhood on the
circle through `x`, centred at `p`, lies in the closed colour; no point of the arc need be
in its open colour. A unit circle centred at `z` crosses it at `x`. -/
theorem not_mem_support_of_transverse_circle_arc {i : Label} {p x z : Plane}
    (harc : C.F i ∈ 𝓝[Metric.sphere p (dist x p)] x) (hxz : dist x z = 1)
    (hzp : z ≠ p) (htr : ((x-p)/(z-p)).im ≠ 0) : z ∉ C.F i := by
  have hN := mem_nhdsWithin_iff_eventually.mp harc
  have hh := eventually_circle_intersection (x := x) hzp htr hN
  have hc : Tendsto (fun v : Plane => (p,v)) (𝓝 z) (𝓝 (p,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply not_mem_support_of_eventual_unit_neighbor C
  filter_upwards [hc.eventually hh] with v hv
  obtain ⟨w,hw,hwp,hwv⟩ := hv
  exact ⟨w,hw (Metric.mem_sphere.mpr hwp),(dist_comm ..).trans (hwv.trans hxz)⟩

/-- Coordinate form: it suffices that the arc radius `x-p` is not parallel to the
outgoing unit step `z-x`. This includes the translated sum at any two nonparallel axes. -/
theorem not_mem_support_of_crossing_radii {i : Label} {p x z : Plane}
    (harc : C.F i ∈ 𝓝[Metric.sphere p (dist x p)] x) (hxz : dist x z = 1)
    (hcross : planeCross (x-p) (z-x) ≠ 0) : z ∉ C.F i := by
  have he : planeCross (x-p) (z-p) = planeCross (x-p) (z-x) := by
    simp only [planeCross, Complex.sub_re,Complex.sub_im]; ring
  have h : planeCross (x-p) (z-p) ≠ 0 := he.trans_ne hcross
  exact not_mem_support_of_transverse_circle_arc C harc hxz
    (fun eq => h (by simp [eq,planeCross])) (div_im_ne_zero_of_planeCross h)

/-- Unit-circle arc exclusion in metric form (strict triangle inequalities at the two
centres). In particular the input distances may be those of an equilateral triangle. -/
theorem not_mem_support_of_unit_arc {i : Label} {p x z : Plane}
    (harc : C.F i ∈ 𝓝[Metric.sphere p 1] x) (hxp : dist x p = 1) (hxz : dist x z = 1)
    (hpz : p ≠ z) (hlt : dist p z < 2) : z ∉ C.F i := by
  rw [← hxp] at harc
  exact not_mem_support_of_transverse_circle_arc C harc hxz hpz.symm
    (unit_triangle_transverse hxp hxz hpz hlt)

/-- Adjacent regular sites on a unit circle carry disjoint lists. In fact only the list
at `x` needs to be supported on rim arcs. -/
theorem disjoint_lists_of_unit_arc {p x z : Plane} (hxp : dist x p = 1)
    (hzp : dist z p = 1) (hxz : dist x z = 1)
    (harc : ∀ i ∈ C.L x, C.F i ∈ 𝓝[Metric.sphere p 1] x) : Disjoint (C.L x) (C.L z) := by
  have hpz : dist p z = 1 := (dist_comm ..).trans hzp
  apply Finset.disjoint_left.mpr
  intro i hi hiz
  exact not_mem_support_of_unit_arc C (harc i hi) hxp hxz
    (dist_ne_zero.mp (by rw [hpz]; norm_num)) (by linarith) (C.mem_L.mp hiz)

/-- The vector sum of the radius of a supported arc and a nonparallel unit step excludes
the closed colour. `u` may have any length. -/
theorem sum_excludes_arc {i : Label} {p u v : Plane}
    (harc : C.F i ∈ 𝓝[Metric.sphere p ‖u‖] (p+u)) (hv : ‖v‖ = 1)
    (huv : planeCross u v ≠ 0) : p+u+v ∉ C.F i := by
  apply not_mem_support_of_crossing_radii C (p := p) (x := p+u)
  · simpa only [Complex.dist_eq,add_sub_cancel_left] using harc
  · rw [dist_comm,Complex.dist_eq,add_sub_cancel_left,hv]
  · simpa only [add_sub_cancel_left] using huv

/-- Combined sum exclusion: the other common neighbour of the two nonparallel unit
steps cannot carry any name that supports an arc through either parent. -/
theorem sum_disjoint_parent_lists {p u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : planeCross u v ≠ 0)
    (huArc : ∀ i ∈ C.L (p+u), C.F i ∈ 𝓝[Metric.sphere p 1] (p+u))
    (hvArc : ∀ i ∈ C.L (p+v), C.F i ∈ 𝓝[Metric.sphere p 1] (p+v)) :
    Disjoint (C.L (p+u) ∪ C.L (p+v)) (C.L (p+u+v)) := by
  apply Finset.disjoint_left.mpr
  intro i h hi
  rcases Finset.mem_union.mp h with h | h
  · exact sum_excludes_arc C (by simpa [hu] using huArc i h) hv huv (C.mem_L.mp hi)
  · have hvu : planeCross v u ≠ 0 := by rwa [planeCross_swap,neg_ne_zero]
    have hh := sum_excludes_arc C (by simpa [hv] using hvArc i h) hu hvu
    exact hh (by simpa only [add_right_comm p v u] using C.mem_L.mp hi)

/-- Two closed-colour arcs through `x` with nonparallel radii make the name safe at `x`:
no unit neighbour of `x` can belong to this closed colour. -/
theorem safe_of_two_transverse_arcs {i : Label} {p q x : Plane}
    (harc₁ : C.F i ∈ 𝓝[Metric.sphere p (dist x p)] x)
    (harc₂ : C.F i ∈ 𝓝[Metric.sphere q (dist x q)] x)
    (htr : planeCross (x-p) (x-q) ≠ 0) {z : Plane} (hxz : dist x z = 1) : z ∉ C.F i := by
  have hne : z-x ≠ 0 := fun e => by rw [sub_eq_zero.mp e,dist_self] at hxz; norm_num at hxz
  rcases nonparallel_at_least_one htr hne with hp | hq
  · exact not_mem_support_of_crossing_radii C harc₁ hxz hp
  · exact not_mem_support_of_crossing_radii C harc₂ hxz hq

/-- A same-pair patch at one rim site forbids the exact double *throughout a neighbourhood*
of the centre, ruling the pair out as an accumulating exact-double edge. -/
theorem eventually_ne_pair_of_rim_patch {p u : Plane} {a b : Label} (hu : ‖u‖ = 1)
    (hab : a ≠ b) (hL : C.L (p+u) ⊆ {a,b}) : ∀ᶠ x in 𝓝 p, C.L x ≠ {a,b} := by
  have hc : ContinuousAt (fun x : Plane => x+u) p := by fun_prop
  filter_upwards [hc.tendsto.eventually (geo_local C (p+u))] with x hx
  intro he
  exact exact_doubles_not_unit C hab he (hx.trans hL)
    (by rw [dist_comm,Complex.dist_eq,add_sub_cancel_left,hu])

/-- Uniform secant exclusion at a rim patch carrying only `a,b`. No nearby *closed*
`a` site and *closed* `b` site differ by a short nonzero multiple of a unit direction
nearly perpendicular to `u`. No regularity along the rim arc itself is needed. -/
theorem rim_pair_secant {p u : Plane} {a b : Label} (hpair : C.L (p+u) ⊆ {a,b}) :
    ∃ δ > (0:ℝ), ∀ {x w : Plane} {t : ℝ}, dist x p < δ → |t| < δ →
      dist w (Complex.I*u) < δ → ‖w‖ = 1 → t ≠ 0 →
      (x ∈ C.F a → x+(t:ℂ)*w ∉ C.F b) ∧ (x ∈ C.F b → x+(t:ℂ)*w ∉ C.F a) := by
  have hN : {s | C.L s ⊆ {a,b}} ∈ 𝓝 (p+u) :=
    (geo_local C (p+u)).mono fun _ h => h.trans hpair
  obtain ⟨δ,hδ,H⟩ := near_tangent_chord_witness hN
  refine ⟨δ,hδ,?_⟩
  intro x w t hx ht hw hn h0
  obtain ⟨s,hs,hsx,hsy,hxy,hlt⟩ := H hx ht hw hn h0
  constructor
  · intro ha hb; exact not_pair_of_unit_incidence C ha hb hsx hsy hxy hlt hs
  · intro hb ha
    exact not_pair_of_unit_incidence C ha hb hsy hsx hxy.symm (by rwa [dist_comm]) hs

/-- Central double-cone exclusion from just a two-name rim patch and membership in the
two central supports. This uses actual secants of the two different supports. -/
theorem rim_pair_excludes_double_cone {p u : Plane} {a b : Label} (hpair : C.L (p+u) ⊆ {a,b})
    (ha : p ∈ C.F a) (hb : p ∈ C.F b) : ∃ δ > (0:ℝ),
      ∀ z ∈ puncturedDoubleCone p (Complex.I*u) δ, z ∉ C.F a ∧ z ∉ C.F b := by
  obtain ⟨δ,hδ,H⟩ := rim_pair_secant C hpair
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨t,w,h0,ht,hn,hw,rfl⟩
  have he := H (x := p) (by simpa using hδ) ht hw hn h0
  exact ⟨he.2 hb,he.1 ha⟩

/-- An arc in one closed support, on the unit circle at `p+u`, excludes that support
from a whole short punctured double cone about the perpendicular axis at `p`. -/
theorem rim_arc_excludes_double_cone {p u : Plane} {i : Label}
    (harc : C.F i ∈ 𝓝[Metric.sphere p 1] (p+u)) : ∃ δ > (0:ℝ),
      ∀ z ∈ puncturedDoubleCone p (Complex.I*u) δ, z ∉ C.F i := by
  have hN : {s | C.F i ∈ 𝓝[Metric.sphere p 1] s} ∈ 𝓝 (p+u) := by
    change ∀ᶠ s in 𝓝 (p+u), C.F i ∈ 𝓝[Metric.sphere p 1] s
    simpa only [mem_nhdsWithin_iff_eventually] using
      eventually_eventually_nhds.mpr (mem_nhdsWithin_iff_eventually.mp harc)
  obtain ⟨δ,hδ,H⟩ := near_tangent_chord_witness hN
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨t,w,h0,ht,hn,hw,rfl⟩
  obtain ⟨s,hs,hsp,hsz,hpz,hlt⟩ := H (x := p) (by simpa using hδ) ht hw hn h0
  exact not_mem_support_of_unit_arc C hs hsp hsz hpz hlt

/-- IVT version of transverse exclusion. The paths need not be circle arcs or
smooth. It suffices to have strict distances on both sides arbitrarily near the
parameter, and an entire support germ on the continuous path. -/
theorem not_mem_support_of_crossing_curve {γ : ℝ → Plane} (hc : Continuous γ)
    {t : ℝ} {z : Plane} {i : Label} (hs : ∀ᶠ s in 𝓝 t, γ s ∈ C.F i)
    (hlo : ∃ᶠ s in 𝓝 t, dist z (γ s) < 1) (hhi : ∃ᶠ s in 𝓝 t, 1 < dist z (γ s)) :
    z ∉ C.F i := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hs
  have hK := ((convex_ball t δ).isPreconnected).image γ hc.continuousOn
  have hsub : γ '' Metric.ball t δ ⊆ C.F i := by
    rintro _ ⟨s,hs,rfl⟩; exact hball hs
  obtain ⟨a,ha,ha'⟩ := (hlo.and_eventually (Metric.ball_mem_nhds t hδ)).exists
  obtain ⟨b,hb,hb'⟩ := (hhi.and_eventually (Metric.ball_mem_nhds t hδ)).exists
  exact not_mem_support_of_straddle C hK hsub (mem_image_of_mem _ ha') (mem_image_of_mem _ hb') ha hb

/-- The only possible same-colour unit contacts with a support line germ are along the
normal to that line. -/
theorem not_mem_support_of_crossing_line {p v z : Plane} {i : Label}
    (hline : ∀ᶠ t : ℝ in 𝓝 0, p+(t:ℂ)*v ∈ C.F i) (hpz : dist z p = 1)
    (htr : planeDot v (p-z) ≠ 0) : z ∉ C.F i := by
  have h := line_straddles_unit hpz htr
  exact not_mem_support_of_crossing_curve C (by fun_prop) hline h.1 h.2

/-- A monochrome punctured double cone makes its colour safe at the vertex, even
without assuming vertex membership. Closedness fills the missing vertex. -/
theorem safe_of_monochrome_double_cone {p v : Plane} {δ : ℝ} {i : Label} (hδ : 0 < δ)
    (hv : ‖v‖ = 1) (hm : puncturedDoubleCone p v δ ⊆ C.F i) {z : Plane} (hpz : dist z p = 1) :
    z ∉ C.F i := by
  have hrs : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ :=
    (isOpen_lt continuous_id.abs continuous_const).eventually_mem (by simpa using hδ)
  have line {w : Plane} (hw : ‖w‖ = 1) (hd : dist w v < δ) :
      ∀ᶠ t : ℝ in 𝓝 0, p+(t:ℂ)*w ∈ C.F i := by
    have hl {t : ℝ} (ht : |t| < δ) (hne : t ≠ 0) : p+(t:ℂ)*w ∈ C.F i :=
      hm ⟨t,w,hne,ht,hw,hd,rfl⟩
    have hc : ContinuousAt (fun t : ℝ => p+(t:ℂ)*w) 0 := by fun_prop
    have hend : Tendsto (fun t : ℝ => p+(t:ℂ)*w) (𝓝[>] 0) (𝓝 p) := by
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have he : p ∈ C.F i := by
      apply isClosed_closure.mem_of_tendsto hend
      filter_upwards [hrs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
      exact hl ht (ne_of_gt hp)
    filter_upwards [hrs] with t ht
    by_cases e : t = 0
    · simpa only [e,Complex.ofReal_zero,zero_mul,add_zero] using he
    · exact hl ht e
  obtain ⟨w,hw,hn,hvw⟩ := exists_nearby_unit_nonparallel hv (Metric.ball_mem_nhds v hδ)
  have hne : p-z ≠ 0 := fun e => by rw [sub_eq_zero.mp e,dist_self] at hpz; norm_num at hpz
  rcases not_orthogonal_to_both hvw hne with h₁ | h₂
  · exact not_mem_support_of_crossing_line C (line hv (by simpa using hδ)) hpz h₁
  · exact not_mem_support_of_crossing_line C (line hn hw) hpz h₂

/-- An internal two-name rim patch at a triple makes the third central name safe.
This form applies before assuming there are no triples anywhere else. -/
theorem safe_third_of_internal_pair {p u : Plane} {a b c : Label} (hu : ‖u‖ = 1)
    (hcent : C.L p ⊆ {a,b,c}) (ha : p ∈ C.F a) (hb : p ∈ C.F b)
    (hpair : C.L (p+u) ⊆ {a,b}) {z : Plane} (hpz : dist z p = 1) : z ∉ C.F c := by
  obtain ⟨δ,hδ,H⟩ := rim_pair_excludes_double_cone C hpair ha hb
  obtain ⟨ε,hε,Hε⟩ := Metric.mem_nhds_iff.mp (geo_local C p)
  apply safe_of_monochrome_double_cone C (p := p) (v := Complex.I*u) (δ := min δ ε)
    (lt_min hδ hε) (by simp [hu]) _ hpz
  intro w hw
  obtain ⟨hna,hnb⟩ := H w (puncturedDoubleCone_mono (min_le_left ..) hw)
  have hw' := Hε (puncturedDoubleCone_subset_ball (puncturedDoubleCone_mono (min_le_right ..) hw))
  obtain ⟨i,hi⟩ := geo_nonempty C w
  have hs := hcent (hw' hi)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact (hna (C.mem_L.mp hi)).elim
  · exact (hnb (C.mem_L.mp hi)).elim
  · exact C.mem_L.mp hi

/-- The actual list at a regular circle site has cardinality at most two, with regularity
stated just as support germs for the names present there. -/
theorem card_le_two_of_arc_germs {p x : Plane} (hxp : x ≠ p)
    (harc : ∀ i ∈ C.L x, C.F i ∈ 𝓝[Metric.sphere p (dist x p)] x) : (C.L x).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨K,hK,hsub,hx,y,hy,hne⟩ := exists_preconnected_circle_germ hxp
    (inter_mem (inter_mem (harc a ha) (harc b hb)) (harc c hc))
  exact hne (triple_preconnected_subsingleton C hK hab hac hbc (fun _ h => (hsub h).1.1)
    (fun _ h => (hsub h).1.2) (fun _ h => (hsub h).2) hx hy)

/-- Two opposite rim patches of disjoint pairs at a fivefold force the fifth name safe.
The proof is local and uses only the indicated list inclusion and support memberships. -/
theorem safe_fifth_of_opposite_pairs {p u : Plane} {a b c d e : Label} (hu : ‖u‖ = 1)
    (hcent : C.L p ⊆ {a,b,c,d,e}) (ha : p ∈ C.F a) (hb : p ∈ C.F b)
    (hc : p ∈ C.F c) (hd : p ∈ C.F d) (hpos : C.L (p+u) ⊆ {a,b}) (hneg : C.L (p-u) ⊆ {c,d})
    {z : Plane} (hpz : dist z p = 1) : z ∉ C.F e := by
  obtain ⟨r,hr,Hab⟩ := rim_pair_excludes_double_cone C hpos ha hb
  rw [sub_eq_add_neg] at hneg
  obtain ⟨s,hs,Hcd⟩ := rim_pair_excludes_double_cone C hneg hc hd
  simp only [mul_neg,puncturedDoubleCone_neg] at Hcd
  obtain ⟨ε,hε,Hε⟩ := Metric.mem_nhds_iff.mp (geo_local C p)
  let δ := min (min r s) ε
  have hδ : 0 < δ := lt_min (lt_min hr hs) hε
  apply safe_of_monochrome_double_cone C (p := p) (v := Complex.I*u) hδ (by simp [hu]) _ hpz
  intro w hw
  have hr' : δ ≤ r := (min_le_left ..).trans (min_le_left ..)
  have hs' : δ ≤ s := (min_le_left ..).trans (min_le_right ..)
  obtain ⟨hna,hnb⟩ := Hab w (puncturedDoubleCone_mono hr' hw)
  obtain ⟨hnc,hnd⟩ := Hcd w (puncturedDoubleCone_mono hs' hw)
  have hw' := Hε (puncturedDoubleCone_subset_ball (puncturedDoubleCone_mono (min_le_right ..) hw))
  obtain ⟨i,hi⟩ := geo_nonempty C w
  have h := hcent (hw' hi)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (hna (C.mem_L.mp hi)).elim
  · exact (hnb (C.mem_L.mp hi)).elim
  · exact (hnc (C.mem_L.mp hi)).elim
  · exact (hnd (C.mem_L.mp hi)).elim
  · exact C.mem_L.mp hi

end Chart
end
end HN4
