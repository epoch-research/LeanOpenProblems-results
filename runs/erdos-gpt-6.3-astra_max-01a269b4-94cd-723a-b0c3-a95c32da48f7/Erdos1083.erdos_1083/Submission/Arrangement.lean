import Submission.CutBase

/-! # Central hyperplane arrangements in general position

Three possible extensions of a cube would shatter a set larger than the ambient
vector-space dimension. To cover the chamber of a sign pattern by simplicial
cones, we choose one extreme ray in each face and cone off the facets not
containing it. Flags ending at rays are counted using cubes of the arrangement.
-/

namespace Erdos1083.Cut
open Finset Module

section Extensions

variable {I E : Type} [DecidableEq I] [Fintype I] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {f : I → Dual ℝ E}

omit [DecidableEq I] [FiniteDimensional ℝ E] in
private theorem mem_signs_all {p : I → Bool} :
    p ∈ signs f Set.univ ↔ ∃ x, HasSign f p x := by
  classical
  simp [signs]

omit [DecidableEq I] in

/-- A linear relation on a shattered set of forms would be contradicted by a
point whose signs agree with those of its nonzero coefficients. -/
private theorem card_le_of_shattered {S : Finset I}
    (h : Zone.Shatters (signs f Set.univ) S) : #S ≤ finrank ℝ E := by
  classical
  have hi : LinearIndependent ℝ (fun i : S => f i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    by_contra hk
    let q : I → Bool := fun i => if h : i ∈ S then decide (0 < c ⟨i, h⟩) else false
    obtain ⟨p, hp, he⟩ := h q
    obtain ⟨x, hs⟩ := mem_signs_all.mp hp
    have hpos (i : S) (hne : c i ≠ 0) : 0 < c i * f i x := by
      have hi : if 0 < c i then 0 < f i x else f i x < 0 := by
        simpa [he _ i.2, q, i.2] using hs i
      rcases lt_or_gt_of_ne hne with hi' | hi'
      · exact mul_pos_of_neg_of_neg hi' (by simpa [hi'.not_gt] using hi)
      · exact mul_pos hi' (by simpa [hi'] using hi)
    have hsum : 0 < ∑ i : S, c i * f i x := by
      refine sum_pos' (fun i _ => ?_) ⟨k, mem_univ _, hpos k hk⟩
      by_cases h0 : c i = 0
      · simp [h0]
      · exact (hpos i h0).le
    have hzero := LinearMap.congr_fun hc x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hzero
    exact hsum.ne' hzero
  simpa only [Fintype.card_coe, Subspace.dual_finrank_eq] using hi.fintype_card_le_finrank

omit [FiniteDimensional ℝ E] in
/-- Three extensions give all patterns on the union, using the symmetry `x ↦ -x`.
After this reversal if necessary, two of the three requested signs already agree
with the base pattern, and we can fill the remaining one freely along with `J`. -/
private theorem shatter_three {S J T : Finset I} {p : I → Bool} (hJ : J ⊆ S)
    (hT : T ⊆ Zone.extensions (signs f Set.univ) S p J) (ht : #T = 3) :
    Zone.Shatters (signs f Set.univ) (J ∪ T) := by
  have small (q : I → Bool) (hq : #{i ∈ T | q i ≠ p i} ≤ 1) :
      ∃ r ∈ signs f Set.univ, ∀ i ∈ J ∪ T, r i = q i := by
    obtain ⟨U, hu, hU, hu1⟩ := exists_subsuperset_card_eq (filter_subset _ _) hq
      (show 1 ≤ #T by omega)
    obtain ⟨a, rfl⟩ := card_eq_one.mp hu1
    have ha := Zone.mem_extensions.mp (hT (hU (mem_singleton_self a)))
    let w : I → Bool := fun i => if i ∈ J ∪ T then q i else p i
    have hw : ∀ i ∈ S \ insert a J, w i = p i := by
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      by_cases h : i ∈ J ∪ T
      · rw [show w i = q i from if_pos h]
        by_contra hne
        rcases mem_union.mp h with hiJ | hiT
        · exact hn (mem_insert_of_mem hiJ)
        · exact hn (mem_insert.mpr (.inl (mem_singleton.mp (hu (mem_filter.mpr ⟨hiT, hne⟩)))))
      · exact if_neg h
    obtain ⟨r, hr, he⟩ := ha.2.2 w hw
    refine ⟨r, hr, fun i hi => (he i ?_).trans (if_pos hi)⟩
    exact (mem_union.mp hi).elim (@hJ i) fun hiT => (Zone.mem_extensions.mp (hT hiT)).1
  intro q
  by_cases hq : #{i ∈ T | q i ≠ p i} ≤ 1
  · exact small q hq
  have hneg : #{i ∈ T | (!q i) ≠ p i} ≤ 1 := by
    have hc := card_filter_add_card_filter_not (s := T) (fun i => q i ≠ p i)
    have hd : #{i ∈ T | ¬ (q i ≠ p i)} ≤ 1 := by omega
    simpa only [Ne, Bool.not_eq, not_not] using hd
  obtain ⟨r, hr, he⟩ := small (fun i => !q i) hneg
  refine ⟨fun i => !r i, ?_, fun i hi => by simp [he i hi]⟩
  obtain ⟨x, hs⟩ := mem_signs_all.mp hr
  refine mem_signs_all.mpr ⟨-x, fun i => ?_⟩
  cases hri : r i <;> simpa [hri] using hs i

/-- The local two-extension bound for a central arrangement. In fact general
position is not needed for this part. -/
theorem geo_two (hd : finrank ℝ E = n + 1) (_hf : GP f) (X : Set E) :
    Zone.TwoExtensions n (signs f Set.univ) (signs f X) := by
  intro S p _ J hJ hc
  by_contra! h
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
  have hdj : Disjoint J T := disjoint_left.mpr fun _ hi hiT =>
    (Zone.mem_extensions.mp (hT hiT)).2.1 hi
  have hle := card_le_of_shattered (shatter_three hJ hT ht)
  rw [card_union_of_disjoint hdj, ht, hc, hd] at hle
  omega

end Extensions

variable {I E : Type} [AddCommGroup E] [Module ℝ E] {f g : I → Dual ℝ E}
    {x y u : E} {J : Finset I} {n : ℕ}

/- Oriented forms, interpolation and active constraints -/

/-- Orient all forms to make their positive sides agree with `p`. -/
private noncomputable def orient (f : I → Dual ℝ E) (p : I → Bool) (i : I) : Dual ℝ E :=
  if p i then f i else -f i

private theorem gp_orient (hf : GP f) (p : I → Bool) : GP (orient f p) := by
  intro S hS
  convert (hf S hS).units_smul (fun i : S => if p i then 1 else -1) using 1
  ext i
  cases hpi : p i <;> simp [orient, hpi]

private theorem sign_change (p q : I → Bool) :
    HasSign f q x ↔ ∀ i, if q i = p i then 0 < orient f p i x else orient f p i x < 0 := by
  unfold HasSign
  apply forall_congr'
  intro i
  cases hpi : p i <;> cases q i <;> simp [orient, hpi]

/-- On any independent set of forms the values may be prescribed arbitrarily. -/
private theorem eval_surjective (hg : GP g) (hJ : #J ≤ finrank ℝ E) :
    Function.Surjective (LinearMap.pi (fun i : J => g i)) := by
  have h : LinearIndependent ℝ (fun i : J => (g i : E → ℝ)) :=
    (hg J hJ).map' (LinearMap.ltoFun ℝ E ℝ ℝ) (LinearMap.ker_eq_bot.mpr
      (fun _ _ he => LinearMap.ext (congrFun he)))
  have hs := span_flip_eq_top_iff_linearIndependent.mpr h
  apply LinearMap.range_eq_top.mp
  change Submodule.span ℝ ((LinearMap.pi (fun i : J => g i)).range : Set (J → ℝ)) = ⊤ at hs
  rwa [Submodule.span_eq] at hs

private theorem prescribe (hg : GP g) (hJ : #J ≤ finrank ℝ E) (r : I → ℝ) :
    ∃ y : E, ∀ i ∈ J, g i y = r i := by
  obtain ⟨y, hy⟩ := eval_surjective hg hJ (fun i => r i)
  exact ⟨y, fun i hi => congrFun hy ⟨i, hi⟩⟩

variable [Fintype I]

private noncomputable def active (g : I → Dual ℝ E) (x : E) : Finset I :=
  {i | g i x = 0}

private theorem mem_active {i : I} : i ∈ active g x ↔ g i x = 0 := by
  simp [active]

/-- Points of a closed face, including possibly lower-dimensional faces. -/
private def OnFace (g : I → Dual ℝ E) (J : Finset I) (x : E) : Prop :=
  (∀ i, 0 ≤ g i x) ∧ J ⊆ active g x

private def Live (g : I → Dual ℝ E) (J : Finset I) : Prop :=
  ∃ x, OnFace g J x ∧ x ≠ 0

private theorem active_le [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1)
    (hg : GP g) (hx : x ≠ 0) : #(active g x) ≤ n := by
  by_contra! h
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show n + 1 ≤ #(active g x) from h)
  let L := LinearMap.pi (fun i : S => g i)
  have he : finrank ℝ E = finrank ℝ (S → ℝ) := by
    rw [finrank_pi, Fintype.card_coe, hs, hd]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
      (eval_surjective hg (by rw [hs, hd]))
  apply hx
  apply hinj
  rw [map_zero]
  exact funext fun i => mem_active.mp (hS i.2)

private theorem positive_of_inactive (hx : ∀ i, 0 ≤ g i x) {i : I}
    (hi : i ∉ active g x) : 0 < g i x :=
  lt_of_le_of_ne (hx i) fun he => hi (mem_active.mpr he.symm)

private theorem positive_on_ray (hm : n + 1 ≤ Fintype.card I) (hx : ∀ i, 0 ≤ g i x)
    (ha : #(active g x) = n) : ∃ i, 0 < g i x := by
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show #(active g x) < #(univ : Finset I) by rw [ha, card_univ]; exact hm)
  exact ⟨i, positive_of_inactive hx hi⟩

/-- We can perturb a point of the cone to prescribe values at its active forms:
a large multiple of the point itself ensures strict positivity elsewhere. -/
private theorem perturb (hg : GP g) (hx : ∀ i, 0 ≤ g i x)
    (ha : #(active g x) ≤ finrank ℝ E) (r : I → ℝ) :
    ∃ z, (∀ i ∈ active g x, g i z = r i) ∧ (∀ i, i ∉ active g x → 0 < g i z) := by
  obtain ⟨y, hy⟩ := prescribe hg ha r
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => -(g i y) / g i x)).bddAbove
  refine ⟨y + (b + 1) • x, ?_, ?_⟩
  · intro i hi
    simp [map_add, map_smul, hy i hi, mem_active.mp hi]
  · intro i hi
    have h : -(g i y) / g i x < b + 1 :=
      lt_of_le_of_lt (hb (Set.mem_range_self i)) (lt_add_one b)
    rw [map_add, map_smul, smul_eq_mul]
    exact neg_lt_iff_pos_add'.mp ((div_lt_iff₀ (positive_of_inactive hx hi)).mp h)

variable [DecidableEq I]

/-- Each ray with `n` active inequalities gives an incident `n`-cube. -/
private theorem cube_of_ray (hd : finrank ℝ E = n + 1) (hf : GP f) (p : I → Bool)
    (hx : ∀ i, 0 ≤ orient f p i x) (ha : #(active (orient f p) x) = n) :
    active (orient f p) x ∈ Zone.cubes (signs f Set.univ) univ p n := by
  refine Zone.mem_cubes.mpr ⟨subset_univ _, ha, Zone.cube_univ_iff.mpr ?_⟩
  intro q hq
  obtain ⟨z, hz, hz'⟩ := perturb (gp_orient hf p) hx (by omega)
    (fun i => if q i = p i then 1 else -1)
  refine mem_signs_all.mpr ⟨z, (sign_change p q).mpr (fun i => ?_)⟩
  by_cases hi : i ∈ active (orient f p) x
  · rw [hz i hi]
    split <;> norm_num
  · simpa [hq i hi] using hz' i hi

/- Finding extreme rays and projecting a face onto lower-dimensional faces. -/

/-- Slide `x` in direction `-y` up to the first new constraint, taking the least
ratio over precisely the forms which are positive on `y`. -/
private theorem hit_boundary (hx : OnFace g J x) (hy : J ⊆ active g y)
    (hp : ∃ i, 0 < g i y) :
    ∃ i, ∃ t : ℝ, 0 < g i y ∧ 0 ≤ t ∧ OnFace g (insert i J) (x - t • y) := by
  let B : Finset I := {i | 0 < g i y}
  obtain ⟨a, ha⟩ := hp
  obtain ⟨i, hi, hmin⟩ := exists_min_image B (fun i => g i x / g i y)
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hi' : 0 < g i y := (mem_filter.mp hi).2
  have ht := div_nonneg (hx.1 i) hi'.le
  refine ⟨i, g i x / g i y, hi', ht, ?_, insert_subset ?_ ?_⟩
  · intro j
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
    by_cases hj : 0 < g j y
    · exact (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hj)).trans (hx.1 j)
  · rw [mem_active, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi'.ne', sub_self]
  · intro j hj
    simp [mem_active, map_sub, map_smul, mem_active.mp (hx.2 hj), mem_active.mp (hy hj)]

omit [DecidableEq I] in
private theorem remains_nonzero {i : I} (hix : i ∉ active g x) (hiy : i ∈ active g y) (t : ℝ) :
    x - t • y ≠ 0 := by
  intro he
  apply hix
  rw [sub_eq_zero.mp he, mem_active, map_smul, mem_active.mp hiy, smul_zero]

/-- If fewer than `n` inequalities are active, we can move in the face to
increase their number. A second inactive coordinate is held fixed to stay away
from the origin. -/
private theorem more_active (hd : finrank ℝ E = n + 1) (hg : GP g)
    (hm : n + 1 ≤ Fintype.card I) (hx : OnFace g J x) (ha : #(active g x) < n) :
    ∃ z, OnFace g J z ∧ z ≠ 0 ∧ active g x ⊂ active g z := by
  have hc : 1 < #(univ \ active g x) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨i, hi, k, hk, hik⟩ := one_lt_card.mp hc
  have hs : #(insert i (insert k (active g x))) ≤ finrank ℝ E := by
    have := card_insert_le i (insert k (active g x))
    have := card_insert_le k (active g x)
    omega
  obtain ⟨y, hy⟩ := prescribe hg hs (fun j => if j = i then 1 else 0)
  have hz : active g x ⊆ active g y := by
    intro j hj
    have hji : j ≠ i := fun h => (mem_sdiff.mp hi).2 (h ▸ hj)
    exact mem_active.mpr ((hy j (mem_insert_of_mem (mem_insert_of_mem hj))).trans (if_neg hji))
  have hky : k ∈ active g y :=
    mem_active.mpr ((hy k (mem_insert_of_mem (mem_insert_self _ _))).trans (if_neg hik.symm))
  have hip : 0 < g i y := by simp [hy i (mem_insert_self _ _)]
  obtain ⟨j, t, hj, -, hb⟩ := hit_boundary (show OnFace g (active g x) x from ⟨hx.1, Subset.rfl⟩)
    hz ⟨i, hip⟩
  obtain ⟨hj', hsub⟩ := insert_subset_iff.mp hb.2
  refine ⟨x - t • y, ⟨hb.1, hx.2.trans hsub⟩, remains_nonzero (mem_sdiff.mp hk).2 hky t, ?_⟩
  exact (ssubset_iff_of_subset hsub).mpr ⟨j, hj', fun h => hj.ne' (mem_active.mp (hz h))⟩

/-- A nontrivial face has a ray cut out by exactly `n` of the forms. -/
private theorem extreme_exists [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1) (hg : GP g)
    (hm : n + 1 ≤ Fintype.card I) (hlive : Live g J) :
    ∃ u, OnFace g J u ∧ #(active g u) = n := by
  classical
  let A := (univ : Finset (Finset I)).filter fun K =>
    ∃ x, OnFace g J x ∧ x ≠ 0 ∧ active g x = K
  have hmem (x : E) (hx : OnFace g J x) (hne : x ≠ 0) : active g x ∈ A :=
    mem_filter.mpr ⟨mem_univ _, x, hx, hne, rfl⟩
  obtain ⟨x, hx, hne⟩ := hlive
  obtain ⟨K, hK, hmax⟩ := exists_max_image A card ⟨_, hmem x hx hne⟩
  obtain ⟨u, hu, hu0, rfl⟩ := (mem_filter.mp hK).2
  refine ⟨u, hu, le_antisymm (active_le hd hg hu0) ?_⟩
  by_contra! hlt
  obtain ⟨z, hz, hz0, hss⟩ := more_active hd hg hm hu hlt
  exact (card_lt_card hss).not_ge (hmax _ (hmem z hz hz0))

/-- For a one-dimensional face, the boundary hit by subtracting the chosen ray
can only be the origin. -/
private theorem on_ray [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1) (hg : GP g)
    (hm : n + 1 ≤ Fintype.card I) (hJ : #J = n)
    (hu : OnFace g J u) (ha : #(active g u) = n) (hx : OnFace g J x) :
    ∃ t : ℝ, 0 ≤ t ∧ t • u = x := by
  obtain ⟨i, t, hi, ht, hb⟩ := hit_boundary hx hu.2 (positive_on_ray hm hu.1 ha)
  refine ⟨t, ht, (sub_eq_zero.mp ?_).symm⟩
  by_contra h
  have hmax := (card_le_card hb.2).trans (active_le hd hg h)
  have hiJ : i ∉ J := fun h => hi.ne' (mem_active.mp (hu.2 h))
  rw [card_insert_of_notMem hiJ, hJ] at hmax
  omega

/-- In higher dimension, subtracting the chosen ray leaves a point of a live
facet not containing the ray. When the remainder is zero, use a perturbation
to find such a facet, since the origin alone doesn't certify liveness. -/
private theorem into_facet (hd : finrank ℝ E = n + 1) (hg : GP g)
    (hm : n + 1 ≤ Fintype.card I) (hJ : #J < n)
    (hu : OnFace g J u) (ha : #(active g u) = n) (hx : OnFace g J x) :
    ∃ i, 0 < g i u ∧ Live g (insert i J) ∧
      ∃ t : ℝ, 0 ≤ t ∧ OnFace g (insert i J) (x - t • u) := by
  have hp := positive_on_ray hm hu.1 ha
  obtain ⟨i, t, hi, ht, hb⟩ := hit_boundary hx hu.2 hp
  by_cases h : x - t • u = 0
  · obtain ⟨k, hk, hkJ⟩ := exists_mem_notMem_of_card_lt_card
      (show #J < #(active g u) by omega)
    obtain ⟨z, hz, hz'⟩ := perturb hg hu.1 (by omega) (fun a => if a ∈ J then 0 else 1)
    have hzJ : OnFace g J z := by
      constructor
      · intro a
        by_cases ha : a ∈ active g u
        · rw [hz a ha]
          split <;> norm_num
        · exact (hz' a ha).le
      · intro a ha
        exact mem_active.mpr ((hz a (hu.2 ha)).trans (if_pos ha))
    have hkz : k ∉ active g z := by simp [mem_active, hz k hk, hkJ]
    obtain ⟨j, b, hj, -, hjz⟩ := hit_boundary hzJ hu.2 hp
    refine ⟨j, hj, ⟨_, hjz, remains_nonzero hkz hk b⟩, t, ht, ?_⟩
    rw [h]
    exact ⟨fun i => by simp, fun i _ => mem_active.mpr (map_zero _)⟩
  · exact ⟨i, hi, ⟨_, hb, h⟩, t, ht, hb⟩

/- Counting flags and assembling the cones. -/

omit [Fintype I] in
/-- In the step from `J` to all the `insert i J`, an `n`-set `K` containing `J`
is charged at most `k` times, once for each member of `K \ J`. -/
private theorem flag_count {T : Finset (Finset I)} (hT : ∀ K ∈ T, #K = n)
    {A : Finset I} (hA : ∀ i ∈ A, i ∉ J) {k : ℕ} (hk : #J + k = n) :
    (∑ i ∈ A, #{K ∈ T | insert i J ⊆ K}) ≤ k * #{K ∈ T | J ⊆ K} := by
  calc
    _ = ∑ K ∈ T, #{i ∈ A | insert i J ⊆ K} := by
      simp_rw [card_filter]
      rw [sum_comm]
    _ ≤ ∑ K ∈ T, if J ⊆ K then k else 0 := by
      refine sum_le_sum fun K hK => ?_
      by_cases h : J ⊆ K
      · have hsub : {i ∈ A | insert i J ⊆ K} ⊆ K \ J := by
          intro i hi
          obtain ⟨hiA, hiK⟩ := mem_filter.mp hi
          exact mem_sdiff.mpr ⟨(insert_subset_iff.mp hiK).1, hA i hiA⟩
        rw [if_pos h]
        refine (card_le_card hsub).trans ?_
        rw [card_sdiff_of_subset h, hT K hK]
        omega
      · have he : {i ∈ A | insert i J ⊆ K} = (∅ : Finset I) :=
          filter_eq_empty_iff.mpr fun _ _ hi => h (insert_subset_iff.mp hi).2
        rw [if_neg h, he, card_empty]
    _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

private def RayList (g : I → Dual ℝ E) (n : ℕ) (J : Finset I) {k : ℕ} (v : Fin k → E) : Prop :=
  LinearIndependent ℝ v ∧ ∀ j, OnFace g J (v j) ∧ #(active g (v j)) = n

private def InCone {k : ℕ} (v : Fin k → E) (x : E) : Prop :=
  ∃ c : Fin k → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • v j = x

/-- The new ray is independent from the facet, as witnessed by `g i`. -/
private theorem cons_rays {i : I} {k : ℕ} {v : Fin k → E}
    (hu : OnFace g J u) (ha : #(active g u) = n) (hi : 0 < g i u)
    (hv : RayList g n (insert i J) v) : RayList g n J (Fin.cons u v) := by
  have hker : Submodule.span ℝ (Set.range v) ≤ (g i).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (mem_active.mp ((hv.2 j).1.2 (mem_insert_self _ _)))
  refine ⟨hv.1.finCons (fun h => hi.ne' (LinearMap.mem_ker.mp (hker h))), ?_⟩
  intro j
  cases j using Fin.cases with
  | zero => exact ⟨hu, ha⟩
  | succ j =>
    obtain ⟨⟨h₁, h₂⟩, hj⟩ := hv.2 j
    exact ⟨⟨h₁, (insert_subset_iff.mp h₂).2⟩, hj⟩

private theorem cons_in_cone {k : ℕ} {v : Fin k → E} {t : ℝ}
    (ht : 0 ≤ t) (hx : InCone v (x - t • u)) : InCone (Fin.cons u v) x := by
  obtain ⟨c, hc, he⟩ := hx
  refine ⟨Fin.cons t c, fun j => ?_, ?_⟩
  · cases j using Fin.cases with
    | zero => exact ht
    | succ j => exact hc j
  · rw [Fin.sum_univ_succ, add_comm]
    simp only [Fin.cons_zero, Fin.cons_succ, he, sub_add_cancel]

/-- Recursive cover of any nontrivial face. The family `T` consists of `n`-sets
and must include the active sets of all rays. Only members containing `J` are
charged to the cover of `J`, with a factor of `(n - #J)!`. -/
private theorem face_cover [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1) (hg : GP g)
    (hm : n + 1 ≤ Fintype.card I) (T : Finset (Finset I)) (hT : ∀ K ∈ T, #K = n)
    (hray : ∀ z, (∀ i, 0 ≤ g i z) → #(active g z) = n → active g z ∈ T)
    (k : ℕ) (hJ : #J + k = n) (hlive : Live g J) :
    ∃ C : Finset (Fin (k + 1) → E), #C ≤ k.factorial * #{K ∈ T | J ⊆ K} ∧
      (∀ v ∈ C, RayList g n J v) ∧ ∀ x, OnFace g J x → ∃ v ∈ C, InCone v x := by
  classical
  induction k generalizing J with
  | zero =>
    obtain ⟨u, hu, ha⟩ := extreme_exists hd hg hm hlive
    have hu0 : u ≠ 0 := by
      obtain ⟨i, hi⟩ := positive_on_ray hm hu.1 ha
      intro h
      exact hi.ne' (by rw [h, map_zero])
    refine ⟨{fun _ => u}, ?_, ?_, ?_⟩
    · rw [card_singleton, Nat.factorial_zero, one_mul]
      exact card_pos.mpr ⟨_, mem_filter.mpr ⟨hray u hu.1 ha, hu.2⟩⟩
    · intro v hv
      obtain rfl := mem_singleton.mp hv
      exact ⟨(linearIndependent_unique_iff (v := fun _ : Fin 1 => u)).mpr hu0,
        fun _ => ⟨hu, ha⟩⟩
    · intro x hx
      obtain ⟨t, ht, he⟩ := on_ray hd hg hm hJ hu ha hx
      exact ⟨_, mem_singleton_self _, fun _ => t, fun _ => ht, by rwa [Fin.sum_univ_one]⟩
  | succ k ih =>
    obtain ⟨u, hu, ha⟩ := extreme_exists hd hg hm hlive
    let A : Finset I := {i | 0 < g i u ∧ Live g (insert i J)}
    have hA (i : I) (hi : i ∈ A) : i ∉ J :=
      fun h => (mem_filter.mp hi).2.1.ne' (mem_active.mp (hu.2 h))
    have hfac (i : I) (hi : i ∈ A) := ih (J := insert i J)
      (by rw [card_insert_of_notMem (hA i hi)]; omega) (mem_filter.mp hi).2.2
    choose! D hD using hfac
    let prepend : (Fin (k + 1) → E) → Fin (k + 1 + 1) → E := fun v => Fin.cons u v
    let C := A.biUnion fun i => (D i).image prepend
    refine ⟨C, ?_, ?_, ?_⟩
    · calc
        #C ≤ ∑ i ∈ A, #((D i).image prepend) := card_biUnion_le
        _ ≤ ∑ i ∈ A, k.factorial * #{K ∈ T | insert i J ⊆ K} :=
          sum_le_sum fun i hi => card_image_le.trans (hD i hi).1
        _ = k.factorial * ∑ i ∈ A, #{K ∈ T | insert i J ⊆ K} := (mul_sum ..).symm
        _ ≤ k.factorial * ((k + 1) * #{K ∈ T | J ⊆ K}) :=
          Nat.mul_le_mul_left _ (flag_count hT hA hJ)
        _ = _ := by rw [Nat.factorial_succ]; ac_rfl
    · intro v hv
      obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact cons_rays hu ha (mem_filter.mp hi).2.1 ((hD i hi).2.1 w hw)
    · intro x hx
      obtain ⟨i, hi, hl, t, ht, hx'⟩ := into_facet hd hg hm (by omega) hu ha hx
      have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ _, hi, hl⟩
      obtain ⟨v, hv, hc⟩ := (hD i hiA).2.2 _ hx'
      exact ⟨prepend v, mem_biUnion.mpr ⟨i, hiA, mem_image_of_mem _ hv⟩, cons_in_cone ht hc⟩

/-- Cover a chamber by simplicial cones with rays on `n` sample hyperplanes.
The number of cones is controlled by the incident `n`-cubes of the full sign
family. No lower-dimensional pieces are discarded in this cover. -/
theorem cones [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1) (hf : GP f)
    (hm : n + 1 ≤ Fintype.card I) (p : I → Bool) :
    ∃ C : Finset (Fin (n + 1) → E),
      C.card ≤ (n + 1).factorial * (Zone.cubes (signs f Set.univ) univ p n).card ∧
      (∀ v ∈ C, LinearIndependent ℝ v ∧
        (∀ j i, if p i then 0 ≤ f i (v j) else f i (v j) ≤ 0) ∧
        (∀ j, n ≤ #{i | f i (v j) = 0})) ∧
      ∀ x, HasSign f p x → ∃ v ∈ C, ∃ c : Fin (n + 1) → ℝ,
        (∀ j, 0 ≤ c j) ∧ ∑ j, c j • v j = x := by
  let g := orient f p
  have hsign (x : E) (hx : HasSign f p x) : OnFace g ∅ x ∧ x ≠ 0 := by
    have hpos : ∀ i, 0 < g i x := by simpa [g] using (sign_change p p).mp hx
    refine ⟨⟨fun i => (hpos i).le, empty_subset _⟩, ?_⟩
    obtain ⟨i, -⟩ := card_pos.mp (show 0 < #(univ : Finset I) by rw [card_univ]; omega)
    intro h
    exact (hpos i).ne' (by rw [h, map_zero])
  by_cases hlive : Live g ∅
  · let T := Zone.cubes (signs f Set.univ) univ p n
    obtain ⟨C, hC, hlist, hcover⟩ := face_cover hd (gp_orient hf p) hm T
      (fun _ h => (Zone.mem_cubes.mp h).2.1) (fun _ hw ha => cube_of_ray hd hf p hw ha)
      n (by simp) hlive
    refine ⟨C, ?_, ?_, fun x hx => hcover x (hsign x hx).1⟩
    · exact hC.trans (Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ _)) (card_filter_le _ _))
    · intro v hv
      obtain ⟨hli, hr⟩ := hlist v hv
      refine ⟨hli, fun j i => ?_, fun j => ?_⟩
      · cases hi : p i <;> simpa [orient, hi] using (hr j).1.1 i
      · change n ≤ #(active f (v j))
        have he : active f (v j) = active (orient f p) (v j) := by
          ext i
          cases hi : p i <;> simp [mem_active, orient, hi]
        rw [he, (hr j).2]
  · refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
    exact (hlive ⟨x, hsign x hx⟩).elim

end Erdos1083.Cut
