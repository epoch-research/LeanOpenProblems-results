import Submission.HN.PairCut
import Submission.HN.WindingLift

/-!
# The weighted support map and the single-edge circle tests

The third order statistic is the minimum of the maxima over the distinct triples.
The normalized positive weights lie in the geometric label graph, not in a graph
of informal label words. A character for an oriented edge uses the coordinate of
its terminal vertex on that edge and is zero on every other edge.
-/

open Set Metric Topology HN.PairCut HN.Rim
open scoped unitInterval BigOperators

namespace HN.Winding

noncomputable section

abbrev DistinctTriple := {t : Label × Label × Label //
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

private theorem triple_nonempty : (Finset.univ : Finset DistinctTriple).Nonempty :=
  ⟨⟨(0, 1, 2), by decide⟩, Finset.mem_univ _⟩

/-- The locus of at least three supports, including the higher-order points. -/
def tripleSet (P : Paint) : Set ℂ := ⋃ t : DistinctTriple, P.F t.val.1 ∩ P.F t.val.2.1 ∩ P.F t.val.2.2

theorem mem_tripleSet {P : Paint} {x : ℂ} : x ∈ tripleSet P ↔
    ∃ i j k : Label, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ P.F i ∧ x ∈ P.F j ∧ x ∈ P.F k := by
  simp only [tripleSet, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨t, ⟨hi, hj⟩, hk⟩
    exact ⟨t.val.1, t.val.2.1, t.val.2.2, t.2.1, t.2.2.1, t.2.2.2, hi, hj, hk⟩
  · rintro ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩
    exact ⟨⟨(i,j,k), hij,hik,hjk⟩, ⟨hi,hj⟩, hk⟩

theorem isClosed_tripleSet (P : Paint) : IsClosed (tripleSet P) :=
  isClosed_iUnion_of_finite fun _ ↦ ((P.isClosed_F _).inter (P.isClosed_F _)).inter (P.isClosed_F _)

theorem isTotallyDisconnected_tripleSet (P : Paint) : IsTotallyDisconnected (tripleSet P) :=
  HN.Planar.isTotallyDisconnected_iUnion_finite
    (fun _ ↦ ((P.isClosed_F _).inter (P.isClosed_F _)).inter (P.isClosed_F _))
    (fun t ↦ P.isTotallyDisconnected_inter_three t.2.1 t.2.2.1 t.2.2.2)

/-- Clipped distance, with the empty support assigned distance one (not the
convention `Metric.infDist x ∅ = 0`). -/
def supportDist (P : Paint) (i : Label) (x : ℂ) : ℝ := by
  classical
  exact if (P.F i).Nonempty then min 1 (infDist x (P.F i)) else 1

@[fun_prop] theorem continuous_supportDist (P : Paint) (i : Label) : Continuous (supportDist P i) := by
  change Continuous (fun x ↦ supportDist P i x)
  by_cases h : (P.F i).Nonempty
  · simpa only [supportDist, if_pos h] using (continuous_const (y := (1 : ℝ))).min
      (continuous_infDist_pt (s := P.F i))
  · simpa only [supportDist, if_neg h] using (continuous_const : Continuous (fun _ : ℂ ↦ (1 : ℝ)))

theorem supportDist_nonneg (P : Paint) (i : Label) (x : ℂ) : 0 ≤ supportDist P i x := by
  unfold supportDist
  split
  · exact le_min zero_le_one infDist_nonneg
  · exact zero_le_one

@[simp] theorem supportDist_eq_zero {P : Paint} {i : Label} {x : ℂ} :
    supportDist P i x = 0 ↔ x ∈ P.F i := by
  classical
  by_cases h : (P.F i).Nonempty
  · rw [supportDist, if_pos h, (P.isClosed_F i).mem_iff_infDist_zero h]
    by_cases hle : infDist x (P.F i) ≤ 1
    · rw [min_eq_right hle]
    · rw [min_eq_left (le_of_lt (not_le.mp hle))]
      exact iff_of_false one_ne_zero (fun hz ↦ hle (hz ▸ zero_le_one))
  · simp only [supportDist, if_neg h, one_ne_zero, false_iff]
    exact fun hx ↦ h ⟨x,hx⟩

theorem supportDist_pos {P : Paint} {i : Label} {x : ℂ} (h : x ∉ P.F i) : 0 < supportDist P i x :=
  lt_of_le_of_ne (supportDist_nonneg P i x) (Ne.symm (mt supportDist_eq_zero.mp h))

theorem mem_thickening_of_supportDist_lt {P : Paint} {i : Label} {x : ℂ} {η : ℝ}
    (hη : η ≤ 1) (h : supportDist P i x < η) : x ∈ thickening η (P.F i) := by
  unfold supportDist at h
  split at h
  · rename_i hi
    exact (mem_thickening_iff_infDist_lt hi).2 ((min_lt_iff.mp h).resolve_left (not_lt_of_ge hη))
  · exact (not_lt_of_ge hη h).elim

/-- Min of the triple maxima: the third-smallest clipped distance. -/
def thirdDist (P : Paint) (x : ℂ) : ℝ :=
  Finset.univ.inf' triple_nonempty fun t ↦ max (supportDist P t.val.1 x)
    (max (supportDist P t.val.2.1 x) (supportDist P t.val.2.2 x))

@[fun_prop] theorem continuous_thirdDist (P : Paint) : Continuous (thirdDist P) :=
  Continuous.finset_inf'_apply _ fun _ _ ↦
    (continuous_supportDist _ _).max ((continuous_supportDist _ _).max (continuous_supportDist _ _))

theorem thirdDist_le (P : Paint) (x : ℂ) {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    thirdDist P x ≤ max (supportDist P i x) (max (supportDist P j x) (supportDist P k x)) :=
  Finset.inf'_le (fun t : DistinctTriple ↦ max (supportDist P t.val.1 x)
    (max (supportDist P t.val.2.1 x) (supportDist P t.val.2.2 x)))
    (Finset.mem_univ (⟨(i,j,k),hij,hik,hjk⟩ : DistinctTriple))

theorem thirdDist_pos {P : Paint} {x : ℂ} (h : x ∉ tripleSet P) : 0 < thirdDist P x := by
  rw [thirdDist, Finset.lt_inf'_iff]
  intro t _
  simp only [lt_max_iff]
  by_contra! h'
  have hz (i : Label) (hi : supportDist P i x ≤ 0) : x ∈ P.F i :=
    supportDist_eq_zero.1 (hi.antisymm (supportDist_nonneg _ _ _))
  exact h (mem_tripleSet.2 ⟨_, _, _, t.2.1, t.2.2.1, t.2.2.2,
    hz _ h'.1, hz _ h'.2.1, hz _ h'.2.2⟩)

def weight (P : Paint) (η : ℝ) (x : ℂ) (i : Label) : ℝ :=
  max 0 (min η (thirdDist P x) - supportDist P i x)

@[fun_prop] theorem continuous_weight (P : Paint) (i : Label) :
    Continuous fun z : ℝ × ℂ ↦ weight P z.1 z.2 i := by
  unfold weight
  fun_prop

private theorem weight_nonneg (P : Paint) (η : ℝ) (x : ℂ) (i : Label) : 0 ≤ weight P η x i :=
  le_max_left _ _

private theorem weight_pos {P : Paint} {η : ℝ} {x : ℂ} {i : Label} :
    0 < weight P η x i ↔ supportDist P i x < min η (thirdDist P x) := by
  simp [weight]

private theorem sum_weight_pos {P : Paint} {η : ℝ} (hη : 0 < η) {x : ℂ} (hx : x ∉ tripleSet P) :
    0 < ∑ i, weight P η x i := by
  obtain ⟨i, hi⟩ := P.cover x
  have hwi : 0 < weight P η x i := weight_pos.2 (by
    rw [supportDist_eq_zero.2 hi]
    exact lt_min hη (thirdDist_pos hx))
  exact hwi.trans_le (Finset.single_le_sum (fun j _ ↦ weight_nonneg P η x j) (Finset.mem_univ _))

def coordinates (P : Paint) (η : ℝ) (x : ℂ) (i : Label) : ℝ :=
  weight P η x i / ∑ j, weight P η x j

private theorem coordinates_pos {P : Paint} {η : ℝ} (hη : 0 < η) {x : ℂ} (hx : x ∉ tripleSet P)
    {i : Label} : 0 < coordinates P η x i ↔ supportDist P i x < min η (thirdDist P x) := by
  rw [coordinates, div_pos_iff_of_pos_right (sum_weight_pos hη hx), weight_pos]

private theorem no_three_coordinates {P : Paint} {η : ℝ} (hη : 0 < η) {x : ℂ}
    (hx : x ∉ tripleSet P) {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < coordinates P η x i) (hj : 0 < coordinates P η x j) (hk : 0 < coordinates P η x k) : False := by
  have h := thirdDist_le P x hij hik hjk
  have h' (i : Label) (hwi : 0 < coordinates P η x i) : supportDist P i x < thirdDist P x :=
    ((coordinates_pos hη hx).1 hwi).trans_le (min_le_right _ _)
  exact not_lt_of_ge h (max_lt (h' i hi) (max_lt (h' j hj) (h' k hk)))

theorem coordinates_mem_skeleton {P : Paint} {η : ℝ} (hη : 0 < η) {x : ℂ} (hx : x ∉ tripleSet P) :
    coordinates P η x ∈ globalSkeleton := by
  apply (mem_skeleton_iff (⊤ : SimpleGraph Label) _).2
  refine ⟨⟨fun i ↦ div_nonneg (weight_nonneg _ _ _ _) (sum_weight_pos hη hx).le, ?_⟩, ?_,
    fun a b hab _ _ ↦ hab⟩
  · rw [show (∑ i, coordinates P η x i) = (∑ i, weight P η x i) / (∑ i, weight P η x i) from
      (Finset.sum_div ..).symm, div_self (sum_weight_pos hη hx).ne']
  · by_contra! hc
    obtain ⟨s, hs, hs'⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hs'
    exact no_three_coordinates hη hx hij hik hjk
      ((mem_positiveSupport ..).1 (hs (by simp)))
      ((mem_positiveSupport ..).1 (hs (by simp)))
      ((mem_positiveSupport ..).1 (hs (by simp)))

/-- The continuously parameterized weighted support graph map. -/
def supportFamily (P : Paint) : C({η : ℝ // 0 < η} × ↥((tripleSet P)ᶜ), globalSkeleton) where
  toFun z := ⟨coordinates P z.1 z.2, coordinates_mem_skeleton z.1.2 z.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    let E : {η : ℝ // 0 < η} × ↥((tripleSet P)ᶜ) → ℝ × ℂ := fun z ↦ (z.1, z.2)
    have hE : Continuous E := by fun_prop
    exact ((continuous_weight P i).comp hE).div
      (continuous_finsetSum _ fun j _ ↦ (continuous_weight P j).comp hE)
      (fun z ↦ (sum_weight_pos z.1.2 z.2.2).ne')

def supportMap (P : Paint) (η : ℝ) (hη : 0 < η) : C(↥((tripleSet P)ᶜ), globalSkeleton) :=
  (supportFamily P).comp ((ContinuousMap.const _ ⟨η, hη⟩).prodMk (ContinuousMap.id _))

theorem supportMap_homotopic (P : Paint) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (supportMap P η hη).Homotopic (supportMap P δ hδ) := by
  let tmap : I → {s : ℝ // 0 < s} := fun t ↦ ⟨AffineMap.lineMap η δ (t : ℝ),
    (convex_Ioi (0 : ℝ)).segment_subset hη hδ (lineMap_mem_segment ℝ η δ t.2)⟩
  have ht : Continuous tmap := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨⟨fun z ↦ supportFamily P (tmap z.1, z.2),
    (supportFamily P).continuous.comp ((ht.comp continuous_fst).prodMk continuous_snd)⟩, ?_, ?_⟩⟩
  · intro x
    have he : tmap 0 = ⟨η, hη⟩ := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    change supportFamily P (tmap 0,x) = supportFamily P (⟨η,hη⟩, x)
    rw [he]
  · intro x
    have he : tmap 1 = ⟨δ, hδ⟩ := Subtype.ext (AffineMap.lineMap_apply_one _ _)
    change supportFamily P (tmap 1,x) = supportFamily P (⟨δ,hδ⟩, x)
    rw [he]

theorem supportMap_dist_lt {P : Paint} {η : ℝ} (hη : 0 < η) {x : ↥((tripleSet P)ᶜ)} {i : Label}
    (hi : 0 < (supportMap P η hη x).val i) : supportDist P i x < η :=
  ((coordinates_pos hη x.2).1 hi).trans_le (min_le_left _ _)

theorem supportMap_near {P : Paint} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {x : ↥((tripleSet P)ᶜ)} {i : Label}
    (hi : 0 < (supportMap P η hη x).val i) : (x : ℂ) ∈ thickening η (P.F i) :=
  mem_thickening_of_supportDist_lt hη' (supportMap_dist_lt hη hi)

/-- A finite set of continuous clearance tests on a compact contour has a single
strictly positive common threshold. The compact set need not miss all the cuts in
an open neighborhood. -/
theorem exists_small_threshold {ι : Type*} [Finite ι] {K : Set ℂ} (hK : IsCompact K)
    (d : ι → ℂ → ℝ) (hc : ∀ i, Continuous (d i)) (hp : ∀ i, ∀ x ∈ K, 0 < d i x) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ i, ∀ x ∈ K, η ≤ d i x := by
  classical
  by_cases h : K.Nonempty
  · choose x hx hmin using fun i ↦ hK.exists_isMinOn h (hc i).continuousOn
    let D : Option ι → ℝ := fun i ↦ i.elim 1 (fun i ↦ d i (x i))
    let : Fintype (Option ι) := Fintype.ofFinite _
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
    exact ⟨D j, by cases j with | none => exact zero_lt_one | some j => exact hp j _ (hx j),
      hj none (Finset.mem_univ _), fun i y hy ↦ (hj (some i) (Finset.mem_univ _)).trans (hmin i hy)⟩
  · exact ⟨1, zero_lt_one, le_rfl, fun _ y hy ↦ (h ⟨y,hy⟩).elim⟩

abbrev TestIndex (J : Set Label) (B : Set (Label × Label)) := ↥(Jᶜ) ⊕ ↥B

/-- Distances controlling a finite list of absent labels and absent pairs. -/
def clearanceTest (P : Paint) {J : Set Label} {B : Set (Label × Label)} : TestIndex J B → ℂ → ℝ :=
  Sum.elim (fun i ↦ supportDist P i.val)
    (fun ij x ↦ max (supportDist P ij.val.1 x) (supportDist P ij.val.2 x))

theorem continuous_clearanceTest (P : Paint) {J : Set Label} {B : Set (Label × Label)}
    (i : TestIndex J B) : Continuous (clearanceTest P i) := by
  cases i with
  | inl i => exact continuous_supportDist ..
  | inr i => exact (continuous_supportDist ..).max (continuous_supportDist ..)

theorem clearanceTest_pos (P : Paint) {J : Set Label} {B : Set (Label × Label)} {x : ℂ}
    (hJ : ∀ i ∉ J, x ∉ P.F i) (hB : ∀ ij ∈ B, x ∉ P.F ij.1 ∩ P.F ij.2)
    (i : TestIndex J B) : 0 < clearanceTest P i x := by
  cases i with
  | inl i => exact supportDist_pos (hJ i.val i.2)
  | inr i =>
    change 0 < max (supportDist P i.val.1 x) (supportDist P i.val.2 x)
    by_contra! h
    exact (hB i.val i.2) ⟨supportDist_eq_zero.1 ((le_max_left ..).trans h |>.antisymm
      (supportDist_nonneg ..)), supportDist_eq_zero.1 ((le_max_right ..).trans h |>.antisymm
      (supportDist_nonneg ..))⟩

/-- Uniform ceiling and pair-omission tests for all sufficiently small positive parameters. -/
theorem exists_supportMap_tests (P : Paint) {K : Set ℂ} (hK : IsCompact K)
    (J : Set Label) (B : Set (Label × Label))
    (hJ : ∀ i ∉ J, ∀ x ∈ K, x ∉ P.F i)
    (hB : ∀ ij ∈ B, ∀ x ∈ K, x ∉ P.F ij.1 ∩ P.F ij.2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ ε →
      ∀ x : ↥((tripleSet P)ᶜ), (x : ℂ) ∈ K →
        (∀ i, 0 < (supportMap P η hη x).val i → i ∈ J) ∧
        (∀ i j, (i,j) ∈ B → ¬ (0 < (supportMap P η hη x).val i ∧ 0 < (supportMap P η hη x).val j)) := by
  obtain ⟨ε,hε,hε',he⟩ := exists_small_threshold hK (clearanceTest P (J := J) (B := B))
    (continuous_clearanceTest P) (fun i x hx ↦ clearanceTest_pos P (fun j hj ↦ hJ j hj x hx)
      (fun ij hij ↦ hB ij hij x hx) i)
  refine ⟨ε, hε, hε', fun η hη hle x hx ↦ ⟨?_,?_⟩⟩
  · intro i hi
    by_contra h
    exact not_lt_of_ge (hle.trans (he (Sum.inl ⟨i,h⟩) x hx)) (supportMap_dist_lt hη hi)
  · rintro i j hij ⟨hi,hj⟩
    exact not_lt_of_ge (hle.trans (he (Sum.inr ⟨(i,j),hij⟩) x hx))
      (max_lt (supportMap_dist_lt hη hi) (supportMap_dist_lt hη hj))

section Edge

variable {V : Type*} [Fintype V]

abbrev FullSkeleton (V : Type*) [Fintype V] := skeleton (⊤ : SimpleGraph V)

theorem coord_nonneg (w : FullSkeleton V) (a : V) : 0 ≤ w.val a := w.2.1.1 a

theorem coord_sum (w : FullSkeleton V) : (∑ i, w.val i) = 1 := w.2.1.2

private theorem sum_pair_eq_one {w : FullSkeleton V} {a b : V} (hab : a ≠ b)
    (ho : ∀ v, v ≠ a → v ≠ b → w.val v = 0) : w.val a + w.val b = 1 := by
  classical
  have h := Finset.sum_subset (f := w.val) (s₁ := {a,b}) (Finset.subset_univ _) (by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact ho i hi.1 hi.2)
  simpa [hab, coord_sum] using h

theorem coord_pair_sum_of_pos (w : FullSkeleton V) {a b : V} (hab : a ≠ b)
    (ha : 0 < w.val a) (hb : 0 < w.val b) : w.val a + w.val b = 1 := by
  classical
  apply sum_pair_eq_one hab
  intro c hca hcb
  by_contra hz
  have hc := lt_of_le_of_ne (coord_nonneg w c) (Ne.symm hz)
  have hcard := (mem_skeleton_iff (⊤ : SimpleGraph V) w.val).1 w.2 |>.2.1
  have hsub : ({c,a,b} : Finset V) ⊆ positiveSupport w.val := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_positiveSupport]
    exact ⟨hc,ha,hb⟩
  have h := (Finset.card_le_card hsub).trans hcard
  simp [hca,hcb,hab] at h

/-- The oriented edge character. A loop traversing `a → b` once and returning
on the other edges has one positive turn. -/
def edgeCharacter (a b : V) (hab : a ≠ b) : C(FullSkeleton V, Torus) where
  toFun w := if w.val a + w.val b = 1 then quotient (w.val b) else 0
  continuous_toFun := by
    classical
    let E : Set (FullSkeleton V) := {w | w.val a + w.val b = 1}
    let f (i : V) : FullSkeleton V → ℝ := fun w ↦ w.val i
    have hc (i : V) : Continuous (f i) := (continuous_apply i).comp continuous_subtype_val
    have hE : IsClosed E := isClosed_eq ((hc a).add (hc b)) continuous_const
    change Continuous (E.piecewise (fun w ↦ quotient (f b w)) (fun _ ↦ 0))
    refine continuous_piecewise (fun w hw ↦ ?_) (quotient.continuous.comp (hc b)).continuousOn
      continuous_const.continuousOn
    have hm : w.val a + w.val b = 1 := (hE.frontier_subset) hw
    by_cases hp : 0 < f b w
    · by_cases hq : 0 < f a w
      · exfalso
        have hint : w ∈ interior E := mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
          (((isOpen_lt continuous_const (hc a)).inter (isOpen_lt continuous_const (hc b))).mem_nhds
            (show w ∈ {u | 0 < f a u} ∩ {u | 0 < f b u} from ⟨hq,hp⟩))
          (fun u hu ↦ coord_pair_sum_of_pos u hab hu.1 hu.2))
        exact hw.2 hint
      · have hz : f a w = 0 := (not_lt.mp hq).antisymm (coord_nonneg w a)
        have ho : f b w = 1 := by simpa [f, hz] using hm
        rw [ho, quotient_apply, AddCircle.coe_period]
    · rw [(not_lt.mp hp).antisymm (coord_nonneg w b), quotient_apply, AddCircle.coe_zero]

theorem edgeCharacter_of_sum {a b : V} (hab : a ≠ b) {w : FullSkeleton V}
    (h : w.val a + w.val b = 1) : edgeCharacter a b hab w = quotient (w.val b) := if_pos h

theorem edgeCharacter_of_omits {a b : V} (hab : a ≠ b) {w : FullSkeleton V}
    (h : ¬ (0 < w.val a ∧ 0 < w.val b)) : edgeCharacter a b hab w = 0 := by
  change (if w.val a + w.val b = 1 then quotient (w.val b) else 0) = 0
  split_ifs with he
  · by_cases hp : 0 < w.val b
    · have hz : w.val a = 0 := (not_lt.mp (fun ha ↦ h ⟨ha,hp⟩)).antisymm (coord_nonneg w a)
      simpa [hz, quotient_apply, AddCircle.coe_period] using congrArg quotient (by simpa [hz] using he : w.val b = 1)
    · rw [(not_lt.mp hp).antisymm (coord_nonneg w b), quotient_apply, AddCircle.coe_zero]
  · rfl

end Edge

end
end HN.Winding
