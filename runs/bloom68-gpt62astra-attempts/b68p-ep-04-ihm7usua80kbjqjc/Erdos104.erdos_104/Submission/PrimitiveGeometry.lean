import FormalConjecturesUtil
import Submission.PairGeometry

/-!
# Primitive four-step paths through selected planar unit stars

Orient the four steps of `x → c → p → d → y` in the direction of traversal.
A zero sum of three unit vectors forces the sum of *any two* of them to have
norm one. For a given unit vector there are at most two such directions (the
unsigned angle is 120°), and just one antipode. We use circle intersections
rather than choosing an orientation or a system of signed angles in the plane.

`StarsAt.card_not_admits_le` bounds failed ordered center pairs by `13d` at a
middle point of marked degree `d`. The optional `card_not_admitsAvoiding_le`
also excludes a finite list of exact endpoint lengths. `SelectedStars.sq_le_sum_between`
sums the local lower bounds to count actual primitive paths by their endpoints;
there is no upper bound here on the number of representations of a displacement.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.PrimitiveGeometry

noncomputable section

/-- Exclude every nonempty proper zero subsum, not just consecutive cancellations.
The indices are step *positions*, so repeated directions are handled with multiplicity. -/
def PrimitiveFour (a b s t : ℝ²) : Prop :=
  ∀ I : Finset (Fin 4), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, ![a, b, s, t] i ≠ 0

/-- Steps of `x → c → p → d → y` with their actual traversal signs. -/
abbrev PrimitivePath (x c p d y : ℝ²) : Prop :=
  PrimitiveFour (c - x) (p - c) (d - p) (y - d)

/-- A pair of steps cancels, or their sum could be the negative of a unit third step. -/
def Exceptional (u v : ℝ²) : Prop := u + v = 0 ∨ ‖u + v‖ = 1

/-- The norm-one exception is exactly the (unsigned) 120° angle between unit steps. -/
theorem norm_add_eq_one_iff_angle {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v‖ = 1 ↔ InnerProductGeometry.angle u v = 2 * Real.pi / 3 := by
  have hsq := norm_add_sq_real u v
  rw [hu, hv] at hsq
  have hcos := InnerProductGeometry.cos_angle u v
  rw [hu, hv, one_mul, div_one] at hcos
  have h120 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  constructor
  · intro h
    apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg .., InnerProductGeometry.angle_le_pi ..⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [hcos, h120]
    rw [h] at hsq
    linarith
  · intro h
    rw [h, h120] at hcos
    nlinarith [norm_nonneg (u + v)]

/-- In the entire plane there are at most three exceptional *unit* directions for `u`:
`-u` and the intersection of the unit circles about `0` and `-u`. -/
theorem exceptionalDirections_encard_le_three {u : ℝ²} (hu : u ≠ 0) :
    {v : ℝ² | ‖v‖ = 1 ∧ Exceptional u v}.encard ≤ 3 := by
  let a : Sphere ℝ² := ⟨0, 1⟩
  let b : Sphere ℝ² := ⟨-u, 1⟩
  have hab : a ≠ b := fun e ↦ (neg_ne_zero.mpr hu) (congrArg Sphere.center e).symm
  have hsub : {v : ℝ² | ‖v‖ = 1 ∧ Exceptional u v} ⊆ insert (-u) ((a : Set ℝ²) ∩ b) := by
    rintro v ⟨hv, he | he⟩
    · exact Or.inl (eq_neg_of_add_eq_zero_right he)
    · refine Or.inr ⟨?_, ?_⟩
      · change dist v 0 = 1
        simpa only [dist_zero_right] using hv
      · change dist v (-u) = 1
        rwa [dist_eq_norm, sub_neg_eq_add, add_comm]
  exact (Set.encard_mono hsub).trans <| (Set.encard_insert_le ..).trans
    (add_le_add_left (sphere_inter_encard_le_two hab) 1)

open Classical in
/-- Translating directions to centers `d` on the unit circle about `p` preserves the bound. -/
theorem card_exceptional_centers_le_three (D : Finset ℝ²) (p : ℝ²) {u : ℝ²} (hu : u ≠ 0)
    (hD : ∀ d ∈ D, dist d p = 1) : (D.filter fun d ↦ Exceptional u (d - p)).card ≤ 3 := by
  let E := D.filter fun d ↦ Exceptional u (d - p)
  have h := Set.encard_le_encard_of_injOn (s := (E : Set ℝ²)) (t := {v | ‖v‖ = 1 ∧ Exceptional u v})
    (f := fun d ↦ d - p) (fun d hd ↦ ⟨(dist_eq_norm ..).symm.trans (hD d (Finset.mem_filter.mp hd).1),
      (Finset.mem_filter.mp hd).2⟩) (fun _ _ _ _ e ↦ sub_left_inj.mp e)
  exact ENat.natCast_le_natCast.mp ((Set.encard_coe_eq_coe_finsetCard E).symm.le.trans
    (h.trans (exceptionalDirections_encard_le_three hu)))

private theorem primitiveFour_of_sums {a b s t : ℝ²}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hab : a + b ≠ 0) (has' : a + s ≠ 0) (hat : a + t ≠ 0)
    (hbs : b + s ≠ 0) (hbt : b + t ≠ 0) (hst : s + t ≠ 0)
    (habs : a + b + s ≠ 0) (habt : a + b + t ≠ 0) (hast : a + s + t ≠ 0)
    (hbst : b + s + t ≠ 0) : PrimitiveFour a b s t := by
  intro I hn hp
  have cases' : I = {0} ∨ I = {1} ∨ I = {2} ∨ I = {3} ∨ I = {0,1} ∨ I = {0,2} ∨
      I = {0,3} ∨ I = {1,2} ∨ I = {1,3} ∨ I = {2,3} ∨ I = {0,1,2} ∨ I = {0,1,3} ∨
      I = {0,2,3} ∨ I = {1,2,3} := by revert hp hn I; decide
  rcases cases' with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp [← add_assoc, *]

private theorem add_unit_ne_zero {u v : ℝ²} (hu : ‖u‖ ≠ 1) (hv : ‖v‖ = 1) : u + v ≠ 0 :=
  fun e ↦ hu (by rw [eq_neg_of_add_eq_zero_left e, norm_neg, hv])

private theorem ne_zero_of_unit {u : ℝ²} (h : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)

/-- Every triple contains the opposite-position pair `(a,s)` or `(b,t)`. Testing
these two pairs for exceptions therefore deals with *all four* possible zero triples. -/
theorem primitiveFour_of_not_exceptional {a b s t : ℝ²}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (has' : ¬Exceptional a s) (hbt : ¬Exceptional b t)
    (hab : a + b ≠ 0) (hbs : b + s ≠ 0) (hst : s + t ≠ 0) (hat : a + t ≠ 0) :
    PrimitiveFour a b s t := by
  obtain ⟨has₀, has₁⟩ := not_or.mp has'
  obtain ⟨hbt₀, hbt₁⟩ := not_or.mp hbt
  apply primitiveFour_of_sums (ne_zero_of_unit ha) (ne_zero_of_unit hb) (ne_zero_of_unit hs)
    (ne_zero_of_unit ht) hab has₀ hat hbs hbt₀ hst
  · simpa only [add_assoc, add_left_comm, add_comm] using add_unit_ne_zero has₁ hb
  · simpa only [add_assoc, add_left_comm, add_comm] using add_unit_ne_zero hbt₁ ha
  · exact add_unit_ne_zero has₁ ht
  · simpa only [add_assoc, add_left_comm, add_comm] using add_unit_ne_zero hbt₁ hs

/-- Local input at one middle point. `D` is a finset of distinct center positions;
`W c` is the *selected* set of three witnesses, not necessarily all neighbors. -/
structure StarsAt (p : ℝ²) (D : Finset ℝ²) (W : ℝ² → Finset ℝ²) : Prop where
  middle : ∀ c ∈ D, p ∈ W c
  card_three : ∀ c ∈ D, (W c).card = 3
  unit : ∀ c ∈ D, ∀ x ∈ W c, dist x c = 1

/-- One of the left outer steps is exceptional against the right middle step. -/
def OneSidedBad (W : ℝ² → Finset ℝ²) (p c d : ℝ²) : Prop :=
  ∃ x ∈ W c, x ≠ p ∧ Exceptional (c - x) (d - p)

open Classical in
/-- Count ordered center pairs satisfying a binary predicate. -/
def centerPairs (D : Finset ℝ²) (R : ℝ² → ℝ² → Prop) : Finset (ℝ² × ℝ²) :=
  (D ×ˢ D).filter fun z ↦ R z.1 z.2

@[simp] theorem mem_centerPairs {D : Finset ℝ²} {R : ℝ² → ℝ² → Prop} {z : ℝ² × ℝ²} :
    z ∈ centerPairs D R ↔ z.1 ∈ D ∧ z.2 ∈ D ∧ R z.1 z.2 := by simp [centerPairs, and_assoc]

open Classical in
/-- Per fixed *left* star at most `2 * 3 = 6` right centers can be left-bad. -/
theorem StarsAt.card_oneSidedBad_le {p D W} (A : StarsAt p D W) {c} (hc : c ∈ D) :
    (D.filter (OneSidedBad W p c)).card ≤ 6 := by
  let X := (W c).erase p
  let E (x : ℝ²) := D.filter fun d ↦ Exceptional (c - x) (d - p)
  have hsub : D.filter (OneSidedBad W p c) ⊆ X.biUnion E := by
    intro d hd
    obtain ⟨hdD, x, hx, hxp, he⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hxp, hx⟩, Finset.mem_filter.mpr ⟨hdD, he⟩⟩
  calc
    _ ≤ (X.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, (E x).card := Finset.card_biUnion_le
    _ ≤ X.card * 3 := X.sum_le_card_nsmul _ 3 fun x hx ↦
      card_exceptional_centers_le_three D p (sub_ne_zero.mpr (by
        have hu := A.unit c hc x (Finset.mem_erase.mp hx).2
        rintro rfl; simp at hu)) (fun d hd ↦ (dist_comm ..).trans (A.unit d hd p (A.middle d hd)))
    _ = 6 := by rw [Finset.card_erase_of_mem (A.middle c hc), A.card_three c hc]

open Classical in
private theorem card_centerPairs_le {D : Finset ℝ²} {R : ℝ² → ℝ² → Prop} {k : ℕ}
    (h : ∀ c ∈ D, (D.filter (R c)).card ≤ k) : (centerPairs D R).card ≤ D.card * k := calc
  _ = ∑ c ∈ D, (D.filter (R c)).card := by
    simpa using Finset.sum_finset_product (f := fun _ ↦ (1 : ℕ)) (centerPairs D R) D
      (fun c ↦ D.filter (R c)) (fun z ↦ by simp [centerPairs, and_assoc])
  _ ≤ _ := D.sum_le_card_nsmul _ _ h

/-- The diagonal and the two directions of the one-sided obstruction. -/
def BadCenterPair (W : ℝ² → Finset ℝ²) (p c d : ℝ²) : Prop :=
  c = d ∨ OneSidedBad W p c d ∨ OneSidedBad W p d c

/-- The reverse obstruction has bounded *columns*, not necessarily bounded rows.
Count it by swapping ordered pairs. -/
theorem StarsAt.card_badCenterPairs_le {p D W} (A : StarsAt p D W) :
    (centerPairs D (BadCenterPair W p)).card ≤ 13 * D.card := by
  classical
  let F := centerPairs D (OneSidedBad W p)
  let B := centerPairs D (fun c d ↦ OneSidedBad W p d c)
  have hF : F.card ≤ D.card * 6 := card_centerPairs_le fun _ hc ↦ A.card_oneSidedBad_le hc
  have hB : B.card ≤ F.card := Finset.card_le_card_of_injOn Prod.swap (by
    rintro ⟨c,d⟩ h
    obtain ⟨hcd, hb⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hcd).symm, hb⟩)
    Prod.swap_injective.injOn
  have hsub : centerPairs D (BadCenterPair W p) ⊆ D.diag ∪ (F ∪ B) := by
    rintro ⟨c,d⟩ h
    obtain ⟨hcd, h | h | h⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (Finset.mem_diag.mpr ⟨(Finset.mem_product.mp hcd).1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcd, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcd, h⟩))
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.diag_card] at h
  have := Finset.card_union_le F B
  omega

/-- An extension uses *marked* endpoints, has distinct points on each side of the
bipartition, and has no proper nonempty zero subsum of its signed steps. -/
def Extension (W : ℝ² → Finset ℝ²) (p c d x y : ℝ²) : Prop :=
  x ∈ W c ∧ y ∈ W d ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ c ≠ d ∧ PrimitivePath x c p d y

/-- Existence of at least one primitive path with this middle point and ordered centers. -/
def Admits (W : ℝ² → Finset ℝ²) (p c d : ℝ²) : Prop := ∃ x y, Extension W p c d x y

private theorem card_at_two_lengths_le (X : Finset ℝ²) {u v : ℝ²} (huv : u ≠ v) (r s : ℝ) :
    (X.filter fun x ↦ dist x u = r ∧ dist x v = s).card ≤ 2 := by
  classical
  let a : Sphere ℝ² := ⟨u, r⟩
  let b : Sphere ℝ² := ⟨v, s⟩
  have hab : a ≠ b := fun e ↦ huv (congrArg Sphere.center e)
  obtain ⟨hf, hc⟩ := (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (sphere_inter_encard_le_two hab)
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hf).trans hc

variable {p : ℝ²} {D : Finset ℝ²} {W : ℝ² → Finset ℝ²}

private theorem StarsAt.two_alternatives (A : StarsAt p D W) {c : ℝ²} (hc : c ∈ D) :
    1 < ((W c).erase p).card := by rw [Finset.card_erase_of_mem (A.middle c hc), A.card_three c hc]; decide

private theorem StarsAt.extension_of_choices (A : StarsAt p D W) {c d x y : ℝ²}
    (hc : c ∈ D) (hd : d ∈ D) (hg : ¬BadCenterPair W p c d)
    (hx : x ∈ W c) (hy : y ∈ W d) (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y)
    (havoid : y ≠ d + (x - c)) : Extension W p c d x y := by
  obtain ⟨hcd, hcross⟩ := not_or.mp hg
  obtain ⟨hl, hr⟩ := not_or.mp hcross
  have h₁ : ¬Exceptional (c - x) (d - p) := fun e ↦ hl ⟨x, hx, hxp, e⟩
  have h₂ : ¬Exceptional (p - c) (y - d) := by
    intro e
    apply hr ⟨y, hy, hyp, ?_⟩
    simpa only [Exceptional, show (d-y) + (c-p) = -((p-c) + (y-d)) by abel, neg_eq_zero, norm_neg] using e
  refine ⟨hx, hy, hxp, hyp, hxy, hcd, primitiveFour_of_not_exceptional ?_ ?_ ?_ ?_ h₁ h₂ ?_ ?_ ?_ ?_⟩
  · rw [← dist_eq_norm, dist_comm]; exact A.unit c hc x hx
  · rw [← dist_eq_norm]; exact A.unit c hc p (A.middle c hc)
  · rw [← dist_eq_norm, dist_comm]; exact A.unit d hd p (A.middle d hd)
  · rw [← dist_eq_norm]; exact A.unit d hd y hy
  · rwa [show (c-x) + (p-c) = p-x by abel, sub_ne_zero, ne_comm]
  · rwa [show (p-c) + (d-p) = d-c by abel, sub_ne_zero, ne_comm]
  · rwa [show (d-p) + (y-d) = y-p by abel, sub_ne_zero]
  · intro e
    apply havoid
    calc
      y = d + (x-c) + ((c-x) + (y-d)) := by abel
      _ = _ := by rw [e, add_zero]

/-- On a surviving turn, choose a left witness off the right circle. Thus **both**
right alternatives differ from this left witness. Only one of them could give the
remaining (first/last) pair cancellation. The full sum is also nonzero since `x ≠ y`. -/
theorem StarsAt.admits_of_not_bad (A : StarsAt p D W) {c d : ℝ²} (hc : c ∈ D) (hd : d ∈ D)
    (hg : ¬BadCenterPair W p c d) : Admits W p c d := by
  have hcd := (not_or.mp hg).1
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ W c, dist x d ≠ 1 := by
    by_contra! h
    have hs := card_at_two_lengths_le (W c) hcd 1 1
    rw [Finset.filter_true_of_mem (fun x hx ↦ ⟨A.unit c hc x hx, h x hx⟩), A.card_three c hc] at hs
    omega
  obtain ⟨y, hy, ha⟩ := Finset.exists_mem_ne (A.two_alternatives hd) (d + (x-c))
  obtain ⟨hyp, hyd⟩ := Finset.mem_erase.mp hy
  have hxp : x ≠ p := fun e ↦ hdx (e ▸ A.unit d hd p (A.middle d hd))
  have hxy : x ≠ y := fun e ↦ hdx (e ▸ A.unit d hd y hyd)
  exact ⟨x, y, A.extension_of_choices hc hd hg hx hyd hxp hyp hxy ha⟩

/-- At most `13d` ordered center pairs fail to give a primitive path through `p`,
including the diagonal in the count. Here `d = D.card`. -/
theorem StarsAt.card_not_admits_le (A : StarsAt p D W) :
    (centerPairs D (fun c d ↦ ¬Admits W p c d)).card ≤ 13 * D.card := by
  refine (Finset.card_le_card ?_).trans A.card_badCenterPairs_le
  rintro ⟨c,d⟩ h
  obtain ⟨hc, hd, hn⟩ := mem_centerPairs.mp h
  exact mem_centerPairs.mpr ⟨hc, hd, Classical.byContradiction fun hg ↦ hn (A.admits_of_not_bad hc hd hg)⟩

/-- Local lower bound, in a form that does not require truncated subtraction. -/
theorem StarsAt.sq_le_admits_add (A : StarsAt p D W) :
    D.card ^ 2 ≤ (centerPairs D (Admits W p)).card + 13 * D.card := by
  have h : (centerPairs D (Admits W p)).card + (centerPairs D (fun c d ↦ ¬Admits W p c d)).card =
      (D ×ˢ D).card := @Finset.card_filter_add_card_filter_not _ _ _
        (fun _ ↦ Classical.propDecidable _) (fun _ ↦ Classical.propDecidable _)
  rw [sq, ← Finset.card_product, ← h]
  exact Nat.add_le_add_left A.card_not_admits_le _

/-- The full sum is the displacement. In an `Extension` this too is nonzero. -/
theorem sum_path_steps (x c p d y : ℝ²) : ∑ i : Fin 4, ![c-x, p-c, d-p, y-d] i = y-x := by
  simp [Fin.sum_univ_succ]

/-- In an actual extension even the full index set cannot give zero: the endpoints differ. -/
theorem Extension.no_zero_subsum {c d x y : ℝ²} (h : Extension W p c d x y)
    {I : Finset (Fin 4)} (hI : I.Nonempty) : ∑ i ∈ I, ![c-x, p-c, d-p, y-d] i ≠ 0 := by
  obtain ⟨_, _, _, _, hxy, _, hprim⟩ := h
  by_cases he : I = Finset.univ
  · subst I; rw [sum_path_steps]; exact sub_ne_zero.mpr hxy.symm
  · exact hprim I hI he

/- Optional avoidance of finitely many endpoint lengths. -/

/-- Two distinct anchors and two finite menus of distances give at most
`2 * |R| * |S|` points: sum the two-circle bound over the ordered radii. -/
theorem card_at_finite_lengths_le (X : Finset ℝ²) {u v : ℝ²} (huv : u ≠ v) (R S : Finset ℝ) :
    (X.filter fun z ↦ dist z u ∈ R ∧ dist z v ∈ S).card ≤ 2 * R.card * S.card := by
  let F (rs : ℝ × ℝ) := X.filter fun z ↦ dist z u = rs.1 ∧ dist z v = rs.2
  have hsub : (X.filter fun z ↦ dist z u ∈ R ∧ dist z v ∈ S) ⊆ (R ×ˢ S).biUnion F := by
    intro z hz
    obtain ⟨hzX, hr, hs⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨(dist z u, dist z v), Finset.mem_product.mpr ⟨hr, hs⟩,
      Finset.mem_filter.mpr ⟨hzX, rfl, rfl⟩⟩
  calc
    _ ≤ ((R ×ˢ S).biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ rs ∈ R ×ˢ S, (F rs).card := Finset.card_biUnion_le
    _ ≤ (R ×ˢ S).card * 2 := (R ×ˢ S).sum_le_card_nsmul _ _ fun rs _ ↦ card_at_two_lengths_le X huv rs.1 rs.2
    _ = _ := by rw [Finset.card_product]; ring

/-- A primitive extension in which the distance between the two endpoints is not in `L`. -/
def AdmitsAvoiding (L : Finset ℝ) (W : ℝ² → Finset ℝ²) (p c d : ℝ²) : Prop :=
  ∃ x y, Extension W p c d x y ∧ dist x y ∉ L

private def ExtraBad (L : Finset ℝ) (W : ℝ² → Finset ℝ²) (p c d : ℝ²) : Prop :=
  ¬BadCenterPair W p c d ∧ ¬AdmitsAvoiding L W p c d

private theorem StarsAt.oriented_alternatives (A : StarsAt p D W) {c : ℝ²} (hc : c ∈ D) :
    ∃ x ∈ (W c).erase p, ∃ u ∈ (W c).erase p, x ≠ u ∧ c + (x-u) ≠ p := by
  obtain ⟨x, hx, u, hu, hxu⟩ := Finset.one_lt_card.mp (A.two_alternatives hc)
  by_cases he : c + (x-u) = p
  · refine ⟨u, hu, x, hx, hxu.symm, fun he' ↦ ?_⟩
    have hcp : c = p := by linear_combination (norm := module) (1/2 : ℝ) • he + (1/2 : ℝ) • he'
    have hpc := A.unit c hc p (A.middle c hc)
    simp [hcp] at hpc
  · exact ⟨x, hx, u, hu, hxu, he⟩

open Classical in
/-- Fix the two left alternatives `x,u`, ordered so `q = c+x-u ≠ p`. Discard at most
`2|L|` right centers with `dist d q ∈ L`. If a remaining turn is direction-good but has
no acceptable extension, it has a marked `y ≠ p` with *both* `dist y x, dist y u ∈ L`.
There are at most `2|L|²` such `y`, each constraining `d` by two distinct unit circles. -/
private theorem StarsAt.card_extraBad_row_le (A : StarsAt p D W) (L : Finset ℝ) (h₀ : 0 ∈ L)
    {c : ℝ²} (hc : c ∈ D) : (D.filter (ExtraBad L W p c)).card ≤ 4 * L.card ^ 2 + 2 * L.card := by
  obtain ⟨x, hx, u, hu, hxu, hq⟩ := A.oriented_alternatives hc
  let q := c + (x-u)
  let M := D.filter fun d ↦ dist d p ∈ ({1} : Finset ℝ) ∧ dist d q ∈ L
  have hM : M.card ≤ 2 * L.card := by simpa [M, q] using card_at_finite_lengths_le D hq.symm {1} L
  have htrans (d : ℝ²) : dist x (d + (u-c)) = dist d q := by
    rw [dist_comm d q, dist_eq_norm, dist_eq_norm]; congr 1; dsimp [q]; abel
  let Y := (D.biUnion W).erase p
  let Z := Y.filter fun y ↦ dist y x ∈ L ∧ dist y u ∈ L
  have hZ : Z.card ≤ 2 * L.card * L.card := card_at_finite_lengths_le Y hxu L L
  let K := Z.biUnion fun y ↦ D.filter fun d ↦ dist d p = 1 ∧ dist d y = 1
  have hK : K.card ≤ 4 * L.card ^ 2 := calc
    _ ≤ ∑ y ∈ Z, (D.filter fun d ↦ dist d p = 1 ∧ dist d y = 1).card := Finset.card_biUnion_le
    _ ≤ Z.card * 2 := Z.sum_le_card_nsmul _ _ fun y hy ↦
      card_at_two_lengths_le D (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1.symm 1 1
    _ ≤ (2 * L.card * L.card) * 2 := Nat.mul_le_mul_right 2 hZ
    _ = _ := by ring
  have hsub : D.filter (ExtraBad L W p c) ⊆ K ∪ M := by
    intro d hd
    obtain ⟨hdD, hg, hn⟩ := Finset.mem_filter.mp hd
    by_cases hm : d ∈ M
    · exact Finset.mem_union_right _ hm
    apply Finset.mem_union_left
    have hdp : dist d p = 1 := (dist_comm ..).trans (A.unit d hdD p (A.middle d hdD))
    have hdq : dist d q ∉ L := fun h ↦ hm (Finset.mem_filter.mpr ⟨hdD, Finset.mem_singleton.mpr hdp, h⟩)
    obtain ⟨y, hy, hmiss⟩ := Finset.exists_mem_ne (A.two_alternatives hdD) (d + (x-c))
    obtain ⟨hyp, hyd⟩ := Finset.mem_erase.mp hy
    -- A right witness not cancelling the outer step from `z` must be at forbidden distance from `z`.
    have hclose (z : ℝ²) (hz : z ∈ (W c).erase p) (ha : y ≠ d + (z-c)) : dist z y ∈ L := by
      by_contra hfar
      have hzy : z ≠ y := by rintro rfl; exact hfar (by simpa only [dist_self] using h₀)
      exact hn ⟨z, y, A.extension_of_choices hc hdD hg (Finset.mem_erase.mp hz).2 hyd
        (Finset.mem_erase.mp hz).1 hyp hzy ha, hfar⟩
    have hxy := hclose x hx hmiss
    have hmiss' : y ≠ d + (u-c) := fun e ↦ hdq (by simpa only [e, htrans] using hxy)
    have huy := hclose u hu hmiss'
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hyp, Finset.mem_biUnion.mpr ⟨d, hdD, hyd⟩⟩, ?_, ?_⟩, Finset.mem_filter.mpr ⟨hdD, hdp, ?_⟩⟩
    · rwa [dist_comm]
    · rwa [dist_comm]
    · exact (dist_comm ..).trans (A.unit d hdD y hyd)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK hM))

/-- In addition to primitivity, one can avoid *any prescribed finite set* of exact
endpoint distances containing zero, with an explicit linear-in-degree exception count. -/
theorem StarsAt.card_not_admitsAvoiding_le (A : StarsAt p D W) (L : Finset ℝ) (h₀ : 0 ∈ L) :
    (centerPairs D (fun c d ↦ ¬AdmitsAvoiding L W p c d)).card ≤
      (13 + 4 * L.card ^ 2 + 2 * L.card) * D.card := by
  have hex : (centerPairs D (ExtraBad L W p)).card ≤ D.card * (4 * L.card ^ 2 + 2 * L.card) :=
    card_centerPairs_le fun _ hc ↦ A.card_extraBad_row_le L h₀ hc
  have hsub : centerPairs D (fun c d ↦ ¬AdmitsAvoiding L W p c d) ⊆
      centerPairs D (BadCenterPair W p) ∪ centerPairs D (ExtraBad L W p) := by
    intro z hz
    obtain ⟨hc, hd, hn⟩ := mem_centerPairs.mp hz
    by_cases hb : BadCenterPair W p z.1 z.2
    · exact Finset.mem_union_left _ (mem_centerPairs.mpr ⟨hc, hd, hb⟩)
    · exact Finset.mem_union_right _ (mem_centerPairs.mpr ⟨hc, hd, hb, hn⟩)
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    _ ≤ _ := Nat.add_le_add A.card_badCenterPairs_le hex
    _ = _ := by ring

/-- In particular, at most `33d` turns fail if endpoints must be neither equal nor a unit apart. -/
theorem StarsAt.card_not_admitsAvoiding_zero_one_le (A : StarsAt p D W) :
    (centerPairs D (fun c d ↦ ¬AdmitsAvoiding {0,1} W p c d)).card ≤ 33 * D.card := by
  simpa using A.card_not_admitsAvoiding_le {0,1} (by simp)

/- Counting marked paths by their ordered endpoints. -/

/-- Global form of the input; witnesses may overlap across stars, and center positions
need not be disjoint from `P`. There is no codegree or multiplicity assumption. -/
structure SelectedStars (P C : Finset ℝ²) (W : ℝ² → Finset ℝ²) : Prop where
  subset : ∀ c ∈ C, W c ⊆ P
  card_three : ∀ c ∈ C, (W c).card = 3
  unit : ∀ c ∈ C, ∀ x ∈ W c, dist x c = 1

/-- Centers actually marked at `p`, not all centers incident at unit distance to `p`. -/
def centersAt (C : Finset ℝ²) (W : ℝ² → Finset ℝ²) (p : ℝ²) : Finset ℝ² := C.filter fun c ↦ p ∈ W c

variable {P C : Finset ℝ²}

theorem SelectedStars.starsAt (A : SelectedStars P C W) (p : ℝ²) : StarsAt p (centersAt C W p) W where
  middle _ hc := (Finset.mem_filter.mp hc).2
  card_three c hc := A.card_three c (Finset.mem_filter.mp hc).1
  unit c hc := A.unit c (Finset.mem_filter.mp hc).1

open Classical in
/-- Middle triples extendible using marked incidences only. -/
def viableTurns (P C : Finset ℝ²) (W : ℝ² → Finset ℝ²) : Finset (ℝ² × ℝ² × ℝ²) :=
  (P ×ˢ (C ×ˢ C)).filter fun w ↦ w.1 ∈ W w.2.1 ∧ w.1 ∈ W w.2.2 ∧ Admits W w.1 w.2.1 w.2.2

@[simp] theorem mem_viableTurns {w : ℝ² × ℝ² × ℝ²} : w ∈ viableTurns P C W ↔
    w.1 ∈ P ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C ∧ w.1 ∈ W w.2.1 ∧ w.1 ∈ W w.2.2 ∧ Admits W w.1 w.2.1 w.2.2 := by
  simp [viableTurns, and_assoc]

open Classical in
/-- Distinct oriented marked primitive paths `x → c → p → d → y` for fixed endpoints,
recorded without multiplicity as the triples `(p,c,d)`. -/
def primitiveBetween (P C : Finset ℝ²) (W : ℝ² → Finset ℝ²) (x y : ℝ²) : Finset (ℝ² × ℝ² × ℝ²) :=
  (viableTurns P C W).filter fun w ↦ Extension W w.1 w.2.1 w.2.2 x y

@[simp] theorem mem_primitiveBetween {w : ℝ² × ℝ² × ℝ²} {x y : ℝ²} : w ∈ primitiveBetween P C W x y ↔
    w.1 ∈ P ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C ∧ w.1 ∈ W w.2.1 ∧ w.1 ∈ W w.2.2 ∧ Extension W w.1 w.2.1 w.2.2 x y := by
  classical
  rw [primitiveBetween, Finset.mem_filter, mem_viableTurns]
  exact ⟨fun ⟨⟨hp, hc, hd, hpc, hpd, _⟩, h⟩ ↦ ⟨hp, hc, hd, hpc, hpd, h⟩,
    fun ⟨hp, hc, hd, hpc, hpd, h⟩ ↦ ⟨⟨hp, hc, hd, hpc, hpd, ⟨x, y, h⟩⟩, h⟩⟩

private theorem SelectedStars.sum_degrees (A : SelectedStars P C W) :
    ∑ p ∈ P, (centersAt C W p).card = 3 * C.card := by
  let r (c p : ℝ²) := p ∈ W c
  have h (c : ℝ²) (hc : c ∈ C) : P.bipartiteAbove r c = W c := by
    ext x
    exact (Finset.mem_bipartiteAbove r).trans ⟨And.right, fun hx ↦ ⟨A.subset c hc hx, hx⟩⟩
  calc
    _ = ∑ c ∈ C, (P.bipartiteAbove r c).card := by
      simpa only [centersAt, Finset.bipartiteBelow, r] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := P) r).symm
    _ = ∑ _c ∈ C, 3 := Finset.sum_congr rfl fun c hc ↦ (congrArg Finset.card (h c hc)).trans (A.card_three c hc)
    _ = _ := by simp [Nat.mul_comm]

private theorem card_viableTurns :
    (viableTurns P C W).card = ∑ p ∈ P, (centerPairs (centersAt C W p) (Admits W p)).card := by
  simpa using Finset.sum_finset_product (f := fun _ ↦ (1 : ℕ)) (viableTurns P C W) P
    (fun p ↦ centerPairs (centersAt C W p) (Admits W p)) (fun w ↦ by simp [centersAt, and_assoc, and_left_comm])

private theorem SelectedStars.viableTurns_le_sum_between (A : SelectedStars P C W) :
    (viableTurns P C W).card ≤ ∑ z ∈ P.offDiag, (primitiveBetween P C W z.1 z.2).card := by
  classical
  let T := viableTurns P C W
  let r (w : ℝ² × ℝ² × ℝ²) (z : ℝ² × ℝ²) := Extension W w.1 w.2.1 w.2.2 z.1 z.2
  have h₁ (w : ℝ² × ℝ² × ℝ²) (hw : w ∈ T) : 1 ≤ (P.offDiag.bipartiteAbove r w).card := by
    obtain ⟨_, hc, hd, _, _, x, y, h⟩ := mem_viableTurns.mp hw
    exact Finset.card_pos.mpr ⟨(x,y), (Finset.mem_bipartiteAbove r).mpr
      ⟨Finset.mem_offDiag.mpr ⟨A.subset _ hc h.1, A.subset _ hd h.2.1, h.2.2.2.2.1⟩, h⟩⟩
  calc
    T.card = T.card • (1 : ℕ) := by simp
    _ ≤ ∑ w ∈ T, (P.offDiag.bipartiteAbove r w).card := T.card_nsmul_le_sum _ _ h₁
    _ = ∑ z ∈ P.offDiag, (T.bipartiteBelow r z).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ = _ := rfl

/-- Lower bound on the total number of marked primitive paths, grouped by distinct
ordered endpoints. This is division-free, also for empty configurations. -/
theorem SelectedStars.sq_le_sum_between (A : SelectedStars P C W) :
    (3 * C.card) ^ 2 ≤ P.card * (39 * C.card + ∑ z ∈ P.offDiag, (primitiveBetween P C W z.1 z.2).card) := calc
  _ = (∑ p ∈ P, (centersAt C W p).card) ^ 2 := by rw [A.sum_degrees]
  _ ≤ P.card * ∑ p ∈ P, (centersAt C W p).card ^ 2 := sq_sum_le_card_mul_sum_sq
  _ ≤ P.card * ∑ p ∈ P, ((centerPairs (centersAt C W p) (Admits W p)).card + 13 * (centersAt C W p).card) :=
    Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ ↦ (A.starsAt p).sq_le_admits_add)
  _ = P.card * (39 * C.card + (viableTurns P C W).card) := by
    rw [Finset.sum_add_distrib, ← card_viableTurns, ← Finset.mul_sum, A.sum_degrees]; ring
  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left A.viableTurns_le_sum_between _)

/-- A density threshold forces *some* ordered distinct endpoints to have more than `B`
primitive paths. No upper bound on the number of primitive representations is asserted. -/
theorem SelectedStars.exists_many_between (A : SelectedStars P C W) {B : ℕ}
    (h : P.card * (39 * C.card + P.offDiag.card * B) < (3 * C.card) ^ 2) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ B < (primitiveBetween P C W x y).card := by
  by_contra! hcap
  have hsum : ∑ z ∈ P.offDiag, (primitiveBetween P C W z.1 z.2).card ≤ P.offDiag.card * B :=
    P.offDiag.sum_le_card_nsmul _ B fun z hz ↦
      hcap _ (Finset.mem_offDiag.mp hz).1 _ (Finset.mem_offDiag.mp hz).2.1 (Finset.mem_offDiag.mp hz).2.2
  exact h.not_ge (A.sq_le_sum_between.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum _)))

end

end Erdos104.PrimitiveGeometry
