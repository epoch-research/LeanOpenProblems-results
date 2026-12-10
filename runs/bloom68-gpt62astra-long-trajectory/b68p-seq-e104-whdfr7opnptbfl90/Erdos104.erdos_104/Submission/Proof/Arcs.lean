import FormalConjecturesUtil

/-! # Order changes of flat-extended circle arcs in a sweep

For a pair of wires, `Wire.critical` consists of at most six abscissas. Away from
these, a tie on a closed interval propagates to the whole interval, and hence strict
order is constant there. A nondecreasing sweep can cross each coordinate at most
once in each of two senses (reaching it, passing it). Thus `Wire.lt_flip_bound`
and `Wire.le_flip_bound` both give 12, even with common tails and repeated samples.
`Wire.val_holder` gives the same square-root modulus of continuity for all wires.
-/

open scoped EuclideanGeometry

namespace Audit104.Arcs

noncomputable section

/-- Upper (`true`) or lower (`false`) unit-circle arc, extended by the height of the
center outside its horizontal domain. `Real.sqrt` is zero on negative inputs. -/
def arcY (p : ℝ²) (up : Bool) (x : ℝ) : ℝ :=
  p 1 + (if up then 1 else -1) * Real.sqrt (1 - (x - p 0) ^ 2)

/-- A sweep label: a flat-extended cap or a horizontal line. -/
inductive Wire where
  | cap (p : ℝ²) (up : Bool)
  | hor (y : ℝ)

/-- Height of a wire at the given abscissa. -/
def Wire.val : Wire → ℝ → ℝ
  | .cap p up => arcY p up
  | .hor y => fun _ => y

@[fun_prop] theorem continuous_arcY (p : ℝ²) (up : Bool) : Continuous (arcY p up) := by
  unfold arcY
  fun_prop

@[fun_prop] theorem Wire.continuous_val (a : Wire) : Continuous a.val := by
  cases a with
  | cap p up => exact continuous_arcY p up
  | hor y => exact continuous_const

/-- On the closed cap domain the graph point satisfies the supporting circle equation. -/
theorem arcY_circle_eq (p : ℝ²) (up : Bool) {x : ℝ} (h : 0 ≤ 1 - (x - p 0) ^ 2) :
    (x - p 0) ^ 2 + (arcY p up x - p 1) ^ 2 = 1 := by
  have hs := Real.sq_sqrt h
  cases up <;> simp [arcY] <;> linarith only [hs]

private theorem arcY_dist (p : ℝ²) (up : Bool) {x : ℝ} (h : 0 ≤ 1 - (x - p 0) ^ 2) :
    dist (!₂[x, arcY p up x] : ℝ²) p = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist x (p 0) ^ 2 + dist (arcY p up x) (p 1) ^ 2) = 1
  simp only [Real.dist_eq, sq_abs, arcY_circle_eq p up h, Real.sqrt_one]

namespace Wire

/-- The height of the flat part. -/
def base : Wire → ℝ
  | cap p _ => p 1
  | hor y => y

-- A negative sentinel makes a horizontal wire permanently flat.
private def radicand : Wire → ℝ → ℝ
  | cap p _ => fun x => 1 - (x - p 0) ^ 2
  | hor _ => fun _ => -1

private theorem continuous_radicand (a : Wire) : Continuous a.radicand := by
  cases a <;> unfold radicand <;> fun_prop

private theorem val_of_nonpos (a : Wire) {x : ℝ} (h : a.radicand x ≤ 0) : a.val x = a.base := by
  cases a with
  | hor _ => rfl
  | cap p up =>
    change 1 - (x - p 0) ^ 2 ≤ 0 at h
    simp [val, arcY, base, Real.sqrt_eq_zero_of_nonpos h]

-- Candidate abscissas for the supporting circle at a given horizontal level.
private def heightCuts : Wire → ℝ → Finset ℝ
  | cap p _, y =>
    if 0 ≤ 1 - (y - p 1) ^ 2 then
      {p 0 - Real.sqrt (1 - (y - p 1) ^ 2), p 0 + Real.sqrt (1 - (y - p 1) ^ 2)}
    else ∅
  | hor _, _ => ∅

private theorem card_heightCuts (a : Wire) (y : ℝ) : (a.heightCuts y).card ≤ 2 := by
  cases a with
  | hor _ => simp [heightCuts]
  | cap p up =>
    simp only [heightCuts]
    split
    · exact Finset.card_le_two
    · simp

private theorem mem_heightCuts (a : Wire) {x : ℝ} (h : 0 ≤ a.radicand x) :
    x ∈ a.heightCuts (a.val x) := by
  cases a with
  | hor _ => norm_num [radicand] at h
  | cap p up =>
    have hr : 1 - (arcY p up x - p 1) ^ 2 = (x - p 0) ^ 2 := by
      linarith only [arcY_circle_eq p up h]
    simp only [val, heightCuts, hr, if_pos (sq_nonneg _), Finset.mem_insert, Finset.mem_singleton,
      Real.sqrt_sq_eq_abs]
    rcases le_total x (p 0) with hx | hx
    · left; rw [abs_of_nonpos (sub_nonpos.mpr hx)]; ring
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hx)]; ring

-- Exclude coincident circles *before* taking the projection: their intersection
-- is infinite, but two open branches of the same circle tie only if identical.
private def properMeet (p q : ℝ²) : Set ℝ² :=
  {z | p ≠ q ∧ dist z p = 1 ∧ dist z q = 1}

private def circleXs (p q : ℝ²) : Set ℝ := (fun z : ℝ² => z 0) '' properMeet p q

private theorem circleXs_small (p q : ℝ²) : (circleXs p q).Finite ∧ (circleXs p q).ncard ≤ 2 := by
  apply Set.encard_le_coe_iff_finite_ncard_le.mp
  apply (Set.encard_image_le _ _).trans
  rcases (properMeet p q).subsingleton_or_nontrivial with hs | ⟨u, hu, v, hv, huv⟩
  · exact (Set.encard_le_one_iff_subsingleton.mpr hs).trans (by norm_num)
  · have hsub : properMeet p q ⊆ {u, v} := by
      intro z hz
      exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        (Fact.out : Module.finrank ℝ ℝ² = 2) hz.1 huv hu.2.1 hv.2.1 hz.2.1 hu.2.2 hv.2.2 hz.2.2
    exact (Set.encard_le_encard hsub).trans_eq (Set.encard_pair huv)

private def circleCuts : Wire → Wire → Finset ℝ
  | cap p _, cap q _ => (circleXs_small p q).1.toFinset
  | _, _ => ∅

private theorem card_circleCuts (a b : Wire) : (circleCuts a b).card ≤ 2 := by
  cases a <;> cases b <;> simp only [circleCuts, ← Set.ncard_eq_toFinset_card, Finset.card_empty, Nat.zero_le]
  exact (circleXs_small _ _).2

private theorem circleCuts_comm (a b : Wire) : circleCuts a b = circleCuts b a := by
  cases a <;> cases b <;> try rfl
  ext x
  simp [circleCuts, circleXs, properMeet, ne_comm, and_comm]

/-- Candidate order-change coordinates. Use each circle vs. the other baseline, and
proper circle–circle intersections. When baselines coincide, the circle–baseline cuts
already include the cap endpoints. -/
def critical (a b : Wire) : Finset ℝ :=
  a.heightCuts b.base ∪ (b.heightCuts a.base ∪ circleCuts a b)

/-- The same localization works for either ordering of the labels. -/
theorem critical_comm (a b : Wire) : critical a b = critical b a := by
  unfold critical
  rw [circleCuts_comm a b, Finset.union_left_comm]

theorem card_critical_le (a b : Wire) : (critical a b).card ≤ 6 := by
  have h₁ := Finset.card_union_le (a.heightCuts b.base) (b.heightCuts a.base ∪ circleCuts a b)
  have h₂ := Finset.card_union_le (b.heightCuts a.base) (circleCuts a b)
  unfold critical
  have := card_heightCuts a b.base
  have := card_heightCuts b a.base
  have := card_circleCuts a b
  omega

-- If the wire is flat at z, it can leave the flat part only across its own base level
-- on the circle (a zero of the radicand). This deals with intervals of ties on tails.
private theorem flat_on_of_avoids {a : Wire} {l r z w : ℝ}
    (hz : z ∈ Set.Icc l r) (hw : w ∈ Set.Icc l r) (hf : a.radicand z ≤ 0)
    (avoid : ∀ t ∈ Set.Icc l r, t ∉ a.heightCuts a.base) : a.val w = a.base := by
  by_cases h : a.radicand w ≤ 0
  · exact val_of_nonpos a h
  obtain ⟨t, ht, he⟩ := isPreconnected_Icc.intermediate_value₂ hz hw
    (continuous_radicand a).continuousOn (continuousOn_const (c := (0 : ℝ))) hf (le_of_not_ge h)
  have hm := mem_heightCuts a he.ge
  rw [val_of_nonpos a he.le] at hm
  exact (avoid t ht hm).elim

-- Two non-flat arcs meeting off the proper-circle cuts must be the very same branch.
private theorem eq_of_active_meeting {a b : Wire} {z w : ℝ} (ha : 0 < a.radicand z)
    (hb : 0 < b.radicand z) (he : a.val z = b.val z) (hn : z ∉ circleCuts a b) :
    a.val w = b.val w := by
  cases a with
  | hor _ => norm_num [radicand] at ha
  | cap p u =>
    cases b with
    | hor _ => norm_num [radicand] at hb
    | cap q v =>
      change arcY p u z = arcY q v z at he
      by_cases hpq : p = q
      · subst q
        have hs : 0 < Real.sqrt (1 - (z - p 0) ^ 2) := Real.sqrt_pos.mpr ha
        have huv : u = v := by
          cases u <;> cases v <;> first | rfl | (simp [arcY] at he; linarith)
        rw [huv]
      · have h₁ := arcY_dist p u ha.le
        have h₂ := arcY_dist q v hb.le
        rw [← he] at h₂
        have hm : z ∈ circleXs p q := ⟨!₂[z, arcY p u z], ⟨hpq, h₁, h₂⟩, rfl⟩
        exact (hn ((circleXs_small p q).1.mem_toFinset.mpr hm)).elim

/-- A tie anywhere on a closed interval avoiding `critical` holds everywhere on it. -/
theorem eq_of_avoids_critical {a b : Wire} {l r z w : ℝ}
    (avoid : ∀ t ∈ Set.Icc l r, t ∉ critical a b) (hz : z ∈ Set.Icc l r)
    (hw : w ∈ Set.Icc l r) (he : a.val z = b.val z) : a.val w = b.val w := by
  have cuts (t : ℝ) (ht : t ∈ Set.Icc l r) :
      t ∉ a.heightCuts b.base ∧ t ∉ b.heightCuts a.base ∧ t ∉ circleCuts a b := by
    simpa only [critical, Finset.mem_union, not_or] using avoid t ht
  by_cases ha : 0 < a.radicand z
  · by_cases hb : 0 < b.radicand z
    · exact eq_of_active_meeting ha hb he (cuts z hz).2.2
    · have hm := mem_heightCuts a ha.le
      rw [he, val_of_nonpos b (le_of_not_gt hb)] at hm
      exact ((cuts z hz).1 hm).elim
  · by_cases hb : 0 < b.radicand z
    · have hm := mem_heightCuts b hb.le
      rw [← he, val_of_nonpos a (le_of_not_gt ha)] at hm
      exact ((cuts z hz).2.1 hm).elim
    · have hbase : a.base = b.base :=
        (val_of_nonpos a (le_of_not_gt ha)).symm.trans (he.trans (val_of_nonpos b (le_of_not_gt hb)))
      have fa := flat_on_of_avoids hz hw (le_of_not_gt ha) (fun t ht => hbase ▸ (cuts t ht).1)
      have fb := flat_on_of_avoids hz hw (le_of_not_gt hb) (fun t ht => hbase ▸ (cuts t ht).2.1)
      exact fa.trans (hbase.trans fb.symm)

/-- Away from the critical coordinates a closed interval has constant strict order. -/
theorem lt_iff_of_avoids_critical {a b : Wire} {l r : ℝ} (hlr : l ≤ r)
    (avoid : ∀ t ∈ Set.Icc l r, t ∉ critical a b) :
    a.val l < b.val l ↔ a.val r < b.val r := by
  have step {u v : ℝ} (hu : u ∈ Set.Icc l r) (hv : v ∈ Set.Icc l r)
      (hlt : a.val u < b.val u) : a.val v < b.val v := by
    by_contra! hge
    obtain ⟨z, hz, he⟩ := isPreconnected_Icc.intermediate_value₂ hu hv
      a.continuous_val.continuousOn b.continuous_val.continuousOn hlt.le hge
    exact hlt.ne (eq_of_avoids_critical avoid hz hu he)
  exact ⟨step (Set.left_mem_Icc.mpr hlr) (Set.right_mem_Icc.mpr hlr),
    step (Set.right_mem_Icc.mpr hlr) (Set.left_mem_Icc.mpr hlr)⟩

/-- The very same cut set localizes non-strict order. -/
theorem le_iff_of_avoids_critical {a b : Wire} {l r : ℝ} (hlr : l ≤ r)
    (avoid : ∀ t ∈ Set.Icc l r, t ∉ critical a b) :
    a.val l ≤ b.val l ↔ a.val r ≤ b.val r := by
  have h := lt_iff_of_avoids_critical (a := b) (b := a) hlr (by rwa [critical_comm b a])
  simpa only [not_lt] using not_congr h

end Wire

/- Counting passages through the critical coordinates. -/

-- A monotone predicate on the sweep can have just one false-to-true edge.
private def risingEdges (P : ℝ → Prop) [DecidablePred P] (x : ℕ → ℝ) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun t => ¬ P (x t) ∧ P (x (t + 1))

private theorem card_risingEdges (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ {u v}, u ≤ v → P u → P v) (x : ℕ → ℝ) (T : ℕ)
    (hx : MonotoneOn x (Set.Iic T)) : (risingEdges P x T).card ≤ 1 := by
  have no_lt {i j : ℕ} (hi : i ∈ risingEdges P x T) (hj : j ∈ risingEdges P x T) (hij : i < j) :
      False := by
    obtain ⟨hiT, _, hPi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjT, hnPj, _⟩ := Finset.mem_filter.mp hj
    exact hnPj (hP (hx (Finset.mem_range.mp hiT) (Finset.mem_range.mp hjT).le hij) hPi)
  exact Finset.card_le_one_iff.mpr fun hi hj =>
    le_antisymm (le_of_not_gt (no_lt hj hi)) (le_of_not_gt (no_lt hi hj))

/-- If `P` is constant across every closed interval missing `K`, a nondecreasing sweep
has at most `2 * K.card` changes. A sweep may pause at a cut: charge an edge either
to first reaching the cut (`c ≤ x`) or to leaving it strictly behind (`c < x`). -/
theorem card_sweep_flips_le (P : ℝ → Prop) [DecidablePred P] (K : Finset ℝ)
    (stable : ∀ {l r}, l ≤ r → (∀ c ∈ Set.Icc l r, c ∉ K) → (P l ↔ P r))
    (x : ℕ → ℝ) (T : ℕ) (hx : MonotoneOn x (Set.Iic T)) :
    ((Finset.range T).filter fun t => P (x t) ↔ ¬ P (x (t + 1))).card ≤ 2 * K.card := by
  let hits (c : ℝ) := risingEdges (c ≤ ·) x T ∪ risingEdges (c < ·) x T
  have hcard (c : ℝ) : (hits c).card ≤ 2 :=
    (Finset.card_union_le ..).trans (Nat.add_le_add
      (card_risingEdges (c ≤ ·) (fun h hc => hc.trans h) x T hx)
      (card_risingEdges (c < ·) (fun h hc => hc.trans_le h) x T hx))
  calc
    _ ≤ (K.biUnion hits).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨htT, hflip⟩ := Finset.mem_filter.mp ht
      have ht' : t < T := Finset.mem_range.mp htT
      have hle : x t ≤ x (t + 1) := hx ht'.le ht' (Nat.le_succ _)
      have hlt : x t < x (t + 1) := hle.lt_of_ne (fun he => by simp [he] at hflip)
      obtain ⟨c, hc, hK⟩ : ∃ c ∈ Set.Icc (x t) (x (t + 1)), c ∈ K := by
        by_contra! h
        have := stable hle h
        tauto
      refine Finset.mem_biUnion.mpr ⟨c, hK, Finset.mem_union.mpr ?_⟩
      rcases lt_or_eq_of_le hc.1 with h₁ | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨htT, not_le.mpr h₁, hc.2⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨htT, lt_irrefl _, hlt⟩)
    _ ≤ K.card * 2 := Finset.card_biUnion_le_card_mul K hits 2 (fun c _ => hcard c)
    _ = 2 * K.card := Nat.mul_comm ..

/-- Strict pair-order changes on edges `t → t+1` for `t < T`. Only monotonicity
through time `T` is needed; no assumptions about coincidences or ties are made. -/
theorem Wire.lt_flip_bound (a b : Wire) (x : ℕ → ℝ) (T : ℕ) (hx : MonotoneOn x (Set.Iic T)) :
    ((Finset.range T).filter fun t =>
      (a.val (x t) < b.val (x t)) ↔ ¬ (a.val (x (t + 1)) < b.val (x (t + 1)))).card ≤ 12 :=
  (card_sweep_flips_le (fun z => a.val z < b.val z) (critical a b)
    (fun hlr h => lt_iff_of_avoids_critical hlr h) x T hx).trans
    (Nat.mul_le_mul_left 2 (card_critical_le a b))

/-- Non-strict pair-order changes: complement the strict order of the reversed pair. -/
theorem Wire.le_flip_bound (a b : Wire) (x : ℕ → ℝ) (T : ℕ) (hx : MonotoneOn x (Set.Iic T)) :
    ((Finset.range T).filter fun t =>
      (a.val (x t) ≤ b.val (x t)) ↔ ¬ (a.val (x (t + 1)) ≤ b.val (x (t + 1)))).card ≤ 12 := by
  calc
    _ = ((Finset.range T).filter fun t =>
        (b.val (x t) < a.val (x t)) ↔ ¬ (b.val (x (t + 1)) < a.val (x (t + 1)))).card := by
      congr 1
      apply Finset.filter_congr
      intro t _
      simp only [← not_le, not_not]
      tauto
    _ ≤ 12 := lt_flip_bound b a x T hx

/- Uniform height control, including the junctions with the flat tails. -/

private def clip : ℝ → Set.Icc (-1 : ℝ) 1 := Set.projIcc (-1) 1 (by norm_num)

-- Squaring the height after Lean's zero extension of sqrt is exactly the same as
-- clamping the argument to the cap's domain first.
private theorem sq_height (s : ℝ) :
    Real.sqrt (1 - s ^ 2) ^ 2 = 1 - (clip s : ℝ) ^ 2 := by
  rw [Real.sq_sqrt']
  rcases le_total s (-1) with h | hl
  · rw [clip, Set.projIcc_of_le_left _ h, max_eq_right (by nlinarith only [sq_nonneg (s + 1), h])]
    norm_num
  rcases le_total 1 s with h | hr
  · rw [clip, Set.projIcc_of_right_le _ h, max_eq_right (by nlinarith only [sq_nonneg (s - 1), h])]
    norm_num
  rw [clip, Set.projIcc_of_mem _ (show s ∈ Set.Icc (-1 : ℝ) 1 from ⟨hl, hr⟩)]
  apply max_eq_left
  nlinarith only [mul_nonneg (by linarith : 0 ≤ 1 + s) (sub_nonneg.mpr hr)]

private theorem sq_sub_le_abs_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), ← sq_abs, sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem height_holder (s t : ℝ) :
    |Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - t ^ 2)| ≤ Real.sqrt (2 * |s - t|) := by
  apply Real.abs_le_sqrt
  calc
    _ ≤ |Real.sqrt (1 - s ^ 2) ^ 2 - Real.sqrt (1 - t ^ 2) ^ 2| :=
      sq_sub_le_abs_sub_sq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = |(clip s : ℝ) + (clip t : ℝ)| * |(clip s : ℝ) - (clip t : ℝ)| := by
      rw [sq_height, sq_height, sub_sub_sub_cancel_left, abs_sub_comm, sq_sub_sq, abs_mul]
    _ ≤ 2 * |s - t| := by
      apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
      · exact abs_le.mpr ⟨by linarith only [(clip s).2.1, (clip t).2.1],
          by linarith only [(clip s).2.2, (clip t).2.2]⟩
      · have h : LipschitzWith 1 clip := LipschitzWith.projIcc _
        simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul s t

/-- Uniform `1/2`-Hölder estimate, with no restriction on either abscissa. -/
theorem arcY_holder (p : ℝ²) (up : Bool) (x y : ℝ) :
    |arcY p up x - arcY p up y| ≤ Real.sqrt (2 * |x - y|) := by
  have hs : |(if up then (1 : ℝ) else -1)| = 1 := by cases up <;> norm_num
  rw [arcY, arcY, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hs, one_mul]
  simpa only [sub_sub_sub_cancel_right] using height_holder (x - p 0) (y - p 0)

/-- Same Hölder modulus for every wire. -/
theorem Wire.val_holder (a : Wire) (x y : ℝ) :
    |a.val x - a.val y| ≤ Real.sqrt (2 * |x - y|) := by
  cases a with
  | cap p up => exact arcY_holder p up x y
  | hor c => simp [val]

end
end Audit104.Arcs
