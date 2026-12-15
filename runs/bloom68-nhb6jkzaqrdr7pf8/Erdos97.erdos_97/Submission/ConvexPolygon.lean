import Submission.Geometry
import FormalConjecturesUtil

/-!
# Bridging `ℝ²` and `ConvexIndep` to `Point ℝ` and `CyclicStrictConvex`

This module connects `EuclideanSpace ℝ (Fin 2)` and `ConvexIndep` from
`FormalConjecturesForMathlib.Geometry.2d` to `Point ℝ` and `CyclicStrictConvex` in `Submission.Geometry`.
-/

open EuclideanGeometry
open Real

namespace Erdos97

/- ### Part 1: Bijection between `ℝ²` and `Point ℝ` -/

/-- Convert a point in `ℝ²` to `Point ℝ`. -/
def ofR2 (p : ℝ²) : Point ℝ := (p 0, p 1)

/-- Convert a `Point ℝ` to `ℝ²`. -/
noncomputable def toR2 (p : Point ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]

@[simp] theorem ofR2_fst (p : ℝ²) : (ofR2 p).1 = p 0 := rfl

@[simp] theorem ofR2_snd (p : ℝ²) : (ofR2 p).2 = p 1 := rfl

@[simp] theorem toR2_apply_zero (p : Point ℝ) : toR2 p 0 = p.1 := rfl

@[simp] theorem toR2_apply_one (p : Point ℝ) : toR2 p 1 = p.2 := rfl

@[simp] theorem ofR2_toR2 (p : Point ℝ) : ofR2 (toR2 p) = p := rfl

@[simp] theorem toR2_ofR2 (p : ℝ²) : toR2 (ofR2 p) = p := by
  ext i
  fin_cases i <;> rfl

theorem ofR2_injective : Function.Injective ofR2 := by
  intro p q h
  have := congrArg toR2 h
  simpa using this

theorem toR2_injective : Function.Injective toR2 := by
  intro p q h
  have := congrArg ofR2 h
  simpa using this

theorem dist_eq_euclideanDist (p q : ℝ²) :
    dist p q = euclideanDist (ofR2 p) (ofR2 q) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, euclideanDist_eq_sqrt_sqDist]
  congr 1
  simp only [Real.dist_eq, sq_abs, sqDist, ofR2]
  ring

theorem sq_dist_eq_sqDist (p q : ℝ²) :
    dist p q ^ 2 = sqDist (ofR2 p) (ofR2 q) := by
  rw [dist_eq_euclideanDist, sq_euclideanDist]

/- ### Part 2: Cardinality bound for `HasNEquidistantProperty` -/

theorem card_filter_dist_eq_le_pred {A : Finset ℝ²} {p : ℝ²} (hp : p ∈ A)
    {r : ℝ} (hr : r > 0) :
    (A.filter fun q ↦ dist p q = r).card ≤ A.card - 1 := by
  have hsub : A.filter (fun q ↦ dist p q = r) ⊆ A.erase p := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_erase]
    refine ⟨?_, hq.1⟩
    rintro rfl
    rw [dist_self] at hq
    linarith
  calc
    (A.filter fun q ↦ dist p q = r).card ≤ (A.erase p).card := Finset.card_le_card hsub
    _ = A.card - 1 := Finset.card_erase_of_mem hp

theorem five_le_card_of_four_equidistant {A : Finset ℝ²}
    (hne : A.Nonempty)
    (heq : ∀ p ∈ A, ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ 4) :
    5 ≤ A.card := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hcard⟩ := heq p hp
  have hle := card_filter_dist_eq_le_pred hp hr
  have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨p, hp⟩
  omega

theorem card_filter_euclideanDist_eq {A : Finset ℝ²} (e : Fin A.card ≃ A)
    (i : Fin A.card) (r : ℝ) :
    (Finset.univ.filter fun j : Fin A.card ↦
        euclideanDist (ofR2 (e i).1) (ofR2 (e j).1) = r).card =
      (A.filter fun q ↦ dist (e i).1 q = r).card := by
  apply Finset.card_bij (fun j _ ↦ (e j).1)
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨(e j).2, ?_⟩
    rw [dist_eq_euclideanDist]
    exact hj.2
  · intro j₁ _ j₂ _ h
    exact e.injective (Subtype.ext h)
  · intro q hq
    rw [Finset.mem_filter] at hq
    let j := e.symm ⟨q, hq.1⟩
    have hj : e j = ⟨q, hq.1⟩ := e.apply_symm_apply _
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val hj⟩
    rw [hj, ← dist_eq_euclideanDist]
    exact hq.2

theorem card_filter_sqDist_eq {A : Finset ℝ²} (e : Fin A.card ≃ A)
    (i : Fin A.card) {r : ℝ} (hr : 0 ≤ r) :
    (Finset.univ.filter fun j : Fin A.card ↦
        sqDist (ofR2 (e i).1) (ofR2 (e j).1) = r ^ 2).card =
      (A.filter fun q ↦ dist (e i).1 q = r).card := by
  rw [← card_filter_euclideanDist_eq e i r]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnonneg := euclideanDist_nonneg (ofR2 (e i).1) (ofR2 (e j).1)
  rw [← sq_euclideanDist]
  exact ⟨fun h => by nlinarith, fun h => by rw [h]⟩

/- ### Part 3: `ConvexIndep` implies `CyclicStrictConvex` -/

private def inRightHalfPlane (v : Point ℝ) : Prop :=
  0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

private theorem inRightHalfPlane_fst_nonneg {v : Point ℝ} (h : inRightHalfPlane v) :
    0 ≤ v.1 := by
  rcases h with h1 | ⟨h1, _⟩ <;> linarith

private theorem inRightHalfPlane_of_lex_lt {p₀ p : ℝ²}
    (h : toLex (ofR2 p₀) < toLex (ofR2 p)) :
    inRightHalfPlane (sub (ofR2 p) (ofR2 p₀)) := by
  rw [Prod.Lex.lt_iff] at h
  dsimp [inRightHalfPlane, sub] at h ⊢
  rcases h with h1 | ⟨h1, h2⟩
  · left; linarith
  · right; exact ⟨by linarith, by linarith⟩

private theorem exists_pos_smul_of_cross_eq_zero {u v : Point ℝ}
    (hu : inRightHalfPlane u) (hv : inRightHalfPlane v)
    (hcross : cross u v = 0) :
    ∃ t : ℝ, 0 < t ∧ v.1 = t * u.1 ∧ v.2 = t * u.2 := by
  unfold cross at hcross
  rcases hu with hu1 | ⟨hu1, hu2⟩
  · rcases hv with hv1 | ⟨hv1, hv2⟩
    · refine ⟨v.1 / u.1, div_pos hv1 hu1, ?_, ?_⟩
      · field_simp [ne_of_gt hu1]
      · field_simp [ne_of_gt hu1]
        linarith
    · exfalso
      rw [hv1] at hcross
      nlinarith
  · rw [hu1] at hcross
    have hv1 : v.1 = 0 := by nlinarith
    rcases hv with hv1' | ⟨_, hv2⟩
    · linarith
    · refine ⟨v.2 / u.2, div_pos hv2 hu2, ?_, ?_⟩
      · simp [hu1, hv1]
      · field_simp [ne_of_gt hu2]

private theorem turn_ne_zero_of_convexIndep {A : Finset ℝ²}
    (hconv : ConvexIndep (↑A : Set ℝ²)) {p₀ p q : ℝ²}
    (hp₀ : p₀ ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hp₀p : toLex (ofR2 p₀) < toLex (ofR2 p))
    (hp₀q : toLex (ofR2 p₀) < toLex (ofR2 q))
    (hpq : p ≠ q) :
    turn (ofR2 p₀) (ofR2 p) (ofR2 q) ≠ 0 := by
  intro hturn
  have hu := inRightHalfPlane_of_lex_lt hp₀p
  have hv := inRightHalfPlane_of_lex_lt hp₀q
  have hcross : cross (sub (ofR2 p) (ofR2 p₀)) (sub (ofR2 q) (ofR2 p₀)) = 0 := hturn
  obtain ⟨t, ht_pos, h1, h2⟩ := exists_pos_smul_of_cross_eq_zero hu hv hcross
  dsimp [sub, ofR2] at h1 h2
  have ht_ne_one : t ≠ 1 := by
    rintro rfl
    apply hpq
    apply ofR2_injective
    exact Prod.ext (by dsimp [ofR2]; linarith) (by dsimp [ofR2]; linarith)
  have hp₀_ne_p : p₀ ≠ p := fun h => (lt_irrefl _ (h ▸ hp₀p))
  have hp₀_ne_q : p₀ ≠ q := fun h => (lt_irrefl _ (h ▸ hp₀q))
  rcases lt_or_gt_of_ne ht_ne_one with ht_lt | ht_gt
  · -- `0 < t < 1`: `q = (1 - t) • p₀ + t • p ∈ convexHull ℝ (A \ {q})`
    have hq_eq : (1 - t) • p₀ + t • p = q := by
      apply ofR2_injective
      apply Prod.ext
      · change (1 - t) * p₀ 0 + t * p 0 = q 0
        linarith
      · change (1 - t) * p₀ 1 + t * p 1 = q 1
        linarith
    have hp₀_mem : p₀ ∈ convexHull ℝ (↑A \ {q}) :=
      subset_convexHull ℝ (↑A \ {q}) ⟨hp₀, hp₀_ne_q⟩
    have hp_mem : p ∈ convexHull ℝ (↑A \ {q}) :=
      subset_convexHull ℝ (↑A \ {q}) ⟨hp, hpq⟩
    have hcomb := (convex_convexHull ℝ (↑A \ {q})) hp₀_mem hp_mem
      (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ t) (by ring)
    rw [hq_eq] at hcomb
    exact hconv q hq hcomb
  · -- `1 < t`: `p = (1 - 1/t) • p₀ + (1/t) • q ∈ convexHull ℝ (A \ {p})`
    let s := 1 / t
    have hs_pos : 0 < s := div_pos one_pos ht_pos
    have hs_lt : s < 1 := (div_lt_one ht_pos).mpr ht_gt
    have hp_eq : (1 - s) • p₀ + s • q = p := by
      apply ofR2_injective
      apply Prod.ext
      · change (1 - 1 / t) * p₀ 0 + (1 / t) * q 0 = p 0
        field_simp [ne_of_gt ht_pos]
        linarith
      · change (1 - 1 / t) * p₀ 1 + (1 / t) * q 1 = p 1
        field_simp [ne_of_gt ht_pos]
        linarith
    have hp₀_mem : p₀ ∈ convexHull ℝ (↑A \ {p}) :=
      subset_convexHull ℝ (↑A \ {p}) ⟨hp₀, hp₀_ne_p⟩
    have hq_mem : q ∈ convexHull ℝ (↑A \ {p}) :=
      subset_convexHull ℝ (↑A \ {p}) ⟨hq, hpq.symm⟩
    have hcomb := (convex_convexHull ℝ (↑A \ {p})) hp₀_mem hq_mem
      (by linarith : 0 ≤ 1 - s) (by linarith : 0 ≤ s) (by ring)
    rw [hp_eq] at hcomb
    exact hconv p hp hcomb

private theorem cross_trans_inRightHalfPlane {u v w : Point ℝ}
    (hu : inRightHalfPlane u) (hv : inRightHalfPlane v) (hw : inRightHalfPlane w)
    (huv : 0 < cross u v) (hvw : 0 < cross v w) :
    0 < cross u w := by
  have hw1 : 0 ≤ w.1 := inRightHalfPlane_fst_nonneg hw
  have hv1 : 0 < v.1 := by
    rcases hv with hv1 | ⟨hv1, hv2⟩
    · exact hv1
    · exfalso
      unfold cross at hvw
      rw [hv1] at hvw
      nlinarith
  have hu1 : 0 < u.1 := by
    rcases hu with hu1 | ⟨hu1, hu2⟩
    · exact hu1
    · exfalso
      unfold cross at huv
      rw [hu1] at huv
      nlinarith
  have hid : v.1 * cross u w = u.1 * cross v w + w.1 * cross u v := by
    unfold cross
    ring
  have hpos : 0 < v.1 * cross u w := by nlinarith
  nlinarith

private theorem three_point_convex_comb_mem_convexHull {S : Set ℝ²}
    {x y z : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    a • x + b • y + c • z ∈ convexHull ℝ S := by
  have hx' : x ∈ convexHull ℝ S := subset_convexHull ℝ S hx
  have hy' : y ∈ convexHull ℝ S := subset_convexHull ℝ S hy
  have hz' : z ∈ convexHull ℝ S := subset_convexHull ℝ S hz
  have hab : 0 < a + b := add_pos ha hb
  let q := (a / (a + b)) • x + (b / (a + b)) • y
  have hq : q ∈ convexHull ℝ S := by
    apply (convex_convexHull ℝ S) hx' hy'
    · exact div_nonneg ha.le hab.le
    · exact div_nonneg hb.le hab.le
    · field_simp [ne_of_gt hab]
  have hfinal : (a + b) • q + c • z ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) hq hz' hab.le hc hsum
  have heq : (a + b) • q + c • z = a • x + b • y + c • z := by
    dsimp [q]
    rw [smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ (ne_of_gt hab), mul_div_cancel₀ _ (ne_of_gt hab)]
  rwa [heq] at hfinal

/-- Any finite convex-independent point set `A ⊆ ℝ²` with `3 ≤ A.card` admits a
cyclic ordering `e : Fin A.card ≃ A` whose coordinates form a `CyclicStrictConvex` polygon. -/
theorem convexIndep_implies_cyclicStrictConvex
    {A : Finset ℝ²} (hconv : ConvexIndep (↑A : Set ℝ²)) (hn : 3 ≤ A.card) :
    haveI : NeZero A.card := ⟨by omega⟩
    ∃ e : Fin A.card ≃ A, CyclicStrictConvex (fun i ↦ ofR2 (e i).1) := by
  classical
  have : NeZero A.card := ⟨by omega⟩
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  -- Step 1: Pick lexicographic minimum `p₀ ∈ A`
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image A (fun p ↦ toLex (ofR2 p)) hne
  have hp₀_lt : ∀ p ∈ A, p ≠ p₀ → toLex (ofR2 p₀) < toLex (ofR2 p) := by
    intro p hp hne_p
    refine lt_of_le_of_ne (hp₀_min p hp) ?_
    intro heq
    exact hne_p (ofR2_injective (toLex.injective heq)).symm
  -- Step 3: Define strict radial order on `A` with `p₀` as minimum
  let ltA : A → A → Prop := fun x y ↦
    (x.1 = p₀ ∧ y.1 ≠ p₀) ∨
      (x.1 ≠ p₀ ∧ y.1 ≠ p₀ ∧ 0 < turn (ofR2 p₀) (ofR2 x.1) (ofR2 y.1))
  have hltA_irrefl : ∀ x : A, ¬ltA x x := by
    rintro x (⟨h1, h2⟩ | ⟨_, _, hturn⟩)
    · exact h2 h1
    · rw [turn_self_right] at hturn
      exact lt_irrefl 0 hturn
  have hltA_trans : ∀ x y z : A, ltA x y → ltA y z → ltA x z := by
    rintro x y z (⟨hx0, hy0⟩ | ⟨hx0, hy0, hxy⟩) (⟨hy0', hz0⟩ | ⟨hy0', hz0, hyz⟩)
    · exact (hy0 hy0').elim
    · exact Or.inl ⟨hx0, hz0⟩
    · exact (hy0 hy0').elim
    · refine Or.inr ⟨hx0, hz0, ?_⟩
      exact cross_trans_inRightHalfPlane
        (inRightHalfPlane_of_lex_lt (hp₀_lt x.1 x.2 hx0))
        (inRightHalfPlane_of_lex_lt (hp₀_lt y.1 y.2 hy0))
        (inRightHalfPlane_of_lex_lt (hp₀_lt z.1 z.2 hz0))
        hxy hyz
  have hltA_trich : ∀ x y : A, x ≠ y → ltA x y ∨ ltA y x := by
    intro x y hxy
    have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    by_cases hx0 : x.1 = p₀
    · exact Or.inl (Or.inl ⟨hx0, fun hy0 => hxy_val (hx0.trans hy0.symm)⟩)
    · by_cases hy0 : y.1 = p₀
      · exact Or.inr (Or.inl ⟨hy0, hx0⟩)
      · have hne0 := turn_ne_zero_of_convexIndep hconv hp₀ x.2 y.2
          (hp₀_lt x.1 x.2 hx0) (hp₀_lt y.1 y.2 hy0) hxy_val
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · right
          refine Or.inr ⟨hy0, hx0, ?_⟩
          rw [turn_swap]
          linarith
        · exact Or.inl (Or.inr ⟨hx0, hy0, hpos⟩)
  -- Sort `A` using `Finset.sort` with `leA x y := x = y ∨ ltA x y`
  let leA : A → A → Prop := fun x y ↦ x = y ∨ ltA x y
  have : IsTrans A leA := ⟨by
    rintro x y z (hxy | hxy) (hyz | hyz)
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (hxy ▸ hyz)
    · exact Or.inr (hyz ▸ hxy)
    · exact Or.inr (hltA_trans x y z hxy hyz)⟩
  have : Std.Antisymm leA := ⟨by
    rintro x y (hxy | hxy) (hyx | hyx)
    · exact hxy
    · exact hxy
    · exact hyx.symm
    · exact (hltA_irrefl x (hltA_trans x y x hxy hyx)).elim⟩
  have : Std.Total leA := ⟨by
    intro x y
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    · rcases hltA_trich x y h with hxy | hyx
      · exact Or.inl (Or.inr hxy)
      · exact Or.inr (Or.inr hyx)⟩
  let L := (Finset.univ : Finset A).sort leA
  have hL_len : L.length = A.card := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_coe]
  have hL_nodup : L.Nodup := (Finset.univ : Finset A).sort_nodup leA
  have hL_sorted : L.Pairwise leA := (Finset.univ : Finset A).pairwise_sort leA
  let e_to : Fin A.card → A := fun i ↦ L.get (i.cast hL_len.symm)
  have he_inj : Function.Injective e_to := by
    intro i j hij
    have := (List.nodup_iff_injective_get.mp hL_nodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let e : Fin A.card ≃ A := Equiv.ofBijective e_to
    ((Fintype.bijective_iff_injective_and_card e_to).mpr
      ⟨he_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩)
  have he_lt : ∀ {i j : Fin A.card}, i < j → ltA (e i) (e j) := by
    intro i j hij
    have hle : leA (e i) (e j) :=
      List.pairwise_iff_get.mp hL_sorted (i.cast hL_len.symm) (j.cast hL_len.symm) hij
    rcases hle with heq | hlt
    · exact (ne_of_lt hij (e.injective heq)).elim
    · exact hlt
  have he0 : (e 0).1 = p₀ := by
    let idx0 := e.symm ⟨p₀, hp₀⟩
    have hidx0 : e idx0 = ⟨p₀, hp₀⟩ := e.apply_symm_apply _
    by_cases h0 : idx0 = 0
    · rw [← h0, hidx0]
    · have hpos : (0 : Fin A.card) < idx0 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
      have hlt := he_lt hpos
      rw [hidx0] at hlt
      rcases hlt with ⟨_, hne0⟩ | ⟨_, hne0, _⟩ <;> exact (hne0 rfl).elim
  let P : Fin A.card → Point ℝ := fun i ↦ ofR2 (e i).1
  have hturn0 : ∀ {j k : Fin A.card}, (0 : Fin A.card) < j → j < k →
      0 < turn (P 0) (P j) (P k) := by
    intro j k hj hjk
    have h0j := he_lt hj
    have hjk' := he_lt hjk
    have hj_ne : (e j).1 ≠ p₀ := by
      rcases h0j with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
    rcases hjk' with ⟨hj0, _⟩ | ⟨_, _, hturn⟩
    · exact (hj_ne hj0).elim
    · dsimp [P]
      rwa [he0]
  -- Step 4: Show `0 < turn (P i) (P j) (P k)` for all `0 < i < j < k`
  have hturn_all : ∀ {i j k : Fin A.card}, i < j → j < k →
      0 < turn (P i) (P j) (P k) := by
    intro i j k hij hjk
    by_cases hi0 : i = 0
    · subst hi0
      exact hturn0 hij hjk
    · have hi_pos : (0 : Fin A.card) < i := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
      have hj_pos : (0 : Fin A.card) < j := lt_trans hi_pos hij
      have hα : 0 < turn (P 0) (P i) (P j) := hturn0 hi_pos hij
      have hβ : 0 < turn (P 0) (P j) (P k) := hturn0 hj_pos hjk
      have hS_pos : 0 < turn (P 0) (P i) (P k) := hturn0 hi_pos (lt_trans hij hjk)
      by_contra hle
      have hγ : 0 ≤ -turn (P i) (P j) (P k) := by linarith [le_of_not_gt hle]
      let α := turn (P 0) (P i) (P j)
      let β := turn (P 0) (P j) (P k)
      let γ := -turn (P i) (P j) (P k)
      let S := α + β + γ
      have hS_eq : S = turn (P 0) (P i) (P k) := by
        dsimp [S, α, β, γ]
        linarith [turn_cocycle (P 0) (P i) (P j) (P k)]
      have hS : 0 < S := hS_eq ▸ hS_pos
      have hcomb_eq :
          (α / S) • (e k).1 + (β / S) • (e i).1 + (γ / S) • (e 0).1 = (e j).1 := by
        apply ofR2_injective
        have hc1 := turn_cramer_fst (P 0) (P i) (P j) (P k)
        have hc2 := turn_cramer_snd (P 0) (P i) (P j) (P k)
        apply Prod.ext
        · change (α / S) * (P k).1 + (β / S) * (P i).1 + (γ / S) * (P 0).1 = (P j).1
          field_simp [ne_of_gt hS]
          rw [hS_eq]
          dsimp [α, β, γ]
          linarith [hc1]
        · change (α / S) * (P k).2 + (β / S) * (P i).2 + (γ / S) * (P 0).2 = (P j).2
          field_simp [ne_of_gt hS]
          rw [hS_eq]
          dsimp [α, β, γ]
          linarith [hc2]
      have hk_mem : (e k).1 ∈ (↑A : Set ℝ²) \ {(e j).1} :=
        ⟨(e k).2, fun h => (ne_of_gt hjk) (e.injective (Subtype.ext h))⟩
      have hi_mem : (e i).1 ∈ (↑A : Set ℝ²) \ {(e j).1} :=
        ⟨(e i).2, fun h => (ne_of_lt hij) (e.injective (Subtype.ext h))⟩
      have h0_mem : (e 0).1 ∈ (↑A : Set ℝ²) \ {(e j).1} :=
        ⟨(e 0).2, fun h => (ne_of_lt hj_pos) (e.injective (Subtype.ext h))⟩
      have hj_hull := three_point_convex_comb_mem_convexHull hk_mem hi_mem h0_mem
        (div_pos hα hS) (div_pos hβ hS) (div_nonneg hγ hS.le)
        (by rw [← add_div, ← add_div]; exact div_self (ne_of_gt hS))
      rw [hcomb_eq] at hj_hull
      exact hconv (e j).1 (e j).2 hj_hull
  -- Step 5: Conclude `CyclicStrictConvex P`
  refine ⟨e, ?_⟩
  intro i j hji hjnext
  by_cases hlast : i.val + 1 < A.card
  · have hnext_val : (cyclicNext i).val = i.val + 1 := by
      simp [cyclicNext, Fin.add_def, Nat.mod_eq_of_lt hlast]
    have hi_next : i < cyclicNext i := by
      change i.val < (cyclicNext i).val
      omega
    rcases lt_or_gt_of_ne hji with hji_lt | hij_lt
    · have h := hturn_all hji_lt hi_next
      rw [turn_cyclic] at h
      exact h
    · have hnext_lt : cyclicNext i < j := by
        change (cyclicNext i).val < j.val
        have : j.val ≠ (cyclicNext i).val := Fin.val_ne_of_ne hjnext
        omega
      exact hturn_all hi_next hnext_lt
  · have hnext0 : cyclicNext i = 0 := by
      apply Fin.ext
      have hi_eq : i.val + 1 = A.card := by omega
      simp [cyclicNext, Fin.add_def, hi_eq]
    rw [hnext0] at hjnext ⊢
    have hj_pos : (0 : Fin A.card) < j := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hjnext)
    have hji_lt : j < i := by
      change j.val < i.val
      have : j.val ≠ i.val := Fin.val_ne_of_ne hji
      omega
    have h := hturn_all hj_pos hji_lt
    rw [turn_cyclic (P i)]
    exact h

end Erdos97
