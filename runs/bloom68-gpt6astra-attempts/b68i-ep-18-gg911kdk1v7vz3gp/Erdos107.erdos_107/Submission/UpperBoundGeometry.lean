import FormalConjecturesUtil
import Submission.GeometryCertificate

/-!
# Homogeneous orientations imply actual convex independence

The order is an arbitrary index order, not an order on either coordinate.
At each vertex two incident oriented edges provide a strictly separating
affine functional.  This bridges the combinatorial Ramsey conclusion to
`EuclideanGeometry.ConvexIndep`, not to a surrogate polygon predicate.
-/

open EuclideanGeometry GeometryCertificate

namespace UpperBound

theorem det_cycle (a b c : ℝ²) : det b c a = det a b c := by
  unfold det
  ring

theorem det_reverse (a b c : ℝ²) : det c b a = -det a b c := by
  unfold det
  ring

/-- The converse to the determinant/collinearity implication in the certificate
library. It applies to arbitrary real coordinates, including repeated points. -/
theorem collinear_of_det_eq_zero {a b c : ℝ²} (hd : det a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  by_cases hab : a = b
  · subst b
    simpa using collinear_pair ℝ a c
  have hrepr : ∃ t : ℝ, c = t • (b - a) + a := by
    by_cases hx : b 0 - a 0 = 0
    · have hy : b 1 - a 1 ≠ 0 := by
        intro hy
        apply hab
        apply PiLp.ext
        intro i
        fin_cases i
        · exact (sub_eq_zero.mp hx).symm
        · exact (sub_eq_zero.mp hy).symm
      have hcx : c 0 - a 0 = 0 := by
        have hm : (b 1 - a 1) * (c 0 - a 0) = 0 := by
          simpa [det, hx] using hd.symm
        exact (mul_eq_zero.mp hm).resolve_left hy
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        rw [hx, mul_zero, zero_add]
        exact sub_eq_zero.mp hcx
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        rw [div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        rw [div_mul_cancel₀ _ hx]
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp
        dsimp [det] at hd
        nlinarith
  obtain ⟨t, ht⟩ := hrepr
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, ht⟩

theorem det_ne_zero_of_nonTrilinear {s : Set ℝ²} (hs : NonTrilinear s)
    {a b c : ℝ²} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : det a b c ≠ 0 :=
  fun hd => hs ha hb hc hab hbc hac (collinear_of_det_eq_zero hd)

/-- A determinant is affine in its third point. -/
theorem det_combo (a b x y : ℝ²) {u v : ℝ} (huv : u + v = 1) :
    det a b (u • x + v • y) = u * det a b x + v * det a b y := by
  calc
    det a b (u • x + v • y) = u * det a b x + v * det a b y +
        (u + v - 1) * ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) := by
      change (b 0 - a 0) * (u * x 1 + v * y 1 - a 1) -
          (b 1 - a 1) * (u * x 0 + v * y 0 - a 0) = _
      unfold det
      ring
    _ = _ := by rw [huv]; ring

/-- The strict half-plane obtained by summing two edge functionals is convex. -/
theorem convex_det_sum_pos (l a r : ℝ²) :
    Convex ℝ {z : ℝ² | 0 < det l a z + det a r z} := by
  intro x hx y hy u v hu hv huv
  change 0 < det l a (u • x + v • y) + det a r (u • x + v • y)
  change 0 < det l a x + det a r x at hx
  change 0 < det l a y + det a r y at hy
  rw [det_combo _ _ _ _ huv, det_combo _ _ _ _ huv]
  have hux := mul_nonneg hu hx.le
  have hvy := mul_nonneg hv hy.le
  have hp : 0 < u * (det l a x + det a r x) + v * (det l a y + det a r y) := by
    rcases eq_or_lt_of_le hu with he | he
    · have hv1 : v = 1 := by linarith
      simpa [← he, hv1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos he hx) hvy
  nlinarith [hp]

/-- Strict separation from a convex hull by the sum of two determinants. -/
theorem not_mem_convexHull_of_det_sum_pos {s : Set ℝ²} {l a r : ℝ²}
    (hs : ∀ z ∈ s, 0 < det l a z + det a r z) : a ∉ convexHull ℝ s := by
  intro ha
  have hh := convexHull_min hs (convex_det_sum_pos l a r) ha
  change 0 < det l a a + det a r a at hh
  simp [det, mul_comm] at hh

/-- Cyclically consecutive indices form a supporting oriented edge. -/
theorem det_pos_of_adjacent {n : ℕ} {p : Fin n → ℝ²}
    (hp : ∀ i j k, i < j → j < k → 0 < det (p i) (p j) (p k))
    {i j k : Fin n}
    (hij : i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0))
    (hki : k ≠ i) (hkj : k ≠ j) : 0 < det (p i) (p j) (p k) := by
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  rcases hij with hij | ⟨hin, hj0⟩
  · have hij' : i < j := by omega
    by_cases hki'' : k < i
    · simpa only [det_cycle] using hp k i j hki'' hij'
    · have hjk : j < k := by omega
      exact hp i j k hij' hjk
  · have hjk : j < k := by omega
    have hki'' : k < i := by omega
    simpa only [det_cycle] using hp j k i hjk hki''

/-- In a homogeneous orientation every point is exposed by an affine
functional.  The proof explicitly covers the first and last index. -/
theorem convexIndep_of_det_pos {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²)
    (hp : ∀ i j k, i < j → j < k → 0 < det (p i) (p j) (p k)) :
    ConvexIndep (Set.range p) := by
  intro a ha
  obtain ⟨i, rfl⟩ := ha
  let l : Fin n := ⟨if i.val = 0 then n - 1 else i.val - 1, by
    split_ifs <;> omega⟩
  let r : Fin n := ⟨if i.val + 1 < n then i.val + 1 else 0, by
    split_ifs <;> omega⟩
  have hli : l ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [l] at hv
    split_ifs at hv <;> omega
  have hri : r ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [r] at hv
    split_ifs at hv <;> omega
  have hlr : l ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [l, r] at hv
    split_ifs at hv <;> omega
  have hli_adj : l.val + 1 = i.val ∨ (l.val + 1 = n ∧ i.val = 0) := by
    dsimp [l]
    split_ifs <;> omega
  have hir_adj : i.val + 1 = r.val ∨ (i.val + 1 = n ∧ r.val = 0) := by
    dsimp [r]
    split_ifs <;> omega
  apply not_mem_convexHull_of_det_sum_pos (l := p l) (r := p r)
  rintro z ⟨⟨j, rfl⟩, hj⟩
  have hji : j ≠ i := by
    intro h
    apply hj
    simp [h]
  by_cases hjl : j = l
  · subst j
    have hh := det_pos_of_adjacent hp hir_adj hli hlr
    simpa [det, mul_comm] using hh
  · by_cases hjr : j = r
    · subst j
      have hh := det_pos_of_adjacent hp hli_adj hlr.symm hri
      simpa [det, mul_comm] using hh
    · exact add_pos (det_pos_of_adjacent hp hli_adj hjl hji)
        (det_pos_of_adjacent hp hir_adj hji hjr)

/-- Reversing the index order handles the other orientation without making
any assumption on x-coordinates. -/
theorem convexIndep_of_det_neg {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²)
    (hp : ∀ i j k, i < j → j < k → det (p i) (p j) (p k) < 0) :
    ConvexIndep (Set.range p) := by
  have hh : ConvexIndep (Set.range (fun i : Fin n => p i.rev)) := by
    apply convexIndep_of_det_pos hn
    intro i j k hij hjk
    have h := hp k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
    rw [det_reverse] at h
    linarith
  have heq : Set.range (fun i : Fin n => p i.rev) = Set.range p := by
    exact Fin.rev_surjective.range_comp p
  rwa [heq] at hh

end UpperBound

