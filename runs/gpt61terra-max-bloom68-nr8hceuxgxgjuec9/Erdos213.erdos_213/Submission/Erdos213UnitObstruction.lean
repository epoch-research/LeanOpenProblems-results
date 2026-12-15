import Submission.Spec

/-!
A concrete obstruction for integer-distance sets in semi-general position.

The geometric result appears in Avdeev,
"On existence of integral point sets and their diameter bounds",
arXiv:1906.11926.  The proof here uses a direct rational-square/mod-4 argument.
None of the admitted declarations of `Submission.Spec` is used.
-/

namespace Erdos213UnitObstruction

lemma square_mod4_not_neg_one (z : ZMod 4) : z * z ≠ -1 := by
  fin_cases z <;> decide

theorem rational_unit_equation (m : ℤ) (x : ℚ) : x^2 + 1 ≠ 4 * (m : ℚ)^2 := by
  intro h
  let z : ℤ := 4 * m^2 - 1
  have hsq : IsSquare (z : ℚ) := by
    refine ⟨x, ?_⟩
    dsimp [z]
    push_cast
    nlinarith
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hmod := congrArg (fun t : ℤ => (t : ZMod 4)) hk
  simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] at hmod
  rw [show (4 : ZMod 4) = 0 by decide] at hmod
  simp only [zero_mul, zero_sub] at hmod
  exact square_mod4_not_neg_one (k : ZMod 4) hmod.symm

lemma normalized_unit_obstruction_aux (m n s : ℤ) (u v : ℝ) (hs : s ≠ 0)
    (hm : (m : ℝ)^2 = (1 : ℝ)/4 + u^2)
    (hn : (n : ℝ)^2 = (1 : ℝ)/4 + v^2)
    (hsep : v - u = (s : ℝ)) : False := by
  let x : ℚ := ((n : ℚ)^2 - (m : ℚ)^2 - (s : ℚ)^2) / (s : ℚ)
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hxR : (x : ℝ) = 2 * u := by
    dsimp [x]
    push_cast
    apply (div_eq_iff hsR).2
    rw [← hsep]
    nlinarith [hm, hn]
  have hx : x^2 + 1 = 4 * (m : ℚ)^2 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hxR]
    nlinarith [hm]
  exact rational_unit_equation m x hx

/-- A unit base cannot have two more distinct points on its perpendicular
    bisector when all six distances are integers. -/
theorem normalized_unit_obstruction (m n s : ℤ) (u v : ℝ) (hs : s ≠ 0)
    (hm : (m : ℝ)^2 = (1 : ℝ)/4 + u^2)
    (hn : (n : ℝ)^2 = (1 : ℝ)/4 + v^2)
    (hsep : (v - u)^2 = (s : ℝ)^2) : False := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsep with h | h
  · exact normalized_unit_obstruction_aux m n s u v hs hm hn h
  · exact normalized_unit_obstruction_aux m n (-s) u v (neg_ne_zero.mpr hs) hm hn (by simpa using h)

open EuclideanGeometry

lemma unit_bisector (a b x : ℝ²) (hu : dist a b = 1)
    (hnc : ¬ Collinear ℝ ({a,b,x} : Set ℝ²))
    (ha : dist x a ∈ Set.range (Int.cast : ℤ → ℝ))
    (hb : dist x b ∈ Set.range (Int.cast : ℤ → ℝ)) : dist x a = dist x b := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have ht1 : dist x a < dist x b + dist b a := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hw
    apply hnc
    have heq : ({x,b,a} : Set ℝ²) = {a,b,x} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← heq]
    exact hw.collinear
  have ht2 : dist x b < dist x a + dist a b := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hw
    apply hnc
    have heq : ({x,a,b} : Set ℝ²) = {a,b,x} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← heq]
    exact hw.collinear
  rw [← hm, ← hn, dist_comm b a, hu] at ht1
  rw [← hm, ← hn, hu] at ht2
  have hm_bound : m < n + 1 := by exact_mod_cast ht1
  have hn_bound : n < m + 1 := by exact_mod_cast ht2
  have hmn : m = n := by omega
  rw [← hm, ← hn, hmn]

/-- The signed perpendicular coordinate relative to a unit edge. -/
def perp (a b x : ℝ²) : ℝ :=
  (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

def along (a b x : ℝ²) : ℝ :=
  (b 0 - a 0) * (x 0 - a 0) + (b 1 - a 1) * (x 1 - a 1)

lemma plane_distance_sq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma baseline_unit (a b : ℝ²) (hu : dist a b = 1) :
    (b 0 - a 0)^2 + (b 1 - a 1)^2 = 1 := by
  have h := plane_distance_sq a b
  rw [hu] at h
  nlinarith

lemma bisector_projection (a b x : ℝ²) (hu : dist a b = 1)
    (heq : dist x a = dist x b) : 2 * along a b x = 1 := by
  have hunit := baseline_unit a b hu
  have hda := plane_distance_sq x a
  have hdb := plane_distance_sq x b
  rw [← heq] at hdb
  dsimp [along]
  nlinarith

lemma perp_sq_dist (a b x : ℝ²) (hu : dist a b = 1)
    (heq : dist x a = dist x b) :
    dist x a ^ 2 = (1 : ℝ)/4 + perp a b x ^ 2 := by
  have hunit := baseline_unit a b hu
  have hproj := bisector_projection a b x hu heq
  have hda := plane_distance_sq x a
  have hident : perp a b x ^ 2 + along a b x ^ 2 =
      ((b 0 - a 0)^2 + (b 1 - a 1)^2) *
        ((x 0 - a 0)^2 + (x 1 - a 1)^2) := by
    dsimp [perp, along]
    ring
  rw [hunit, one_mul] at hident
  nlinarith

lemma perp_diff_sq_dist (a b x y : ℝ²) (hu : dist a b = 1)
    (hex : dist x a = dist x b) (hey : dist y a = dist y b) :
    (perp a b y - perp a b x)^2 = dist y x ^ 2 := by
  have hunit := baseline_unit a b hu
  have hprojx := bisector_projection a b x hu hex
  have hprojy := bisector_projection a b y hu hey
  have hdyx := plane_distance_sq y x
  have hident : (perp a b y - perp a b x)^2 + (along a b y - along a b x)^2 =
      ((b 0 - a 0)^2 + (b 1 - a 1)^2) *
        ((y 0 - x 0)^2 + (y 1 - x 1)^2) := by
    dsimp [perp, along]
    ring
  rw [hunit, one_mul] at hident
  nlinarith

/-- Four integral-distance points cannot have a unit edge and two further
    points outside its line. -/
theorem no_four_with_unit_edge (a b x y : ℝ²) (hu : dist a b = 1)
    (hx : ¬ Collinear ℝ ({a,b,x} : Set ℝ²))
    (hy : ¬ Collinear ℝ ({a,b,y} : Set ℝ²)) (hxy : x ≠ y)
    (hxa : dist x a ∈ Set.range (Int.cast : ℤ → ℝ))
    (hxb : dist x b ∈ Set.range (Int.cast : ℤ → ℝ))
    (hya : dist y a ∈ Set.range (Int.cast : ℤ → ℝ))
    (hyb : dist y b ∈ Set.range (Int.cast : ℤ → ℝ))
    (hyx : dist y x ∈ Set.range (Int.cast : ℤ → ℝ)) : False := by
  have heqx := unit_bisector a b x hu hx hxa hxb
  have heqy := unit_bisector a b y hu hy hya hyb
  obtain ⟨m, hm⟩ := hxa
  obtain ⟨n, hn⟩ := hya
  obtain ⟨s, hs⟩ := hyx
  have hsne : s ≠ 0 := by
    intro h
    subst s
    simp only [Int.cast_zero] at hs
    have : y = x := dist_eq_zero.mp hs.symm
    exact hxy this.symm
  apply normalized_unit_obstruction m n s (perp a b x) (perp a b y) hsne
  · simpa only [hm] using perp_sq_dist a b x hu heqx
  · simpa only [hn] using perp_sq_dist a b y hu heqy
  · simpa only [hs] using perp_diff_sq_dist a b x y hu heqx heqy

/-- Every semi-general-position integral set with at least four points
    has no distance-one pair.  No circle condition is required. -/
theorem no_unit_in_large_set {S : Set ℝ²} (hf : S.Finite) (hc : 4 ≤ S.ncard)
    (htri : NonTrilinear S)
    (hint : S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)))
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) : dist a b ≠ 1 := by
  intro hu
  have hab : a ≠ b := by
    intro h
    subst b
    simp at hu
  have hpair : ({a,b} : Set ℝ²) ⊆ S := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  have hc' : (S \ {a,b}).ncard = S.ncard - 2 := by
    rw [Set.ncard_sdiff hpair (by simp), Set.ncard_pair hab]
  have hlarge : 1 < (S \ {a,b}).ncard := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := (Set.one_lt_ncard_iff (hf.subset Set.sdiff_subset)).mp hlarge
  obtain ⟨hxS, hxnot⟩ := hx
  obtain ⟨hyS, hynot⟩ := hy
  have hxne : x ≠ a ∧ x ≠ b := by simpa using hxnot
  have hyne : y ≠ a ∧ y ≠ b := by simpa using hynot
  have hcolx := htri ha hb hxS hab hxne.2.symm hxne.1.symm
  have hcoly := htri ha hb hyS hab hyne.2.symm hyne.1.symm
  exact no_four_with_unit_edge a b x y hu hcolx hcoly hxy
    (hint hxS ha hxne.1) (hint hxS hb hxne.2)
    (hint hyS ha hyne.1) (hint hyS hb hyne.2) (hint hyS hxS hxy.symm)

/-- In particular every nonzero distance is at least two. -/
theorem distances_at_least_two {S : Set ℝ²} (hf : S.Finite) (hc : 4 ≤ S.ncard)
    (htri : NonTrilinear S)
    (hint : S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)))
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ dist a b := by
  obtain ⟨z, hz⟩ := hint ha hb hab
  have hposR : (0 : ℝ) < (z : ℝ) := by rw [hz]; exact dist_pos.mpr hab
  have hpos : 0 < z := by exact_mod_cast hposR
  have hne1 : z ≠ 1 := by
    intro h
    subst z
    apply no_unit_in_large_set hf hc htri hint ha hb
    simpa using hz.symm
  have hz2 : (2 : ℤ) ≤ z := by omega
  have hr2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
  simpa only [hz] using hr2

#print axioms rational_unit_equation
#print axioms normalized_unit_obstruction
#print axioms no_four_with_unit_edge
#print axioms no_unit_in_large_set
#print axioms distances_at_least_two

end Erdos213UnitObstruction
