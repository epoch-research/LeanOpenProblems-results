import FormalConjecturesUtil
import Submission.Existence
import Submission.LowerBound
import Submission.Four
import Submission.Five

/-!
# Erdős Problem 107

*References:*
- [erdosproblems.com/107](https://www.erdosproblems.com/107)
- [Wikipedia](https://en.wikipedia.org/wiki/Happy_ending_problem)
-/

open Filter
open EuclideanGeometry

namespace Erdos107

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain a convex $n$-gon. -/
def cardSet (n : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
  HasConvexNGon n pts }

/-- The function $f(n)$ specified in `erdos_107`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf (cardSet n)

/- Elementary reductions and general-position configurations. -/

lemma cardSet_upward_closed (n N M : ℕ) (hNM : N ≤ M)
    (hN : N ∈ cardSet n) : M ∈ cardSet n := by
  intro pts hcard hgen
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (hcard ▸ hNM)
  obtain ⟨t, htcard, hts, htconv⟩ := hN s hscard
    (Set.Triplewise.mono (Finset.coe_subset.mpr hs) hgen)
  exact ⟨t, htcard, hts.trans (Finset.coe_subset.mpr hs), htconv⟩

lemma f_eq_succ_iff (n k : ℕ) :
    f n = k + 1 ↔ k + 1 ∈ cardSet n ∧ k ∉ cardSet n :=
  Nat.sInf_upward_closed_eq_succ_iff (cardSet_upward_closed n) k

lemma hasConvexNGon_card_le {n : ℕ} {pts : Finset ℝ²}
    (h : HasConvexNGon n (pts : Set ℝ²)) : n ≤ pts.card := by
  obtain ⟨s, hs, hsub, _⟩ := h
  rw [← hs]
  exact Finset.card_le_card (Finset.coe_subset.mp hsub)

lemma not_cardSet_of_counterexample {n N : ℕ} (pts : Finset ℝ²)
    (hcard : pts.card = N) (hgen : NonTrilinear (pts : Set ℝ²))
    (hbad : ¬ HasConvexNGon n (pts : Set ℝ²)) : N ∉ cardSet n := by
  intro hN
  exact hbad (hN pts hcard hgen)

lemma f_ne_succ_of_counterexample {n k : ℕ} (pts : Finset ℝ²)
    (hcard : pts.card = k + 1) (hgen : NonTrilinear (pts : Set ℝ²))
    (hbad : ¬ HasConvexNGon n (pts : Set ℝ²)) : f n ≠ k + 1 := by
  intro heq
  exact not_cardSet_of_counterexample pts hcard hgen hbad ((f_eq_succ_iff n k).mp heq).1

lemma disproof_of_counterexample {n : ℕ} (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hcard : pts.card = 2 ^ (n - 2) + 1) (hgen : NonTrilinear (pts : Set ℝ²))
    (hbad : ¬ HasConvexNGon n (pts : Set ℝ²)) :
    ¬ (∀ m ≥ 3, f m = 2 ^ (m - 2) + 1) := by
  intro h
  exact f_ne_succ_of_counterexample pts hcard hgen hbad (h n hn)

lemma convexIndep_triple_of_not_collinear {a b c : ℝ²}
    (h : ¬ Collinear ℝ {a, b, c}) : ConvexIndep {a, b, c} := by
  have ha : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.mpr h
  have hc : ConvexIndependent ℝ ![a, b, c] := by
    intro s i hi
    exact (ha.mem_affineSpan_iff i s).mp (convexHull_subset_affineSpan _ hi)
  have hs : Set.range ![a, b, c] = {a, b, c} := by
    ext x
    simp [or_comm, or_left_comm]
  have hr := convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc.range
  simpa only [hs, ConvexIndep] using hr

lemma three_mem_cardSet : 3 ∈ cardSet 3 := by
  classical
  intro pts hcard hgen
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  refine ⟨{a, b, c}, by simp [hab, hac, hbc], Set.Subset.rfl, ?_⟩
  rw [Finset.coe_insert, Finset.coe_pair]
  apply convexIndep_triple_of_not_collinear
  exact hgen (by simp) (by simp) (by simp) hab hbc hac

lemma two_not_mem_cardSet_three : 2 ∉ cardSet 3 := by
  classical
  intro h
  let a : ℝ² := 0
  let b : ℝ² := EuclideanSpace.single 0 1
  have hab : a ≠ b := by
    intro heq
    have he := congrArg (fun p : ℝ² => p 0) heq
    norm_num [a, b, EuclideanSpace.single] at he
  have hcard : ({a, b} : Finset ℝ²).card = 2 := by simp [hab]
  have hgen : NonTrilinear (({a, b} : Finset ℝ²) : Set ℝ²) := by
    rw [Finset.coe_pair]
    exact Set.triplewise_pair _
  have hc := hasConvexNGon_card_le (h {a, b} hcard hgen)
  omega

lemma f_three : f 3 = 3 := by
  exact (f_eq_succ_iff 3 2).mpr ⟨three_mem_cardSet, two_not_mem_cardSet_three⟩

/-- Convex independence rules out collinear triples of distinct points. -/
lemma nonTrilinear_of_convexIndep {S : Set ℝ²} (hS : ConvexIndep S) :
    NonTrilinear S := by
  intro a ha b hb c hc hab hbc hac hcol
  have middle_not_mem (x y z : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : x ≠ y) (hyz : y ≠ z) (hbtw : Wbtw ℝ x y z) : False := by
    apply hS y hy
    apply convexHull_mono (s := {x, z}) (t := S \ {y}) ?_
    · simpa only [convexHull_pair] using hbtw.mem_segment
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨⟨hx, hxy⟩, ⟨hz, hyz.symm⟩⟩
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact middle_not_mem a b c ha hb hc hab hbc h
  · exact middle_not_mem b c a hb hc ha hbc hac.symm h
  · exact middle_not_mem c a b hc ha hb hac.symm hab h

/-- The parabola supplies general-position point sets of every finite cardinality. -/
noncomputable def parabolaPoint (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t ^ 2]

lemma parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro x y h
  exact congrArg (fun p : ℝ² => p 0) h

lemma parabola_convexIndep : ConvexIndep (Set.range parabolaPoint) := by
  rintro _ ⟨t, rfl⟩ h
  let L : ℝ² → ℝ := fun p => p 1 - 2 * t * p 0
  have hL : IsLinearMap ℝ L := by
    constructor
    · intro x y
      simp only [L, PiLp.add_apply]
      ring
    · intro c x
      simp only [L, PiLp.smul_apply, smul_eq_mul]
      ring
  have hsub : Set.range parabolaPoint \ {parabolaPoint t} ⊆
      {p : ℝ² | -(t ^ 2) < L p} := by
    rintro p ⟨⟨u, rfl⟩, hne⟩
    have hut : u ≠ t := by
      intro heq
      exact hne (by simp [heq])
    have hp : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hut)
    change -(t ^ 2) < u ^ 2 - 2 * t * u
    nlinarith
  have hp := convexHull_min hsub (convex_halfSpace_gt hL (-(t ^ 2))) h
  change -(t ^ 2) < t ^ 2 - 2 * t * t at hp
  nlinarith

lemma convexIndep_mono {S T : Set ℝ²} (h : S ⊆ T) (hT : ConvexIndep T) :
    ConvexIndep S := by
  intro a ha hmem
  exact hT a (h ha) (convexHull_mono (Set.sdiff_subset_sdiff_left h) hmem)

lemma exists_generalPosition_card (N : ℕ) :
    ∃ pts : Finset ℝ², pts.card = N ∧ NonTrilinear (pts : Set ℝ²) := by
  classical
  let g : ℕ → ℝ² := fun i => parabolaPoint i
  have hg : Function.Injective g := by
    intro i j hij
    exact_mod_cast (parabolaPoint_injective hij)
  refine ⟨(Finset.range N).image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg, Finset.card_range]
  · apply nonTrilinear_of_convexIndep
    apply convexIndep_mono (T := Set.range parabolaPoint) ?_ parabola_convexIndep
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i, rfl⟩

lemma not_mem_cardSet_of_lt {n N : ℕ} (hN : N < n) : N ∉ cardSet n := by
  obtain ⟨pts, hcard, hgen⟩ := exists_generalPosition_card N
  intro h
  have hle := hasConvexNGon_card_le (h pts hcard hgen)
  omega

lemma le_f_of_nonempty {n : ℕ} (h : (cardSet n).Nonempty) : n ≤ f n := by
  by_contra hn
  exact not_mem_cardSet_of_lt (Nat.lt_of_not_ge hn) (Nat.sInf_mem h)

lemma f_eq_zero_iff_cardSet_empty {n : ℕ} (hn : 0 < n) :
    f n = 0 ↔ cardSet n = ∅ := by
  rw [f, Nat.sInf_eq_zero]
  simp [not_mem_cardSet_of_lt hn]


/-- The threshold set is nonempty, so the natural-number infimum is a genuine minimum. -/
lemma cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty :=
  ESExistence.exists_convex_ngon n

lemma le_f (n : ℕ) : n ≤ f n := le_f_of_nonempty (cardSet_nonempty n)

lemma f_pos {n : ℕ} (hn : 0 < n) : 0 < f n := lt_of_lt_of_le hn (le_f n)

lemma f_le_choose (n : ℕ) : f n ≤ Nat.choose (n + n) n + 1 :=
  Nat.sInf_le (ESExistence.convex_ngon_of_card_choose n)

lemma f_mem_cardSet (n : ℕ) : f n ∈ cardSet n := Nat.sInf_mem (cardSet_nonempty n)

lemma mem_cardSet_iff (n N : ℕ) : N ∈ cardSet n ↔ f n ≤ N := by
  constructor
  · exact Nat.sInf_le
  · intro h
    exact cardSet_upward_closed n (f n) N h (f_mem_cardSet n)

/-- The classical binomial upper bound. -/
lemma f_le_classical_upper (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ Nat.choose ((n - 2) + (n - 2)) (n - 2) + 1 := by
  apply Nat.sInf_le
  intro pts hcard hgen
  have h := ESExistence.convex_ngon_add_two_of_card_choose (n - 2) pts hcard hgen
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ n)] using h

lemma sharp_predecessor_not_mem (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n - 2) ∉ cardSet n := by
  obtain ⟨pts, hcard, hgen, hbad⟩ := lower_bound_construction n hn
  exact not_cardSet_of_counterexample pts hcard hgen hbad

/-- The known sharp lower bound for the specified minimum. -/
lemma sharp_lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  by_contra h
  exact sharp_predecessor_not_mem n hn
    (cardSet_upward_closed n (f n) (2 ^ (n - 2)) (by omega) (f_mem_cardSet n))

/-- With the lower construction established, equality is precisely the sharp forcing bound. -/
lemma sharp_equality_iff (n : ℕ) (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔ 2 ^ (n - 2) + 1 ∈ cardSet n := by
  rw [f_eq_succ_iff]
  exact and_iff_left (sharp_predecessor_not_mem n hn)

lemma conjecture_iff_sharp_upper :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
    (∀ n ≥ 3, ∀ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²)) := by
  constructor
  · intro h n hn
    exact (sharp_equality_iff n hn).mp (h n hn)
  · intro h n hn
    exact (sharp_equality_iff n hn).mpr (h n hn)

lemma five_mem_cardSet_four : 5 ∈ cardSet 4 :=
  ESExistence.convex_ngon_four_of_card_five

lemma f_four : f 4 = 5 := by
  apply Nat.le_antisymm
  · exact Nat.sInf_le five_mem_cardSet_four
  · simpa using sharp_lower_bound 4 (by norm_num)

lemma nine_mem_cardSet_five : 9 ∈ cardSet 5 :=
  ESExistence.convex_ngon_five_of_card_nine

lemma f_five : f 5 = 9 := by
  apply Nat.le_antisymm
  · exact Nat.sInf_le nine_mem_cardSet_five
  · simpa using sharp_lower_bound 5 (by norm_num)

lemma sharp_equality_small (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    f n = 2 ^ (n - 2) + 1 := by
  interval_cases n
  · simpa using f_three
  · simpa using f_four
  · simpa using f_five

/-- The verified cases remove polygon sizes three, four, and five from the remaining problem. -/
lemma conjecture_iff_from_six :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
    (∀ n ≥ 6, f n = 2 ^ (n - 2) + 1) := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    by_cases hn' : n ≤ 5
    · exact sharp_equality_small n hn hn'
    · exact h n (by omega)

/-- A geometric half-subset lemma would suffice for the full sharp bound.
The half-subset hypothesis is not asserted here. -/
lemma conjecture_of_rank_halving
    (hhalf : ∀ n ≥ 3, ∀ pts : Finset ℝ²,
      NonTrilinear (pts : Set ℝ²) → ¬ HasConvexNGon (n + 1) (pts : Set ℝ²) →
      ∃ s : Finset ℝ², s ⊆ pts ∧ pts.card ≤ 2 * s.card ∧
        ¬ HasConvexNGon n (s : Set ℝ²)) :
    ∀ n ≥ 3, f n = 2 ^ (n - 2) + 1 := by
  have hbound : ∀ n ≥ 3, ∀ pts : Finset ℝ²,
      NonTrilinear (pts : Set ℝ²) → ¬ HasConvexNGon n (pts : Set ℝ²) →
      pts.card ≤ 2 ^ (n - 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro pts hgen hbad
      have hsmall : pts.card < 3 := by
        by_contra h
        exact hbad (cardSet_upward_closed 3 3 pts.card (by omega)
          three_mem_cardSet pts rfl hgen)
      norm_num
      omega
    | succ n hn ih =>
      intro pts hgen hbad
      obtain ⟨s, hs, hsize, hsbad⟩ := hhalf n hn pts hgen hbad
      have hsubgen := Set.Triplewise.mono (Finset.coe_subset.mpr hs) hgen
      have hscard := ih s hsubgen hsbad
      have hp : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [hp, pow_succ]
      omega
  apply conjecture_iff_sharp_upper.mpr
  intro n hn pts hcard hgen
  by_contra hbad
  have hsize := hbound n hn pts hgen hbad
  omega

/-- An unrestricted binary rank-lowering partition implies the half-subset
hypothesis. Unlike restricted line or canonical cuts, no such planar partition
is presumed to exist in this theorem. -/
lemma conjecture_of_rank_partition
    (hpart : ∀ n ≥ 3, ∀ pts : Finset ℝ²,
      NonTrilinear (pts : Set ℝ²) → ¬ HasConvexNGon (n + 1) (pts : Set ℝ²) →
      ∃ a b : Finset ℝ², a ∪ b = pts ∧
        ¬ HasConvexNGon n (a : Set ℝ²) ∧ ¬ HasConvexNGon n (b : Set ℝ²)) :
    ∀ n ≥ 3, f n = 2 ^ (n - 2) + 1 := by
  apply conjecture_of_rank_halving
  intro n hn pts hgen hbad
  obtain ⟨a, b, hab, ha, hb⟩ := hpart n hn pts hgen hbad
  have hcard : pts.card ≤ a.card + b.card := by
    rw [← hab]
    exact Finset.card_union_le _ _
  by_cases hle : a.card ≤ b.card
  · exact ⟨b, hab ▸ Finset.subset_union_right, by omega, hb⟩
  · exact ⟨a, hab ▸ Finset.subset_union_left, by omega, ha⟩

/-- A disproof is equivalent to an actual general-position configuration at the proposed size. -/
lemma neg_conjecture_iff_counterexample :
    ¬ (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
    ∃ n, 3 ≤ n ∧ ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 ∧
      NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) := by
  rw [conjecture_iff_sharp_upper]
  push Not
  rfl

/-- Any failure has a first polygon size. At that size, every subset at the
previous conjectured threshold already contains a polygon of the previous size.
This is a consequence of minimality, not an assumed rank-reduction property. -/
lemma first_counterexample
    (hfail : ¬ (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1)) :
    ∃ n, 6 ≤ n ∧
      (∀ m, 3 ≤ m → m < n → f m = 2 ^ (m - 2) + 1) ∧
      ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 ∧
        NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) ∧
        ∀ s : Finset ℝ², s ⊆ pts → 2 ^ (n - 3) + 1 ≤ s.card →
          HasConvexNGon (n - 1) (s : Set ℝ²) := by
  classical
  have hex : ∃ n, 3 ≤ n ∧ f n ≠ 2 ^ (n - 2) + 1 := by
    by_contra h
    apply hfail
    intro n hn
    by_contra hne
    exact h ⟨n, hn, hne⟩
  let n := Nat.find hex
  have hn : 3 ≤ n ∧ f n ≠ 2 ^ (n - 2) + 1 := Nat.find_spec hex
  have hsmall (m : ℕ) (hm : 3 ≤ m) (hmn : m < n) :
      f m = 2 ^ (m - 2) + 1 := by
    by_contra h
    exact Nat.find_min hex hmn ⟨hm, h⟩
  have hn6 : 6 ≤ n := by
    by_contra h
    exact hn.2 (sharp_equality_small n hn.1 (by omega))
  have hnot : ¬ ∀ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
    intro h
    exact hn.2 ((sharp_equality_iff n hn.1).mpr h)
  push Not at hnot
  obtain ⟨pts, hcard, hgen, hbad⟩ := hnot
  refine ⟨n, hn6, hsmall, pts, hcard, hgen, hbad, ?_⟩
  intro s hs hscard
  have hprev := (sharp_equality_iff (n - 1) (by omega)).mp
    (hsmall (n - 1) (by omega) (by omega))
  have he : n - 1 - 2 = n - 3 := by omega
  rw [he] at hprev
  exact cardSet_upward_closed (n - 1) (2 ^ (n - 3) + 1) s.card hscard hprev
    s rfl (Set.Triplewise.mono (Finset.coe_subset.mpr hs) hgen)

/--
Let $f(n)$ be minimal such that any $f(n)$ points in $ℝ^2$, no three on a line,
contain $n$ points which form the vertices of a convex $n$-gon.
Prove that $f(n) = 2^{n-2} + 1$.
-/
theorem erdos_107 : ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  sorry

namespace variants

end Erdos107.variants

theorem Erdos107.erdos_107.disproof : ¬ (type_of% @Erdos107.erdos_107) := sorry
