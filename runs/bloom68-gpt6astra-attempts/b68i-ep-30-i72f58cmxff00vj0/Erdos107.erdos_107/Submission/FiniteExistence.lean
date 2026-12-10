import Submission.LowerBound
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import Mathlib.Combinatorics.Pigeonhole

/-!
# Finite Erdős--Szekeres existence

Every sufficiently large finite planar set with no three collinear points contains
`n` points in convex position. The bound here is deliberately non-optimal:
`tripleRamseyBound n = linkBound (2*n)`, where
`linkBound 0 = 0` and `linkBound (k+1) = choose (2*linkBound k) (linkBound k) + 1`.

Repeated applications of the two-color graph Ramsey theorem produce a set on which
the color of a triple depends only on its least vertex. Pigeonholing those colors
gives a homogeneous triple set. Signed coordinate determinants color the triples;
the sum of the two incident-edge determinants strictly separates each selected
vertex from the convex hull of the others.

The main theorem is `Erdos107FiniteExistence.finite_existence`. Combined with the
checked lower construction, `sharp_numeric_lower_bound` and `minimum_ne_zero`
apply to exactly the set of admissible cardinalities used in `Submission.Spec`,
without importing or modifying that file. No sharp upper bound is asserted.
-/

open EuclideanGeometry Erdos107LowerBound

namespace Erdos107FiniteExistence

noncomputable section


/-- A deliberately generous bound for a sequence with homogeneous forward links. -/
def linkBound : ℕ → ℕ
  | 0 => 0
  | k + 1 => (linkBound k + linkBound k).choose (linkBound k) + 1

/-- On this subset, the color of an increasing triple depends only on its first vertex. -/
theorem exists_homogeneous_links (k : ℕ) :
    ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)),
      linkBound k ≤ V.card →
      ∃ S ⊆ V, S.card = k ∧ ∃ d : Fin m → Bool,
        ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → c {i, j, l} = d i := by
  classical
  induction k with
  | zero =>
    intro m c V hV
    exact ⟨∅, Finset.empty_subset _, by simp, fun _ => false, by simp⟩
  | succ k ih =>
    intro m c V hV
    have hVpos : V.Nonempty := Finset.card_pos.mp (by simp only [linkBound] at hV; omega)
    let a := V.min' hVpos
    have ha : a ∈ V := V.min'_mem hVpos
    have hsize : (linkBound k + linkBound k).choose (linkBound k) ≤ (V.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      simp only [linkBound] at hV
      omega
    have hram := Combinatorics.Diagonal.hasRamseyProperty_choose (linkBound k) (linkBound k)
      (fun e => c (insert a e)) (V.erase a) hsize
    have hex : ∃ T ⊆ V.erase a, T.card = linkBound k ∧ ∃ b : Bool,
        ∀ e ⊆ T, e.card = 2 → c (insert a e) = b := by
      rcases hram with ⟨T, hT, hcard, hmono⟩ | ⟨T, hT, hcard, hmono⟩
      · exact ⟨T, hT, hcard, false, hmono⟩
      · exact ⟨T, hT, hcard, true, hmono⟩
    obtain ⟨T, hT, hcard, b, hb⟩ := hex
    obtain ⟨S, hS, hScard, d, hd⟩ := ih c T hcard.ge
    have hSV : S ⊆ V := hS.trans (hT.trans (Finset.erase_subset _ _))
    have haS : a ∉ S := fun h => (Finset.mem_erase.mp (hT (hS h))).1 rfl
    have hnew : insert a S ⊆ V := Finset.insert_subset ha hSV
    refine ⟨insert a S, hnew, ?_, fun i => if i = a then b else d i, ?_⟩
    · rw [Finset.card_insert_of_notMem haS, hScard]
    · intro i hi j hj l hl hij hjl
      have hai : a ≤ i := V.min'_le i (hnew hi)
      have hja : j ≠ a := ne_of_gt (lt_of_le_of_lt hai hij)
      have hla : l ≠ a := ne_of_gt (lt_of_le_of_lt hai (hij.trans hjl))
      have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hja
      have hlS : l ∈ S := (Finset.mem_insert.mp hl).resolve_left hla
      by_cases hia : i = a
      · subst i
        simp only [ite_true]
        apply hb {j, l}
        · exact Finset.insert_subset (hS hjS) (Finset.singleton_subset_iff.mpr (hS hlS))
        · simp [ne_of_lt hjl]
      · simp only [if_neg hia]
        exact hd i ((Finset.mem_insert.mp hi).resolve_left hia) j hjS l hlS hij hjl

/-- A finite (non-optimal) two-color triple Ramsey bound. -/
def tripleRamseyBound (n : ℕ) : ℕ := linkBound (2 * n)

/-- Every two-coloring of triples on this many vertices has a homogeneous `n`-subset. -/
theorem finite_triple_ramsey (n : ℕ)
    (c : Finset (Fin (tripleRamseyBound n)) → Bool) :
    ∃ S : Finset (Fin (tripleRamseyBound n)), S.card = n ∧ ∃ b : Bool,
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → c {i, j, k} = b := by
  classical
  obtain ⟨S, _, hScard, d, hd⟩ := exists_homogeneous_links (2 * n) (m := tripleRamseyBound n) c Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; exact le_rfl)
  obtain ⟨b, _, hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := S) (t := Finset.univ) (f := d) (n := n)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simp [hScard])
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hb
  refine ⟨T, hTcard, b, ?_⟩
  intro i hi j hj k hk hij hjk
  have hi' := Finset.mem_filter.mp (hT hi)
  have hj' := Finset.mem_filter.mp (hT hj)
  have hk' := Finset.mem_filter.mp (hT hk)
  exact (hd i hi'.1 j hj'.1 k hk'.1 hij hjk).trans hi'.2



/-- Zero determinant implies collinearity, without any nonvertical-pair assumption. -/
theorem collinear_of_orient_zero {a b c : ℝ²} (hab : a ≠ b)
    (h : orient a b c = 0) : Collinear ℝ ({a, b, c} : Set ℝ²) := by
  by_cases hx : a 0 ≠ b 0
  · exact collinear_of_orient_eq_zero hx h
  have hx : a 0 = b 0 := not_ne_iff.mp hx
  have hy : a 1 ≠ b 1 := by
    intro hy
    apply hab
    ext i
    fin_cases i <;> assumption
  have hdy : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hy.symm
  have hc : c ∈ affineSpan ℝ ({a, b} : Set ℝ²) := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module']
      field_simp [hdy]
      unfold orient at h
      nlinarith [h]
    · simp [AffineMap.lineMap_apply_module']
      field_simp
      ring
  convert collinear_insert_of_mem_affineSpan_pair hc using 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- General position forces every determinant on distinct points to be nonzero. -/
theorem orient_ne_zero {S : Set ℝ²} (hS : NonTrilinear S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : orient a b c ≠ 0 := by
  intro h
  exact hS ha hb hc hab hbc hac (collinear_of_orient_zero hab h)

/-- Consecutive edges, including the closing edge, in the cyclic order on `Fin n`. -/
def CyclicEdge {n : ℕ} (i j : Fin n) : Prop :=
  j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0)

/-- All other vertices lie strictly on one side of every cyclic edge. -/
theorem cyclicEdge_orient_pos {n : ℕ} {p : Fin n → ℝ²} {s : ℝ}
    (h : ∀ i j k, i < j → j < k → 0 < s * orient (p i) (p j) (p k))
    {i j k : Fin n} (he : CyclicEdge i j) (hki : k ≠ i) (hkj : k ≠ j) :
    0 < s * orient (p i) (p j) (p k) := by
  rcases he with he | ⟨hi, hj⟩
  · by_cases hk : k < i
    · rw [orient_rotate (p k) (p i) (p j)]
      exact h k i j hk (by omega)
    · exact h i j k (by omega) (by omega)
  · rw [← orient_rotate (p i) (p j) (p k)]
    exact h j k i (by omega) (by omega)

/-- The two neighbors of a vertex are distinct when there are at least three vertices. -/
theorem exists_cyclic_neighbors {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ a b : Fin n, CyclicEdge a i ∧ CyclicEdge i b ∧ a ≠ b ∧ a ≠ i ∧ b ≠ i := by
  by_cases hi : i.val = 0
  · refine ⟨⟨n - 1, by omega⟩, ⟨1, by omega⟩, Or.inr ⟨by simp; omega, hi⟩,
      Or.inl (by simp; omega), ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> (simp at this; all_goals omega)
  · by_cases hl : i.val + 1 = n
    · refine ⟨⟨i.val - 1, by omega⟩, ⟨0, by omega⟩, Or.inl (by simp; omega),
        Or.inr ⟨hl, rfl⟩, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> (simp at this; all_goals omega)
    · refine ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩,
        Or.inl (by simp; omega), Or.inl rfl, ?_, ?_, ?_⟩ <;>
        intro h <;> have := congrArg Fin.val h <;> (simp at this; all_goals omega)

/-- The sum of two signed edge determinants defines an open convex halfspace. -/
theorem convex_corner (a p b : ℝ²) (s : ℝ) :
    Convex ℝ {z : ℝ² | 0 < s * orient a p z + s * orient p b z} := by
  let L : ℝ² → ℝ := fun z => s * ((p 0 - a 0) * z 1 - (p 1 - a 1) * z 0) +
    s * ((b 0 - p 0) * z 1 - (b 1 - p 1) * z 0)
  have hL : IsLinearMap ℝ L := by
    constructor
    · intro x y
      simp [L, PiLp.add_apply]
      ring
    · intro t x
      simp [L, PiLp.smul_apply]
      ring
  have heq : {z : ℝ² | 0 < s * orient a p z + s * orient p b z} =
      {z : ℝ² | L p < L z} := by
    ext z
    change (0 < s * orient a p z + s * orient p b z) ↔ L p < L z
    dsimp [L]
    unfold orient
    constructor <;> intro h <;> nlinarith
  rw [heq]
  exact convex_halfSpace_gt hL (L p)

/-- Homogeneous nonzero orientation of all increasing triples certifies the actual
library definition `ConvexIndep`, in either orientation. -/
theorem convexIndep_of_signed_orient {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²) (s : ℝ)
    (h : ∀ i j k, i < j → j < k → 0 < s * orient (p i) (p j) (p k)) :
    ConvexIndep (Set.range p) := by
  rintro x ⟨i, rfl⟩ hmem
  obtain ⟨a, b, hai, hib, hab, ha, hb⟩ := exists_cyclic_neighbors hn i
  have hedge : ∀ {u v : Fin n}, CyclicEdge u v → ∀ k,
      0 ≤ s * orient (p u) (p v) (p k) := by
    intro u v huv k
    by_cases hku : k = u
    · subst k; simp
    by_cases hkv : k = v
    · subst k; simp
    exact (cyclicEdge_orient_pos h huv hku hkv).le
  have hsub : Set.range p \ {p i} ⊆
      {z : ℝ² | 0 < s * orient (p a) (p i) z + s * orient (p i) (p b) z} := by
    rintro z ⟨⟨k, rfl⟩, hki⟩
    have hki' : k ≠ i := by intro he; subst k; exact hki rfl
    by_cases hka : k = a
    · have hp := cyclicEdge_orient_pos h hib hki' (by simpa [hka] using hab)
      exact add_pos_of_nonneg_of_pos (hedge hai k) hp
    · exact add_pos_of_pos_of_nonneg (cyclicEdge_orient_pos h hai hka hki') (hedge hib k)
  have hh := convexHull_min hsub (convex_corner (p a) (p i) (p b) s) hmem
  simp at hh


/-- A subset is colored positive exactly when all of its increasing triples are positive. -/
def orientationColor {m : ℕ} (p : Fin m → ℝ²) (e : Finset (Fin m)) : Bool :=
  @decide (∀ i ∈ e, ∀ j ∈ e, ∀ k ∈ e, i < j → j < k →
    0 < orient (p i) (p j) (p k)) (Classical.propDecidable _)

theorem orientationColor_triple {m : ℕ} (p : Fin m → ℝ²) {i j k : Fin m}
    (hij : i < j) (hjk : j < k) :
    orientationColor p {i, j, k} = decide (0 < orient (p i) (p j) (p k)) := by
  classical
  unfold orientationColor
  congr 1
  apply propext
  constructor
  · intro h
    exact h i (by simp) j (by simp) k (by simp) hij hjk
  · intro h a ha b hb c hc hab hbc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | exact h | omega

/-- The explicit finite Ramsey bound guarantees a convex `n`-gon. -/
theorem hasConvexNGon_of_card (n : ℕ) (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hcard : pts.card = tripleRamseyBound n) (hpts : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon n pts := by
  classical
  let e : Fin (tripleRamseyBound n) ≃ pts := (Finset.equivFinOfCardEq hcard).symm
  let p : Fin (tripleRamseyBound n) → ℝ² := fun i => (e i).val
  have hpinj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hpmem : ∀ i, p i ∈ pts := fun i => (e i).property
  obtain ⟨S, hScard, b, hS⟩ := finite_triple_ramsey n (orientationColor p)
  let q : Fin n → ℝ² := fun i => p (S.orderEmbOfFin hScard i)
  have hqinj : Function.Injective q := hpinj.comp (S.orderEmbOfFin hScard).injective
  have hqmem : ∀ i, q i ∈ pts := fun i => hpmem _
  have hcolor : ∀ i j k : Fin n, i < j → j < k →
      decide (0 < orient (q i) (q j) (q k)) = b := by
    intro i j k hij hjk
    have hij' := (S.orderEmbOfFin hScard).strictMono hij
    have hjk' := (S.orderEmbOfFin hScard).strictMono hjk
    exact (orientationColor_triple p hij' hjk').symm.trans
      (hS _ (S.orderEmbOfFin_mem hScard i) _ (S.orderEmbOfFin_mem hScard j)
        _ (S.orderEmbOfFin_mem hScard k) hij' hjk')
  have hne : ∀ i j k : Fin n, i < j → j < k → orient (q i) (q j) (q k) ≠ 0 := by
    intro i j k hij hjk
    exact orient_ne_zero hpts (hqmem i) (hqmem j) (hqmem k)
      (fun h => (ne_of_lt hij) (hqinj h)) (fun h => (ne_of_lt hjk) (hqinj h))
      (fun h => (ne_of_lt (hij.trans hjk)) (hqinj h))
  have hconv : ConvexIndep (Set.range q) := by
    cases b
    · apply convexIndep_of_signed_orient hn q (-1)
      intro i j k hij hjk
      have hle : orient (q i) (q j) (q k) ≤ 0 :=
        le_of_not_gt (of_decide_eq_false (hcolor i j k hij hjk))
      have hnz := hne i j k hij hjk
      simp only [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne hle hnz)
    · apply convexIndep_of_signed_orient hn q 1
      intro i j k hij hjk
      simpa only [one_mul] using of_decide_eq_true (hcolor i j k hij hjk)
  refine ⟨Finset.univ.image q, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hqmem i
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hconv

/-- Finite upper existence, with exactly the planar definitions used in the problem. -/
theorem finite_existence (n : ℕ) (hn : 3 ≤ n) :
    ∃ N : ℕ, ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n pts :=
  ⟨tripleRamseyBound n, hasConvexNGon_of_card n hn⟩

/-- The actual set of admissible cardinalities is nonempty. -/
theorem admissible_nonempty (n : ℕ) (hn : 3 ≤ n) :
    {N : ℕ | ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n pts}.Nonempty :=
  finite_existence n hn

/-- Every admissible cardinality is strictly larger than the lower construction. -/
theorem lower_bound_of_admissible (n : ℕ) (hn : 3 ≤ n) {N : ℕ}
    (hN : ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n pts) :
    2 ^ (n - 2) + 1 ≤ N := by
  classical
  by_contra hle
  have hsmall : N ≤ 2 ^ (n - 2) := by omega
  obtain ⟨pts, hcard, hgen, hbad⟩ := Erdos107LowerBound.exists_lower_bound n hn
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq (hsmall.trans_eq hcard.symm)
  have hsub : (T : Set ℝ²) ⊆ pts := Finset.coe_subset.mpr hT
  obtain ⟨U, hUcard, hUsub, hUconv⟩ := hN T hTcard (Set.Triplewise.mono hsub hgen)
  exact hbad ⟨U, hUcard, hUsub.trans hsub, hUconv⟩

/-- The sharp numerical lower bound for the minimum in the problem statement.
Unfolding `Erdos107.f` and `Erdos107.cardSet` makes this exactly `2^(n-2)+1 ≤ f n`. -/
theorem sharp_numeric_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ≤ sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts} :=
  lower_bound_of_admissible n hn (Nat.sInf_mem (admissible_nonempty n hn))

/-- In particular, the natural-number infimum is not the empty-set default zero. -/
theorem minimum_ne_zero (n : ℕ) (hn : 3 ≤ n) :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts} ≠ 0 := by
  have h := sharp_numeric_lower_bound n hn
  exact ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) h)

end

end Erdos107FiniteExistence
