import Submission.Geometry

/-!
# From planar point sets to marked meetings

After a generic shear, use the first coordinate as velocity and the second as intercept.
No five collinear means no five dual lines at any meeting. Two of the four velocities
of a marked meeting determine it, so few meetings have two velocities nearby in rank.
This allows selection of a fixed ordered quadruple of velocity buckets. The final
`asymp` lemma takes the line-count definition as a parameter to avoid any dependence on
the entry module.
-/

/- Interface for separating many ordered four-tuples by four disjoint intervals. -/
namespace Four

/-- Many four-tuples on ordered reals with pair multiplicity one can be separated into four intervals. -/
def BucketLemma : Prop := ∀ δ : ℝ, 0 < δ → ∃ δ' : ℝ, 0 < δ' ∧ ∃ N : ℕ,
  ∀ n ≥ N, ∀ {ι : Type} (E : Finset ι) (S : Finset ℝ) (u : ι → Finset ℝ),
  S.card ≤ n → δ * (n : ℝ)^2 ≤ E.card →
  (∀ i ∈ E, u i ⊆ S ∧ (u i).card = 4) →
  (∀ i ∈ E, ∀ j ∈ E, ∀ x ∈ u i, x ∈ u j → ∀ y ∈ u i, y ∈ u j → x ≠ y → i = j) →
  ∃ P : Finset ι, P ⊆ E ∧ δ' * (n : ℝ)^2 ≤ P.card ∧ ∃ A : Slot → Finset ℝ,
    (∀ i j : Slot, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) ∧
    (∀ i ∈ P, ∀ k, ∃ x ∈ A k, x ∈ u i)

end Four

/- Ordered quantile selection for four-tuples with pair multiplicity one. -/

namespace Four

noncomputable section
open Finset

private def bucketRank (S : Finset ℝ) (x : ℝ) : ℕ :=
  (S.filter fun y => y < x).card

private lemma bucketRank_strictMonoOn (S : Finset ℝ) : StrictMonoOn (bucketRank S) S := by
  intro x hx y _ hxy
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hzS, hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzS, hzx.trans hxy⟩
  · intro h
    have hxx : x ∈ S.filter (· < x) := h (mem_filter.mpr ⟨hx, hxy⟩)
    exact (lt_irrefl x) (mem_filter.mp hxx).2

private def bucket (S : Finset ℝ) (m : ℕ) (x : ℝ) : ℕ := bucketRank S x / m

private lemma bucket_mono (S : Finset ℝ) (m : ℕ) : MonotoneOn (bucket S m) S := by
  intro x hx y hy hxy
  exact Nat.div_le_div_right ((bucketRank_strictMonoOn S).monotoneOn hx hy hxy)

private lemma bucket_lt {S : Finset ℝ} {n K : ℕ} (hS : S.card ≤ n) (hK : 0 < K) (x : ℝ) :
    bucket S (n / K + 1) x < K := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos (n / K))).mpr
  exact ((card_filter_le S (· < x)).trans hS).trans_lt (Nat.lt_mul_div_succ n hK)

/-- Record a colliding pair by its first element and just the residue of the second rank.
The first element determines the quotient, so this record recovers the pair and hence the tuple. -/
private lemma card_collisions {ι : Type} {E : Finset ι} {S : Finset ℝ} {u : ι → Finset ℝ}
    {m : ℕ} (hm : 0 < m) (hsub : ∀ i ∈ E, u i ⊆ S)
    (huniq : ∀ i ∈ E, ∀ j ∈ E, ∀ x ∈ u i, x ∈ u j → ∀ y ∈ u i, y ∈ u j → x ≠ y → i = j)
    (B : Finset ι) (hB : B ⊆ E) (hbad : ∀ i ∈ B, ¬ Set.InjOn (bucket S m) (u i)) :
    B.card ≤ S.card * m := by
  have hpair : ∀ i : B, ∃ x y : ℝ, x ∈ u i ∧ y ∈ u i ∧
      bucket S m x = bucket S m y ∧ x ≠ y := by
    intro i
    have h := hbad i i.property
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨x, hx, y, hy, heq, hne⟩ := h
    exact ⟨x, y, hx, hy, heq, hne⟩
  choose x y hx hy heq hne using hpair
  let q : B → S × Fin m := fun i =>
    (⟨x i, hsub i (hB i.property) (hx i)⟩, ⟨bucketRank S (y i) % m, Nat.mod_lt _ hm⟩)
  have hq : Function.Injective q := by
    intro i j h
    have h₁ : x i = x j := congrArg (fun p : S × Fin m => p.1.val) h
    have hmod : bucketRank S (y i) % m = bucketRank S (y j) % m :=
      congrArg (fun p : S × Fin m => p.2.val) h
    have hdiv : bucket S m (y i) = bucket S m (y j) := by rw [← heq i, h₁, heq j]
    have h₂ : y i = y j := (bucketRank_strictMonoOn S).injOn
      (hsub i (hB i.property) (hy i)) (hsub j (hB j.property) (hy j))
      ((Nat.ext_div_mod_iff m _ _).mpr ⟨hdiv, hmod⟩)
    exact Subtype.ext (huniq i (hB i.property) j (hB j.property)
      (x i) (hx i) (by rw [h₁]; exact hx j) (y i) (hy i) (by rw [h₂]; exact hy j) (hne i))
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective q hq

/-- For large enough `K`, collisions consume at most half the given density. -/
private lemma collision_bound {n K : ℕ} {δ : ℝ} (hK : 0 < K) (hn : K ≤ n) (hδK : 4 ≤ δ * K) :
    ((n * (n / K + 1) : ℕ) : ℝ) ≤ δ / 2 * (n : ℝ)^2 := by
  have hwidth : K * (n / K + 1) ≤ 2 * n := by
    rw [mul_add, mul_one, two_mul]
    exact Nat.add_le_add (Nat.mul_div_le n K) hn
  have hw : (K : ℝ) * ↑(n / K + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hwidth
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ hK'
  calc
    _ = (n : ℝ) * (K * ↑(n / K + 1)) := by ring
    _ ≤ n * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 4 * ((n : ℝ)^2 / 2) := by ring
    _ ≤ δ * K * ((n : ℝ)^2 / 2) := mul_le_mul_of_nonneg_right hδK (by positivity)
    _ = _ := by ring

/-- A common set of four bucket indices can be found at a cost of at most `K^4`. -/
private lemma common_bucket_pattern {ι : Type} {G : Finset ι} {u : ι → Finset ℝ}
    {K : ℕ} {f : ℝ → ℕ} (hK : 4 ≤ K) (hf : ∀ x, f x < K)
    (hG : ∀ i ∈ G, (u i).card = 4 ∧ Set.InjOn f (u i))
    {b : ℝ} (hb : 0 ≤ b) (hsize : (K : ℝ)^4 * b ≤ G.card) :
    ∃ s : Finset ℕ, s.card = 4 ∧ b ≤ (G.filter fun i => (u i).image f = s).card := by
  let t := powersetCard 4 (range K)
  have hmap : ∀ i ∈ G, (u i).image f ∈ t := by
    intro i hi
    refine mem_powersetCard.mpr ⟨?_, (card_image_of_injOn (hG i hi).2).trans (hG i hi).1⟩
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (hf x)
  have ht : t.Nonempty := powersetCard_nonempty.mpr (by simpa using hK)
  have htcard : (t.card : ℝ) ≤ (K : ℝ)^4 := by
    dsimp [t]
    rw [card_powersetCard, card_range]
    exact_mod_cast Nat.choose_le_pow K 4
  have havg : t.card • b ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right htcard hb).trans hsize
  obtain ⟨s, hs, hmany⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun i => (u i).image f) hmap ht havg
  exact ⟨s, (mem_powersetCard.mp hs).2, hmany⟩

/-- Partition by rank, discard tuples with a repeated bucket, and retain a common pattern. -/
theorem bucketLemma : BucketLemma := by
  intro δ hδ
  obtain ⟨K, h⟩ := exists_nat_gt (max (4 : ℝ) (4 / δ))
  have h4 : 4 ≤ K := by
    have : (4 : ℝ) ≤ K := (le_max_left _ _).trans h.le
    exact_mod_cast this
  have hK : 0 < K := lt_of_lt_of_le (by decide : 0 < 4) h4
  have hδK : 4 ≤ δ * K := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans h.le)
  let δ' := (δ / 2) / (K : ℝ)^4
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  refine ⟨δ', hδ', K, ?_⟩
  intro n hn ι E S u hS hE hu huniq
  let m := n / K + 1
  let good := fun i => Set.InjOn (bucket S m) (u i)
  let G := E.filter good
  let B := E.filter (fun i => ¬ good i)
  have hB : B.card ≤ n * m := by
    refine (card_collisions (m := m) (S := S) (Nat.succ_pos _) (fun i hi => (hu i hi).1)
      huniq B (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)).trans ?_
    exact Nat.mul_le_mul_right _ hS
  have hBr : (B.card : ℝ) ≤ δ / 2 * (n : ℝ)^2 :=
    (Nat.cast_le.mpr hB).trans (collision_bound hK hn hδK)
  have hsum : (G.card : ℝ) + B.card = E.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := E) good
  have hsize : (K : ℝ)^4 * (δ' * (n : ℝ)^2) ≤ G.card := by
    have hc : (K : ℝ)^4 * δ' = δ / 2 := mul_div_cancel₀ _ (by positivity)
    rw [← mul_assoc, hc]
    linarith only [hsum, hE, hBr]
  have hgood : ∀ i ∈ G, (u i).card = 4 ∧ Set.InjOn (bucket S m) (u i) := by
    intro i hi
    obtain ⟨hi, hinj⟩ := mem_filter.mp hi
    exact ⟨(hu i hi).2, hinj⟩
  obtain ⟨s, hs, hmany⟩ := common_bucket_pattern h4 (bucket_lt hS hK) hgood
    (by positivity) hsize
  let a := s.orderEmbOfFin hs
  refine ⟨G.filter (fun i => (u i).image (bucket S m) = s),
    (filter_subset _ _).trans (filter_subset _ _), hmany,
    fun k => S.filter (fun x => bucket S m x = a k), ?_, ?_⟩
  · intro i j hij x hx y hy
    obtain ⟨hx, hxi⟩ := mem_filter.mp hx
    obtain ⟨hy, hyj⟩ := mem_filter.mp hy
    by_contra! hyx
    have hle := bucket_mono S m hy hx hyx
    rw [hyj, hxi] at hle
    exact (not_lt_of_ge hle) (a.strictMono hij)
  · intro i hi k
    obtain ⟨hi, hfi⟩ := mem_filter.mp hi
    have hki : a k ∈ (u i).image (bucket S m) := by
      rw [hfi]
      exact orderEmbOfFin_mem s hs k
    obtain ⟨x, hx, hxk⟩ := mem_image.mp hki
    exact ⟨x, mem_filter.mpr ⟨(hu i (mem_filter.mp hi).1).1 hx, hxk⟩, hx⟩

end
end Four

/- Convert finite planar configurations to ordered tables by shearing and point-line duality. -/

namespace Four
noncomputable section
open EuclideanGeometry Finset

namespace Planar

/-- First coordinate after a shear, used as the slope of the dual line. -/
private def v (c : ℝ) (p : ℝ²) : ℝ := p 0 + c * p 1

private def dualLine (c : ℝ) (p : ℝ²) : P := (v c p, p 1)

private def fiber (c : ℝ) (z : P) : Set ℝ² := {p | Hits (dualLine c p) z}

/-- Exclude the finitely many shears for which two different points have equal slope. -/
private lemma exists_shear {S : Set ℝ²} (hS : S.Finite) : ∃ c : ℝ, Set.InjOn (v c) S := by
  let bad (x : ℝ² × ℝ²) := (x.2 0 - x.1 0) / (x.1 1 - x.2 1)
  obtain ⟨c, hc⟩ := ((hS.prod hS).image bad).exists_notMem
  refine ⟨c, ?_⟩
  intro p hp q hq he
  unfold v at he
  by_cases h : p 1 = q 1
  · apply PiLp.ext
    intro i
    fin_cases i
    · rw [h] at he
      exact add_right_cancel he
    · exact h
  · exfalso
    apply hc
    refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
    change (q 0 - p 0) / (p 1 - q 1) = c
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linear_combination -he

/-- A dual point gives a collinear set in the original plane, parametrized by `v c p`. -/
private lemma collinear_fiber (c : ℝ) (z : P) : Collinear ℝ (fiber c z) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[-c * z.2, z.2], !₂[1 + c * z.1, -z.1], ?_⟩
  intro p hp
  change z.2 = p 1 + z.1 * v c p at hp
  refine ⟨v c p, PiLp.ext ?_⟩
  intro i
  fin_cases i
  · change p 0 = v c p * (1 + c * z.1) + -c * z.2
    rw [hp]
    unfold v
    ring
  · change p 1 = v c p * -z.1 + z.2
    rw [hp]
    ring

/-- The primal line through two points is exactly the fiber of their dual intersection. -/
private lemma realize_pair {c : ℝ} {p q : ℝ²} (hne : v c p ≠ v c q) :
    ∃ z, (affineSpan ℝ {p, q} : Set ℝ²) = fiber c z := by
  let t := (q 1 - p 1) / (v c p - v c q)
  let z : P := (t, p 1 + t * v c p)
  have hp : z.2 = p 1 + z.1 * v c p := rfl
  have hq : z.2 = q 1 + z.1 * v c q := by
    have ht : z.1 * (v c p - v c q) = q 1 - p 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    rw [hp]
    linear_combination ht
  refine ⟨z, Set.Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨a, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    rw [AffineMap.lineMap_apply_module]
    change z.2 = ((1 - a) • p + a • q) 1 + z.1 * v c ((1 - a) • p + a • q)
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    linear_combination (1 - a) * hp + a * hq
  · have hspan := (collinear_fiber c z).affineSpan_eq_of_ne (p₁ := p) (p₂ := q)
      hp hq (fun he => hne (congrArg (v c) he))
    rw [hspan]
    exact subset_affineSpan ℝ _

/-- Slopes belonging to the marked points of a primal line. -/
private def marks {S : Set ℝ²} (hS : S.Finite) (c : ℝ) (l : AffineSubspace ℝ ℝ²) : Finset ℝ :=
  (hS.inter_of_right (l : Set ℝ²)).toFinset.image (v c)

private lemma mem_marks {S : Set ℝ²} {hS : S.Finite} {c x : ℝ} {l : AffineSubspace ℝ ℝ²} :
    x ∈ marks hS c l ↔ ∃ p, (p ∈ l ∧ p ∈ S) ∧ v c p = x := by
  simp only [marks, mem_image, Set.Finite.mem_toFinset, Set.mem_inter_iff, SetLike.mem_coe]

private lemma marks_card {S : Set ℝ²} (hS : S.Finite) {c : ℝ} (hv : Set.InjOn (v c) S)
    (l : AffineSubspace ℝ ℝ²) : (marks hS c l).card = ((l : Set ℝ²) ∩ S).ncard := by
  unfold marks
  rw [Set.ncard_eq_toFinset_card _ (hS.inter_of_right _)]
  apply card_image_of_injOn
  rw [Set.Finite.coe_toFinset]
  exact hv.mono Set.inter_subset_right

/-- Two distinct common slopes pull back to two distinct common points. -/
private lemma eq_of_shared_marks {S : Set ℝ²} {hS : S.Finite} {c : ℝ} (hv : Set.InjOn (v c) S)
    {l m : AffineSubspace ℝ ℝ²}
    (hl : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = l)
    (hm : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = m)
    {x y : ℝ} (hxl : x ∈ marks hS c l) (hxm : x ∈ marks hS c m)
    (hyl : y ∈ marks hS c l) (hym : y ∈ marks hS c m) (hne : x ≠ y) : l = m := by
  have common {r : ℝ} (hrl : r ∈ marks hS c l) (hrm : r ∈ marks hS c m) :
      ∃ p : ℝ², p ∈ l ∧ p ∈ m ∧ v c p = r := by
    obtain ⟨p, ⟨hpl, hp⟩, hpr⟩ := mem_marks.mp hrl
    obtain ⟨q, ⟨hqm, hq⟩, hqr⟩ := mem_marks.mp hrm
    have he := hv hp hq (hpr.trans hqr.symm)
    exact ⟨p, hpl, he.symm ▸ hqm, hpr⟩
  obtain ⟨p, hpl, hpm, rfl⟩ := common hxl hxm
  obtain ⟨q, hql, hqm, rfl⟩ := common hyl hym
  have hpq : p ≠ q := fun he => hne (congrArg (v c) he)
  obtain ⟨_, _, _, _, _, rfl⟩ := hl
  obtain ⟨_, _, _, _, _, rfl⟩ := hm
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hpm hqm hpq)

/-- A subfamily of the dual lines is clean: five hits at a dual point would give
five points of `S` in the corresponding fiber. -/
private lemma clean_of_duals {S : Set ℝ²} (hS : S.Finite) (hno : NonCollinearFor 5 S)
    {c : ℝ} (hv : Set.InjOn (v c) S) {R : Finset P}
    (hR : ∀ l ∈ R, ∃ p ∈ S, dualLine c p = l) : Clean R := by
  classical
  constructor
  · intro l hl m hm he
    obtain ⟨p, hp, rfl⟩ := hR l hl
    obtain ⟨q, hq, rfl⟩ := hR m hm
    exact congrArg (dualLine c) (hv hp hq he)
  · intro z
    have hcard : (fiber c z ∩ S).ncard ≤ 4 := by
      by_contra! h
      obtain ⟨A, hA, hn⟩ := Set.exists_subset_card_eq (show 5 ≤ (fiber c z ∩ S).ncard from h)
      have hAS : A ⊆ S := hA.trans Set.inter_subset_right
      exact hno A hAS (hS.subset hAS) hn
        ((collinear_fiber c z).subset (hA.trans Set.inter_subset_left))
    have hfin := hS.inter_of_right (fiber c z)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
    have hsub : R.filter (Hits · z) ⊆ hfin.toFinset.image (dualLine c) := by
      intro l hl
      obtain ⟨hlR, hlz⟩ := mem_filter.mp hl
      obtain ⟨p, hp, rfl⟩ := hR l hlR
      exact mem_image.mpr ⟨p, hfin.mem_toFinset.mpr ⟨hlz, hp⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans hcard)

/-- Turn selected primal lines into dual events, and ordered slope buckets into families. -/
private lemma table_of_marks {S : Set ℝ²} (hS : S.Finite) (hno : NonCollinearFor 5 S)
    {c : ℝ} (hv : Set.InjOn (v c) S) (I : Finset (AffineSubspace ℝ ℝ²))
    (hI : ∀ l ∈ I, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = l)
    (A : Slot → Finset ℝ)
    (hA : ∀ i j : Slot, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y)
    (hcover : ∀ l ∈ I, ∀ i, ∃ x ∈ A i, x ∈ marks hS c l) :
    ∃ T : Table, (∀ i, (T.F i).card ≤ S.ncard) ∧ T.E.card = I.card := by
  classical
  have hreal : ∀ l ∈ I, ∃ z, (l : Set ℝ²) = fiber c z := by
    intro l hl
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hI l hl
    exact realize_pair (hv.ne hp hq hpq)
  choose! z hz using hreal
  have hinj : Set.InjOn z ↑I := by
    intro l hl m hm he
    apply AffineSubspace.coe_injective
    rw [hz l hl, hz m hm, he]
  let F (i : Slot) := (hS.toFinset.filter fun p => v c p ∈ A i).image (dualLine c)
  have memF (i : Slot) (l : P) :
      l ∈ F i ↔ ∃ p, (p ∈ S ∧ v c p ∈ A i) ∧ dualLine c p = l := by
    simp only [F, mem_image, mem_filter, Set.Finite.mem_toFinset]
  have hclean : Clean (univ.biUnion F) := by
    apply clean_of_duals hS hno hv
    intro l hl
    obtain ⟨i, _, hli⟩ := mem_biUnion.mp hl
    obtain ⟨p, ⟨hp, _⟩, he⟩ := (memF i l).mp hli
    exact ⟨p, hp, he⟩
  refine ⟨⟨F, I.image z, hclean, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij l hl m hm
    obtain ⟨p, ⟨_, hpi⟩, rfl⟩ := (memF i l).mp hl
    obtain ⟨q, ⟨_, hqj⟩, rfl⟩ := (memF j m).mp hm
    exact hA i j hij (v c p) hpi (v c q) hqj
  · intro w hw i
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
    obtain ⟨x, hx, hxl⟩ := hcover l hl i
    obtain ⟨p, ⟨hpl, hp⟩, rfl⟩ := mem_marks.mp hxl
    refine ⟨dualLine c p, (memF i _).mpr ⟨p, ⟨hp, hx⟩, rfl⟩, ?_⟩
    change p ∈ fiber c (z l)
    rw [← hz l hl]
    exact hpl
  · intro i
    change (F i).card ≤ S.ncard
    rw [Set.ncard_eq_toFinset_card S hS]
    exact card_image_le.trans (card_filter_le _ _)
  · exact card_image_of_injOn hinj

end Planar

open Planar in
/-- Arbitrarily large planar configurations with a positive quadratic density of
four-point lines yield arbitrarily large ordered tables of positive density. -/
theorem denseRaw_of_planar (buc : BucketLemma)
    (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonCollinearFor 5 S ∧
      ∃ L : Finset (AffineSubspace ℝ ℝ²), δ * (n : ℝ)^2 ≤ L.card ∧
      ∀ l ∈ L, (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = l) ∧
        ((l : Set ℝ²) ∩ S).ncard = 4) : DenseRaw := by
  classical
  obtain ⟨δ', hδ', N₀, hb⟩ := buc δ hδ
  refine ⟨δ', hδ', ?_⟩
  intro N
  obtain ⟨n, hn, S, hS, hSn, hno, L, hcard, hL⟩ := h (max N N₀)
  obtain ⟨c, hv⟩ := exists_shear hS
  let V := hS.toFinset.image (v c)
  have hV : V.card ≤ n := by
    rw [← hSn, Set.ncard_eq_toFinset_card S hS]
    exact card_image_le
  have hu : ∀ l ∈ L, marks hS c l ⊆ V ∧ (marks hS c l).card = 4 := by
    intro l hl
    refine ⟨?_, (marks_card hS hv l).trans (hL l hl).2⟩
    intro x hx
    obtain ⟨p, ⟨_, hp⟩, rfl⟩ := mem_marks.mp hx
    exact mem_image.mpr ⟨p, hS.mem_toFinset.mpr hp, rfl⟩
  obtain ⟨I, hI, hbig, A, hA, hcover⟩ :=
    hb n (le_trans (le_max_right _ _) hn) L V (marks hS c) hV hcard hu
      (fun l hl m hm _ hxl hxm _ hyl hym =>
        eq_of_shared_marks hv (hL l hl).1 (hL m hm).1 hxl hxm hyl hym)
  obtain ⟨T, hF, hE⟩ := table_of_marks hS hno hv I (fun l hl => (hL l (hI hl)).1) A hA hcover
  refine ⟨n, le_trans (le_max_left _ _) hn, T, fun i => (hF i).trans hSn.le, ?_⟩
  rwa [hE]

end
end Four

/- Deduce the little-o estimate for planar line counts from the ordered table bound. -/

namespace Four

open EuclideanGeometry Filter Asymptotics

/-- In the absence of dense tables, the maximal four-point line count is subquadratic. -/
theorem asymp (h : ¬ DenseRaw) (lines : ℕ → Set ℝ² → Set (AffineSubspace ℝ ℝ²))
    (hl : ∀ S l, l ∈ lines 4 S →
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = l) ∧ ((l : Set ℝ²) ∩ S).ncard = 4) :
    (fun n => ((sSup {(lines 4 S).ncard | (S : Set ℝ²) (_ : S.ncard = n)
      (_ : S.Finite) (_ : NonCollinearFor 5 S)} : ℕ) : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  apply isLittleO_iff.mpr
  intro δ hδ
  obtain ⟨N, hN⟩ := not_forall.mp (mt (denseRaw_of_planar bucketLemma δ hδ) h)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  simp only [norm_pow, Real.norm_natCast]
  have hnn := mul_nonneg hδ.le (sq_nonneg (n : ℝ))
  -- Bound the natural supremum by the floor, even when its defining set is empty.
  apply (Nat.le_floor_iff hnn).mp
  apply csSup_le'
  rintro _ ⟨S, hSn, hS, hno, rfl⟩
  apply (Nat.le_floor_iff hnn).mpr
  by_contra! hbig
  have hfin : (lines 4 S).Finite :=
    Set.finite_of_ncard_pos (by exact_mod_cast hnn.trans_lt hbig)
  apply hN
  refine ⟨n, hn, S, hS, hSn, hno, hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hbig.le
  · exact fun l hl' => hl S l (hfin.mem_toFinset.mp hl')

end Four
