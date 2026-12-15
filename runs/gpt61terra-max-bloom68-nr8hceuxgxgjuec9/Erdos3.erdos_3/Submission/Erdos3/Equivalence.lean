import Submission.Erdos3.Harmonic
import Submission.Erdos3.Gluing
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The dyadic extremal-density equivalence

The extremal function `Harmonic.extremal k N` is the maximum cardinality of
an increasing-`k`-AP-free subset of `[1,N]`.  The shell argument gives one
direction; the other chooses extremal blocks independently and glues them
on each parity of the dyadic scales.  This is an equivalence, not a proof
that the density series converge.
-/

open scoped BigOperators

namespace Erdos3Reduction

/-- A countable union of finite blocks. -/
def blocksUnion (F : ℕ → Finset ℕ) : Set ℕ := ⋃ j, (F j : Set ℕ)

/-- Cardinality density is controlled by reciprocal mass when a block lies in
    `[1, C*L]`. -/
theorem density_le_block_mass (E F : Finset ℕ) (L C : ℕ)
    (hL : 0 < L) (hC : 0 < C) (hcard : F.card = E.card)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ C*L) :
    (E.card : ℝ) / (L : ℝ) ≤ (C : ℝ) * ∑ n ∈ F, 1/(n : ℝ) := by
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hCr : (0:ℝ) < C := by exact_mod_cast hC
  have hsum : (F.card : ℝ) * (1 / ((C*L : ℕ) : ℝ)) ≤
      ∑ n ∈ F, 1/(n : ℝ) := by
    calc
      _ = ∑ _n ∈ F, 1 / ((C*L : ℕ) : ℝ) := by simp
      _ ≤ ∑ n ∈ F, 1/(n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnpos : (0:ℝ) < n := by exact_mod_cast (hF n hn).1
        have hnle : (n : ℝ) ≤ ((C*L : ℕ) : ℝ) := by exact_mod_cast (hF n hn).2
        exact one_div_le_one_div_of_le hnpos hnle
  have hratio : (E.card : ℝ) / ((C:ℝ)*(L:ℝ)) ≤
      ∑ n ∈ F, 1/(n : ℝ) := by
    simpa [hcard, Nat.cast_mul, div_eq_mul_inv] using hsum
  calc
    (E.card : ℝ) / (L : ℝ) =
        (C:ℝ) * ((E.card:ℝ)/((C:ℝ)*(L:ℝ))) := by field_simp
    _ ≤ (C:ℝ) * ∑ n ∈ F, 1/(n:ℝ) :=
      mul_le_mul_of_nonneg_left hratio hCr.le

/-- If disjoint translated blocks have a summable union, then their normalized
    cardinalities have a summable series. -/
theorem summable_density_of_disjoint_blocks
    (E F : ℕ → Finset ℕ) (L : ℕ → ℕ) (C : ℕ)
    (hC : 0 < C) (hL : ∀ j, 0 < L j)
    (hcard : ∀ j, (F j).card = (E j).card)
    (hF : ∀ j n, n ∈ F j → 0 < n ∧ n ≤ C*L j)
    (hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hs : Summable (fun a : blocksUnion F => 1/(a : ℝ))) :
    Summable (fun j => ((E j).card : ℝ) / (L j : ℝ)) := by
  have hind : Summable ((blocksUnion F).indicator (fun n : ℕ => 1/(n : ℝ))) :=
    (summable_subtype_iff_indicator (s := blocksUnion F)
      (f := fun n : ℕ => 1/(n : ℝ))).mp hs
  have hnonneg (n : ℕ) : 0 ≤ (blocksUnion F).indicator (fun n : ℕ => 1/(n : ℝ)) n := by
    apply Set.indicator_nonneg
    intro x hx
    positivity
  have hblock : Summable (fun j => ∑ n ∈ F j, 1/(n : ℝ)) := by
    apply summable_of_sum_le (c := ∑' n,
      (blocksUnion F).indicator (fun n : ℕ => 1/(n : ℝ)) n)
    · intro j
      apply Finset.sum_nonneg
      intro n hn
      positivity
    · intro s
      have hp : (s : Set ℕ).PairwiseDisjoint F := by
        intro i hi j hj hij
        exact hdis i j hij
      have hsum := Finset.sum_biUnion (f := fun n : ℕ => 1/(n : ℝ)) hp
      rw [← hsum]
      calc
        _ = ∑ n ∈ s.biUnion F,
            (blocksUnion F).indicator (fun n : ℕ => 1/(n : ℝ)) n := by
          apply Finset.sum_congr rfl
          intro n hn
          obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
          have hA : n ∈ blocksUnion F := Set.mem_iUnion.mpr ⟨j, hnj⟩
          exact (Set.indicator_of_mem hA (fun m : ℕ => 1/(m:ℝ))).symm
        _ ≤ _ := hind.sum_le_tsum (s.biUnion F) (by intro n hn; exact hnonneg n)
  apply (hblock.mul_left (C:ℝ)).of_nonneg_of_le
  · intro j
    positivity
  · intro j
    exact density_le_block_mass (E j) (F j) (L j) C (hL j) hC (hcard j) (hF j)

/-- Summability on one parity of the dyadic scales, for any `k ≥ 3`. -/
theorem extremal_density_parity_of_free_summable (k r : ℕ) (hk : 3 ≤ k)
    (hs : ∀ A : Set ℕ, ¬ standardAP A k →
      Summable (fun a : A => 1/(a : ℝ))) :
    Summable (fun j => Harmonic.extremalDensity k (r+2*j)) := by
  have hchoose : ∀ j, ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 (2^(r+2*j)) ∧
      ¬ standardAP (E : Set ℕ) k ∧
        E.card = Harmonic.extremal k (2^(r+2*j)) := by
    intro j
    exact Harmonic.extremal_achieved k (2^(r+2*j)) (by omega)
  choose E hE using hchoose
  let F : ℕ → Finset ℕ := fun j =>
    (E j).image (fun x => (5*2^(r+2*j))/3 + x)
  let ES : ℕ → Set ℕ := fun j => (E j : Set ℕ)
  have hEbound : ∀ j x, x ∈ ES j → 0 < x ∧ x ≤ 2^(r+2*j) := by
    intro j x hx
    have hx' : x ∈ E j := hx
    have hhx := Finset.mem_Icc.mp ((hE j).1 hx')
    omega
  have hEfree : ∀ j, ¬ standardAP (ES j) k := by
    intro j hAP
    apply (hE j).2.1
    exact hAP
  have hFD (j : ℕ) : (F j : Set ℕ) = Gluing.parityBlock ES r j := by
    ext n
    simp only [F, Finset.mem_coe, Finset.mem_image, Gluing.parityBlock,
      Set.mem_ofPred_eq, ES]
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, he.symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, he.symm⟩
  have hforward (j n : ℕ) (hn : n ∈ F j) :
      n ∈ Gluing.parityBlock ES r j := by
    rw [← hFD j]
    exact hn
  have hfu : blocksUnion F = ⋃ j, Gluing.parityBlock ES r j := by
    simp only [blocksUnion, hFD]
  have hfree : ¬ standardAP (blocksUnion F) k := by
    rw [hfu]
    exact Gluing.parity_gluing ES r k hk hEbound hEfree
  have hsum : Summable (fun a : blocksUnion F => 1/(a : ℝ)) := by
    apply hs (blocksUnion F)
    exact hfree
  have hFcard : ∀ j, (F j).card = (E j).card := by
    intro j
    exact Finset.card_image_of_injective (E j) (fun _ _ he => Nat.add_left_cancel he)
  have hFloc : ∀ j n, n ∈ F j → 0 < n ∧ n ≤ 4*2^(r+2*j) := by
    intro j n hn
    have hb := Gluing.parity_block_bounds ES r j n (hEbound j) (hforward j n hn)
    omega
  have hordered : ∀ i j, i < j → Disjoint (F i) (F j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    have hbi := (Gluing.parity_block_bounds ES r i n (hEbound i)
      (hforward i n hni)).2
    have hbj := (Gluing.parity_block_bounds ES r j n (hEbound j)
      (hforward j n hnj)).1
    have hpow : 4*2^(r+2*i) ≤ 2^(r+2*j) := by
      have ht : (2:ℕ)^(r+2*i+2) ≤ 2^(r+2*j) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simpa [pow_add, Nat.mul_comm] using ht
    omega
  have hdis : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hordered i j hij
    · exact (hordered j i hji).symm
  have hresult := summable_density_of_disjoint_blocks E F (fun j => 2^(r+2*j)) 4
    (by decide) (fun j => by positivity) hFcard hFloc hdis hsum
  have hfun : (fun j => ((E j).card : ℝ) / (((2^(r+2*j) : ℕ) : ℝ))) =
      (fun j => Harmonic.extremalDensity k (r+2*j)) := by
    funext j
    simp [Harmonic.extremalDensity, (hE j).2.2]
  rw [hfun] at hresult
  exact hresult

/-- If all `k`-free sets have summable reciprocals, then so does the
    complete dyadic extremal-density series. -/
theorem extremal_density_summable_of_free_summable (k : ℕ) (hk : 3 ≤ k)
    (hs : ∀ A : Set ℕ, ¬ standardAP A k →
      Summable (fun a : A => 1/(a : ℝ))) :
    Summable (Harmonic.extremalDensity k) := by
  apply Summable.even_add_odd
  · simpa using extremal_density_parity_of_free_summable k 0 hk hs
  · simpa [Nat.add_comm] using extremal_density_parity_of_free_summable k 1 hk hs

/-- For every `k ≥ 3`, the extremal-density series is summable exactly when
    every `k`-progression-free set has a summable reciprocal family. -/
theorem extremal_density_iff_free_summable (k : ℕ) (hk : 3 ≤ k) :
    Summable (Harmonic.extremalDensity k) ↔
      ∀ A : Set ℕ, ¬ standardAP A k →
        Summable (fun a : A => 1/(a : ℝ)) := by
  constructor
  · intro hδ A hfree
    apply Harmonic.summable_of_shell_majorant A (Harmonic.extremalDensity k) hδ
    intro j
    unfold Harmonic.extremalDensity
    apply div_le_div_of_nonneg_right
    · exact_mod_cast Harmonic.shell_card_le_extremal A k j hfree
    · positivity
  · exact extremal_density_summable_of_free_summable k hk

/-- A nonsummable extremal-density series gives a single `k`-free set with
    nonsummable reciprocals. -/
theorem non_summable_extremal_density_gives_counterexample (k : ℕ) (hk : 3 ≤ k)
    (hns : ¬ Summable (Harmonic.extremalDensity k)) :
    ∃ A : Set ℕ, ¬ standardAP A k ∧
      ¬ Summable (fun a : A => 1/(a : ℝ)) := by
  rw [extremal_density_iff_free_summable k hk] at hns
  push Not at hns
  exact hns

/-- The Erdős 3 proposition is equivalent to convergence of every dyadic
    extremal-density series.  Neither direction asserts convergence outright. -/
theorem target_iff_extremal_density : Target ↔
    ∀ k : ℕ, 3 ≤ k → Summable (Harmonic.extremalDensity k) := by
  constructor
  · intro ht k hk
    apply (extremal_density_iff_free_summable k hk).2
    intro A hfree
    by_contra hns
    have happ : standardAP A k :=
      (conclusion_iff_all_standard A).mp (ht A hns) k
    exact hfree happ
  · exact Harmonic.target_of_extremal_density_summable

/-- The converse direction: the target would imply each density series is
    summable.  This implication uses the block-gluing construction. -/
theorem extremal_density_summable_of_target (h : Target) (k : ℕ) (hk : 3 ≤ k) :
    Summable (Harmonic.extremalDensity k) :=
  (target_iff_extremal_density.mp h) k hk

/-- The left-hand proposition is written exactly as in the specification. -/
theorem specification_type_iff_extremal_density :
    (∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) ↔
      ∀ k : ℕ, 3 ≤ k → Summable (Harmonic.extremalDensity k) :=
  target_iff_extremal_density

/-- The same exact equivalence, using the project's canonical finite
    extremal cardinality directly. -/
theorem specification_type_iff_maxCard_density :
    (∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) ↔
      ∀ k : ℕ, 3 ≤ k → Summable (fun j =>
        (Set.IsAPOfLengthFree.maxCard k (2^j) : ℝ) / ((2^j : ℕ) : ℝ)) := by
  rw [specification_type_iff_extremal_density]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  rw [Harmonic.extremalDensity_eq_maxCard k (by omega)]

/-- A failure of the target is equivalent to failure of one density series. -/
theorem not_target_iff_non_summable_extremal_density : ¬ Target ↔
    ∃ k : ℕ, 3 ≤ k ∧ ¬ Summable (Harmonic.extremalDensity k) := by
  rw [target_iff_extremal_density]
  push Not
  rfl

end Erdos3Reduction
