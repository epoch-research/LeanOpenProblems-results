import Submission.Maynard.CantelliDifferenceDensity

/-!
# Bounded holes from a finite-difference property

A global `k`-position difference property forces bounded holes: choose a
maximal finite set of positions with no permitted positive differences, and
add an arbitrary far-right point.  The difference with one of the finitely
many old positions must be permitted.  This geometry alone does not force
the permitted set to be all nonnegative reals; see `FullGapObstruction`.

The prime application below concerns arbitrary prime differences, not
consecutive gaps.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.DifferenceSyndetic

open Maynard.FullGapObstruction Maynard.PrimeDifferenceLimits

/-- No increasing pair in the finite set has the specified relation. -/
def PairAvoiding {α : Type*} [LT α] (r : α → α → Prop) (T : Finset α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → ¬ r x y

/-- Every set of `k` distinct positions has an increasing related pair. -/
def FinitePairProperty {α : Type*} [LT α] (r : α → α → Prop) (k : ℕ) : Prop :=
  ∀ T : Finset α, T.card = k → ∃ x ∈ T, ∃ y ∈ T, x < y ∧ r x y

/-- A finite-pair property yields a nonempty finite maximal avoiding set.
This is a purely combinatorial theorem for any linearly ordered type. -/
theorem exists_maximal_avoiding {α : Type*} [LinearOrder α] [Nonempty α]
    (r : α → α → Prop) {k : ℕ} (hk : 2 ≤ k) (hglobal : FinitePairProperty r k) :
    ∃ T : Finset α, T.Nonempty ∧ PairAvoiding r T ∧
      ∀ x, x ∉ T → ¬ PairAvoiding r (insert x T) := by
  classical
  have hbound {T : Finset α} (hT : PairAvoiding r T) : T.card < k := by
    by_contra hn
    have hkT : k ≤ T.card := by omega
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hkT
    obtain ⟨x, hx, y, hy, hxy, hrel⟩ := hglobal U hUcard
    exact hT x (hUT hx) y (hUT hy) hxy hrel
  let P : ℕ → Prop := fun n => ∃ T : Finset α, T.card = n ∧ PairAvoiding r T
  let x₀ : α := Classical.choice inferInstance
  have hP1 : P 1 := by
    refine ⟨{x₀}, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy
    subst x
    subst y
    exact (lt_irrefl x₀ hxy).elim
  let m := Nat.findGreatest P (k - 1)
  have hmP : P m := Nat.findGreatest_spec (show 1 ≤ k - 1 by omega) hP1
  have hm1 : 1 ≤ m := Nat.le_findGreatest (show 1 ≤ k - 1 by omega) hP1
  obtain ⟨T, hcard, havoid⟩ := hmP
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨T, hne, havoid, ?_⟩
  intro x hx hnew
  have hlt := hbound hnew
  have hle : (insert x T).card ≤ m := Nat.le_findGreatest (by omega)
    ⟨insert x T, rfl, hnew⟩
  rw [Finset.card_insert_of_notMem hx, hcard] at hle
  omega

/-- A point to the right of a maximal avoiding set must be related to one
of the finitely many points in that set. -/
theorem neighbor_of_maximal {α : Type*} [LinearOrder α] (r : α → α → Prop)
    (T : Finset α) (havoid : PairAvoiding r T)
    (hmax : ∀ x, x ∉ T → ¬ PairAvoiding r (insert x T))
    (x : α) (hright : ∀ t ∈ T, t < x) : ∃ t ∈ T, r t x := by
  classical
  by_contra hnone
  have hx : x ∉ T := by
    intro hxT
    exact lt_irrefl x (hright x hxT)
  apply hmax x hx
  intro a ha b hb hab
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact (lt_irrefl _ hab).elim
    · exact (not_lt_of_ge (le_of_lt (hright b hb)) hab).elim
  · rcases hb with rfl | hb
    · intro hrel
      exact hnone ⟨a, ha, hrel⟩
    · exact havoid a ha b hb hab

/-- Any global finite-difference property on the real line makes the set
syndetic on the nonnegative half-line.  The bound is qualitative. -/
theorem real_syndetic_of_global {S : Set ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hglobal : GlobalDifferenceProperty S k) :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 0 ≤ R →
      ∃ d : ℝ, R ≤ d ∧ d ≤ R + L ∧ d ∈ S := by
  classical
  let r : ℝ → ℝ → Prop := fun x y => y - x ∈ S
  have hprop : FinitePairProperty r k := hglobal
  obtain ⟨T, hne, havoid, hmax⟩ := exists_maximal_avoiding r hk hprop
  let lo := T.min' hne
  let hi := T.max' hne
  let L : ℝ := hi - lo + 1
  have hlohi : lo ≤ hi := Finset.min'_le T hi (Finset.max'_mem T hne)
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨L, hL, ?_⟩
  intro R hR
  let x : ℝ := R + hi + 1
  have hright : ∀ t ∈ T, t < x := by
    intro t ht
    have h := Finset.le_max' T t ht
    dsimp [hi, x] at *
    linarith
  obtain ⟨t, ht, hmem⟩ := neighbor_of_maximal r T havoid hmax x hright
  have htlo : lo ≤ t := Finset.min'_le T t ht
  have hthi : t ≤ hi := Finset.le_max' T t ht
  refine ⟨x - t, ?_, ?_, hmem⟩ <;> dsimp [x, L] <;> linarith

/-- The same abstract argument on natural positions, with truncated
subtraction used only in the order `x < y`. -/
theorem nat_syndetic_of_finite_pair_property {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hglobal : ∀ T : Finset ℕ, T.card = k →
      ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ S) :
    ∃ L : ℕ, 0 < L ∧ ∀ R : ℕ, ∃ d : ℕ, R ≤ d ∧ d ≤ R + L ∧ d ∈ S := by
  classical
  let r : ℕ → ℕ → Prop := fun x y => y - x ∈ S
  have hprop : FinitePairProperty r k := hglobal
  obtain ⟨T, hne, havoid, hmax⟩ := exists_maximal_avoiding r hk hprop
  let hi := T.max' hne
  let L := hi + 1
  refine ⟨L, by dsimp [L]; omega, ?_⟩
  intro R
  let x := R + hi + 1
  have hright : ∀ t ∈ T, t < x := by
    intro t ht
    have h := Finset.le_max' T t ht
    dsimp [hi, x] at *
    omega
  obtain ⟨t, ht, hmem⟩ := neighbor_of_maximal r T havoid hmax x hright
  have hthi : t ≤ hi := Finset.le_max' T t ht
  refine ⟨x - t, ?_, ?_, hmem⟩ <;> dsimp [x, L] <;> omega

/-- **Unconditional, nonconsecutive version:** the finite limit set of
normalized differences of arbitrary primes has bounded holes. -/
theorem primeDifference_limits_syndetic :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 0 ≤ R →
      ∃ d : ℝ, R ≤ d ∧ d ≤ R + L ∧ d ∈ primeDifferenceLimitSet :=
  real_syndetic_of_global (by norm_num)
    Maynard.CantelliPrimeDifference.primeDifference_global_differences

/-- The same conclusion with actual prime-pair sequences spelled out.  The
two primes in each pair need not be consecutive. -/
theorem primeDifference_sequences_syndetic :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 0 ≤ R →
      ∃ d : ℝ, R ≤ d ∧ d ≤ R + L ∧
        ∃ p q : ℕ → ℕ, StrictMono p ∧
          (∀ i, (p i).Prime ∧ (q i).Prime ∧ p i < q i) ∧
          Tendsto (fun i => primeDifference (p i) (q i)) atTop (𝓝 d) := by
  obtain ⟨L, hL, hs⟩ := primeDifference_limits_syndetic
  refine ⟨L, hL, ?_⟩
  intro R hR
  obtain ⟨d, hd1, hd2, hd⟩ := hs R hR
  exact ⟨d, hd1, hd2, sequence_of_mem_primeDifferenceLimitSet hd⟩

#print axioms exists_maximal_avoiding
#print axioms neighbor_of_maximal
#print axioms real_syndetic_of_global
#print axioms nat_syndetic_of_finite_pair_property
#print axioms primeDifference_limits_syndetic
#print axioms primeDifference_sequences_syndetic

end Maynard.DifferenceSyndetic
