import Submission.Proof713.Rich713.Defs

/-!
# Cleaning a common core

For two different coordinates, a tag shared by their anchors costs at most one
neighborhood. For two distinct tags of excessive codegree, charge all their
common corners to the corresponding summand of `cross`.
-/

open SimpleGraph Finset Filter Function Erdos713.Seq
open scoped Classical

noncomputable section
namespace Erdos713.Rich

section Finite
variable {V : Type*} [Fintype V]

private def sharedBad (G : SimpleGraph V) (x y : V) : Finset V :=
  (common G x y).biUnion (nbr G)

private def crossBad (G : SimpleGraph V) (T : ℕ) (x y : V) : Finset V :=
  (nbr G x).biUnion fun t => (nbr G y).biUnion fun u =>
    if t ≠ u ∧ T < cd G t u then common G t u else ∅

private lemma card_crossBad_le (G : SimpleGraph V) (T : ℕ) (x y : V) :
    (crossBad G T x y).card ≤ cross G T x y := by
  unfold crossBad cross
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro u _
  split_ifs <;> exact le_rfl

private def excluded (G : SimpleGraph V) (T : ℕ) (a : I → V) : Finset V :=
  univ.biUnion fun i : I => nbr G (a i) ∪ (univ.erase i).biUnion fun j =>
    sharedBad G (a i) (a j) ∪ crossBad G T (a i) (a j)

private lemma excluded_of_flag {G : SimpleGraph V} {a : I → V} {T : ℕ}
    {i : I} {p : V} (h : G.Adj (a i) p) : p ∈ excluded G T a :=
  mem_biUnion.mpr ⟨i, mem_univ i, mem_union_left _ (mem_nbr.mpr h)⟩

private lemma excluded_of_pair {G : SimpleGraph V} {a : I → V} {T : ℕ}
    {i j : I} {p : V} (hij : i ≠ j)
    (h : p ∈ sharedBad G (a i) (a j) ∪ crossBad G T (a i) (a j)) :
    p ∈ excluded G T a :=
  mem_biUnion.mpr ⟨i, mem_univ i, mem_union_right _ (mem_biUnion.mpr
    ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ j⟩, h⟩)⟩

/-- Anchors themselves are already absent from `core`, by the definition of `row`. -/
private def cleaned (G : SimpleGraph V) (K T : ℕ) (a : I ↪ V) : Raw G T := by
  let R := core G K a \ excluded G T a
  have hrow {p : V} (hp : p ∈ R) (i : I) :
      p ≠ a i ∧ 3 ≤ cd G p (a i) ∧ cd G p (a i) ≤ K :=
    (mem_filter.mp ((mem_filter.mp (mem_sdiff.mp hp).1).2 i)).2
  have own (p : V) (hp : p ∈ R) (i j : I) (hij : i ≠ j) (t : V)
      (ht : t ∈ common G (a i) p) (hj : G.Adj (a j) t) : False := by
    apply (mem_sdiff.mp hp).2
    apply excluded_of_pair hij
    apply mem_union_left
    exact mem_biUnion.mpr ⟨t, mem_common.mpr ⟨(mem_common.mp ht).1, hj⟩,
      mem_nbr.mpr (mem_common.mp ht).2.symm⟩
  refine { a := a, R := R, many := ?_, point_ne := fun p hp i => (hrow hp i).1,
           not_flag := fun p hp i h => (mem_sdiff.mp hp).2 (excluded_of_flag h),
           own := own, cap := ?_ }
  · intro p hp i
    rw [cd_comm]
    exact (hrow hp i).2.1
  · intro p hp i j hij t ht u hu
    have hne : t ≠ u := by
      rintro rfl
      exact own p hp i j hij t ht (mem_common.mp hu).1
    by_contra! hlarge
    apply (mem_sdiff.mp hp).2
    apply excluded_of_pair hij
    apply mem_union_right
    refine mem_biUnion.mpr ⟨t, mem_nbr.mpr (mem_common.mp ht).1, mem_biUnion.mpr
      ⟨u, mem_nbr.mpr (mem_common.mp hu).1, ?_⟩⟩
    rw [if_pos ⟨hne, hlarge⟩]
    exact mem_common.mpr ⟨(mem_common.mp ht).2.symm, (mem_common.mp hu).2.symm⟩

private lemma core_card_le (G : SimpleGraph V) (K T : ℕ) (a : I ↪ V) :
    (core G K a).card ≤ (cleaned G K T a).R.card + (excluded G T a).card :=
  card_le_card_sdiff_add_card (s := core G K a) (t := excluded G T a)

omit [Fintype V] in
private lemma real_card_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset V)
    {B : ℝ} (h : ∀ i ∈ s, ((f i).card : ℝ) ≤ B) :
    ((s.biUnion f).card : ℝ) ≤ s.card * B := calc
  _ ≤ ∑ i ∈ s, ((f i).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := s) (t := f))
  _ ≤ ∑ _i ∈ s, B := sum_le_sum h
  _ = _ := by simp [nsmul_eq_mul]

omit [Fintype V] in
private lemma real_card_union_le (s t : Finset V) :
    ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + t.card := by exact_mod_cast card_union_le s t

private lemma card_excluded_le (G : SimpleGraph V) (T K0 : ℕ) (a : I → V) {D H : ℝ}
    (hD : 0 ≤ D) (hdeg : ∀ x, ((nbr G x).card : ℝ) ≤ D)
    (hpair : ∀ i j, i ≠ j → cd G (a i) (a j) ≤ K0 ∧ (cross G T (a i) (a j) : ℝ) ≤ H) :
    ((excluded G T a).card : ℝ) ≤ 7 * (D + 6 * (K0 * D + H)) := by
  have pair (i j : I) (hij : i ≠ j) :
      ((sharedBad G (a i) (a j) ∪ crossBad G T (a i) (a j)).card : ℝ) ≤ K0 * D + H := by
    obtain ⟨hc, hx⟩ := hpair i j hij
    apply (real_card_union_le _ _).trans
    apply add_le_add
    · calc
        _ ≤ (cd G (a i) (a j) : ℝ) * D := real_card_biUnion_le _ _ fun t _ => hdeg t
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD
    · exact le_trans (by exact_mod_cast (card_crossBad_le G T (a i) (a j))) hx
  calc
    _ ≤ ((univ : Finset I).card : ℝ) * (D + 6 * (K0 * D + H)) := by
      apply real_card_biUnion_le
      intro i _
      apply (real_card_union_le _ _).trans
      apply add_le_add (hdeg _)
      have h := real_card_biUnion_le (univ.erase i) _ fun j hj => pair i j (mem_erase.mp hj).1.symm
      simpa [I, card_erase_of_mem] using h
    _ = _ := by simp [I]

end Finite

private lemma eventually_sqrt_loss (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt n ≤ δ * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / δ) ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : C / δ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (hN.le.trans (by exact_mod_cast hn))
  calc
    _ ≤ (Real.sqrt n * δ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hs) (Real.sqrt_nonneg _)
    _ = δ * (Real.sqrt n) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

/-- Finite cleanup: after charging the 42 ordered pairs of distinct coordinates,
removing all incompatible corners leaves a raw net of density at least `α / 2`.
The large-`n` threshold depends only on `M`, `α`, and `K0`. -/
theorem cleanup {M α : ℝ} (hM : 0 < M) (hα : 0 < α) (K0 : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (K T : ℕ) (a : I ↪ Fin n),
      (∀ x, ((nbr G x).card : ℝ) ≤ M * Real.sqrt n) →
      α * n ≤ ((core G K a).card : ℝ) →
      (∀ i j, i ≠ j → cd G (a i) (a j) ≤ K0 ∧ (cross G T (a i) (a j) : ℝ) ≤ α / 200 * n) →
      ∃ A : Raw G T, α / 2 * n ≤ (A.R.card : ℝ) := by
  filter_upwards [eventually_sqrt_loss ((7 + 42 * (K0 : ℝ)) * M) (show 0 < α / 4 by positivity)]
    with n hsmall
  intro G K T a hdeg hcore hpair
  refine ⟨cleaned G K T a, ?_⟩
  have hbad := card_excluded_le G T K0 a (show 0 ≤ M * Real.sqrt n by positivity) hdeg hpair
  have hloss : ((excluded G T a).card : ℝ) ≤
      ((7 + 42 * (K0 : ℝ)) * M) * Real.sqrt n + 42 * (α / 200 * n) := hbad.trans_eq (by ring)
  have hsplit : ((core G K a).card : ℝ) ≤ ((cleaned G K T a).R.card : ℝ) + (excluded G T a).card := by
    exact_mod_cast core_card_le G K T a
  linarith only [hcore, hsplit, hloss, hsmall, mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]

end Erdos713.Rich
