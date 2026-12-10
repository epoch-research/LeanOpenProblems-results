import FormalConjecturesUtil
import Submission.Shift

/-!
# The rank-two Erdős matching bound

The pairs `{i, 2*k-1-i}` for `i < k` form a matching. If one such pair `{i,j}` is
absent from a shifted family, each edge either meets `[0,i)` or lies entirely in
`[i,j)`. The resulting count is a convex quadratic in `i`; its two endpoints give
the clique and the star bounds.
-/

namespace Erdos1020.Pairs

open Finset Shift

variable {n k : ℕ} {A : Family n}

/-- The `k` test pairs are disjoint, so a family with no `k`-matching misses one. -/
private lemma missing_pair (hn : 2*k ≤ n) (hm : NoMatching A k) :
    ∃ i j : Fin n, i.val < k ∧ j.val = 2*k-1-i.val ∧ {i, j} ∉ A := by
  let lo (a : Fin k) : Fin n := ⟨a.val, by omega⟩
  let hi (a : Fin k) : Fin n := ⟨2*k-1-a.val, by omega⟩
  let edge (a : Fin k) : Finset (Fin n) := {lo a, hi a}
  have hd : Pairwise fun a b => Disjoint (edge a) (edge b) := by
    intro a b hab
    simp only [edge, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
      not_or, Fin.ext_iff, lo, hi] at hab ⊢
    omega
  have hinj : Function.Injective edge := by
    intro a b h
    by_contra hab
    have ha : lo a ∈ edge a := mem_insert_self ..
    exact disjoint_left.mp (hd hab) ha (h ▸ ha)
  by_contra! hall
  apply hm
  refine ⟨univ.image edge, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact hall (lo a) (hi a) a.isLt rfl
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro e he f hf hef
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp hf
    exact hd (fun h => hef (congrArg edge h))

private lemma lower_first (hs : IsShifted A) {a b i : Fin n} (he : {a, b} ∈ A)
    (hia : i ≤ a) (hab : a ≠ b) (hib : i ≠ b) : {i, b} ∈ A := by
  obtain rfl | hia := eq_or_lt_of_le hia
  · exact he
  have h := hs he hia (mem_insert_self ..) (by simp [hia.ne, hib])
  rwa [erase_insert (by simpa using hab)] at h

/-- All pairs meeting `[0,i)`, together with all pairs in `[i,j)`. -/
private def envelope (i j : Fin n) : Family n :=
  (univ.powersetCard 2 \ (Ici i).powersetCard 2) ∪ (Ico i j).powersetCard 2

private lemma subset_envelope (hs : IsShifted A) (hu : Uniform A 2) {i j : Fin n}
    (hij : i < j) (hmiss : {i, j} ∉ A) : A ⊆ envelope i j := by
  -- If the first vertex is at least `i`, the other vertex must be below `j`:
  -- otherwise lower the first to `i`, and then lower the other to `j`.
  have small {a b : Fin n} (hab : a ≠ b) (he : {a, b} ∈ A) (hia : i ≤ a) : b < j := by
    by_contra! hjb
    have hib := hij.trans_le hjb
    have h := lower_first hs he hia hab hib.ne
    rw [pair_comm i b] at h
    exact hmiss (pair_comm j i ▸ lower_first hs h hjb hib.ne' hij.ne')
  intro e he
  by_cases h : e ⊆ Ici i
  · apply mem_union_right
    refine mem_powersetCard.mpr ⟨?_, hu e he⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hu e he)
    have hia := mem_Ici.mp (h (mem_insert_self ..))
    have hib : i ≤ b := mem_Ici.mp (h (by simp))
    exact insert_subset (mem_Ico.mpr ⟨hia, small hab.symm (pair_comm a b ▸ he) hib⟩)
      (singleton_subset_iff.mpr (mem_Ico.mpr ⟨hib, small hab he hia⟩))
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩,
      fun h' => h (mem_powersetCard.mp h').1⟩)

private lemma card_envelope (i j : Fin n) :
    (envelope i j).card = n.choose 2 - (n-i.val).choose 2 + (j.val-i.val).choose 2 := by
  rw [envelope, card_union_of_disjoint (disjoint_sdiff_self_left.mono_right
    (powersetCard_mono Ico_subset_Ici_self)), card_sdiff_of_subset (powersetCard_mono (subset_univ _))]
  simp

/-- A missing test pair gives the sum of the `i`-star count and a smaller clique count. -/
theorem shifted_card_bound (hn : 2*k ≤ n) (hs : IsShifted A) (hu : Uniform A 2)
    (hm : NoMatching A k) : ∃ i < k,
      A.card ≤ n.choose 2 - (n-i).choose 2 + (2*k-1-2*i).choose 2 := by
  obtain ⟨i, j, hi, hj, hmiss⟩ := missing_pair hn hm
  have hij : i < j := Fin.lt_def.mpr (by omega)
  refine ⟨i.val, hi, ?_⟩
  calc
    A.card ≤ (envelope i j).card := card_le_card (subset_envelope hs hu hij hmiss)
    _ = _ := by rw [card_envelope, show j.val-i.val = 2*k-1-2*i by omega]

/-- On `0 ≤ i ≤ k-1` the count agrees with a rational quadratic of leading
coefficient `3/2`. It is thus at most the larger of its values at `0` and `k-1`. -/
private lemma count_le_endpoints {i : ℕ} (hn : 2*k ≤ n) (hi : i < k) :
    n.choose 2 - (n-i).choose 2 + (2*k-1-2*i).choose 2 ≤
      max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2) := by
  let f (t : ℕ) := n.choose 2 - (n-t).choose 2 + (2*k-1-2*t).choose 2
  let b : ℚ := (n : ℚ) - 4*(k : ℚ) + 5/2
  let c : ℚ := (2*(k : ℚ)-1)*((k : ℚ)-1)
  let q (x : ℚ) := (3/2 : ℚ)*x^2 + b*x + c
  have expand (t : ℕ) (ht : t < k) : (f t : ℚ) = q t := by
    dsimp only [f, q, b, c]
    simp only [Nat.cast_add, Nat.cast_sub (Nat.choose_le_choose 2 (Nat.sub_le n t)),
      Nat.cast_choose_two, Nat.cast_sub (show t ≤ n by omega),
      Nat.cast_sub (show 2*t ≤ 2*k-1 by omega), Nat.cast_sub (show 1 ≤ 2*k by omega),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hq : ConvexOn ℚ Set.univ q :=
    ((even_two.convexOn_pow.smul (by norm_num : (0 : ℚ) ≤ 3/2)).add
      ((LinearMap.mul ℚ ℚ b).convexOn convex_univ)).add_const c
  have h0 : f 0 = (2*k-1).choose 2 := by simp [f]
  have hlast : f (k-1) = n.choose 2 - (n-k+1).choose 2 := by
    simp [f, show 2*k-1-2*(k-1) = 1 by omega, show n-(k-1) = n-k+1 by omega]
  change f i ≤ _
  rw [← h0, ← hlast]
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_max, expand i hi, expand 0 (by omega), expand (k-1) (by omega)]
  exact hq.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _)
    ⟨by simp, Nat.cast_le.mpr (by omega)⟩

/-- The rank-two Erdős matching upper bound, for every `k` and `n ≥ 2*k`. -/
theorem upperBound (hn : 2*k ≤ n) :
    Shift.UpperBound n 2 k (max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2)) := by
  apply upperBound_iff_shifted.mpr
  intro A hs hu hm
  obtain ⟨i, hi, h⟩ := shifted_card_bound hn hs hu hm
  exact h.trans (count_le_endpoints hn hi)

end Erdos1020.Pairs
