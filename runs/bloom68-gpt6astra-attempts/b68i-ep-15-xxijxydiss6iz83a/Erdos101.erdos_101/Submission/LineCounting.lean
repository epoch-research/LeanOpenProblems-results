import FormalConjecturesUtil

/-!
# Pair counting for determined affine lines

These unconditional bounds do not establish the little-o assertion in Erdős Problem 101.
-/

namespace Erdos101.LineCounting

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

open Classical in
/-- Count ordered distinct point-pairs on a finite family of distinct determined lines. -/
theorem card_mul_le (s : Finset P) (ls : Finset (AffineSubspace K P)) (k : ℕ)
    (hline : ∀ l ∈ ls, ∃ p q : P, l = affineSpan K {p, q})
    (hcard : ∀ l ∈ ls, (s.filter fun p => p ∈ l).card = k) :
    ls.card * (k * k - k) ≤ s.card * s.card - s.card := by
  classical
  let pairs (l : AffineSubspace K P) := (s.filter fun p => p ∈ l).offDiag
  have hdis : (↑ls : Set (AffineSubspace K P)).PairwiseDisjoint pairs := by
    intro l hl m hm hlm
    apply Finset.disjoint_left.mpr
    intro z hz hzm
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨hpm, hqm, _⟩ := Finset.mem_offDiag.mp hzm
    have hpL := (Finset.mem_filter.mp hp).2
    have hqL := (Finset.mem_filter.mp hq).2
    have hpM := (Finset.mem_filter.mp hpm).2
    have hqM := (Finset.mem_filter.mp hqm).2
    obtain ⟨a, b, hab⟩ := hline l hl
    obtain ⟨c, d, hcd⟩ := hline m hm
    have heqL : affineSpan K {z.1, z.2} = l := by
      rw [hab] at hpL hqL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
    have heqM : affineSpan K {z.1, z.2} = m := by
      rw [hcd] at hpM hqM ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hpq
    exact hlm (heqL.symm.trans heqM)
  have hsub : ls.biUnion pairs ⊆ s.offDiag := by
    intro z hz
    obtain ⟨l, _, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hz
    exact Finset.mem_offDiag.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩
  calc
    ls.card * (k * k - k) = ∑ l ∈ ls, (pairs l).card := by
      calc
        _ = ∑ _l ∈ ls, (k * k - k) := by simp
        _ = _ := Finset.sum_congr rfl fun l hl => by
          simp [pairs, Finset.offDiag_card, hcard l hl]
    _ = (ls.biUnion pairs).card := (Finset.card_biUnion hdis).symm
    _ ≤ s.offDiag.card := Finset.card_le_card hsub
    _ = s.card * s.card - s.card := Finset.offDiag_card s

/-- The set version of ordered pair counting. -/
theorem ncard_mul_le (s : Set P) (ls : Set (AffineSubspace K P)) (k : ℕ)
    (hs : s.Finite) (hls : ls.Finite)
    (hline : ∀ l ∈ ls, ∃ p q : P, l = affineSpan K {p, q})
    (hcard : ∀ l ∈ ls, ((l : Set P) ∩ s).ncard = k) :
    ls.ncard * (k * k - k) ≤ s.ncard * s.ncard - s.ncard := by
  classical
  have hfilt (l : AffineSubspace K P) :
      (↑(hs.toFinset.filter fun p => p ∈ l) : Set P) = (l : Set P) ∩ s := by
    ext p
    simp [and_comm]
  rw [Set.ncard_eq_toFinset_card ls hls, Set.ncard_eq_toFinset_card s hs]
  apply card_mul_le hs.toFinset hls.toFinset k
  · intro l hl
    exact hline l (hls.mem_toFinset.mp hl)
  · intro l hl
    rw [← Set.ncard_coe_finset, hfilt]
    exact hcard l (hls.mem_toFinset.mp hl)

/-- Any family of lines determined by a finite point set is finite. -/
theorem finite_of_determined (s : Set P) (ls : Set (AffineSubspace K P))
    (hs : s.Finite)
    (hline : ∀ l ∈ ls, ∃ p ∈ s, ∃ q ∈ s, l = affineSpan K {p, q}) :
    ls.Finite := by
  let f : P × P → AffineSubspace K P := fun pq => affineSpan K {pq.1, pq.2}
  apply ((hs.prod hs).image f).subset
  intro l hl
  obtain ⟨p, hp, q, hq, rfl⟩ := hline l hl
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- In particular, each four-point line uses twelve distinct ordered point-pairs. -/
theorem four_lines_bound (s : Set P) (ls : Set (AffineSubspace K P))
    (hs : s.Finite)
    (hline : ∀ l ∈ ls, ∃ p ∈ s, ∃ q ∈ s, l = affineSpan K {p, q})
    (hcard : ∀ l ∈ ls, ((l : Set P) ∩ s).ncard = 4) :
    12 * ls.ncard ≤ s.ncard * (s.ncard - 1) := by
  have h := ncard_mul_le s ls 4 hs (finite_of_determined s ls hs hline)
    (fun l hl => by obtain ⟨p, _, q, _, hpq⟩ := hline l hl; exact ⟨p, q, hpq⟩) hcard
  simpa [Nat.mul_sub_left_distrib, Nat.mul_comm] using h

end Erdos101.LineCounting
