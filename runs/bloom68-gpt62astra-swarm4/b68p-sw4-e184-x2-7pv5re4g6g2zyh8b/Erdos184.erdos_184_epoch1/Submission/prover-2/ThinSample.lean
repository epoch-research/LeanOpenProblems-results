import Submission.AbsDefs

/-!
# A thin sample for a polynomial list of sets

Color every vertex independently with one of `2^16` colors. We count colorings directly:
a prescribed color on `s` vertices costs a factor of `2^(16*s)`. Even after taking a union
over all subsets of a test set `T`, the fraction of colorings putting more than `T.card / 8`
vertices of `T` in a prescribed color is at most `2^(-T.card)`. We can afford a union bound
over *all* colors as well as the list of tests. Thus the largest color class in `C` works,
without needing a separate concentration bound for its size.
-/

namespace Erdos184Aux

open Finset

private abbrev SampleColor := Fin (2 ^ 16)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Colorings which are identically `c` on `S`. -/
private def fixedOn (S : Finset V) (c : SampleColor) : Finset (V → SampleColor) :=
  Fintype.piFinset fun v ↦ if v ∈ S then {c} else univ

private theorem card_fixedOn (S : Finset V) (c : SampleColor) :
    (fixedOn S c).card = 2 ^ (16 * (Fintype.card V - S.card)) := by
  calc
    (fixedOn S c).card = ∏ v : V, if v ∈ Sᶜ then 2 ^ 16 else 1 := by
      rw [fixedOn, Fintype.card_piFinset]
      apply Fintype.prod_congr
      intro v
      by_cases hv : v ∈ S <;> simp [hv, SampleColor]
    _ = (2 ^ 16) ^ Sᶜ.card := by rw [Fintype.prod_ite_mem]; simp
    _ = _ := by rw [← pow_mul, card_compl]

/-- A bad coloring has a witness: a monochromatic subset of more than one eighth of `T`. -/
private def badAt (T : Finset V) (c : SampleColor) : Finset (V → SampleColor) :=
  (T.powerset.filter (fun S ↦ T.card < 8 * S.card)).biUnion (fun S ↦ fixedOn S c)

private theorem card_badAt_le (T : Finset V) (c : SampleColor) :
    (badAt T c).card ≤ 2 ^ (16 * Fintype.card V - T.card) := by
  let W := T.powerset.filter (fun S ↦ T.card < 8 * S.card)
  have hW : W.card ≤ 2 ^ T.card := (card_filter_le ..).trans_eq (card_powerset T)
  have ht := T.card_le_univ
  calc
    (badAt T c).card ≤ W.card * 2 ^ (16 * Fintype.card V - 2 * T.card) := by
      apply card_biUnion_le_card_mul
      intro S hS
      have hs := (mem_filter.mp hS).2
      have hn := S.card_le_univ
      rw [card_fixedOn]
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ ≤ 2 ^ T.card * 2 ^ (16 * Fintype.card V - 2 * T.card) := Nat.mul_le_mul_right _ hW
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- If the union bound is strictly below one, every color of one coloring passes every large
    test. Here `m` is the minimum size of the tests that need to be passed. -/
private theorem exists_thinColoring (m : ℕ) (L : Finset (Finset V))
    (hL : L.card * 2 ^ 16 < 2 ^ m) :
    ∃ f : V → SampleColor, ∀ T ∈ L, m ≤ T.card →
      ∀ c, 8 * (T.filter fun v ↦ f v = c).card ≤ T.card := by
  classical
  by_cases hm : m ≤ Fintype.card V
  · let J := (L.filter fun T ↦ m ≤ T.card) ×ˢ (univ : Finset SampleColor)
    let B := J.biUnion (fun p ↦ badAt p.1 p.2)
    have hJ : J.card ≤ L.card * 2 ^ 16 := by
      rw [Finset.card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    have hB : B.card < (univ : Finset (V → SampleColor)).card := calc
      B.card ≤ J.card * 2 ^ (16 * Fintype.card V - m) := by
        apply card_biUnion_le_card_mul
        intro p hp
        have ht := (mem_filter.mp (mem_product.mp hp).1).2
        exact (card_badAt_le ..).trans
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ht _))
      _ < 2 ^ m * 2 ^ (16 * Fintype.card V - m) :=
        Nat.mul_lt_mul_of_pos_right (hJ.trans_lt hL) (by positivity)
      _ = (univ : Finset (V → SampleColor)).card := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1; omega
    obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hB
    refine ⟨f, fun T hT hmT c ↦ ?_⟩
    by_contra! hfat
    apply hf
    refine mem_biUnion.mpr
      ⟨(T, c), mem_product.mpr ⟨mem_filter.mpr ⟨hT, hmT⟩, mem_univ _⟩, ?_⟩
    let S := T.filter (fun v ↦ f v = c)
    refine mem_biUnion.mpr
      ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), hfat⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro v
    by_cases hv : v ∈ S
    · simpa only [if_pos hv, mem_singleton] using (mem_filter.mp hv).2
    · simp [hv]
  · exact ⟨fun _ ↦ 0, fun T _ hT ↦ False.elim (hm (hT.trans T.card_le_univ))⟩

/-- For `q ≥ 3`, `2^(q^10)` dominates both the list size and the number of colors. -/
private theorem sample_budget {q : ℕ} (hq : 3 ≤ q) : q ^ 2000 * 2 ^ 16 < 2 ^ (q ^ 10) := by
  have hpow (d : ℕ) : q ^ d * 2 ^ 16 ≤ 2 ^ (q * d + 16) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q.lt_two_pow_self.le d)
  refine (hpow 2000).trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
  have h : 2006 ≤ q ^ 9 := (by decide : 2006 ≤ 3 ^ 9).trans (Nat.pow_le_pow_left hq 9)
  have := Nat.mul_le_mul_right q h
  rw [pow_succ q 9]
  omega

/-- In fact `q ≥ 3` suffices, and the retained fraction is at least `1 / 65536`. -/
theorem exists_thinSample_of_three_le {q : ℕ} (hq : 3 ≤ q) (C : Finset V)
    (L : Finset (Finset V)) (hL : L.card ≤ q ^ 2000) :
    ∃ A ⊆ C, C.card ≤ 65536 * A.card ∧ ThinOn q A L := by
  classical
  obtain ⟨f, hf⟩ := exists_thinColoring (q ^ 10) L
    ((Nat.mul_le_mul_right _ hL).trans_lt (sample_budget hq))
  have hsum : ∑ c : SampleColor, (C.filter fun v ↦ f v = c).card = C.card := by
    simp [sum_card_fiberwise_eq_card_filter]
  have havg : ∑ _c : SampleColor, C.card ≤
      ∑ c : SampleColor, 65536 * (C.filter fun v ↦ f v = c).card := by
    rw [← Finset.mul_sum, hsum]; simp [SampleColor]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨C.filter (fun v ↦ f v = c), filter_subset .., hc, fun T hT ↦ ?_⟩
  by_cases h : T.card < q ^ 10
  · exact Or.inl h
  · refine Or.inr ((Nat.mul_le_mul_left 8 (card_le_card ?_)).trans (hf T hT (le_of_not_gt h) c))
    intro v hv
    obtain ⟨hvC, hvT⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨hvT, (mem_filter.mp hvC).2⟩

/-- An absolute threshold for sampling a fixed positive fraction of `C` thinly on `L`. -/
theorem exists_thinSample :
    ∃ q0 : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ), q0 ≤ q →
      ∀ (C : Finset V) (L : Finset (Finset V)), L.card ≤ q ^ 2000 →
        ∃ A ⊆ C, C.card ≤ 131072 * A.card ∧ ThinOn q A L := by
  refine ⟨3, fun {V} _ _ q hq C L hL ↦ ?_⟩
  obtain ⟨A, hAC, hcard, hthin⟩ := exists_thinSample_of_three_le hq C L hL
  exact ⟨A, hAC, by omega, hthin⟩

end Erdos184Aux
