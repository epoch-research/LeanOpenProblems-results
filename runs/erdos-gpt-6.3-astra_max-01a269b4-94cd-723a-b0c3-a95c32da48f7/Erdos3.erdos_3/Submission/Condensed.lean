import Submission.Local

/-!
# An exact sparse-scale test for Erdős 3

At `4^(2^j)` the main logarithm is proportional to `2^j`, and the
iterated logarithm to `j`. We can test the conjecture just on these
lengths, with an explicit weight and no implicit interpolation hypothesis.
-/

namespace Erdos3

open Set.IsAPOfLengthFree

/-- Splitting into residue classes modulo `d` bounds the extremal number
at a multiple of `m` in terms of that at `m`. -/
theorem maxCard_mul_le {k d : ℕ} (hk : 1 < k) (hd : 0 < d) (m : ℕ) :
    maxCard k (m*d) ≤ d * maxCard k m := by
  obtain ⟨S, hS, hf, hc⟩ := exists_maxCard hk (m*d)
  let T (a : ℕ) := (hits S (a+1) d m).image (fun j ↦ a+1 + (j-1)*d)
  have hU : S ⊆ (Finset.range d).biUnion T := by
    intro i hi
    obtain ⟨hli, hui⟩ := Finset.mem_Icc.mp (hS hi)
    have hq : (i-1)/d < m := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have he : (i-1)%d + 1 + ((i-1)/d+1-1)*d = i := by
      rw [Nat.add_sub_cancel, mul_comm]
      have := Nat.div_add_mod (i-1) d
      omega
    refine Finset.mem_biUnion.mpr ⟨(i-1)%d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    refine Finset.mem_image.mpr ⟨(i-1)/d+1, Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq⟩
    · rwa [he]
  have hT (a : ℕ) : (T a).card ≤ maxCard k m :=
    Finset.card_image_le.trans (card_le_maxCard (Finset.filter_subset _ _)
      (hits_free hk ((free_iff hk).mp hf) hd (a+1) m))
  rw [← hc]
  refine (Finset.card_le_card hU).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_card_nsmul (Finset.range d) (fun i ↦ (T i).card)
    (maxCard k m) (fun i _ ↦ hT i)

theorem extremal_antitone {k : ℕ} (hk : 1 < k) : Antitone (extremal k) := by
  apply antitone_nat_of_succ_le
  intro n
  have he : (maxCard k (4^n*4) : ℝ) ≤ 4 * (maxCard k (4^n) : ℝ) := by
    exact_mod_cast maxCard_mul_le hk (by decide : 0 < 4) (4^n)
  unfold extremal
  rw [pow_succ, pow_succ]
  field_simp
  simpa [mul_comm] using he

noncomputable def condensed (k j : ℕ) : ℝ := 2^j * extremal k (2^j)

theorem summable_condensed {k : ℕ} (hk : 1 < k) :
    Summable (condensed k) ↔ Summable (extremal k) := by
  exact summable_condensed_iff_of_nonneg (extremal_nonneg k)
    (fun _ _ _ h ↦ extremal_antitone hk h)

theorem condensed_criterion :
    (∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) ↔
    ∀ k : ℕ, 3 ≤ k → Summable (condensed k) := by
  rw [extremal_criterion]
  exact forall_congr' fun k ↦ forall_congr' fun hk ↦ (summable_condensed (by omega : 1 < k)).symm

/-- A sufficient estimate, with a constant permitted to depend on `k`.
It requires only a squared iterated-log saving past the logarithmic barrier. -/
theorem of_iterated_log_bound (h : ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ j : ℕ,
    (j+1)^2 * 2^j * maxCard k (4^(2^j)) ≤ C * 4^(2^j)) :
    ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  apply condensed_criterion.mpr
  intro k hk
  obtain ⟨C, hC⟩ := h k hk
  have hs : Summable fun j : ℕ ↦ (1 : ℝ) / ((j+1 : ℕ) : ℝ)^2 :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine .of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (extremal_nonneg _ _))
    ?_ (hs.mul_left (C : ℝ))
  intro j
  unfold condensed extremal
  rw [← mul_div_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ (((j+1 : ℕ) : ℝ)^2), ← mul_assoc]
  exact_mod_cast hC j

/-- If the extremal series diverges, one can encounter arbitrarily large
violations of the iterated-log bound precisely at steps where squaring the
length loses little more than half of the extremal density. -/
theorem square_obstruction {k : ℕ} (hk : 1 < k) (h : ¬ Summable (extremal k))
    (C : ℝ) (b : ℕ) :
    ∃ j > b, C < ((j+2 : ℕ) : ℝ)^2 * condensed k (j+1) ∧
      ((j+1 : ℕ) : ℝ)^2 * extremal k (2^j) <
        2 * ((j+2 : ℕ) : ℝ)^2 * extremal k (2^(j+1)) := by
  let s (i : ℕ) : ℝ := ((i+1 : ℕ) : ℝ)^2 * condensed k i
  have hu : ¬ BddAbove (Set.range s) := by
    rintro ⟨c,hc⟩
    have hs : Summable fun i : ℕ ↦ (1 : ℝ) / ((i+1 : ℕ) : ℝ)^2 :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply h
    apply (summable_condensed hk).mp
    refine .of_nonneg_of_le (fun i ↦ mul_nonneg (by positivity) (extremal_nonneg _ _))
      ?_ (hs.mul_left c)
    intro i
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
    exact hc (Set.mem_range_self i)
  have ne (i : ℕ) : (Finset.range (i+1)).Nonempty :=
    ⟨i, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image _ s (ne (b+1))
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp hu (max C (s m))
  let P (t : ℕ) := max C (s m) < s t
  have hex : ∃ t, P t := ⟨i,hi⟩
  classical
  let n := Nat.find hex
  have hn : P n := Nat.find_spec hex
  have hnb : b+1 < n := by
    by_contra! hle
    exact (max_lt_iff.mp hn).2.not_ge (hm n (Finset.mem_range.mpr (by omega)))
  let j := n-1
  have hj : j+1 = n := by omega
  have hj' : ¬ P j := Nat.find_min hex (show j < n by omega)
  have hl : s j < s n := lt_of_le_of_lt (le_of_not_gt hj') hn
  rw [← hj] at hn hl
  refine ⟨j, by omega, (max_lt_iff.mp hn).1, ?_⟩
  apply (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2^j)).mp
  dsimp only [s, condensed] at hl
  rw [pow_succ (2 : ℝ)] at hl
  convert hl using 1 <;> first | rfl | ring

end Erdos3
