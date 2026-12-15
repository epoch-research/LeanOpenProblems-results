import Submission.Necessary

/-! # A sufficient periodic test for Erdős 647

Test only the congruences `z ≡ k [MOD d]` with `d ≤ B`.
The origin passes every such test. A small enough positive representative
satisfies the original condition by pairing the divisors of `z-k`.
-/

namespace Erdos647

/-- An elementary estimate, useful at a point divisible by all the moduli. -/
theorem twice_tau_le {k : ℕ} (hk : 0 < k) :
    2 * k.divisors.card ≤ k + 2 := by
  have hs : k.divisors ⊆ insert k (Finset.Icc 1 (k / 2)) := by
    intro d hd
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hpos := Nat.pos_of_dvd_of_pos hdiv hk
    by_cases he : d = k
    · exact Finset.mem_insert.mpr (.inl he)
    refine Finset.mem_insert.mpr (.inr (Finset.mem_Icc.mpr ⟨hpos, ?_⟩))
    obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by
      by_contra! h
      interval_cases q <;> simp_all
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      ((Nat.mul_le_mul_left d hq2).trans hq.ge)
  have hc := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  rw [Nat.card_Icc] at hc
  omega

/-- Matching moduli between 1 and `B`. -/
def matchesAt (B z k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter fun d ↦ z % d = k % d

/-- A sufficient test that is periodic in `z`. -/
def Passes (B z : ℕ) : Prop := ∀ k : ℕ, 0 < k → 2 * (matchesAt B z k).card ≤ k + 2

namespace Passes

variable {B z z' : ℕ}

/-- It suffices to test the shifts strictly below `2*B`. -/
theorem of_short (h : ∀ k : ℕ, 0 < k → k < 2 * B →
    2 * (matchesAt B z k).card ≤ k + 2) : Passes B z := by
  intro k hk
  rcases lt_or_ge k (2*B) with hlt | hge
  · exact h k hk hlt
  have hc : (matchesAt B z k).card ≤ (Finset.Icc 1 B).card := Finset.card_filter_le _ _
  rw [Nat.card_Icc] at hc
  omega

/-- Every modulus needs only the residue of `z` modulo the common period. -/
theorem of_modEq (h : Passes B z) (he : z ≡ z' [MOD (Finset.Icc 1 B).lcm id]) :
    Passes B z' := by
  intro k hk
  have hr : matchesAt B z' k = matchesAt B z k := by
    apply Finset.filter_congr
    intro d hd
    have hm : z % d = z' % d := he.of_dvd (Finset.dvd_lcm (f := id) hd)
    rw [hm]
  rw [hr]
  exact h k hk

theorem zero (B : ℕ) : Passes B 0 := by
  intro k hk
  have hs : matchesAt B 0 k ⊆ k.divisors := by
    intro d hd
    have he := (Finset.mem_filter.mp hd).2
    rw [Nat.zero_mod] at he
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero he.symm, hk.ne'⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans (twice_tau_le hk)

/-- Every divisor of `z-k` is in `matchesAt` or complementary to one there. -/
theorem fits (h : Passes B z) (hz : z ≤ (B + 1)^2) : Fits z := by
  intro k hk hlt
  let m := z - k
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  let S := matchesAt B z k
  let f : ℕ → ℕ := (m / ·)
  have hmem : ∀ d, d ∣ m → d ≤ B → d ∈ S := by
    intro d hd hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd hm,hb⟩, ?_⟩
    exact ((Nat.modEq_iff_dvd' hlt.le).mpr hd).symm
  have hs : m.divisors ⊆ S ∪ S.image f := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    apply Finset.mem_union.mpr
    rcases le_or_gt d B with hb | hb
    · exact .inl (hmem _ hd' hb)
    have hc : m / d ≤ B := by
      by_contra! hbad
      have he : (B+1)^2 ≤ m := by
        rw [pow_two]
        exact (Nat.mul_le_mul hb hbad).trans (Nat.mul_div_cancel' hd').le
      unfold m at he
      omega
    exact .inr (Finset.mem_image.mpr ⟨m / d, hmem _ (Nat.div_dvd_of_dvd hd') hc,
      Nat.div_div_self hd' hm.ne'⟩)
  calc
    m.divisors.card ≤ (S ∪ S.image f).card := Finset.card_le_card hs
    _ ≤ S.card + (S.image f).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ k + 2 := by rw [← two_mul]; exact h k hk

end Passes
end Erdos647
