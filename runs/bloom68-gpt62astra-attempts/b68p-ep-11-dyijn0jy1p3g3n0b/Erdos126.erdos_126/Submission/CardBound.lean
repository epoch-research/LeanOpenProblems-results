import Submission.Neighbors

/-!
# A cardinality bound from the far-neighbor estimate

When the maximum height is greater than 16, the far neighbors of its two
endpoints cover the entire positive part of the set.
-/

namespace Erdos126

private theorem height_support (A : Finset ℕ) {a b : ℕ}
    (ha : a ∈ A.erase 0) (hb : b ∈ A.erase 0) :
    (ht a b).primeFactors ⊆ insert 2 (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors := by
  by_cases hab : a = b
  · subst b
    rw [ht_self (Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1), Nat.prime_two.primeFactors]
    simp
  · have hpair : (a, b) ∈ A.offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩
    have hd : a + b ∣ ∏ z ∈ A.offDiag, (z.1 + z.2) :=
      Finset.dvd_prod_of_mem (fun z : ℕ × ℕ ↦ z.1 + z.2) hpair
    have hP : (∏ z ∈ A.offDiag, (z.1 + z.2)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro z hz hzero
      have hne := (Finset.mem_offDiag.mp hz).2.2
      omega
    exact (Nat.primeFactors_mono ((ht_dvd_add a b).trans hd) hP).trans (Finset.subset_insert _ _)

private theorem far_from_endpoint {x y c : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hlarge : 16 < ht x y) :
    Real.log (ht x y) < 4 * (Real.log (ht x c) - Real.log 2) ∨
    Real.log (ht x y) < 4 * (Real.log (ht y c) - Real.log 2) := by
  have htri : ht x y ≤ ht x c * ht y c := by
    simpa only [ht_comm c y] using ht_triangle hx hy hc
  have hxc : (0 : ℝ) < ht x c := by exact_mod_cast ht_pos hx hc
  have hyc : (0 : ℝ) < ht y c := by exact_mod_cast ht_pos hy hc
  have hlog : Real.log (ht x y) ≤ Real.log (ht x c) + Real.log (ht y c) := by
    rw [← Real.log_mul hxc.ne' hyc.ne']
    exact Real.log_le_log (by exact_mod_cast ht_pos hx hy) (by exact_mod_cast htri)
  have h16 : (2 : ℝ) ^ 4 < ht x y := by norm_num; exact_mod_cast hlarge
  have hlog16 : 4 * Real.log 2 < Real.log (ht x y) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 4) h16
  by_contra! h
  linarith only [hlog, hlog16, h.1, h.2]

private theorem card_le_small_or_twice (B : Finset ℕ) (M : ℕ) (hB : ∀ a ∈ B, 0 < a)
    (hf : ∀ {K x : ℕ}, x ∈ B → 1 < K → (∀ a ∈ B, ∀ b ∈ B, ht a b ≤ K) →
      (B.filter fun b ↦ Real.log K < 4 * (Real.log (ht x b) - Real.log 2)).card ≤ M) :
    B.card ≤ 289 ∨ B.card ≤ 2 * M := by
  obtain hempty | hne := B.eq_empty_or_nonempty
  · left; simp [hempty]
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
    Finset.exists_max_image (B ×ˢ B) (fun z ↦ ht z.1 z.2) (hne.product hne)
  have hh (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) : ht a b ≤ ht x y :=
    hmax (a, b) (Finset.mk_mem_product ha hb)
  rcases le_or_gt (ht x y) 16 with hsmall | hlarge
  · exact Or.inl (card_le_of_ht_le B (K := 16) hB fun a ha b hb ↦ (hh a ha b hb).trans hsmall)
  · right
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    let far (z : ℕ) := B.filter fun b ↦ Real.log (ht x y) < 4 * (Real.log (ht z b) - Real.log 2)
    have hsize (z : ℕ) (hz : z ∈ B) : (far z).card ≤ M := hf (K := ht x y) hz (by omega) hh
    have hcover : B ⊆ far x ∪ far y := by
      intro c hc
      simp only [far, Finset.mem_union, Finset.mem_filter, hc, true_and]
      exact far_from_endpoint (hB x hx) (hB y hy) (hB c hc) hlarge
    calc
      B.card ≤ (far x ∪ far y).card := Finset.card_le_card hcover
      _ ≤ (far x).card + (far y).card := Finset.card_union_le _ _
      _ ≤ 2 * M := by rw [two_mul]; exact add_le_add (hsize x hx) (hsize y hy)

/-- A polynomial estimate for the size of a set in terms of the distinct prime
factors of its restricted sums. -/
theorem card_bound (A : Finset ℕ) :
    A.card ≤ 400 * ((∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card + 1) ^ 3 := by
  let B := A.erase 0
  let P := ∏ z ∈ A.offDiag, (z.1 + z.2)
  let S := insert 2 P.primeFactors
  have hB (a : ℕ) (ha : a ∈ B) : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hSp (p : ℕ) (hp : p ∈ S) : Nat.Prime p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  have hs0 : S.Nonempty := ⟨2, Finset.mem_insert_self _ _⟩
  have hs (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) : (ht a b).primeFactors ⊆ S :=
    height_support A ha hb
  have hA1 : A.card ≤ B.card + 1 := by
    have h : A.card - 1 ≤ B.card := Finset.pred_card_le_card_erase
    omega
  have hSc : S.card ≤ P.primeFactors.card + 1 := Finset.card_insert_le _ _
  change A.card ≤ 400 * (P.primeFactors.card + 1) ^ 3
  rcases card_le_small_or_twice B (S.card * (4 * S.card ^ 2 + 1)) hB
      (fun {_ _} hx hK hht ↦ far_bound B S hSp hs0 hB hx hs hK hht) with hsmall | hlarge
  · have hpow : 0 < (P.primeFactors.card + 1) ^ 3 := by positivity
    omega
  · calc
      A.card ≤ 2 * (S.card * (4 * S.card ^ 2 + 1)) + 1 := hA1.trans (Nat.succ_le_succ hlarge)
      _ ≤ 2 * ((P.primeFactors.card + 1) * (4 * (P.primeFactors.card + 1) ^ 2 + 1)) + 1 := by
        gcongr
      _ ≤ 400 * (P.primeFactors.card + 1) ^ 3 := by ring_nf; omega

end Erdos126
