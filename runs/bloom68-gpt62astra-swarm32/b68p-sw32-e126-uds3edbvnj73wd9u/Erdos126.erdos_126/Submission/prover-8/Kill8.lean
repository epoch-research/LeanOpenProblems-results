import FormalConjecturesUtil

/-! # A deletion bound for signed valuation energy

To bound the negative energy accumulated by all distinct pairs, delete the two elements with
maximal valuation of their sum. Their joint interaction with any remaining element is nonnegative,
so there is only a loss from the two deleted elements' interaction with one another.
-/

namespace Erdos126

private lemma minvals_le_dist8 {p a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hne : b ≠ c) :
    min ((a+b).factorization p) ((a+c).factorization p) ≤ (Nat.dist b c).factorization p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
  have hb : p^k ∣ a+b := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  have hc : p^k ∣ a+c := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)
  rcases le_total b c with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hc hb
  · rw [Nat.dist_eq_sub_of_le_right h]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hb hc

private lemma sum_offDiag_insert8 (W : ℕ → ℕ → ℝ) (hcom : ∀ a b, W a b = W b a)
    {B : Finset ℕ} {x : ℕ} (hn : x ∉ B) :
    ∑ u ∈ (insert x B).offDiag, W u.1 u.2 =
      (∑ u ∈ B.offDiag, W u.1 u.2) + 2 * ∑ z ∈ B, W x z := by
  classical
  rw [Finset.offDiag_insert hn, Finset.sum_union (by grind [Finset.disjoint_left]),
    Finset.sum_union (by grind [Finset.disjoint_left])]
  simp only [Finset.sum_product, Finset.sum_singleton]
  simp_rw [hcom _ x]
  ring

private noncomputable def signedVal8 (p a b : ℕ) : ℝ :=
  (((Nat.dist a b).factorization p : ℝ) - (a+b).factorization p) * Real.log p

private lemma comm8 (p a b : ℕ) : signedVal8 p a b = signedVal8 p b a := by
  simp [signedVal8, Nat.dist_comm a b, add_comm a b]

/-- Signed energy lower bound using the largest per-row *excess* valuation of a sum,
relative to the sum of an element with itself. -/
theorem energy_excess8 {p : ℕ} (hp : p.Prime) (B : Finset ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hpos : ∀ b ∈ B, 0 < b)
    (hcap : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      (((x+y).factorization p - (2*x).factorization p : ℕ) : ℝ) * Real.log p ≤ L) :
    -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag,
      (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) * Real.log p := by
  classical
  change -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, signedVal8 p z.1 z.2
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : B.offDiag.Nonempty
    · obtain ⟨⟨x,y⟩, hxy, hmax⟩ := B.offDiag.exists_max_image (fun z => (z.1+z.2).factorization p) he
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      let C := (B.erase x).erase y
      have hCx : x ∉ C := by simp [C]
      have hCy : y ∉ C := by simp [C]
      have hCB : C ⊆ B := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hCBl : C ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hCB, fun h => hCx (h ▸ hx)⟩
      have hxYC : x ∉ insert y C := by simp [hne, hCx]
      have heq : insert x (insert y C) = B := by
        dsimp [C]
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hy⟩), Finset.insert_erase hx]
      have ihC := ih C hCBl (fun z hz => hpos z (hCB hz))
        (fun z hz w hw hzw => hcap z (hCB hz) w (hCB hw) hzw)
      have hl := Real.log_natCast_nonneg p
      have hmut : -L ≤ signedVal8 p x y := by
        have hm : min ((2*x).factorization p) ((x+y).factorization p) ≤
            (Nat.dist x y).factorization p := by
          simpa only [two_mul] using minvals_le_dist8 (a := x) hp (hpos x hx) hne
        have ht : ((x+y).factorization p : ℝ) ≤
            (((x+y).factorization p - (2*x).factorization p : ℕ) : ℝ) + (Nat.dist x y).factorization p := by
          exact_mod_cast (show (x+y).factorization p ≤ _ from by omega)
        dsimp [signedVal8]
        have hw := hcap x hx y hy hne
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) hl]
      have hcross (z : ℕ) (hz : z ∈ C) : 0 ≤ signedVal8 p x z + signedVal8 p y z := by
        have hxz : x ≠ z := by rintro rfl; exact hCx hz
        have hyz : y ≠ z := by rintro rfl; exact hCy hz
        have hxzm := hmax (x,z) (Finset.mem_offDiag.mpr ⟨hx,hCB hz,hxz⟩)
        have hyzm := hmax (y,z) (Finset.mem_offDiag.mpr ⟨hy,hCB hz,hyz⟩)
        change (x+z).factorization p ≤ (x+y).factorization p at hxzm
        change (y+z).factorization p ≤ (x+y).factorization p at hyzm
        have hm₁ : (y+z).factorization p ≤ (Nat.dist x z).factorization p := by
          have h := minvals_le_dist8 (a := y) hp (hpos y hy) hxz
          rwa [add_comm y x, min_eq_right hyzm] at h
        have hm₂ : (x+z).factorization p ≤ (Nat.dist y z).factorization p := by
          have h := minvals_le_dist8 (a := x) hp (hpos x hx) hyz
          rwa [min_eq_right hxzm] at h
        dsimp [signedVal8]
        rw [← add_mul]
        apply mul_nonneg _ hl
        have h₁ := (Nat.cast_le (α := ℝ)).mpr hm₁
        have h₂ := (Nat.cast_le (α := ℝ)).mpr hm₂
        linarith
      have hsum := Finset.sum_nonneg hcross
      rw [Finset.sum_add_distrib] at hsum
      rw [← heq, sum_offDiag_insert8 _ (comm8 p) hxYC, sum_offDiag_insert8 _ (comm8 p) hCy,
        Finset.sum_insert hCy, Finset.card_insert_of_notMem hxYC, Finset.card_insert_of_notMem hCy]
      push_cast
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL

end Erdos126
