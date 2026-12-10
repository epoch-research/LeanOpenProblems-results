import Submission.EnergyUpper
import Submission.Partners
import Submission.LogBounds
import Submission.Height

/-! A polynomial bound for a set of positive integers whose restricted pair sums
are all supported on the same set of primes. -/

namespace Erdos126Aux

open Finset

/-- A group of partners giving a large weight to the *same* prime is small:
its negative energy at this prime must be offset by the energies at the other primes. -/
private theorem partner_bound {B S : Finset ℕ} {p u H : ℕ} {t : ℝ}
    (hpos : ∀ x ∈ B, 0 < x) (hu : 0 < u) (hH : 0 < H)
    (hbound : ∀ x ∈ B, ∀ y ∈ B, ht x y ≤ H)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x + y).primeFactors ⊆ S)
    (hpr : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (ht₀ : 0 < t)
    (hscale : Real.log (2 * (H : ℝ)) = 5 * ((S.card : ℝ) + 1) * t)
    (hw : ∀ x ∈ B, t ≤ wt p u x) :
    B.card ≤ 1 + 5 * (S.card + 1)^2 := by
  by_cases hB : B.card = 0
  · simp [hB]
  have hm : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB
  let L := Real.log (2 * (H : ℝ))
  have hL : 0 ≤ L := by rw [show L = _ from hscale]; positivity
  have hneg : energy p B ≤ -(((B.card : ℝ) * B.card - B.card) * t) := by
    have h := B.offDiag.sum_le_card_nsmul (fun xy => excess p xy.1 xy.2 * Real.log p) (-t) <| by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy, hn⟩ := mem_offDiag.mp hxy
      exact excess_neg_of_wt (hpr p hp) hu (hpos x hx) (hpos y hy) hn ht₀ (hw x hx) (hw y hy)
    simpa only [energy, sum_mul, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _),
      Nat.cast_mul, mul_neg] using h
  have hothers : ∑ q ∈ S.erase p, energy q B ≤ (S.card : ℝ) * (B.card * L) := calc
    _ ≤ (S.erase p).card • ((B.card : ℝ) * L) :=
      sum_le_card_nsmul _ _ _ fun q hq => energy_le (hpr q (mem_of_mem_erase hq)) hH hpos hbound
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hL)
      exact_mod_cast card_erase_le (s := S) (a := p)
  have htotal := total_energy_nonneg hpos hs
  rw [← S.sum_erase_add (fun q => energy q B) hp] at htotal
  have hmul : (B.card : ℝ) * (((B.card : ℝ) - 1) * t) ≤ B.card * (S.card * L) := by
    linarith only [htotal, hneg, hothers]
  have hsimp := (mul_le_mul_iff_right₀ hm).mp hmul
  have hcancel : ((B.card : ℝ) - 1) * t ≤ ((S.card : ℝ) * (5 * (S.card + 1 : ℝ))) * t := by
    simpa only [L, hscale, mul_assoc] using hsimp
  have hlin := (mul_le_mul_iff_left₀ ht₀).mp hcancel
  exact_mod_cast (show (B.card : ℝ) ≤ 1 + 5 * ((S.card : ℝ) + 1)^2 by
    nlinarith only [hlin, Nat.cast_nonneg (α := ℝ) S.card])

/-- A point far from an anchor has a large weight at some prime. -/
private theorem exists_large_weight {S : Finset ℕ} {a x H : ℕ} {t : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hs : (a + x).primeFactors ⊆ S)
    (h16 : 16 ≤ H) (hfar : H ≤ (ht a x)^2) (ht₀ : 0 < t)
    (hscale : Real.log (2 * (H : ℝ)) = 5 * ((S.card : ℝ) + 1) * t) :
    ∃ p ∈ S, t ≤ wt p a x := by
  have h1 : (2 : ℝ)^4 ≤ (H : ℝ) := by exact_mod_cast h16
  have h2 : (H : ℝ) ≤ (ht a x : ℝ)^2 := by exact_mod_cast hfar
  have hH : 0 < (H : ℝ) := by linarith only [h1]
  have hlog₁ := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^4) h1
  have hlog₂ := Real.log_le_log hH h2
  rw [Real.log_pow] at hlog₁ hlog₂
  norm_num only [Nat.cast_ofNat] at hlog₁ hlog₂
  rw [Real.log_mul two_ne_zero hH.ne'] at hscale
  have hsum := log_ht_sub_le_weights ha hx hs
  by_contra! h
  have hle : ∑ p ∈ S, wt p a x ≤ (S.card : ℝ) * t := by
    simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul (fun p => wt p a x) t
      (fun p hp => (h p hp).le)
  linarith only [hlog₁, hlog₂, hscale, hsum, hle, ht₀]

/-- The number of positive elements in a set with `S`-smooth pair sums is
at most a cubic polynomial in the number of available primes. -/
theorem positive_card_bound {A S : Finset ℕ}
    (hpos : ∀ x ∈ A, 0 < x) (hpr : ∀ q ∈ S, Nat.Prime q)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x + y).primeFactors ⊆ S) :
    A.card ≤ 256 * (S.card + 1)^3 := by
  classical
  by_cases hsmall : A.card ≤ 256
  · exact hsmall.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨H, h16, hbound, a, ha, b, hb, hfar⟩ := height_anchors hpos (by omega)
  let L := Real.log (2 * (H : ℝ))
  have hH' : (16 : ℝ) ≤ H := by exact_mod_cast h16
  have hL : 0 < L := Real.log_pos (by linarith)
  let t := L / (5 * ((S.card : ℝ) + 1))
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have hscale : Real.log (2 * (H : ℝ)) = 5 * ((S.card : ℝ) + 1) * t := by
    change L = _ * (L / _)
    field_simp
  let C (u p : ℕ) := A.filter fun x => t ≤ wt p u x
  let V (u : ℕ) := S.biUnion (C u)
  have hV (u : ℕ) (hu : u ∈ A) : (V u).card ≤ S.card * (1 + 5 * (S.card + 1)^2) := by
    apply card_biUnion_le_card_mul
    intro p hp
    have hsub : C u p ⊆ A := filter_subset ..
    apply partner_bound (p := p) (u := u) (H := H) (t := t) (fun x hx => hpos x (hsub hx))
      (hpos u hu) (by omega) (fun x hx y hy => hbound x (hsub hx) y (hsub hy))
      (fun x hx y hy => hs x (hsub hx) y (hsub hy)) hpr hp ht₀ hscale
    exact fun x hx => (mem_filter.mp hx).2
  have memV {u x : ℕ} (hu : u ∈ A) (hx : x ∈ A) (hf : x ≠ u ∧ H ≤ (ht u x)^2) : x ∈ V u := by
    obtain ⟨p, hp, hw⟩ := exists_large_weight (hpos u hu) (hpos x hx) (hs u hu x hx hf.1.symm)
      h16 hf.2 ht₀ hscale
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hw⟩⟩
  have hcov : A ⊆ V a ∪ V b := by
    intro x hx
    exact mem_union.mpr ((hfar x hx).imp (memV ha hx) (memV hb hx))
  calc
    A.card ≤ (V a ∪ V b).card := card_le_card hcov
    _ ≤ (V a).card + (V b).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (hV a ha) (hV b hb)
    _ ≤ 256 * (S.card + 1)^3 := by nlinarith only

end Erdos126Aux
