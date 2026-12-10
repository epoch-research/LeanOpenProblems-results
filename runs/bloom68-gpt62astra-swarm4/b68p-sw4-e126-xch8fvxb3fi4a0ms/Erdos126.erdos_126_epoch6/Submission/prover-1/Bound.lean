import Submission.Height
import Submission.Heavy

/-!
# A cubic bound for the size of the set

The signed kernels have nonpositive total weight on every off-diagonal pair. On a
class heavy for one prime, the contribution of that prime is uniformly positive,
whereas the energy estimate bounds how far the other contributions can be negative.
The classes from two centers cover the entire set.
-/

namespace E126Core
open Finset

noncomputable section

private theorem weight_nonpos (S : Finset ℕ) (a b : ℕ) (hab : a ≠ b)
    (hsmooth : (a+b).primeFactors ⊆ S) : ∑ q ∈ S, K q a b * Real.log q ≤ 0 := by
  have hd := mt Nat.eq_of_dist_eq_zero hab
  have hle : Nat.dist a b ≤ a+b := by unfold Nat.dist; omega
  have hdlog : Real.log (Nat.dist a b : ℕ) ≤ Real.log (a+b : ℕ) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hd) (by exact_mod_cast hle)
  simp only [K, sub_mul, sum_sub_distrib, sum_factor_log_eq S _ hsmooth]
  exact sub_nonpos.mpr ((sum_factor_log_le S (Nat.dist a b)).trans hdlog)

private theorem class_card (B S : Finset ℕ) (H : ℝ) (p c : ℕ)
    (hH : 4 * Real.log 2 ≤ H) (hpS : p ∈ S) (hc : c ≠ 0)
    (hb : ∀ x ∈ B, x ≠ 0) (hprime : ∀ q ∈ S, q.Prime)
    (hclose : ∀ x ∈ B, ∀ y ∈ B, hgt x y ≤ H)
    (hsmooth : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x+y).primeFactors ⊆ S)
    (hheavy : ∀ x ∈ B, heavy H S.card p c x) : B.card ≤ 6 * S.card ^ 2 := by
  classical
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < H := by linarith
  have hsN : 0 < S.card := card_pos.mpr ⟨p,hpS⟩
  have hsR : (0:ℝ) < S.card := by exact_mod_cast hsN
  rcases Nat.eq_zero_or_pos B.card with hzero|hmN
  · simp [hzero]
  have hm : (0:ℝ) < B.card := by exact_mod_cast hmN
  let E (q : ℕ) : ℝ := ∑ ij ∈ B.offDiag, K q ij.1 ij.2 * Real.log q
  have hE : ∑ q ∈ S, E q ≤ 0 := by
    unfold E; rw [sum_comm]
    apply sum_nonpos
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    exact weight_nonpos S _ _ hne (hsmooth x hx y hy hne)
  have hlow (q : ℕ) (hq : q ∈ S) : -(B.card:ℝ) * (H + Real.log 2) ≤ E q := by
    have hq' := hprime q hq
    calc
      -(B.card:ℝ) * (H + Real.log 2) ≤ -(B.card:ℝ) * ((cutoff H q : ℝ) * Real.log q) :=
        mul_le_mul_of_nonpos_left (cutoff_mul_log_le H hpos.le q hq') (by linarith)
      _ = (-(B.card:ℝ) * cutoff H q) * Real.log q := (mul_assoc ..).symm
      _ ≤ (∑ ij ∈ B.offDiag, K q ij.1 ij.2) * Real.log q := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
        exact energy_ge B q _ hq' hb fun x hx y hy hne ↦
          valuation_cutoff H q x y hq' (hb x hx) (hb y hy) hne (hclose x hx y hy)
      _ = E q := by simp [E, sum_mul]
  have hrest : -(S.card:ℝ) * ((B.card:ℝ) * (H + Real.log 2)) ≤ ∑ q ∈ S.erase p, E q := calc
    _ ≤ -((S.erase p).card:ℝ) * ((B.card:ℝ) * (H + Real.log 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact neg_le_neg (by exact_mod_cast (card_erase_le (s:=S) (a:=p)))
    _ = ∑ _q ∈ S.erase p, -(B.card:ℝ) * (H + Real.log 2) := by simp
    _ ≤ _ := sum_le_sum fun q hq ↦ hlow q (mem_of_mem_erase hq)
  have hupper : E p ≤ (S.card:ℝ) * (B.card:ℝ) * (H + Real.log 2) := by
    rw [← sum_erase_add S E hpS] at hE
    linarith only [hrest, hE]
  let t := H / (4 * (S.card:ℝ))
  have hlowp : (B.card:ℝ) * ((B.card:ℝ) - 1) * t ≤ E p := calc
    _ = ∑ _ij ∈ B.offDiag, t := by
      have h : B.card ≤ B.card * B.card := Nat.le_mul_of_pos_right _ hmN
      rw [sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub h, Nat.cast_mul]; ring
    _ ≤ _ := sum_le_sum fun ⟨x,y⟩ hxy ↦ by
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
      exact heavy_co_class S p c x y H hpos hsN (hprime p hpS) hc (hb x hx) (hb y hy) hne
        (hheavy x hx) (hheavy y hy)
  have hnum : ((B.card:ℝ) - 1) * H / (4 * (S.card:ℝ)) ≤ (S.card:ℝ) * (H + Real.log 2) := by
    apply le_of_mul_le_mul_left _ hm
    simpa [t, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using (hlowp.trans hupper)
  have hm' := (div_le_iff₀ (show (0:ℝ) < 4 * S.card by positivity)).mp hnum
  have hsub : (B.card:ℝ) - 1 ≤ 5 * (S.card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hm', mul_nonneg (sq_nonneg (S.card:ℝ)) (sub_nonneg.mpr hH)]
  have hs1 : (1:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast (Nat.one_le_pow 2 S.card hsN)
  exact_mod_cast (show (B.card:ℝ) ≤ 6 * (S.card:ℝ)^2 by linarith)

/-- A set of positive integers with every off-diagonal pair sum supported on a
set of `s` primes has cardinality at most `300 + 12 s³`. -/
theorem card_poly (A S : Finset ℕ) (hpos : ∀ x ∈ A, x ≠ 0) (hprime : ∀ p ∈ S, p.Prime)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 300 + 12 * S.card ^ 3 := by
  classical
  by_cases hbig : 300 ≤ A.card
  · obtain ⟨H,hH,hbound,c,hc,d,hd,hcenters⟩ := height_setup A hpos hbig
    let C (z p : ℕ) : Finset ℕ := A.filter (heavy H S.card p z)
    let F (z : ℕ) : Finset ℕ := S.biUnion (C z)
    have hF (z : ℕ) (hz : z ∈ A) : (F z).card ≤ S.card * (6 * S.card^2) := by
      apply card_biUnion_le_card_mul
      intro p hp
      exact class_card (C z p) S H p z hH hp (hpos z hz)
        (fun x hx ↦ hpos x (mem_filter.mp hx).1) hprime
        (fun x hx y hy ↦ hbound x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun x hx y hy ↦ hsmooth x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun x hx ↦ (mem_filter.mp hx).2)
    have hmem (z : ℕ) (hz : z ∈ A) (y : ℕ) (hy : y ∈ A) (hfar : H/2 ≤ hgt z y) : y ∈ F z := by
      have hne : z ≠ y := by
        rintro rfl; rw [hgt_self] at hfar; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
      obtain ⟨p,hp,hp'⟩ := heavy_exists S z y H hH (hpos z hz) (hpos y hy) (hsmooth z hz y hy hne)
        (hfar.trans (hgt_le_log_sum z y (hpos z hz) (hpos y hy)))
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hy,hp'⟩⟩
    have hcov : A ⊆ F c ∪ F d := by
      intro y hy
      exact mem_union.mpr ((hcenters y hy).imp (hmem c hc y hy) (hmem d hd y hy))
    calc
      A.card ≤ (F c ∪ F d).card := card_le_card hcov
      _ ≤ (F c).card + (F d).card := card_union_le ..
      _ ≤ S.card * (6 * S.card^2) + S.card * (6 * S.card^2) := add_le_add (hF c hc) (hF d hd)
      _ = 12 * S.card ^ 3 := by ring
      _ ≤ _ := by omega
  · omega

end
end E126Core
