import Submission.LocalBound
import Submission.Concentration
import Submission.Heights
import Submission.FactorLogs

/-! # A polynomial bound for sets of prescribed sum support

Use the largest *reduced* height, not the largest element. A member far from `a`
contributes a definite fraction of the logarithm of this height at some prime.
At any one prime, a set of such neighbours has quadratically many pairs of
negative energy, whereas its possible energy gain at each other prime is linear.
-/

namespace Erdos126

open Finset

private def Covers (A S : Finset ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
  (rsum x y).primeFactors ⊆ S

private def Heavy (H r p a b : ℕ) : Prop :=
  Real.log H / (4 * (r : ℝ)) ≤ (((rsum a b).factorization p : ℝ) - (delta p : ℝ)) * Real.log p

/-- Compare the energy lost at `p` on all the pairs of `B` with the total
energy that the primes other than `p` could supply. -/
private lemma heavy_card {B S : Finset ℕ} {a H p : ℕ} (ha : 0 < a) (hH : 16 ≤ H)
    (hp : p ∈ S) (hpr : ∀ q ∈ S, q.Prime) (hpos : ∀ x ∈ B, 0 < x)
    (hheight : ∀ x ∈ B, ∀ y ∈ B, rheight x y ≤ H) (hsupp : Covers B S)
    (hheavy : ∀ x ∈ B, Heavy H S.card p a x) : B.card ≤ 9 * S.card ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  let m : ℝ := B.card
  let r : ℝ := S.card
  let L := Real.log H
  let U := Real.log ((2 * H : ℕ) : ℝ)
  let W := L / (4 * r)
  let E (q : ℕ) := ∑ z ∈ B.offDiag, energy q z.1 z.2
  have hm : 0 < m := Nat.cast_pos.mpr hne.card_pos
  have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast (one_le_card.mpr ⟨p, hp⟩)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hHpos : 0 < H := by omega
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hW : 0 < W := div_pos hL (mul_pos (by norm_num) hr)
  have hU : U ≤ 2 * L := by
    dsimp only [U, L]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hHpos.ne')]
    have h2 : (2 : ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
    linarith only [Real.log_le_log (by norm_num) h2]
  have htotal : 0 ≤ ∑ q ∈ S, E q := by
    dsimp only [E]
    rw [sum_comm]
    apply sum_nonneg
    intro z hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact total_energy_nonneg (hpos _ hx) (hpos _ hy) hne S (hsupp _ hx _ hy hne)
  have hcard : (B.offDiag.card : ℝ) = m * (m - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_right _ hne.card_pos), Nat.cast_mul]
    dsimp only [m]
    ring
  have hneg : E p ≤ -(m * (m - 1) * W) := calc
    E p ≤ ∑ _z ∈ B.offDiag, -W := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hz
      exact energy_neighbours (hpr p hp) ha (hpos _ hx) (hpos _ hy) hxy hW (hheavy _ hx) (hheavy _ hy)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard, mul_neg]
  have hother : ∑ q ∈ S.erase p, E q ≤ r * (m * U) := calc
    _ ≤ ∑ _q ∈ S.erase p, m * U := by
      apply sum_le_sum
      intro q hq
      refine local_bound (hpr q (mem_of_mem_erase hq)) (Nat.mul_pos (by decide) hHpos) B hpos ?_ ?_
      · intro x hx y hy _
        exact (rsum_le_twice_height (hpos _ hx) (hpos _ hy)).trans
          (Nat.mul_le_mul_left _ (hheight _ hx _ hy))
      · intro x hx y hy _
        exact (rdiff_le_twice_height (hpos _ hx) (hpos _ hy)).trans
          (Nat.mul_le_mul_left _ (hheight _ hx _ hy))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hm.le (Real.log_natCast_nonneg _))
      dsimp only [r]
      exact_mod_cast (card_erase_le (s := S) (a := p))
  rw [← sum_erase_add _ E hp] at htotal
  have hineq : (m - 1) * W ≤ r * U := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [htotal, hneg, hother]
  have hineq' := hineq.trans (mul_le_mul_of_nonneg_left hU hr.le)
  dsimp only [W] at hineq'
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hineq'
  have hcancel : (m - 1) * L ≤ (8 * r ^ 2) * L := by linarith only [hineq']
  have hfinal : m ≤ 9 * r ^ 2 := by
    linarith only [(mul_le_mul_iff_left₀ hL).mp hcancel, one_le_pow₀ (n := 2) hr1]
  dsimp only [m, r] at hfinal
  exact_mod_cast hfinal

/-- For a fixed vertex, cover the vertices at height at least `√H` by at most
`S.card` heavy neighbourhoods. -/
private lemma distant_card {A S : Finset ℕ} {a H : ℕ} (ha : a ∈ A) (hH : 16 ≤ H)
    (hpr : ∀ p ∈ S, p.Prime) (hpos : ∀ x ∈ A, 0 < x)
    (hheight : ∀ x ∈ A, ∀ y ∈ A, rheight x y ≤ H) (hsupp : Covers A S) :
    (A.filter (fun b ↦ H ≤ (rheight a b)^2)).card ≤ 9 * S.card ^ 3 := by
  classical
  let B (p : ℕ) := A.filter (fun b ↦ Heavy H S.card p a b)
  have hcov : A.filter (fun b ↦ H ≤ (rheight a b)^2) ⊆ S.biUnion B := by
    intro b hb
    obtain ⟨hb, hfar⟩ := mem_filter.mp hb
    have hab : a ≠ b := by
      rintro rfl
      rw [rheight_self (hpos a ha), one_pow] at hfar
      omega
    have hsum := height_le_rsum (hpos a ha) (hpos b hb)
    obtain ⟨p, hp, hlarge⟩ := exists_heavy hH (hfar.trans (Nat.pow_le_pow_left hsum 2)) S
      (hsupp a ha b hb hab)
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hb, hlarge⟩⟩
  have hB (p : ℕ) (hp : p ∈ S) : (B p).card ≤ 9 * S.card^2 := by
    have hsub : B p ⊆ A := filter_subset ..
    apply heavy_card (hpos _ ha) hH hp hpr (fun x hx ↦ hpos x (hsub hx))
        (fun x hx y hy ↦ hheight x (hsub hx) y (hsub hy))
        (fun x hx y hy ↦ hsupp x (hsub hx) y (hsub hy))
    exact fun x hx ↦ (mem_filter.mp hx).2
  calc
    _ ≤ (S.biUnion B).card := card_le_card hcov
    _ ≤ ∑ p ∈ S, (B p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, 9 * S.card^2 := sum_le_sum hB
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]; ring

private theorem positive_card_bound {A S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime)
    (hpos : ∀ x ∈ A, 0 < x) (hsupp : Covers A S) : A.card ≤ 256 + 18 * S.card ^ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := (A ×ˢ A).exists_max_image
    (fun z : ℕ × ℕ ↦ rheight z.1 z.2) (hne.product hne)
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  let H := rheight a b
  have hheight (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) : rheight x y ≤ H :=
    hmax (x,y) (mem_product.mpr ⟨hx, hy⟩)
  by_cases hH : 16 ≤ H
  · -- Every vertex is distant from at least one of the two endpoints of the diameter.
    let far (x : ℕ) := A.filter (fun y ↦ H ≤ (rheight x y)^2)
    have hcover : A ⊆ far a ∪ far b := by
      intro x hx
      have htri := rheight_triangle (hpos a ha) (hpos x hx) (hpos b hb)
      rw [rheight_comm x b] at htri
      rcases le_total (rheight a x) (rheight b x) with h | h
      · apply mem_union.mpr <| Or.inr <| mem_filter.mpr ⟨hx, ?_⟩
        exact htri.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ h)
      · apply mem_union.mpr <| Or.inl <| mem_filter.mpr ⟨hx, ?_⟩
        exact htri.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ h)
    have hcard := (card_le_card hcover).trans (card_union_le _ _)
    have hfar (x : ℕ) (hx : x ∈ A) : (far x).card ≤ 9 * S.card ^ 3 :=
      distant_card hx hH hpr hpos hheight hsupp
    have := add_le_add (hfar a ha) (hfar b hb)
    omega
  · have hsmall := card_le_of_height_le (hpos a ha) hpos (hheight a ha)
    have hsq : (H+1)^2 ≤ 16^2 := Nat.pow_le_pow_left (by omega) _
    omega

/-- Number of primes appearing in the original off-diagonal product. -/
def supportSize (A : Finset ℕ) : ℕ := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card

theorem card_le_cubic (A : Finset ℕ) : A.card ≤ 257 + 18 * (supportSize A)^3 := by
  let P := ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)
  have hP : P ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    rintro ⟨a,b⟩ hab
    have hne : a ≠ b := (mem_offDiag.mp hab).2.2
    dsimp
    omega
  have hsupp : Covers (A.erase 0) P.primeFactors := by
    intro x hx y hy hne
    have hg : x.gcd y ∣ x+y := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    have hxy : (x,y) ∈ A.offDiag := mem_offDiag.mpr ⟨mem_of_mem_erase hx, mem_of_mem_erase hy, hne⟩
    have hprod : x+y ∣ P := dvd_prod_of_mem (fun z : ℕ × ℕ ↦ z.1+z.2) hxy
    exact Nat.primeFactors_mono ((Nat.div_dvd_of_dvd hg).trans hprod) hP
  have hcard := positive_card_bound (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    (fun x hx ↦ Nat.pos_of_ne_zero (ne_of_mem_erase hx)) hsupp
  change A.card ≤ 257 + 18 * P.primeFactors.card^3
  by_cases h0 : 0 ∈ A
  · have := card_erase_add_one h0
    omega
  · rw [erase_eq_of_notMem h0] at hcard
    omega

end Erdos126
