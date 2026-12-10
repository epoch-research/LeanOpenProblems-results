import Submission.Energy
import Submission.Diameter
import Submission.Witness

/-! # A polynomial bound for the cardinality of a set with smooth pair sums

Use two endpoints of the diameter in reduced height. Every point is far from at
least one endpoint, and the prime witness for this pair puts the point in a
high-valuation ball about the negative of that endpoint. The energy bound on
such a ball, applied at the minimum valuation of its members, controls its size.
-/

namespace Erdos126

open Finset

private noncomputable def weight (x y p : ℕ) : ℝ :=
  (((x+y).factorization p - (2*x).factorization p : ℕ) : ℝ) * Real.log p

private theorem cluster_card {A S : Finset ℕ} {cap : ℕ → ℕ} {U : ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hpos : ∀ z ∈ A, 0 < z)
    (hs : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → (y+z).primeFactors ⊆ S)
    (hc : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → ∀ q ∈ S, (y+z).factorization q ≤ cap q)
    (hd : ∀ y ∈ A, ∀ q ∈ S, (((cap q - (2*y).factorization q : ℕ) : ℝ) * Real.log q ≤
      3 * Real.log U)) (hU : 2 ≤ U) {x p : ℕ} (hx : x ∈ A) (hp : p ∈ S)
    {B : Finset ℕ} (hB : B ⊆ A)
    (hw : ∀ y ∈ B, x ≠ y ∧ Real.log U ≤ 4 * S.card * weight x y p) :
    B.card ≤ 12 * S.card ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z, hz, hmin⟩ := B.exists_min_image (fun y ↦ (x+y).factorization p) hne
  obtain ⟨hxz, hweight⟩ := hw z hz
  have hlog : 0 < Real.log U := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  have hball : ∀ y ∈ B, p ^ (x+z).factorization p ∣ x+y := by
    intro y hy
    exact ((hprime p hp).pow_dvd_iff_le_factorization (show x+y ≠ 0 by have := hpos x hx; omega)).2
      (hmin y hy)
  have hE : (B.card : ℝ) * weight x z p ≤ S.card * (3 * Real.log U) :=
    energy_ball hprime (fun y hy ↦ hpos y (hB hy))
      (fun y hy z hz ↦ hs y (hB hy) z (hB hz)) (fun y hy z hz ↦ hc y (hB hy) z (hB hz))
      (fun y hy ↦ hd y (hB hy)) (by positivity) hp (hc x hx z (hB hz) hxz p hp) (hpos x hx) hball
  have hbound : (B.card : ℝ) * Real.log U ≤ 12 * (S.card : ℝ)^2 * Real.log U := calc
    _ ≤ B.card * (4 * S.card * weight x z p) := mul_le_mul_of_nonneg_left hweight (Nat.cast_nonneg _)
    _ = (4 * S.card) * (B.card * weight x z p) := by ring
    _ ≤ (4 * (S.card : ℝ)) * (S.card * (3 * Real.log U)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right hbound hlog)

/-- Positive inputs and a common prime support for the off-diagonal sums imply a cubic bound. -/
theorem card_le_cube {A S : Finset ℕ} (hprime : ∀ q ∈ S, q.Prime) (hpos : ∀ z ∈ A, 0 < z)
    (hs : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → (y+z).primeFactors ⊆ S) (hn : 2 ≤ A.card) :
    A.card ≤ 24 * S.card ^ 3 := by
  classical
  obtain ⟨U, hU, hUb, a, ha, b, hb, hab⟩ := exists_height_max hpos hn
  obtain ⟨cap, hc, hd⟩ := exists_caps hprime hpos hU hUb
  let X : Finset ℕ := {a, b}
  have hX : X ⊆ A := by
    intro x hx
    rcases (show x = a ∨ x = b by simpa [X] using hx) with rfl | rfl
    · exact ha
    · exact hb
  let cluster (i : ℕ × ℕ) := A.filter (fun y ↦ i.1 ≠ y ∧ Real.log U ≤ 4 * S.card * weight i.1 y i.2)
  have hcluster (i : ℕ × ℕ) (hi : i ∈ X ×ˢ S) : (cluster i).card ≤ 12 * S.card ^ 2 :=
    cluster_card hprime hpos hs hc hd hU (hX (mem_product.mp hi).1) (mem_product.mp hi).2
      (filter_subset _ _) (fun _ hy ↦ (mem_filter.mp hy).2)
  have hcover : A ⊆ (X ×ˢ S).biUnion cluster := by
    intro y hy
    have htri := ht_triangle (hpos a ha) (hpos b hb) (hpos y hy)
    rw [hab, ht_symm y b] at htri
    have hfar : ∃ x ∈ X, U ≤ ht x y ^ 2 := by
      rcases le_total (ht a y) (ht b y) with h | h
      · exact ⟨b, by simp [X], htri.trans (by rw [sq]; gcongr)⟩
      · exact ⟨a, by simp [X], htri.trans (by rw [sq]; gcongr)⟩
    obtain ⟨x, hx, hfar⟩ := hfar
    have hxA := hX hx
    have hxy : x ≠ y := by
      rintro rfl
      simp [ht, Nat.div_self (hpos x hxA)] at hfar
      omega
    obtain ⟨p, hp, hw⟩ := exists_prime_witness (hpos x hxA) (hpos y hy) (hs x hxA y hy hxy)
    change Real.log (ht x y) ≤ 2 * S.card * weight x y p at hw
    have hfar' : Real.log U ≤ 2 * Real.log (ht x y) := calc
      _ ≤ Real.log ((ht x y : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast (show 0 < U by omega))
        (by exact_mod_cast hfar)
      _ = _ := by rw [Real.log_pow, Nat.cast_ofNat]
    exact mem_biUnion.mpr ⟨(x,p), mk_mem_product hx hp, mem_filter.mpr ⟨hy, hxy, by
      dsimp only
      linarith only [hw, hfar']⟩⟩
  have hXcard : X.card ≤ 2 := Finset.card_le_two
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i ∈ X ×ˢ S, 12 * S.card ^ 2 := sum_le_sum hcluster
    _ = (X.card * S.card) * (12 * S.card ^ 2) := by simp
    _ ≤ (2 * S.card) * (12 * S.card ^ 2) := by gcongr
    _ = _ := by ring

/-- Applied to the actual product. Dropping zero costs at most one element. -/
theorem card_le_cube_primeFactors (A : Finset ℕ) :
    A.card ≤ 24 * (∏ e ∈ A.offDiag, (e.1 + e.2)).primeFactors.card ^ 3 + 2 := by
  let P := ∏ e ∈ A.offDiag, (e.1 + e.2)
  let S := P.primeFactors
  change A.card ≤ 24 * S.card ^ 3 + 2
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    have h := (mem_offDiag.mp he).2.2
    omega
  have hprime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  let D := A.erase 0
  have hpos : ∀ z ∈ D, 0 < z := fun z hz ↦ (Nat.pos_of_ne_zero (mem_erase.mp hz).1)
  have hs : ∀ y ∈ D, ∀ z ∈ D, y ≠ z → (y+z).primeFactors ⊆ S := by
    intro y hy z hz hyz
    have hmem : (y,z) ∈ A.offDiag := mem_offDiag.mpr ⟨(mem_erase.mp hy).2, (mem_erase.mp hz).2, hyz⟩
    exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun e : ℕ × ℕ ↦ e.1+e.2) hmem) hP
  have hc : A.card ≤ D.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (card_erase_add_one h).ge
    · simp [D, erase_eq_of_notMem h]
  by_cases h : 2 ≤ D.card
  · have hb := card_le_cube hprime hpos hs h
    omega
  · omega

end Erdos126
