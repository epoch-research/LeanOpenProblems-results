import Submission.HeightMetric
import Submission.Neighbors

/-!
# A polynomial bound in terms of the size of the prime support

Take two anchors with maximal reduced height. For each element, its two heights
relative to the anchors account for this maximal height. Thus for at least one
anchor and prime the element has large positive weight. The neighbor bound
limits the number of elements that can be accounted for in each of these ways.
-/

namespace Erdos126Aux

open Finset

theorem positive_card_bound {X S : Finset ℕ} (hpos : ∀ x ∈ X, 0 < x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hsub : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (x + y).primeFactors ⊆ S) :
    X.card ≤ 1 + 2 * (S.card * (1 + 16 * (S.card + 1)^2)) := by
  classical
  by_cases hsmall : X.card ≤ 1
  · omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_not_ge hsmall)
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := (X ×ˢ X).exists_max_image (fun z => height z.1 z.2)
    ⟨(u,v), mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let H := height a b
  have hmax' (x) (hx : x ∈ X) (y) (hy : y ∈ X) : height x y ≤ H :=
    hmax (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have hH : 2 ≤ H := (two_le_height (hpos _ hu) (hpos _ hv) huv).trans (hmax' _ hu _ hv)
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  let t := Real.log (2 * (H : ℝ)) / (16 * ((S.card : ℝ) + 1))
  have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have ht : 0 < t := div_pos (Real.log_pos (by linarith)) (by linarith)
  have hL : Real.log (2 * (H : ℝ)) = 16 * ((S.card : ℝ) + 1) * t := by
    dsimp only [t]
    field_simp
  have hL' : Real.log (2 * (H : ℝ)) ≤ 2 * Real.log (H : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hHr]
  let N (c p : ℕ) := X.filter fun x => t ≤ weight p c x
  let U (c : ℕ) := S.biUnion (N c)
  have hcover : X ⊆ U a ∪ U b := by
    intro x hx
    by_contra hnot
    have hsum (c : ℕ) (hmiss : x ∉ U c) :
        (∑ p ∈ S, max (weight p c x) 0) ≤ (S.card : ℝ) * t := by
      calc
        _ ≤ ∑ _p ∈ S, t := by
          apply sum_le_sum
          intro p hp
          apply max_le _ ht.le
          by_contra! hlt
          exact hmiss (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx,hlt.le⟩⟩)
        _ = _ := by simp
    have hma := hsum a (fun hx => hnot (mem_union_left _ hx))
    have hmb := hsum b (fun hx => hnot (mem_union_right _ hx))
    have hax := log_height_le (hpos a ha) (hpos x hx) (hsub a ha x hx)
    have hbx := log_height_le (hpos b hb) (hpos x hx) (hsub b hb x hx)
    have hax' : 0 < (height a x : ℝ) := by exact_mod_cast height_pos (hpos _ ha) (hpos _ hx)
    have hbx' : 0 < (height b x : ℝ) := by exact_mod_cast height_pos (hpos _ hb) (hpos _ hx)
    have htri : (H : ℝ) ≤ (height a x : ℝ) * (height b x : ℝ) := by
      exact_mod_cast height_triangle (hpos _ ha) (hpos _ hb) (hpos _ hx)
    have htri' := Real.log_le_log (by linarith : (0 : ℝ) < H) htri
    rw [Real.log_mul hax'.ne' hbx'.ne'] at htri'
    nlinarith only [hma, hmb, hax, hbx, htri', hL, hL', ht, mul_nonneg hs0 ht.le]
  have hNsub (c p : ℕ) : N c p ⊆ X := filter_subset _ _
  have hN (c : ℕ) (hc : c ∈ X) (p : ℕ) (hp : p ∈ S) :
      (N c p).card ≤ 1 + 16 * (S.card + 1)^2 := by
    apply neighbor_bound (hpos c hc) (fun x hx => hpos x (hNsub c p hx))
      (fun x hx y hy => hmax' x (hNsub c p hx) y (hNsub c p hy)) (by omega)
      (fun x hx y hy => hsub x (hNsub c p hx) y (hNsub c p hy)) hprime hp ht hL
    exact fun x hx => (mem_filter.mp hx).2
  have hU (c : ℕ) (hc : c ∈ X) : (U c).card ≤ S.card * (1 + 16 * (S.card + 1)^2) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p ∈ S, (1 + 16 * (S.card + 1)^2) := sum_le_sum (hN c hc)
      _ = _ := by simp
  calc
    X.card ≤ (U a ∪ U b).card := card_le_card hcover
    _ ≤ (U a).card + (U b).card := card_union_le _ _
    _ ≤ _ := by have h₁ := hU a ha; have h₂ := hU b hb; omega

/-- The off-diagonal product in the conjecture (both orders of each pair occur). -/
def sumProduct (A : Finset ℕ) : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

/-- A uniform cubic bound, allowing `0` as a possible member of the set. -/
theorem card_le_cubic (A : Finset ℕ) :
    A.card ≤ 64 * ((sumProduct A).primeFactors.card + 1)^3 := by
  let X := A.erase 0
  let S := (sumProduct A).primeFactors
  have hpos (x : ℕ) (hx : x ∈ X) : 0 < x :=
    Nat.pos_of_ne_zero (mem_erase.mp hx).1
  have hn : sumProduct A ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    rintro ⟨a,b⟩ hab
    have := (mem_offDiag.mp hab).2.2
    change a + b ≠ 0
    omega
  have hs (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ X) (hxy : x ≠ y) :
      (x + y).primeFactors ⊆ S := by
    apply Nat.primeFactors_mono _ hn
    exact dvd_prod_of_mem (fun ⟨a,b⟩ => a+b)
      (mem_offDiag.mpr ⟨mem_of_mem_erase hx, mem_of_mem_erase hy, hxy⟩ : (x,y) ∈ A.offDiag)
  have h := positive_card_bound hpos (fun _ hp => Nat.prime_of_mem_primeFactors hp) hs
  have hX : A.card ≤ X.card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (card_erase_add_one h0).symm.le
    · simp [X, erase_eq_of_notMem h0]
  change A.card ≤ 64 * (S.card + 1)^3
  calc
    A.card ≤ X.card + 1 := hX
    _ ≤ (1 + 2 * (S.card * (1 + 16 * (S.card + 1)^2))) + 1 := Nat.succ_le_succ h
    _ ≤ _ := by ring_nf; omega

end Erdos126Aux
