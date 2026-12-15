import Submission.Erdos672TwoCenterElliptic

/-!
# Affine families of two-center square obstructions

For a square-product primitive AP, the small-prime valuation rows may choose
independently between zero and two given centers. This conditionally rules out the selected
positions when the centers are `a` and `a+620*h`, with `h>0`, and the whole
index pattern fits in the AP. The elliptic input is explicit; this is not a general solution of Erdős 672.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
namespace Erdos672TwoCenterSquareAffine
open Erdos672TwoCenterCurve
open Erdos672TwoCenterElliptic

/-- The original triple pattern, translated by `a` and dilated by `h`. -/
def affineIdx (a h : ℕ) (g : Fin 4) (j : Fin 3) : ℕ := a+h*idx g j

lemma affine_term (n d a h : ℕ) (g : Fin 4) (j : Fin 3) :
    n+affineIdx a h g j*d = (n+a*d)+idx g j*(h*d) := by
  dsimp [affineIdx]; ring

lemma affineIdx_lt {k a h : ℕ} (hk : a+1170*h < k) (g : Fin 4) (j : Fin 3) :
    affineIdx a h g j < k := by
  have hi : idx g j ≤ 1170 := by have := idx_lt g j; omega
  have hh := Nat.mul_le_mul_left h hi
  dsimp [affineIdx]
  nlinarith

lemma affineIdx_ne_left (a h : ℕ) (hh : 0 < h) (g : Fin 4) (j : Fin 3) :
    affineIdx a h g j ≠ a := by
  have ht := Nat.mul_pos hh (idx_pos g j)
  dsimp [affineIdx]
  omega

lemma affineIdx_ne_right (a h : ℕ) (hh : 0 < h) (g : Fin 4) (j : Fin 3) :
    affineIdx a h g j ≠ a+h*620 := by
  intro he
  apply idx_ne_center g j
  apply Nat.mul_left_cancel hh
  dsimp [affineIdx] at he
  omega

lemma dist_left (a h : ℕ) (g : Fin 4) (j : Fin 3) :
    Nat.dist (affineIdx a h g j) a = h*idx g j := by
  simpa [affineIdx, Nat.dist_zero_right] using Nat.dist_add_add_left a (h*idx g j) 0

lemma dist_right (a h : ℕ) (g : Fin 4) (j : Fin 3) :
    Nat.dist (affineIdx a h g j) (a+h*620) = h*Nat.dist (idx g j) 620 := by
  simp [affineIdx, Nat.dist_add_add_left, Nat.dist_mul_left]

lemma affine_index_product (h : ℕ) (g : Fin 4) :
    (∏ j : Fin 3, h*idx g j) = h^3*101088000 := by
  rw [Finset.prod_mul_distrib, index_product]
  simp

lemma affine_distance_product (h : ℕ) (g : Fin 4) :
    (∏ j : Fin 3, h*Nat.dist (idx g j) 620) = h^3*5236000 := by
  rw [Finset.prod_mul_distrib, distance_product]
  simp

/-- Each small-prime row, at the selected positions, independently chooses
zero or the distance model from either of the two indicated centers. -/
def AffineSelectedRows (k n d l a h : ℕ) : Prop :=
  ∀ r : Nat.primesBelow k,
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (affineIdx a h g j) = 0) ∨
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (affineIdx a h g j) =
      (padicValNat r.val (h*idx g j) : ZMod l)) ∨
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (affineIdx a h g j) =
      (padicValNat r.val (h*Nat.dist (idx g j) 620) : ZMod l))

/-- At each prime, all four actual products have identical power classes. -/
theorem affine_group_valuations_equal {k n d q l a h : ℕ}
    (hk : a+1170*h < k) (hn : 0<n) (hh : 0<h) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : AffineSelectedRows k n d l a h) (g : Fin 4) :
    ∀ p, p.Prime → (padicValNat p (groupP (n+a*d) (h*d) g) : ZMod l) =
      padicValNat p (groupP (n+a*d) (h*d) 0) := by
  intro p hprime
  have hstart : 0 < n+a*d := by omega
  by_cases hpk : p < k
  · let r : Nat.primesBelow k := ⟨p, Nat.mem_primesBelow.mpr ⟨hpk,hprime⟩⟩
    rcases hrows r with hz | h0 | h620
    · have hx : ∀ t : Fin 4, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) = 0 := by
        intro t
        apply val_group_zero p l (n+a*d) (h*d) hprime hstart t
        intro j
        have h := hz t j
        simpa only [Erdos672PrimeRows.valuationRow, r, affine_term] using h
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 4, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) =
          padicValNat p (h^3*101088000) := by
        intro t
        have hf : ∀ j, h*idx t j ≠ 0 := by
          intro j; exact (Nat.mul_pos hh (idx_pos t j)).ne'
        have h := val_group_eq_model p l (n+a*d) (h*d) hprime hstart t (fun j => h*idx t j) hf (by
          intro j
          have hj := h0 t j
          simpa only [Erdos672PrimeRows.valuationRow, r, affine_term] using hj)
        simpa only [affine_index_product] using h
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 4, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) =
          padicValNat p (h^3*5236000) := by
        intro t
        have hf : ∀ j, h*Nat.dist (idx t j) 620 ≠ 0 := by
          intro j; exact (Nat.mul_pos hh (dist_pos t j)).ne'
        have h := val_group_eq_model p l (n+a*d) (h*d) hprime hstart t
          (fun j => h*Nat.dist (idx t j) 620) hf (by
            intro j
            have hj := h620 t j
            simpa only [Erdos672PrimeRows.valuationRow, r, affine_term] using hj)
        simpa only [affine_distance_product] using h
      rw [hx g, hx 0]
  · have hx : ∀ t : Fin 4, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) = 0 := by
      intro t
      apply val_group_zero p l (n+a*d) (h*d) hprime hstart t
      intro j
      have hv := Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn (by omega : 0<k)
        hc hprime (by omega) hp (affineIdx a h t j) (affineIdx_lt hk t j)
      simpa only [Erdos672PrimeRows.valuationRow, affine_term] using hv
    rw [hx g, hx 0]

/-- Conditional only on an explicit elliptic x-coordinate classification,
the affine two-center square obstruction holds. -/
theorem no_square_of_affine_two_centers_and_ellipticX
    (H : EllipticXClassification) {k n d q a h : ℕ}
    (hk : a+1170*h < k) (hn : 0<n) (hd : 0<d) (hh : 0<h) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^2)
    (hrows : AffineSelectedRows k n d 2 a h) : False := by
  let N := n+a*d
  let D := h*d
  have hN : 0<N := by dsimp [N]; omega
  have hD : 0<D := Nat.mul_pos hh hd
  have ratio (g : Fin 4) : ∃ x : ℚ, (groupP N D g : ℚ) =
      (groupP N D 0 : ℚ)*x^2 := by
    apply Erdos672Classes.rational_ratio_power_of_equal_valuations (by decide : 0<2)
      (groupP_pos N D hN g).ne' (groupP_pos N D hN 0).ne'
    exact affine_group_valuations_equal hk hn hh hc hp hrows g
  exact no_equal_group_squareclasses_of_noSevenNine
    (noSevenNineSquares_of_ellipticX H) N D hN hD (ratio 1) (ratio 2) (ratio 3)

/-- Every even exponent reduces to the square result, with rows modulo two. -/
theorem no_even_power_of_affine_two_centers_and_ellipticX
    (H : EllipticXClassification) {k n d q l a h : ℕ}
    (hk : a+1170*h < k) (hn : 0<n) (hd : 0<d) (hh : 0<h) (hc : n.Coprime d)
    (hl : 2 ∣ l) (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : AffineSelectedRows k n d 2 a h) : False := by
  obtain ⟨t,rfl⟩ := hl
  have hs : (∏ i ∈ Finset.range k, (n+i*d)) = (q^t)^2 := by
    simpa only [← pow_mul, Nat.mul_comm] using hp
  exact no_square_of_affine_two_centers_and_ellipticX H hk hn hd hh hc hs hrows

/-- Full zero-or-two-center rows imply the weaker selected-position condition. -/
theorem full_rows_imply_affine_selected {k n d l a h : ℕ}
    (hk : a+1170*h < k) (hh : 0<h)
    (hrows : ∀ r : Nat.primesBelow k,
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i = 0) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l a i) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l (a+h*620) i)) :
    AffineSelectedRows k n d l a h := by
  intro r
  rcases hrows r with hz | h0 | h620
  · left; intro g j; exact hz _ (affineIdx_lt hk g j)
  · right; left; intro g j
    have hh' := h0 _ (affineIdx_lt hk g j)
    simpa [Erdos672PrimeRows.distanceRow, affineIdx_ne_left a h hh g j, dist_left] using hh'
  · right; right; intro g j
    have hh' := h620 _ (affineIdx_lt hk g j)
    simpa [Erdos672PrimeRows.distanceRow, affineIdx_ne_right a h hh g j, dist_right] using hh'

#print axioms affine_group_valuations_equal
#print axioms full_rows_imply_affine_selected
#print axioms no_square_of_affine_two_centers_and_ellipticX
#print axioms no_even_power_of_affine_two_centers_and_ellipticX
end Erdos672TwoCenterSquareAffine
