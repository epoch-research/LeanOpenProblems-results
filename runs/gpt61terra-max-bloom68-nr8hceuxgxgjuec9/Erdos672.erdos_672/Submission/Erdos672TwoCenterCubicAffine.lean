import Submission.Erdos672TwoCenterCubic

/-!
# Affine families of two-center cubic obstructions

For a cube-product primitive AP, the small-prime valuation rows may choose
independently between zero and two given centers. This rules out the selected
positions when the centers are `a` and `a+178*h`, with `h>0`, and the whole
index pattern fits in the AP. This is not a general solution of Erdős 672.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
namespace Erdos672TwoCenterCubicAffine
open Erdos672TwoCenterCubic

/-- The original triple pattern, translated by `a` and dilated by `h`. -/
def affineIdx (a h : ℕ) (g j : Fin 3) : ℕ := a+h*idx g j

lemma affine_term (n d a h : ℕ) (g j : Fin 3) :
    n+affineIdx a h g j*d = (n+a*d)+idx g j*(h*d) := by
  dsimp [affineIdx]; ring

lemma affineIdx_lt {k a h : ℕ} (hk : a+2128*h < k) (g j : Fin 3) :
    affineIdx a h g j < k := by
  have hi : idx g j ≤ 2128 := by have := idx_lt g j; omega
  have hh := Nat.mul_le_mul_left h hi
  dsimp [affineIdx]
  nlinarith

lemma affineIdx_ne_left (a h : ℕ) (hh : 0 < h) (g j : Fin 3) :
    affineIdx a h g j ≠ a := by
  have ht := Nat.mul_pos hh (idx_pos g j)
  dsimp [affineIdx]
  omega

lemma affineIdx_ne_right (a h : ℕ) (hh : 0 < h) (g j : Fin 3) :
    affineIdx a h g j ≠ a+h*178 := by
  intro he
  apply idx_ne_center g j
  apply Nat.mul_left_cancel hh
  dsimp [affineIdx] at he
  omega

lemma dist_left (a h : ℕ) (g j : Fin 3) :
    Nat.dist (affineIdx a h g j) a = h*idx g j := by
  simpa [affineIdx, Nat.dist_zero_right] using Nat.dist_add_add_left a (h*idx g j) 0

lemma dist_right (a h : ℕ) (g j : Fin 3) :
    Nat.dist (affineIdx a h g j) (a+h*178) = h*Nat.dist (idx g j) 178 := by
  simp [affineIdx, Nat.dist_add_add_left, Nat.dist_mul_left]

lemma affine_index_product (h : ℕ) (g : Fin 3) :
    (∏ j : Fin 3, h*idx g j) = h^3*27655488 := by
  rw [Finset.prod_mul_distrib, index_product]
  simp

lemma affine_distance_product (h : ℕ) (g : Fin 3) :
    (∏ j : Fin 3, h*Nat.dist (idx g j) 178) = h^3*1392300 := by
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
      (padicValNat r.val (h*Nat.dist (idx g j) 178) : ZMod l))

/-- At each prime, all three actual products have identical power classes. -/
theorem affine_group_valuations_equal {k n d q l a h : ℕ}
    (hk : a+2128*h < k) (hn : 0<n) (hh : 0<h) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : AffineSelectedRows k n d l a h) (g : Fin 3) :
    ∀ p, p.Prime → (padicValNat p (groupP (n+a*d) (h*d) g) : ZMod l) =
      padicValNat p (groupP (n+a*d) (h*d) 0) := by
  intro p hprime
  have hstart : 0 < n+a*d := by omega
  by_cases hpk : p < k
  · let r : Nat.primesBelow k := ⟨p, Nat.mem_primesBelow.mpr ⟨hpk,hprime⟩⟩
    rcases hrows r with hz | h0 | h178
    · have hx : ∀ t : Fin 3, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) = 0 := by
        intro t
        apply val_group_zero p l (n+a*d) (h*d) hprime hstart t
        intro j
        have h := hz t j
        simpa only [Erdos672PrimeRows.valuationRow, r, affine_term] using h
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 3, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) =
          padicValNat p (h^3*27655488) := by
        intro t
        have hf : ∀ j, h*idx t j ≠ 0 := by
          intro j; exact (Nat.mul_pos hh (idx_pos t j)).ne'
        have h := val_group_eq_model p l (n+a*d) (h*d) hprime hstart t (fun j => h*idx t j) hf (by
          intro j
          have hj := h0 t j
          simpa only [Erdos672PrimeRows.valuationRow, r, affine_term] using hj)
        simpa only [affine_index_product] using h
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 3, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) =
          padicValNat p (h^3*1392300) := by
        intro t
        have hf : ∀ j, h*Nat.dist (idx t j) 178 ≠ 0 := by
          intro j; exact (Nat.mul_pos hh (dist_pos t j)).ne'
        have h := val_group_eq_model p l (n+a*d) (h*d) hprime hstart t
          (fun j => h*Nat.dist (idx t j) 178) hf (by
            intro j
            have hj := h178 t j
            simpa only [Erdos672PrimeRows.valuationRow, r, affine_term] using hj)
        simpa only [affine_distance_product] using h
      rw [hx g, hx 0]
  · have hx : ∀ t : Fin 3, (padicValNat p (groupP (n+a*d) (h*d) t) : ZMod l) = 0 := by
      intro t
      apply val_group_zero p l (n+a*d) (h*d) hprime hstart t
      intro j
      have hv := Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn (by omega : 0<k)
        hc hprime (by omega) hp (affineIdx a h t j) (affineIdx_lt hk t j)
      simpa only [Erdos672PrimeRows.valuationRow, affine_term] using hv
    rw [hx g, hx 0]

/-- A generic odd-power grouping obstruction, conditional on the stated
no-three-powers property. The geometry and all valuation steps are uniform. -/
theorem no_power_of_affine_two_centers_and_no_three {k n d q l a h : ℕ}
    (hl : 0<l) (H : Erdos672Classes.NoThreeRationalPowers l)
    (hk : a+2128*h < k) (hn : 0<n) (hd : 0<d) (hh : 0<h) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : AffineSelectedRows k n d l a h) : False := by
  let N := n+a*d
  let D := h*d
  have hN : 0<N := by dsimp [N]; omega
  have hD : 0<D := Nat.mul_pos hh hd
  have ratio (g : Fin 3) : ∃ x : ℚ, (groupP N D g : ℚ) =
      (groupP N D 0 : ℚ)*x^l := by
    apply Erdos672Classes.rational_ratio_power_of_equal_valuations hl
      (groupP_pos N D hN g).ne' (groupP_pos N D hN 0).ne'
    exact affine_group_valuations_equal hk hn hh hc hp hrows g
  obtain ⟨b,hb⟩ := ratio 1
  obtain ⟨c,hc⟩ := ratio 2
  have hQ : (0:ℚ) < groupP N D 0 := by exact_mod_cast groupP_pos N D hN 0
  have hstep : (0:ℚ) < (722:ℚ)*N*D*(N+178*D) := by positivity
  obtain ⟨i1,i2⟩ := groupP_identities N D
  have j1 : (groupP N D 1 : ℚ) = (groupP N D 0 : ℚ) +
      ((722:ℚ)*N*D*(N+178*D)) := by exact_mod_cast i1
  have j2 : (groupP N D 2 : ℚ) = (groupP N D 0 : ℚ) +
      2*((722:ℚ)*N*D*(N+178*D)) := by exact_mod_cast i2
  have hlt : (1:ℚ)^l < b^l := by
    have hm : (groupP N D 0 : ℚ)*((1:ℚ)^l) < (groupP N D 0 : ℚ)*b^l := by
      simpa [hb] using (show (groupP N D 0 : ℚ) < groupP N D 1 by linarith)
    exact lt_of_mul_lt_mul_left hm hQ.le
  have he : (groupP N D 0 : ℚ)*(1+c^l) = (groupP N D 0 : ℚ)*(2*b^l) := by
    nlinarith [hb,hc,j1,j2]
  have hap : (1:ℚ)^l+c^l=2*b^l := by
    simpa using (mul_left_cancel₀ (ne_of_gt hQ) he)
  exact H 1 b c (by simp) hlt hap

/-- For cubes the no-three-powers input is kernel-checked unconditionally. -/
theorem no_cube_of_affine_two_centers {k n d q a h : ℕ}
    (hk : a+2128*h < k) (hn : 0<n) (hd : 0<d) (hh : 0<h) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^3)
    (hrows : AffineSelectedRows k n d 3 a h) : False :=
  no_power_of_affine_two_centers_and_no_three (by decide) Erdos672Classes.noThreeRationalCubes
    hk hn hd hh hc hp hrows

/-- Every exponent divisible by three reduces to the cubic exclusion, with
selected rows stated modulo three. -/
theorem no_multiple_three_of_affine_two_centers {k n d q l a h : ℕ}
    (hk : a+2128*h < k) (hn : 0<n) (hd : 0<d) (hh : 0<h) (hc : n.Coprime d)
    (hl : 3 ∣ l) (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : AffineSelectedRows k n d 3 a h) : False := by
  obtain ⟨t,rfl⟩ := hl
  have hs : (∏ i ∈ Finset.range k, (n+i*d)) = (q^t)^3 := by
    simpa only [← pow_mul, Nat.mul_comm] using hp
  exact no_cube_of_affine_two_centers hk hn hd hh hc hs hrows

/-- Full zero-or-two-center rows imply the weaker selected-position condition. -/
theorem full_rows_imply_affine_selected {k n d l a h : ℕ}
    (hk : a+2128*h < k) (hh : 0<h)
    (hrows : ∀ r : Nat.primesBelow k,
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i = 0) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l a i) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l (a+h*178) i)) :
    AffineSelectedRows k n d l a h := by
  intro r
  rcases hrows r with hz | h0 | h178
  · left; intro g j; exact hz _ (affineIdx_lt hk g j)
  · right; left; intro g j
    have hh' := h0 _ (affineIdx_lt hk g j)
    simpa [Erdos672PrimeRows.distanceRow, affineIdx_ne_left a h hh g j, dist_left] using hh'
  · right; right; intro g j
    have hh' := h178 _ (affineIdx_lt hk g j)
    simpa [Erdos672PrimeRows.distanceRow, affineIdx_ne_right a h hh g j, dist_right] using hh'

#print axioms affine_group_valuations_equal
#print axioms no_power_of_affine_two_centers_and_no_three
#print axioms no_cube_of_affine_two_centers
#print axioms no_multiple_three_of_affine_two_centers
#print axioms full_rows_imply_affine_selected
end Erdos672TwoCenterCubicAffine
