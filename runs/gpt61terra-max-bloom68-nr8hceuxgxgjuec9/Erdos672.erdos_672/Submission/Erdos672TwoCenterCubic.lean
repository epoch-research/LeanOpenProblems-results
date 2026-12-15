import Submission.Erdos672TwoCenterCurve

/-!
# A two-center cubic grouping

This gives an unconditional, all-length exclusion for the indicated mixed
pair of centers, not a proof of Erdős 672. Each prime may choose either
center independently (or have the zero row). The large-prime conditions
come from the actual perfect-cube product, not from a local countermodel.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
namespace Erdos672TwoCenterCubic
open Erdos672TwoCenterCurve

def idx : Fin 3 → Fin 3 → ℕ := ![![228,304,399], ![133,152,1368], ![76,171,2128]]
def groupP (n d : ℕ) (g : Fin 3) : ℕ := ∏ j : Fin 3, (n+idx g j*d)

lemma idx_pos (g j : Fin 3) : 0 < idx g j := by
  fin_cases g <;> fin_cases j <;> norm_num [idx]
lemma idx_lt (g j : Fin 3) : idx g j < 2129 := by
  fin_cases g <;> fin_cases j <;> norm_num [idx]
lemma idx_ne_center (g j : Fin 3) : idx g j ≠ 178 := by
  fin_cases g <;> fin_cases j <;> norm_num [idx]
lemma dist_pos (g j : Fin 3) : 0 < Nat.dist (idx g j) 178 :=
  Nat.dist_pos_of_ne (idx_ne_center g j)

theorem index_product (g : Fin 3) : (∏ j : Fin 3, idx g j) = 27655488 := by
  fin_cases g <;> norm_num [idx, Fin.prod_univ_succ]
theorem distance_product (g : Fin 3) :
    (∏ j : Fin 3, Nat.dist (idx g j) 178) = 1392300 := by
  fin_cases g <;> norm_num [idx, Fin.prod_univ_succ, Nat.dist]

theorem groupP_identities (n d : ℕ) :
    groupP n d 1 = groupP n d 0 + 722*n*d*(n+178*d) ∧
    groupP n d 2 = groupP n d 0 + 2*(722*n*d*(n+178*d)) := by
  simp [groupP, Fin.prod_univ_succ, idx]
  constructor <;> ring

lemma groupP_pos (n d : ℕ) (hn : 0 < n) (g : Fin 3) : 0 < groupP n d g := by
  apply Finset.prod_pos
  intro j _
  positivity

def TwoCenterSelectedRows (k n d l : ℕ) : Prop :=
  ∀ r : Nat.primesBelow k,
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (idx g j) = 0) ∨
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (idx g j) =
      (padicValNat r.val (idx g j) : ZMod l)) ∨
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (idx g j) =
      (padicValNat r.val (Nat.dist (idx g j) 178) : ZMod l))

lemma val_group_eq_model (p l n d : ℕ) (hp : p.Prime) (hn : 0<n)
    (g : Fin 3) (f : Fin 3 → ℕ) (hf : ∀ j, f j ≠ 0)
    (heq : ∀ j, (padicValNat p (n+idx g j*d) : ZMod l) = padicValNat p (f j)) :
    (padicValNat p (groupP n d g) : ZMod l) = padicValNat p (∏ j, f j) := by
  rw [groupP, val_prod_fin p l hp _ (by intro j; omega), val_prod_fin p l hp f hf]
  apply Finset.sum_congr rfl
  intro j _
  exact heq j

lemma val_group_zero (p l n d : ℕ) (hp : p.Prime) (hn : 0<n)
    (g : Fin 3) (heq : ∀ j, (padicValNat p (n+idx g j*d) : ZMod l) = 0) :
    (padicValNat p (groupP n d g) : ZMod l) = 0 := by
  rw [groupP, val_prod_fin p l hp _ (by intro j; omega)]
  apply Finset.sum_eq_zero
  intro j _
  exact heq j

theorem group_valuations_equal {k n d q l : ℕ} (hk : 2129 ≤ k) (hn : 0<n)
    (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : TwoCenterSelectedRows k n d l) (g : Fin 3) :
    ∀ p, p.Prime → (padicValNat p (groupP n d g) : ZMod l) =
      padicValNat p (groupP n d 0) := by
  intro p hprime
  by_cases hpk : p < k
  · let r : Nat.primesBelow k := ⟨p, Nat.mem_primesBelow.mpr ⟨hpk,hprime⟩⟩
    rcases hrows r with hz | h0 | h178
    · have hx : ∀ t : Fin 3, (padicValNat p (groupP n d t) : ZMod l) = 0 := by
        intro t
        apply val_group_zero p l n d hprime hn t
        intro j
        simpa [Erdos672PrimeRows.valuationRow, r] using hz t j
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 3, (padicValNat p (groupP n d t) : ZMod l) =
          padicValNat p 27655488 := by
        intro t
        have h := val_group_eq_model p l n d hprime hn t (fun j => idx t j)
          (fun j => (idx_pos t j).ne') (by
            intro j
            simpa [Erdos672PrimeRows.valuationRow, r] using h0 t j)
        simpa only [index_product] using h
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 3, (padicValNat p (groupP n d t) : ZMod l) =
          padicValNat p 1392300 := by
        intro t
        have h := val_group_eq_model p l n d hprime hn t
          (fun j => Nat.dist (idx t j) 178) (fun j => (dist_pos t j).ne') (by
            intro j
            simpa [Erdos672PrimeRows.valuationRow, r] using h178 t j)
        simpa only [distance_product] using h
      rw [hx g, hx 0]
  · have hx : ∀ t : Fin 3, (padicValNat p (groupP n d t) : ZMod l) = 0 := by
      intro t
      apply val_group_zero p l n d hprime hn t
      intro j
      have h := Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn (by omega : 0<k)
        hc hprime (by omega) hp (idx t j) (lt_of_lt_of_le (idx_lt t j) hk)
      simpa [Erdos672PrimeRows.valuationRow] using h
    rw [hx g, hx 0]

theorem no_power_of_two_centers_and_no_three
    {k n d q l : ℕ} (hl : l.Prime) (H : Erdos672Classes.NoThreeRationalPowers l)
    (hk : 2129 ≤ k) (hn : 0<n) (hd : 0<d) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : TwoCenterSelectedRows k n d l) : False := by
  have ratio (g : Fin 3) : ∃ x : ℚ, (groupP n d g : ℚ) =
      (groupP n d 0 : ℚ)*x^l := by
    apply Erdos672Classes.rational_ratio_power_of_equal_valuations hl.pos
      (groupP_pos n d hn g).ne' (groupP_pos n d hn 0).ne'
    exact group_valuations_equal hk hn hc hp hrows g
  obtain ⟨b,hb⟩ := ratio 1
  obtain ⟨c,hc⟩ := ratio 2
  have hQ : (0:ℚ) < groupP n d 0 := by exact_mod_cast groupP_pos n d hn 0
  have hstep : (0:ℚ) < (722:ℚ)*n*d*(n+178*d) := by positivity
  obtain ⟨i1,i2⟩ := groupP_identities n d
  have j1 : (groupP n d 1 : ℚ) = (groupP n d 0 : ℚ) +
      ((722:ℚ)*n*d*(n+178*d)) := by exact_mod_cast i1
  have j2 : (groupP n d 2 : ℚ) = (groupP n d 0 : ℚ) +
      2*((722:ℚ)*n*d*(n+178*d)) := by exact_mod_cast i2
  have hlt : (1:ℚ)^l < b^l := by
    have hm : (groupP n d 0 : ℚ)*((1:ℚ)^l) < (groupP n d 0 : ℚ)*b^l := by
      simpa [hb] using (show (groupP n d 0 : ℚ) < groupP n d 1 by linarith)
    exact lt_of_mul_lt_mul_left hm hQ.le
  have he : (groupP n d 0 : ℚ)*(1+c^l) =
      (groupP n d 0 : ℚ)*(2*b^l) := by nlinarith [hb,hc,j1,j2]
  have hap : (1:ℚ)^l+c^l=2*b^l := by
    simpa using (mul_left_cancel₀ (ne_of_gt hQ) he)
  exact H 1 b c (by simp) hlt hap

theorem no_cube_of_two_centers {k n d q : ℕ}
    (hk : 2129 ≤ k) (hn : 0<n) (hd : 0<d) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^3)
    (hrows : TwoCenterSelectedRows k n d 3) : False :=
  no_power_of_two_centers_and_no_three Nat.prime_three Erdos672Classes.noThreeRationalCubes
    hk hn hd hc hp hrows

/-- Multiples of three also reduce to cubes, with the row hypothesis stated
modulo three. -/
theorem no_multiple_three_of_two_centers {k n d q l : ℕ}
    (hk : 2129 ≤ k) (hn : 0<n) (hd : 0<d) (hc : n.Coprime d) (hl : 3 ∣ l)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : TwoCenterSelectedRows k n d 3) : False := by
  obtain ⟨t,rfl⟩ := hl
  have hs : (∏ i ∈ Finset.range k, (n+i*d)) = (q^t)^3 := by
    simpa only [← pow_mul, Nat.mul_comm] using hp
  exact no_cube_of_two_centers hk hn hd hc hs hrows

theorem full_rows_imply_selected {k n d l : ℕ} (hk : 2129 ≤ k)
    (hrows : ∀ r : Nat.primesBelow k,
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i = 0) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l 0 i) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l 178 i)) :
    TwoCenterSelectedRows k n d l := by
  intro r
  rcases hrows r with hz | h0 | h178
  · left
    intro g j
    exact hz _ (lt_of_lt_of_le (idx_lt g j) hk)
  · right; left
    intro g j
    have h := h0 _ (lt_of_lt_of_le (idx_lt g j) hk)
    simpa [Erdos672PrimeRows.distanceRow, (idx_pos g j).ne', Nat.dist_zero_right] using h
  · right; right
    intro g j
    have h := h178 _ (lt_of_lt_of_le (idx_lt g j) hk)
    simpa [Erdos672PrimeRows.distanceRow, idx_ne_center] using h

#print axioms index_product
#print axioms distance_product
#print axioms groupP_identities
#print axioms group_valuations_equal
#print axioms full_rows_imply_selected
#print axioms no_power_of_two_centers_and_no_three
#print axioms no_cube_of_two_centers
#print axioms no_multiple_three_of_two_centers
end Erdos672TwoCenterCubic
