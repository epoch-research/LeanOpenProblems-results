import Submission.Erdos672BalancedMixed
import Mathlib.Tactic

/-!
# Factorial second-anchor obstruction using exact gap bounds

The center need not have valuation above that of k!: it is enough for its
p-adic power to exceed every possible nonzero distance from index 1.  If its
small-prime valuation class is a fixed power of k!, the factorial skeleton
obstruction rules out a perfect-power product.
-/

open scoped BigOperators
namespace Erdos672FactorialGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The exact distance bound `p^v_p(A) ≥ k-1` ensures every off-center row
entry is the valuation of its distance. -/
theorem second_row_of_pow_bound {n d k p i : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hp : p.Prime) (hi : i < k) (hij : i ≠ 1)
    (hpow : k-1 ≤ p^(padicValNat p (n+1*d))) :
    padicValNat p (n+i*d) = padicValNat p (Nat.dist i 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hepos : 0 < padicValNat p (n+1*d) := by
    by_contra! h
    have he0 : padicValNat p (n+1*d) = 0 := by omega
    rw [he0] at hpow
    norm_num at hpow
    omega
  have hpdiv : p ∣ n+1*d := dvd_of_one_le_padicValNat hepos
  have hpnd : ¬p ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop hp hpdiv
  have hdistpos : 0 < Nat.dist i 1 := Nat.dist_pos_of_ne hij
  have hdistlt : Nat.dist i 1 < k-1 := by unfold Nat.dist; omega
  have hlt : padicValNat p (Nat.dist i 1) < padicValNat p (n+1*d) := by
    by_contra! h
    have hdiv : p^(padicValNat p (n+1*d)) ∣ Nat.dist i 1 :=
      (padicValNat_dvd_iff_le hdistpos.ne').mpr h
    have hle := Nat.le_of_dvd hdistpos hdiv
    omega
  exact Erdos672FactorialSecond.off_center_of_distance_lt hn hd hp hpnd hij hlt

/-- The exact total valuation when a high second term dominates every gap. -/
theorem second_sum_of_pow_bound {n d k p : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (hp : p.Prime) (hpow : k-1 ≤ p^(padicValNat p (n+1*d))) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
      padicValNat p (n+1*d) + padicValNat p (k-2).factorial := by
  have hzero : padicValNat p n = 0 := by
    have h := second_row_of_pow_bound hn hd hcop hk hp (i:=0) (by omega) (by omega) hpow
    simpa only [Nat.zero_mul, Nat.add_zero, Nat.dist_zero_left, padicValNat_one_right] using h
  have hs : (∑ i ∈ Finset.range (k-2), padicValNat p (n+(2+i)*d)) =
      ∑ i ∈ Finset.range (k-2), padicValNat p (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := second_row_of_pow_bound hn hd hcop hk hp (i:=2+i) (by omega) (by omega) hpow
    have hdist : Nat.dist (2+i) 1 = i+1 := by unfold Nat.dist; omega
    simpa [hdist] using h
  have hsplit : k = 2+(k-2) := by omega
  calc
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
        (∑ i ∈ Finset.range 2, padicValNat p (n+i*d)) +
          (∑ i ∈ Finset.range (k-2), padicValNat p (n+(2+i)*d)) := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
    _ = padicValNat p (n+1*d) + padicValNat p (k-2).factorial := by
      rw [hs, ← Erdos672FactorialSecond.factorial_valuation_sum hp]
      simp [Finset.sum_range_succ, hzero]

/-- Uniform power-class obstruction with the weakest simple gap threshold. -/
theorem factorial_gap_residue_second_no_power {n d k e l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k) (hl : 1 < l)
    (hgap : ∀ p, p.Prime → p ≤ k → k-1 ≤ p^(padicValNat p (n+1*d)))
    (hclass : ∀ p, p.Prime → p ≤ k →
      ((padicValNat p (n+1*d) : ℕ) : ZMod l) =
        ((e*padicValNat p k.factorial : ℕ) : ZMod l)) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  apply Erdos672FactorialSecond.factorial_skeleton_impossible hk hl
  intro r hr hrk
  have h := Erdos672AnchorCut.power_forces_sum_dvd hn hr hprod
  rw [second_sum_of_pow_bound hn hd hcop hk hr (hgap r hr hrk)] at h
  have hz : ((padicValNat r (n+1*d) + padicValNat r (k-2).factorial : ℕ) : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, hclass r hr hrk] at hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add] using hz

/-- A small explicit case where the new bound holds but the older `k!`
valuation bound fails. -/
theorem gap_val_2 : padicValNat 2 176400 = 4 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

theorem gap_val_3 : padicValNat 3 176400 = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

theorem gap_val_5 : padicValNat 5 176400 = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

theorem gap_val_7 : padicValNat 7 176400 = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

theorem factorial_10_val_2 : padicValNat 2 (10 : ℕ).factorial = 8 := by
  have h : (10 : ℕ).factorial = 3628800 := by norm_num [Nat.factorial]
  rw [h]
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

theorem gap_example_conditions :
    (∀ p : ℕ, p.Prime → p ≤ 10 → 9 ≤ p^(padicValNat p 176400)) ∧
    (∀ p : ℕ, p.Prime → p ≤ 10 → 2 ∣ padicValNat p 176400) ∧
    ¬ (padicValNat 2 (10 : ℕ).factorial < padicValNat 2 176400) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp10
    interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [gap_val_2, gap_val_3, gap_val_5, gap_val_7]
  · intro p hp hp10
    interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [gap_val_2, gap_val_3, gap_val_5, gap_val_7]
  · rw [factorial_10_val_2, gap_val_2]
    norm_num

theorem gap_example_not_square (z : ℕ) :
    (∏ i ∈ Finset.range 10, (1+i*176399)) ≠ z^2 := by
  apply factorial_gap_residue_second_no_power (e:=0) (by norm_num) (by norm_num)
    (by norm_num [Nat.Coprime]) (by norm_num) (by norm_num)
  · intro p hp hp10
    have hh := gap_example_conditions.1 p hp hp10
    simpa only [one_mul, show 1+176399 = 176400 by norm_num] using hh
  · intro p hp hp10
    have hh := gap_example_conditions.2.1 p hp hp10
    have hz : ((padicValNat p 176400 : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hh
    simpa only [one_mul, show 1+176399 = 176400 by norm_num,
      zero_mul, Nat.cast_zero] using hz

/-- A second-anchor square at the first unexcluded even length. -/
def gapRoot110 : ℕ := 704932191980994439169255927917610880380993019600

def gapAnchor110 : ℕ :=
  496929395291129600687149691894401979923394464899216084461187910019435418523182176983925984160000

def gapStep110 : ℕ :=
  496929395291129600687149691894401979923394464899216084461187910019435418523182176983925984159999

def gapVal110 (p : ℕ) : ℕ :=
  if p=2 then 8 else if p=3 then 6 else if p=5 ∨ p=7 then 4 else 2

theorem gap110_square_anchor : gapAnchor110 = gapRoot110^2 := by
  norm_num [gapAnchor110, gapRoot110]

theorem gap110_anchor_val (p : ℕ) (hp : p.Prime) (hpk : p ≤ 110) :
    padicValNat p gapAnchor110 = gapVal110 p := by
  apply Erdos672BalancedMixed.valuation_exact hp (by norm_num [gapAnchor110])
  · interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [gapVal110, gapAnchor110, Nat.dvd_iff_mod_eq_zero]
  · interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [gapVal110, gapAnchor110, Nat.dvd_iff_mod_eq_zero]

theorem factorial110_val_2 : padicValNat 2 (110 : ℕ).factorial = 105 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (Nat.factorial_ne_zero _)
  · norm_num [Nat.factorial, Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.factorial, Nat.dvd_iff_mod_eq_zero]

theorem gap110_example_conditions :
    (∀ p : ℕ, p.Prime → p ≤ 110 → 109 ≤ p^(padicValNat p gapAnchor110)) ∧
    (∀ p : ℕ, p.Prime → p ≤ 110 → 2 ∣ padicValNat p gapAnchor110) ∧
    ¬ (padicValNat 2 (110 : ℕ).factorial < padicValNat 2 gapAnchor110) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hpk
    rw [gap110_anchor_val p hp hpk]
    interval_cases p
    all_goals try { norm_num at hp }
    all_goals norm_num [gapVal110]
  · intro p hp hpk
    rw [gap110_anchor_val p hp hpk]
    unfold gapVal110
    split_ifs <;> norm_num
  · rw [factorial110_val_2, gap110_anchor_val 2 (by norm_num) (by norm_num)]
    norm_num [gapVal110]

theorem gap110_example_not_square (z : ℕ) :
    (∏ i ∈ Finset.range 110, (1+i*gapStep110)) ≠ z^2 := by
  have hanchor : 1+1*gapStep110 = gapAnchor110 := by
    norm_num [gapStep110, gapAnchor110]
  apply factorial_gap_residue_second_no_power (e:=0) (by norm_num)
    (by norm_num [gapStep110]) (by norm_num [Nat.Coprime]) (by norm_num) (by norm_num)
  · intro p hp hp110
    rw [hanchor]
    exact gap110_example_conditions.1 p hp hp110
  · intro p hp hp110
    rw [hanchor]
    have hh := gap110_example_conditions.2.1 p hp hp110
    have hz : ((padicValNat p gapAnchor110 : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hh
    simpa only [zero_mul, Nat.cast_zero] using hz

/-- In fact the upper-half-prime cut excludes every nontrivial exponent. -/
theorem gap110_example_not_power (l z : ℕ) (hl : 1 < l) :
    (∏ i ∈ Finset.range 110, (1+i*gapStep110)) ≠ z^l := by
  have hanchor : 1+1*gapStep110 = gapAnchor110 := by
    norm_num [gapStep110, gapAnchor110]
  have h59 : padicValNat 59 (1+1*gapStep110) = 2 := by
    rw [hanchor, gap110_anchor_val 59 (by norm_num) (by norm_num)]
    norm_num [gapVal110]
  have h109 : padicValNat 109 (1+1*gapStep110) = 2 := by
    rw [hanchor, gap110_anchor_val 109 (by norm_num) (by norm_num)]
    norm_num [gapVal110]
  have h59nd : ¬59 ∣ gapStep110 := by norm_num [gapStep110, Nat.dvd_iff_mod_eq_zero]
  have h109nd : ¬109 ∣ gapStep110 := by norm_num [gapStep110, Nat.dvd_iff_mod_eq_zero]
  exact Erdos672AnchorCut.two_prime_cut_no_power (n:=1) (d:=gapStep110) (k:=110)
    (p:=59) (q:=109) (j:=1) (h:=1) (e:=2) (by norm_num) (by norm_num [gapStep110])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h59nd h109nd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h59 h109 (by norm_num) l hl z

#print axioms second_row_of_pow_bound
#print axioms second_sum_of_pow_bound
#print axioms factorial_gap_residue_second_no_power
#print axioms gap_example_conditions
#print axioms gap_example_not_square
#print axioms gap110_square_anchor
#print axioms gap110_example_conditions
#print axioms gap110_example_not_square
#print axioms gap110_example_not_power

end Erdos672FactorialGap
