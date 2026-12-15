import Submission.Erdos406SparsePrefixTree

/-!
# Budget-parametric reduction to three nonregular prefix obstructions

For any fixed digit-sum budget B, three uniformly quantified 3-adic cone
exclusions imply the exact solution classification within that budget.  This
is a soundness theorem for future finite certificates, not an unrestricted
finiteness theorem and not an assumption about the target.
-/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Erdos406SparseBudgetReduction
open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates Erdos406SparseObstructions
open Erdos406Normalized Erdos406SparseThree Erdos406SparseFour

/-- Any fixed digit-sum budget reduces to three families of valuation cones. -/
theorem classify_of_branch_bounds (B : ℕ) (hB2 : 2 ≤ B)
    (hA : ∀ v u : ℕ, 1 ≤ v → u%3 ≠ 0 → (Nat.digits 3 u).sum ≤ B →
      ¬ Cantor (4^(3^v*u)))
    (hB : ∀ v u : ℕ, 2 ≤ v → u%3 ≠ 0 → (Nat.digits 3 u).sum ≤ B-1 →
      ¬ Cantor (4^(1+3^v*u)))
    (hC : ∀ v u : ℕ, 2 ≤ v → u%3 ≠ 0 → (Nat.digits 3 u).sum ≤ B-2 →
      ¬ Cantor (4^(4+3^v*u)))
    (m : ℕ) (hpop : (Nat.digits 3 m).sum ≤ B) (hc : Cantor (4^m)) :
    m=0 ∨ m=1 ∨ m=4 := by
  by_cases hm0 : m=0
  · exact Or.inl hm0
  obtain ⟨v,u,hu,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
  have hu0 : u ≠ 0 := by
    intro hz
    apply hu
    simp [hz]
  have hup : 0 < u := Nat.pos_of_ne_zero hu0
  have hpopu : (Nat.digits 3 u).sum ≤ B := by
    rw [hm, digit_sum_mul_three_pow v u hup] at hpop
    exact hpop
  have humod : u%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hu
  by_cases hv0 : v=0
  · have hcu : Cantor (4^(0+3^v*u)) := by simpa [hm] using hc
    have hu1 := changed_unit_one v 0 u (by simpa using three_pow_gt_one v) hu hcu
    obtain ⟨huform, husum⟩ := unit_tail u hu1
    let q := u/3
    have hpopq : (Nat.digits 3 q).sum ≤ B-1 := by dsimp [q]; omega
    have huform' : u=1+3*q := by simpa [q] using huform
    have hmform : m=1+3*q := by
      rw [hm, hv0]
      simpa using huform' 
    by_cases hq0 : q=0
    · right; left
      simpa [hq0] using hmform
    · obtain ⟨w,t,ht,hqform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 3 (by decide)
      have ht0 : t ≠ 0 := by
        intro hz
        apply ht
        simp [hz]
      have htp : 0 < t := Nat.pos_of_ne_zero ht0
      have hpopt : (Nat.digits 3 t).sum ≤ B-1 := by
        rw [hqform, digit_sum_mul_three_pow w t htp] at hpopq
        exact hpopq
      have htmod : t%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using ht
      have hmshift : m=1+3^(w+1)*t := by
        rw [hmform, hqform, pow_succ]
        ring
      have hcshift : Cantor (4^(1+3^(w+1)*t)) := by simpa [hmshift] using hc
      by_cases hw0 : w=0
      · have ht1 := changed_unit_one (w+1) 1 t (four_lt_three_pow (w+1) (by omega)) ht hcshift
        obtain ⟨htform,htsum⟩ := unit_tail t ht1
        let r := t/3
        have hpopr : (Nat.digits 3 r).sum ≤ B-2 := by dsimp [r]; omega
        have hmr : m=4+9*r := by
          rw [hmshift, hw0, htform]
          dsimp [r]
          norm_num
          ring
        by_cases hr0 : r=0
        · right; right
          simpa [hr0] using hmr
        · obtain ⟨z,s,hs,hrform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr0 3 (by decide)
          have hs0 : s ≠ 0 := by
            intro hz
            apply hs
            simp [hz]
          have hsp : 0 < s := Nat.pos_of_ne_zero hs0
          have hpops : (Nat.digits 3 s).sum ≤ B-2 := by
            rw [hrform, digit_sum_mul_three_pow z s hsp] at hpopr
            exact hpopr
          have hsmod : s%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hs
          have hms : m=4+3^(z+2)*s := by
            rw [hmr, hrform, pow_add]
            norm_num
            ring
          have hcs : Cantor (4^(4+3^(z+2)*s)) := by simpa [hms] using hc
          exact False.elim (hC (z+2) s (by omega) hsmod hpops hcs)
      · exact False.elim (hB (w+1) t (by omega) htmod hpopt hcshift)
  · have hcv : Cantor (4^(3^v*u)) := by simpa [hm] using hc
    exact False.elim (hA v u (by omega) humod hpopu hcv)

#print axioms classify_of_branch_bounds
end Erdos406SparseBudgetReduction
