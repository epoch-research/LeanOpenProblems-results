import FormalConjecturesUtil

/-!
# Cost-to-level estimates for finite additive Rosser cutoffs

Normalized Euler costs for a set `P` of sieve primes have lower endpoint
`scale P p = ∏_{q∈P,q≥p}(1−1/q)`.  A one-sided band estimate for the full
reciprocal-prime sum gives a lower bound for this scale in terms of log p.
The loss is only a constant in unnormalized log units and is independent of P.
-/
namespace Erdos970.Support
open Finset Real
noncomputable section

def scale (P : Finset ℕ) (p : ℕ) : ℝ := ∏ q ∈ P.filter (p ≤ ·), (1 - 1/(q:ℝ))

abbrev PrimeBand (K : ℝ) : Prop := ∀ {p z : ℕ}, 2 ≤ p → p ≤ z →
    ∑ q ∈ (Ioc p z).filter Nat.Prime, (1 : ℝ)/q ≤ log (log z / log p) + K / log p

private def rem (q : ℕ) : ℝ := 1/((q:ℝ) - 1) - 1/(q:ℝ)

private theorem rem_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ rem q := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact sub_nonneg.mpr <| one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The error in replacing `log(q/(q-1))` by `1/q` telescopes even if
we sum it over every integer, rather than only the sieve primes. -/
private theorem sum_rem {p z : ℕ} (h : p ≤ z) :
    ∑ q ∈ Ioc p z, rem q = 1/(p:ℝ) - 1/(z:ℝ) := by
  rw [← neg_neg (∑ q ∈ _, _), ← sum_neg_distrib]
  have hr : ∀ q : ℕ, -rem (q+1) = 1/((q:ℝ)+1) - 1/(q:ℝ) := by
    intro q; simp [rem]
  rw [← Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add' (fun q => -rem q) p z (c:=1)]
  simp_rw [hr]
  have ht := Finset.sum_Ico_sub (fun i : ℕ => (1:ℝ)/i) h
  push_cast at ht
  linarith

theorem scale_pos {P : Finset ℕ} (hP : ∀ q ∈ P, 2 ≤ q) (p : ℕ) : 0 < scale P p := by
  apply prod_pos; intro q hq
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hP q (mem_filter.mp hq).1
  exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))

private theorem atom_log_le {q : ℕ} (hq : 2 ≤ q) :
    log (1 - 1/(q:ℝ))⁻¹ ≤ 1/(q:ℝ) + rem q := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q:ℝ) := by linarith
  have ha : 0 < 1 - 1/(q:ℝ) := sub_pos.mpr ((div_lt_one hqp).2 (by linarith))
  refine (log_le_sub_one_of_pos (inv_pos.mpr ha)).trans_eq ?_
  dsimp [rem]
  field_simp [ha.ne', (show (q:ℝ) - 1 ≠ 0 by linarith)]; ring

/-- `PrimeBand` suffices, not a two-sided Mertens Euler-product estimate. -/
theorem log_inv_scale_le {P : Finset ℕ} {p z : ℕ} {K : ℝ}
    (hband : PrimeBand K) (hz : ∀ q ∈ P, q.Prime ∧ q ≤ z) (hp : 2 ≤ p) (hpz : p ≤ z) :
    log (scale P p)⁻¹ ≤ log (log z / log p) + (K+3) / log p := by
  let A := P.filter (p ≤ ·)
  let B := (Icc p z).filter Nat.Prime
  have hAB : A ⊆ B := by
    intro q hq
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpq,(hz q hq).2⟩,(hz q hq).1⟩
  have hq2 : ∀ q ∈ A, 2 ≤ q := fun q hq => hp.trans (mem_filter.mp hq).2
  have hne {q : ℕ} (h : q ∈ A) : 1 - 1/(q:ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq2 q h
    exact ne_of_gt (sub_pos.mpr <| (div_lt_one (by linarith)).2 (by linarith))
  have hl : log (scale P p)⁻¹ = ∑ q ∈ A, log (1 - 1/(q:ℝ))⁻¹ := by
    dsimp only [scale,A]
    rw [← prod_inv_distrib,Real.log_prod]; intro q hq; exact inv_ne_zero (hne hq)
  have hs : ∑ q ∈ A, 1/(q:ℝ) ≤ 1/(p:ℝ) + ∑ q ∈ (Ioc p z).filter Nat.Prime, 1/(q:ℝ) := by
    calc
      _ ≤ ∑ q ∈ B, 1/(q:ℝ) := sum_le_sum_of_subset_of_nonneg hAB (by intros; positivity)
      _ ≤ _ := by
        rw [show B = ((insert p (Ioc p z)).filter Nat.Prime) by
          dsimp [B]; rw [Icc_eq_cons_Ioc hpz,cons_eq_insert]]
        by_cases hppr : p.Prime
        · simp [filter_insert, hppr]
        · simp [filter_insert,hppr]
  have hst : A ⊆ Icc p z := hAB.trans (filter_subset _ _)
  have hr : ∑ q ∈ A, rem q ≤ rem p + 1/(p:ℝ) := by
    calc
      _ ≤ ∑ q ∈ Icc p z, rem q := sum_le_sum_of_subset_of_nonneg hst
        (fun q hq _ => rem_nonneg (hp.trans (mem_Icc.mp hq).1))
      _ ≤ _ := by rw [Icc_eq_cons_Ioc hpz, sum_cons, sum_rem hpz]; linarith [show (0:ℝ) ≤ 1/z by positivity]
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hplog : 0 < log p := log_pos (by linarith)
  have hpa : 1/((p:ℝ)-1) ≤ 2/(p:ℝ) := by
    rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (by linarith : 0 < (p:ℝ))]; linarith
  have hpi : 1/(p:ℝ) ≤ 1/log p := one_div_le_one_div_of_le hplog (log_le_self <| by linarith)
  rw [hl]
  refine (sum_le_sum (fun q hq => atom_log_le (hq2 q hq))).trans ?_
  rw [sum_add_distrib]
  rw [show rem p = 1/((p:ℝ)-1) - 1/(p:ℝ) by rfl] at hr
  linarith [hband hp hpz,show (2:ℝ)/p = 2 * (1/p) by ring,show (K+3)/log p=K/log p + 3 * (1/log p) by ring]

/-- Every natural log support cost is controlled by the corresponding genuine
Euler-bin cost plus a per-prime additive constant. -/
theorem log_le_scale_mul_add {P : Finset ℕ} {p z : ℕ} {K : ℝ}
    (hband : PrimeBand K) (hz : ∀ q ∈ P, q.Prime ∧ q ≤ z) (hp : 2 ≤ p) (hpz : p ≤ z) :
    log p ≤ scale P p * log z + (K+3) := by
  have hsc := scale_pos (fun q hq => (hz q hq).1.two_le) p
  have hzp' : (p:ℝ) ≤ z := by exact_mod_cast hpz
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpl : 0 < log p := log_pos (by linarith)
  have hzl : 0 < log z := log_pos (by linarith)
  have h0 := neg_le_neg <| log_inv_scale_le hband hz hp hpz
  rw [Real.log_inv,neg_neg] at h0
  have h1 := exp_le_exp.mpr h0
  have h2 := Real.add_one_le_exp (-((K+3)/log p))
  rw [neg_add_rev, Real.exp_add, ← Real.log_inv, Real.exp_log (by positivity), Real.exp_log hsc] at h1
  rw [inv_div] at h1
  have h3 := (mul_le_mul_of_nonneg_right h2 (div_nonneg hpl.le hzl.le)).trans h1
  field_simp [hpl.ne', hzl.ne'] at h3
  nlinarith

/-- Retaining one spare prime cost in a bounded-depth additive sieve saves a
factor `w` on all its actual support moduli; this holds for arbitrary subsets,
not just square-free divisors of an initial primorial. -/
theorem support_prod_mul_le {P Q : Finset ℕ} {w b z : ℕ} {K s : ℝ} {v : ℕ → ℝ}
    (hband : PrimeBand K) (hz : ∀ q ∈ P, q.Prime ∧ q ≤ z) (hQ : Q ⊆ P)
    (hb : b ∈ P) (hwb : w ≤ b)
    (hcost : ∀ q ∈ P, scale P q ≤ v q) (hbudget : (∑ q ∈ Q, v q) + v b ≤ s) :
    (∏ q ∈ Q, (q : ℝ)) * w ≤ exp (s * log z + (Q.card + 1 : ℝ) * (K+3)) := by
  have hzb := hz b hb
  have hlog : 0 ≤ log (z:ℝ) := log_nonneg (by exact_mod_cast hzb.1.one_le.trans hzb.2)
  have hq (q : ℕ) (hq : q ∈ P) : log q ≤ v q * log z + (K+3) :=
    (log_le_scale_mul_add hband hz (hz q hq).1.two_le (hz q hq).2).trans
      (by linarith [mul_le_mul_of_nonneg_right (hcost _ hq) hlog])
  have hprod : 0 < ∏ q ∈ Q, (q:ℝ) := prod_pos (fun q h => by exact_mod_cast (hz q (hQ h)).1.pos)
  have hbpos : (0:ℝ) < b := by exact_mod_cast hzb.1.pos
  refine (mul_le_mul_of_nonneg_left (show (w:ℝ) ≤ b by exact_mod_cast hwb) hprod.le).trans ?_
  have HS := sum_le_sum fun q h => hq q (hQ h)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at HS
  rw [← Real.exp_log (mul_pos hprod hbpos), Real.exp_le_exp, Real.log_mul hprod.ne' hbpos.ne',
    Real.log_prod (f:=fun q : ℕ => (q:ℝ)) (s:=Q) (fun q h => ne_of_gt (show (0:ℝ) < q by exact_mod_cast (hz q (hQ h)).1.pos))]
  nlinarith [mul_le_mul_of_nonneg_right hbudget hlog, hq b hb]

/-- Elementary depth-tail bound.  In the reciprocal-prime application use
`t=2`, so a cutoff at `O(log log z)` primes absorbs any fixed power of `log z`.
There is no accumulated error for depths above `R`: charge once to the first
truncated prefix, which is among the subsets of exactly `R` primes. -/
theorem prefix_mass_le {ι : Type*} {P : Finset ι} (R : ℕ) {g : ι → ℝ} {t : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p) (ht : 0 < t) :
    (∑ Q ∈ P.powersetCard R, ∏ q ∈ Q, g q) ≤ exp (t * ∑ q ∈ P, g q) / t^R := by
  rw [le_div_iff₀ <| pow_pos ht _]
  calc
    _ = ∑ Q ∈ P.powersetCard R, ∏ q ∈ Q, g q * t := by
      rw [Finset.sum_mul]; apply sum_congr rfl; intro Q hQ
      rw [prod_mul_distrib,prod_const, (mem_powersetCard.mp hQ).2]
    _ ≤ ∑ Q ∈ P.powerset, ∏ q ∈ Q, g q * t := sum_le_sum_of_subset_of_nonneg
      (fun Q hQ => mem_powerset.mpr (mem_powersetCard.mp hQ).1)
      (fun Q hQ _ => prod_nonneg fun q h => mul_nonneg (hg q (mem_powerset.mp hQ h)) ht.le)
    _ = ∏ q ∈ P, (g q * t + 1) := (Finset.prod_add_one ..).symm
    _ ≤ ∏ q ∈ P, exp (g q * t) := prod_le_prod
      (fun q h => by linarith [mul_nonneg (hg q h) ht.le]) (fun q h => add_one_le_exp _)
    _ = _ := by rw [← Real.exp_sum, ← sum_mul, mul_comm]

end
end Erdos970.Support
