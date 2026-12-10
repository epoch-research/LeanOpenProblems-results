import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-!
# Prime anchors in a finite arithmetic progression

Auxiliary reductions for Erdős problem 672, not a proof of that problem.
All products are indexed by `Finset.range k`.  The anchor results actually do
not require primitivity or a positive step: positivity of the initial term
and `p ∤ d` suffice.  In particular they apply to positive primitive APs.
-/

set_option autoImplicit false

namespace Erdos672PrimeAnchor

open scoped BigOperators

/-- Congruence of natural numbers is divisibility of their absolute gap. -/
theorem modEq_iff_dvd_dist (m a b : ℕ) :
    Nat.ModEq m a b ↔ m ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.modEq_iff_dvd' hab]
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' hba]

/-- Once the modulus divides the anchor, it divides another AP term exactly
when it divides the index gap, provided it is coprime to the step. -/
theorem dvd_term_iff_dvd_dist {m n d c j : ℕ}
    (hmd : Nat.Coprime m d) (hc : m ∣ n + c * d) :
    m ∣ n + j * d ↔ m ∣ Nat.dist j c := by
  constructor
  · intro hj
    have hmod : Nat.ModEq m (n + j * d) (n + c * d) :=
      hj.modEq_zero_nat.trans hc.zero_modEq_nat
    exact (modEq_iff_dvd_dist m j c).mp
      ((hmod.add_left_cancel' n).cancel_right_of_coprime hmd)
  · intro hgap
    have hmod := ((modEq_iff_dvd_dist m j c).mpr hgap).mul_right d
    exact Nat.modEq_zero_iff_dvd.mp ((hmod.add_left n).trans hc.modEq_zero_nat)

/-- A positive modulus coprime to the step divides a term in one complete
block of residues. -/
theorem exists_dvd_term_lt_modulus {m d : ℕ} (n : ℕ)
    (hm : 0 < m) (hmd : Nat.Coprime m d) :
    ∃ i < m, m ∣ n + i * d := by
  obtain ⟨i, hi, hres⟩ :=
    Nat.exists_mul_mod_eq_of_coprime (m - n % m) hmd.symm (Nat.ne_of_gt hm)
  refine ⟨i, hi, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, mul_comm i d, hres]
  have hnmod : n % m ≤ m := (Nat.mod_lt n hm).le
  calc
    (n % m + (m - n % m) % m) % m = (n % m + (m - n % m)) % m := by
      simp only [Nat.add_mod, Nat.mod_mod]
    _ = 0 := by rw [Nat.add_sub_of_le hnmod, Nat.mod_self]

/-- Every nonempty finite AP has a valuation-maximizing index. -/
theorem exists_valuation_anchor (n d p : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ c < k, ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d) := by
  obtain ⟨c, hc, hmax⟩ := (Finset.range k).exists_max_image
    (fun i => padicValNat p (n + i * d)) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hk))
  exact ⟨c, Finset.mem_range.mp hc, fun i hi => hmax i (Finset.mem_range.mpr hi)⟩

/-- The length is strictly less than the next prime power after the maximum
valuation.  Otherwise a complete residue block produces a larger valuation. -/
theorem length_lt_next_pow_of_maximal {n d k p c : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) :
    k < p ^ (padicValNat p (n + c * d) + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hlen
  obtain ⟨i, hi, hdiv⟩ := exists_dvd_term_lt_modulus n
    (pow_pos hp.pos _) ((hp.coprime_iff_not_dvd.mpr hpd).pow_left _)
  have hbound := hmax i (lt_of_lt_of_le hi hlen)
  have hval := (padicValNat_dvd_iff_le (by omega : n + i * d ≠ 0)).mp hdiv
  omega

/-- Every nonzero index gap in the interval has valuation at most the
anchor valuation.  This is the complete-residue step of the reduction. -/
theorem gap_valuation_le_of_maximal {n d k p c j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hc : c < k) (hj : j < k) (hjc : j ≠ c)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) :
    padicValNat p (Nat.dist j c) ≤ padicValNat p (n + c * d) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlen := length_lt_next_pow_of_maximal hn hp hpd hmax
  have hgap_pos := Nat.dist_pos_of_ne hjc
  have hgap_lt : Nat.dist j c < k := by unfold Nat.dist; omega
  by_contra! hval
  have hdiv : p ^ (padicValNat p (n + c * d) + 1) ∣ Nat.dist j c :=
    (padicValNat_dvd_iff_le (Nat.ne_of_gt hgap_pos)).mpr hval
  have := Nat.le_of_dvd hgap_pos hdiv
  omega

/-- At every index other than a valuation-maximizing anchor, the valuation
of the AP term is exactly that of its distance from the anchor. -/
theorem valuation_eq_dist_of_maximal {n d k p c j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hc : c < k) (hj : j < k) (hjc : j ≠ c)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) :
    padicValNat p (n + j * d) = padicValNat p (Nat.dist j c) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz (i : ℕ) : n + i * d ≠ 0 := by omega
  have hgap_nz : Nat.dist j c ≠ 0 := Nat.ne_of_gt (Nat.dist_pos_of_ne hjc)
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
  apply Nat.le_antisymm
  · apply (padicValNat_dvd_iff_le hgap_nz).mp
    exact (dvd_term_iff_dvd_dist (hcop.pow_left _)
      ((padicValNat_dvd_iff_le (hnz c)).mpr (hmax j hj))).mp pow_padicValNat_dvd
  · apply (padicValNat_dvd_iff_le (hnz j)).mp
    exact (dvd_term_iff_dvd_dist (hcop.pow_left _)
      ((padicValNat_dvd_iff_le (hnz c)).mpr
        (gap_valuation_le_of_maximal hn hp hpd hc hj hjc hmax))).mpr pow_padicValNat_dvd

/-- Existence form of the prime-anchor reduction. -/
theorem exists_prime_anchor {n d k p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    ∃ c < k,
      (∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) ∧
      (∀ j < k, j ≠ c → padicValNat p (n + j * d) = padicValNat p (Nat.dist j c)) := by
  obtain ⟨c, hc, hmax⟩ := exists_valuation_anchor n d p hk
  exact ⟨c, hc, hmax, fun j hj hjc => valuation_eq_dist_of_maximal hn hp hpd hc hj hjc hmax⟩

/-- The product of the nonzero gaps from an index in an interval. -/
theorem prod_dist_erase_range {k c : ℕ} (hc : c < k) :
    (∏ i ∈ (Finset.range k).erase c, Nat.dist i c) =
      c.factorial * (k - 1 - c).factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hck : c = k
    · subst c
      rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, mul_one]
      calc
        (∏ i ∈ Finset.range k, Nat.dist i k) = ∏ i ∈ Finset.range k, (k - i) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact Nat.dist_eq_sub_of_le (Finset.mem_range.mp hi).le
        _ = k.factorial := by
          rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    · have hck' : c < k := by omega
      rw [Finset.range_add_one, Finset.erase_insert_of_ne (Ne.symm hck),
        Finset.prod_insert (by simp), ih hck', Nat.dist_eq_sub_of_le_right hck'.le]
      have hsub : k + 1 - 1 - c = (k - 1 - c) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      have hsub' : k - c = k - 1 - c + 1 := by omega
      rw [hsub']
      ac_rfl

/-- The valuation of a product of nonzero natural numbers. -/
theorem valuation_prod {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  simpa only [Nat.factorization_def _ hp] using
    (Nat.factorization_prod_apply (p := p) hf)

/-- Removing a valuation-maximizing term leaves exactly the valuation of
the two factorials on either side of that index. -/
theorem valuation_prod_erase_eq_factorials {n d k p c : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hc : c < k)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) :
    padicValNat p (∏ i ∈ (Finset.range k).erase c, (n + i * d)) =
      padicValNat p (c.factorial * (k - 1 - c).factorial) := by
  rw [valuation_prod hp _ _ (by intros; omega), ← prod_dist_erase_range hc,
    valuation_prod hp _ _ (by
      intro i hi
      exact Nat.ne_of_gt (Nat.dist_pos_of_ne (Finset.mem_erase.mp hi).1))]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hic, hik⟩ := Finset.mem_erase.mp hi
  exact valuation_eq_dist_of_maximal hn hp hpd hc (Finset.mem_range.mp hik) hic hmax

/-- Exact prime-valuation reduction of the AP product to its anchor and
`c! * (k - 1 - c)!`. -/
theorem valuation_prod_eq_anchor_add_factorials {n d k p c : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hc : c < k)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) :
    padicValNat p (∏ i ∈ Finset.range k, (n + i * d)) =
      padicValNat p (n + c * d) +
        padicValNat p (c.factorial * (k - 1 - c).factorial) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← Finset.mul_prod_erase (Finset.range k) (fun i => n + i * d)
      (Finset.mem_range.mpr hc),
    padicValNat.mul (by omega) (Finset.prod_ne_zero_iff.mpr (by intros; omega)),
    valuation_prod_erase_eq_factorials hn hp hpd hc hmax]

/-- A prime at least as large as the length and not dividing the step can
divide at most one AP term. -/
theorem large_prime_dvd_unique {n d k p c j : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hkp : k ≤ p)
    (hc : c < k) (hj : j < k)
    (hpc : p ∣ n + c * d) (hpj : p ∣ n + j * d) : j = c := by
  by_contra hjc
  have hdiv := (dvd_term_iff_dvd_dist (hp.coprime_iff_not_dvd.mpr hpd) hpc).mp hpj
  have hle := Nat.le_of_dvd (Nat.dist_pos_of_ne hjc) hdiv
  have hlt : Nat.dist j c < k := by unfold Nat.dist; omega
  omega

/-- Away from the unique term divisible by a large prime, all valuations vanish. -/
theorem large_prime_valuation_zero_of_ne {n d k p c j : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hkp : k ≤ p)
    (hc : c < k) (hj : j < k) (hjc : j ≠ c) (hpc : p ∣ n + c * d) :
    padicValNat p (n + j * d) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hpj
  exact hjc (large_prime_dvd_unique hp hpd hkp hc hj hpc hpj)

/-- For a large prime dividing a term, the entire product valuation lies
in that term. -/
theorem large_prime_valuation_prod_eq_term {n d k p c : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hkp : k ≤ p)
    (hc : c < k) (hpc : p ∣ n + c * d) :
    padicValNat p (∏ i ∈ Finset.range k, (n + i * d)) =
      padicValNat p (n + c * d) := by
  rw [valuation_prod hp _ _ (by intros; omega)]
  apply Finset.sum_eq_single c
  · intro j hj hjc
    exact large_prime_valuation_zero_of_ne hp hpd hkp hc (Finset.mem_range.mp hj) hjc hpc
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hc)).elim

/-- If the AP product is an `r`th power, the exponent of a large prime
not dividing the step in every individual term is divisible by `r`. -/
theorem large_prime_exponent_dvd_of_product_pow {n d k p q r j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hkp : k ≤ p)
    (hj : j < k) (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) :
    r ∣ padicValNat p (n + j * d) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hpj : p ∣ n + j * d
  · rw [← large_prime_valuation_prod_eq_term hn hp hpd hkp hj hpj, hpow,
      padicValNat.pow]
    exact dvd_mul_right _ _
  · rw [padicValNat.eq_zero_of_not_dvd hpj]
    exact dvd_zero _

/-- Bundled existence form, including the exact product valuation. -/
theorem exists_prime_anchor_reduction {n d k p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    ∃ c < k,
      (∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d)) ∧
      (∀ j < k, j ≠ c → padicValNat p (n + j * d) = padicValNat p (Nat.dist j c)) ∧
      padicValNat p (∏ i ∈ Finset.range k, (n + i * d)) =
        padicValNat p (n + c * d) +
          padicValNat p (c.factorial * (k - 1 - c).factorial) := by
  obtain ⟨c, hc, hmax, hgap⟩ := exists_prime_anchor hn hk hp hpd
  exact ⟨c, hc, hmax, hgap, valuation_prod_eq_anchor_add_factorials hn hp hpd hc hmax⟩

/-- In an `r`th-power AP product, the anchor exponent plus its factorial
correction is a multiple of `r`, for any prime not dividing the step. -/
theorem anchor_exponent_add_factorials_dvd_of_product_pow {n d k p c q r : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hc : c < k)
    (hmax : ∀ i < k, padicValNat p (n + i * d) ≤ padicValNat p (n + c * d))
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) :
    r ∣ padicValNat p (n + c * d) +
      padicValNat p (c.factorial * (k - 1 - c).factorial) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← valuation_prod_eq_anchor_add_factorials hn hp hpd hc hmax, hpow,
    padicValNat.pow]
  exact dvd_mul_right _ _

/-- In a primitive AP, a prime dividing any term cannot divide the step. -/
theorem prime_not_dvd_step_of_dvd_term {n d p j : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime) (hpj : p ∣ n + j * d) : ¬ p ∣ d := by
  intro hpd
  have hpn : p ∣ n := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpd j)).mpr hpj
  have hpone : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpn hpd
  exact hp.ne_one (Nat.dvd_one.mp hpone)

/-- Large-prime uniqueness for primitive APs; no condition on the step
relative to the prime needs to be assumed. -/
theorem large_prime_dvd_unique_primitive {n d k p c j : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime) (hkp : k ≤ p)
    (hc : c < k) (hj : j < k)
    (hpc : p ∣ n + c * d) (hpj : p ∣ n + j * d) : j = c :=
  large_prime_dvd_unique hp (prime_not_dvd_step_of_dvd_term hcop hp hpc)
    hkp hc hj hpc hpj

/-- At most one term of a primitive AP has nonzero valuation at a prime
at least as large as the AP length. -/
theorem large_prime_valuation_unique_primitive {n d k p c j : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime) (hkp : k ≤ p)
    (hc : c < k) (hj : j < k)
    (hpc : padicValNat p (n + c * d) ≠ 0)
    (hpj : padicValNat p (n + j * d) ≠ 0) : j = c :=
  large_prime_dvd_unique_primitive hcop hp hkp hc hj
    (dvd_of_one_le_padicValNat (by omega)) (dvd_of_one_le_padicValNat (by omega))

/-- For a primitive positive AP with `r`th-power product, every exponent
of every prime `p ≥ k` in every individual term is divisible by `r`. -/
theorem large_prime_exponent_dvd_of_product_pow_primitive {n d k p q r j : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hp : p.Prime) (hkp : k ≤ p)
    (hj : j < k) (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) :
    r ∣ padicValNat p (n + j * d) := by
  by_cases hpj : p ∣ n + j * d
  · exact large_prime_exponent_dvd_of_product_pow hn hp
      (prime_not_dvd_step_of_dvd_term hcop hp hpj) hkp hj hpow
  · rw [padicValNat.eq_zero_of_not_dvd hpj]
    exact dvd_zero _


end Erdos672PrimeAnchor
