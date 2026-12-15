import FormalConjecturesUtil

/-!
# Exact $p$-adic Ultrametric-Sign Representation and Fiber PSD Kernel

This file defines the normalized additive/difference valuations `deltaPlus`, `deltaMinus`,
the metric `sVal`, the difference weight `dVal`, the exact $p$-adic sign splitting `epsSign`
and `zNorm`, the ultrametric similarity `uVal`, and the fiber maps `phiMap`, and proves:
- Exact representation of `sVal` and `dVal` in terms of `uVal` and `epsSign`
- `dVal S a b < sVal a b` and the gap bound `log((a+b)/|a-b|) ≤ sVal a b - dVal S a b`
- Discrete decomposition `uVal p a b = ∑ r ∈ Icc 1 R, 1_{phiMap p r a = phiMap p r b}`
- Nonnegativity of fiber PSD kernels `fiber_kernel_nonneg`
-/

namespace Erdos126Proof

open Finset BigOperators

/-- Excess $p$-adic valuation of $a + b$ over $\min(v_p(a), v_p(b))$. -/
def deltaPlus (p a b : ℕ) : ℕ :=
  (a + b).factorization p - min (a.factorization p) (b.factorization p)

/-- Excess $p$-adic valuation of $|a - b|$ over $\min(v_p(a), v_p(b))$. -/
def deltaMinus (p a b : ℕ) : ℕ :=
  (Int.natAbs ((a : ℤ) - (b : ℤ))).factorization p - min (a.factorization p) (b.factorization p)

/-- The symmetric scale function $S(a, b) = \log((a + b) / \gcd(a, b))$. -/
noncomputable def sVal (a b : ℕ) : ℝ :=
  Real.log (((a + b : ℕ) : ℝ) / ((Nat.gcd a b : ℕ) : ℝ))

/-- The $S$-part of the difference scale $D(a, b) = \sum_{p \in S} \Delta_p^-(a, b) \log p$. -/
noncomputable def dVal (S : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ p ∈ S, (deltaMinus p a b : ℝ) * Real.log (p : ℝ)

/-- The $p$-free part of $a$: $a / p^{v_p(a)}$. -/
def pFree (p a : ℕ) : ℕ :=
  a / p ^ (a.factorization p)

/-- The $p$-adic sign $\epsilon_p(a) \in \{+1, -1\}$.
For $p = 2$, $\epsilon_2(a) = +1$ iff the odd part is $\equiv 1 \pmod 4$.
For odd $p$, $\epsilon_p(a) = +1$ iff the $p$-free part $\bmod p$ lies in $\{1, \dots, (p-1)/2\}$. -/
def epsSign (p a : ℕ) : ℤ :=
  if p = 2 then
    if pFree 2 a % 4 = 1 then 1 else -1
  else
    if pFree p a % p ≤ (p - 1) / 2 then 1 else -1

/-- The sign-normalized $p$-free integer $z_p(a) = \epsilon_p(a) \cdot \mathrm{pFree}(p, a) \in \mathbb{Z}$. -/
def zNorm (p a : ℕ) : ℤ :=
  epsSign p a * (pFree p a : ℤ)

/-- The discrete ultrametric similarity $u_p(a, b) \in \mathbb{N}$. -/
def uVal (p a b : ℕ) : ℕ :=
  if a.factorization p = b.factorization p then
    if p = 2 then
      (Int.natAbs (zNorm 2 a - zNorm 2 b)).factorization 2 - 1
    else
      (Int.natAbs (zNorm p a - zNorm p b)).factorization p
  else
    0

/-- The fiber map $\phi_{p, r}(a) = (v_p(a), z_p(a) \bmod p^{r + \mathbf{1}_{p=2}})$. -/
def phiMap (p r a : ℕ) : ℕ × ℤ :=
  (a.factorization p, zNorm p a % ((p ^ (if p = 2 then r + 1 else r) : ℕ) : ℤ))

/- ### Basic properties of `sVal`, `dVal`, `deltaPlus`, `deltaMinus` -/

lemma sVal_comm (a b : ℕ) : sVal a b = sVal b a := by
  simp only [sVal, Nat.add_comm, Nat.gcd_comm]

lemma deltaPlus_comm (p a b : ℕ) : deltaPlus p a b = deltaPlus p b a := by
  simp only [deltaPlus, Nat.add_comm, min_comm]

lemma deltaMinus_comm (p a b : ℕ) : deltaMinus p a b = deltaMinus p b a := by
  simp only [deltaMinus, min_comm]
  congr 2
  rw [← Int.natAbs_neg, neg_sub]

lemma dVal_comm (S : Finset ℕ) (a b : ℕ) : dVal S a b = dVal S b a := by
  simp only [dVal, deltaMinus_comm]

lemma three_le_add_div_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    3 ≤ (a + b) / Nat.gcd a b := by
  set g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  set a' := a / g
  set b' := b / g
  have ha' : g * a' = a := Nat.mul_div_cancel' hga
  have hb' : g * b' = b := Nat.mul_div_cancel' hgb
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hab' : a' ≠ b' := by
    intro h
    apply hab
    rw [← ha', ← hb', h]
  have hdiv : (a + b) / g = a' + b' := by
    rw [← ha', ← hb', ← mul_add, Nat.mul_div_cancel_left _ hg]
  rw [hdiv]
  omega

lemma sVal_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 0 < sVal a b := by
  unfold sVal
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have h3 := three_le_add_div_gcd ha hb hab
  have hdvd : Nat.gcd a b ∣ a + b := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hcast : (((a + b : ℕ) : ℝ) / ((Nat.gcd a b : ℕ) : ℝ)) = (((a + b) / Nat.gcd a b : ℕ) : ℝ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (ne_of_gt hg))]
  rw [hcast]
  apply Real.log_pos
  have : (3 : ℝ) ≤ (((a + b) / Nat.gcd a b : ℕ) : ℝ) := by exact_mod_cast h3
  linarith

lemma log_nat_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ S, p ^ (n.factorization p) = n := by
    have h1 : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self hn
    have h2 : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = ∏ p ∈ S, p ^ (n.factorization p) := by
      apply Finset.prod_subset
      · intro p hp
        apply hS
        rwa [← Nat.support_factorization]
      · intro p _ hp
        rw [Finsupp.mem_support_iff, not_not] at hp
        rw [hp, pow_zero]
    rw [← h2, h1]
  conv_lhs => rw [← hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p _
    by_cases h0 : n.factorization p = 0
    · rw [h0, pow_zero, Nat.cast_one]; exact one_ne_zero
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h0)
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)

lemma factorization_gcd_eq_min {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ha hb]
  rfl

lemma factorization_add_div_gcd {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a + b) / Nat.gcd a b).factorization p = deltaPlus p a b := by
  have hg : Nat.gcd a b ≠ 0 := ne_of_gt (Nat.gcd_pos_of_pos_left b ha)
  have hdvd : Nat.gcd a b ∣ a + b := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rw [Nat.factorization_div hdvd]
  simp only [Finsupp.tsub_apply, deltaPlus]
  rw [factorization_gcd_eq_min (ne_of_gt ha) (ne_of_gt hb)]

lemma factorization_abs_sub_div_gcd {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Int.natAbs ((a : ℤ) - (b : ℤ)) / Nat.gcd a b).factorization p = deltaMinus p a b := by
  have hdvd : Nat.gcd a b ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have h2 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    exact Int.natCast_dvd.mp (dvd_sub h1 h2)
  rw [Nat.factorization_div hdvd]
  simp only [Finsupp.tsub_apply, deltaMinus]
  rw [factorization_gcd_eq_min (ne_of_gt ha) (ne_of_gt hb)]

lemma sVal_eq_sum_deltaPlus {a b : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hS : (a + b).primeFactors ⊆ S) :
    sVal a b = ∑ p ∈ S, (deltaPlus p a b : ℝ) * Real.log (p : ℝ) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hdvd : Nat.gcd a b ∣ a + b := dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hq_pos : 0 < (a + b) / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hg
  have hcast : (((a + b : ℕ) : ℝ) / ((Nat.gcd a b : ℕ) : ℝ)) = (((a + b) / Nat.gcd a b : ℕ) : ℝ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (ne_of_gt hg))]
  unfold sVal
  rw [hcast]
  have hsub : ((a + b) / Nat.gcd a b).primeFactors ⊆ S := by
    intro p hp
    apply hS
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 (Nat.div_dvd_of_dvd hdvd), by omega⟩
  rw [log_nat_eq_sum_factorization (ne_of_gt hq_pos) hsub]
  apply Finset.sum_congr rfl
  intro p _
  rw [factorization_add_div_gcd ha hb]

lemma dVal_le_log_abs_sub_div_gcd {a b : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hSp : ∀ p ∈ S, p.Prime) :
    dVal S a b ≤ Real.log ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) / ((Nat.gcd a b : ℕ) : ℝ)) := by
  set d := Int.natAbs ((a : ℤ) - (b : ℤ))
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hdvd : Nat.gcd a b ∣ d := by
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have h2 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    exact Int.natCast_dvd.mp (dvd_sub h1 h2)
  set q := d / Nat.gcd a b
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) hg
  have hcast : ((d : ℝ) / ((Nat.gcd a b : ℕ) : ℝ)) = (q : ℝ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (ne_of_gt hg))]
  rw [hcast]
  have hlogq := log_nat_eq_sum_factorization (ne_of_gt hq_pos) (Finset.subset_union_left (s₂ := S))
  rw [hlogq]
  unfold dVal
  have hterm : ∀ p ∈ S, (deltaMinus p a b : ℝ) * Real.log (p : ℝ) = (q.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro p _
    rw [factorization_abs_sub_div_gcd ha hb]
  rw [Finset.sum_congr rfl hterm]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
  intro p hp _
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have hp_prime : p.Prime := by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.prime_of_mem_primeFactors h1
    · exact hSp p h2
  have : (1 : ℕ) ≤ p := le_of_lt hp_prime.one_lt
  exact_mod_cast this

lemma sVal_sub_dVal_ge_log_ratio {a b : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hSp : ∀ p ∈ S, p.Prime) :
    Real.log (((a + b : ℕ) : ℝ) / (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) ≤ sVal a b - dVal S a b := by
  have hd_pos_nat : 0 < Int.natAbs ((a : ℤ) - (b : ℤ)) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
  have hd_pos : (0 : ℝ) < (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
    exact_mod_cast hd_pos_nat
  have hg_pos : (0 : ℝ) < ((Nat.gcd a b : ℕ) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha b
  have hle := dVal_le_log_abs_sub_div_gcd ha hb hab hSp
  have hlog_eq : Real.log (((a + b : ℕ) : ℝ) / (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) =
      sVal a b - Real.log ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) / ((Nat.gcd a b : ℕ) : ℝ)) := by
    unfold sVal
    rw [Real.log_div (ne_of_gt hab_pos) (ne_of_gt hd_pos),
      Real.log_div (ne_of_gt hab_pos) (ne_of_gt hg_pos),
      Real.log_div (ne_of_gt hd_pos) (ne_of_gt hg_pos)]
    ring
  linarith

lemma dVal_lt_sVal {a b : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hSp : ∀ p ∈ S, p.Prime) :
    dVal S a b < sVal a b := by
  have hgap := sVal_sub_dVal_ge_log_ratio ha hb hab hSp
  have hd_pos : 0 < Int.natAbs ((a : ℤ) - (b : ℤ)) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
  have hd_lt : Int.natAbs ((a : ℤ) - (b : ℤ)) < a + b := by
    zify
    cases le_or_gt (a : ℤ) (b : ℤ) with
    | inl h =>
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      omega
    | inr h =>
      rw [abs_of_pos (sub_pos.mpr h)]
      omega
  have hlog_pos : 0 < Real.log (((a + b : ℕ) : ℝ) / (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div (by exact_mod_cast hd_pos)]
    exact_mod_cast hd_lt
  linarith

/- ### Exact $p$-adic Ultrametric-Sign Representation -/

lemma epsSign_cases (p a : ℕ) : epsSign p a = 1 ∨ epsSign p a = -1 := by
  unfold epsSign
  split_ifs <;> simp

lemma epsSign_sq (p a : ℕ) : (epsSign p a : ℝ) * (epsSign p a : ℝ) = 1 := by
  rcases epsSign_cases p a with h | h <;> simp [h]

lemma pFree_mul_pow {p a : ℕ} : p ^ (a.factorization p) * pFree p a = a := by
  unfold pFree
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd a p)

lemma pFree_pos {p a : ℕ} (ha : 0 < a) : 0 < pFree p a := by
  by_contra h
  have h0 : pFree p a = 0 := by omega
  have hm : p ^ (a.factorization p) * pFree p a = a := pFree_mul_pow
  rw [h0, mul_zero] at hm
  omega

lemma not_dvd_pFree {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : ¬ p ∣ pFree p a := by
  intro hdvd
  have hmul : p ^ (a.factorization p) * pFree p a = a := pFree_mul_pow
  have hpow : p ^ (a.factorization p + 1) ∣ a := by
    rw [pow_succ]
    calc p ^ (a.factorization p) * p ∣ p ^ (a.factorization p) * pFree p a :=
          mul_dvd_mul_left _ hdvd
      _ = a := hmul
  have hle := (hp.pow_dvd_iff_le_factorization ha).mp hpow
  omega

lemma zNorm_sub_ne_zero {p a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (heq : a.factorization p = b.factorization p) :
    zNorm p a - zNorm p b ≠ 0 := by
  intro h
  have hz : zNorm p a = zNorm p b := sub_eq_zero.mp h
  unfold zNorm at hz
  have hu_pos : 0 < pFree p a := pFree_pos ha
  have hv_pos : 0 < pFree p b := pFree_pos hb
  have huv : pFree p a = pFree p b := by
    rcases epsSign_cases p a with ha' | ha' <;> rcases epsSign_cases p b with hb' | hb' <;>
      simp [ha', hb'] at hz <;> omega
  apply hab
  rw [← pFree_mul_pow (p := p) (a := a), ← pFree_mul_pow (p := p) (a := b), heq, huv]

lemma factorization_add_of_lt {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hlt : a.factorization p < b.factorization p) :
    (a + b).factorization p = a.factorization p := by
  set e := a.factorization p
  have hdvd_a : p ^ e ∣ a := Nat.ordProj_dvd a p
  have hdvd_b : p ^ (e + 1) ∣ b := (hp.pow_dvd_iff_le_factorization (ne_of_gt hb)).mpr hlt
  have hdvd_b' : p ^ e ∣ b := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hdvd_b
  have hge : e ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp (dvd_add hdvd_a hdvd_b')
  have hlt' : (a + b).factorization p < e + 1 := by
    by_contra h
    have h' : e + 1 ≤ (a + b).factorization p := by omega
    have hdvd_sum : p ^ (e + 1) ∣ a + b := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h'
    have hdvd_a' : p ^ (e + 1) ∣ a := (Nat.dvd_add_left hdvd_b).mp hdvd_sum
    have := (hp.pow_dvd_iff_le_factorization (ne_of_gt ha)).mp hdvd_a'
    omega
  omega

lemma factorization_abs_sub_of_lt {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hlt : a.factorization p < b.factorization p) :
    (Int.natAbs ((a : ℤ) - (b : ℤ))).factorization p = a.factorization p := by
  have hab : a ≠ b := by
    intro h; rw [h] at hlt; exact lt_irrefl _ hlt
  set e := a.factorization p
  have hd_pos : 0 < Int.natAbs ((a : ℤ) - (b : ℤ)) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
  have hdvd_a : ((p ^ e : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd a p)
  have hdvd_b1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (b : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((hp.pow_dvd_iff_le_factorization (ne_of_gt hb)).mpr hlt)
  have hdvd_b : ((p ^ e : ℕ) : ℤ) ∣ (b : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_succ e))) hdvd_b1
  have hge : e ≤ (Int.natAbs ((a : ℤ) - (b : ℤ))).factorization p :=
    (hp.pow_dvd_iff_le_factorization (ne_of_gt hd_pos)).mp (Int.natCast_dvd.mp (dvd_sub hdvd_a hdvd_b))
  have hlt' : (Int.natAbs ((a : ℤ) - (b : ℤ))).factorization p < e + 1 := by
    by_contra h
    have h' : e + 1 ≤ (Int.natAbs ((a : ℤ) - (b : ℤ))).factorization p := by omega
    have hdvd_diff : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
      Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization (ne_of_gt hd_pos)).mpr h')
    have hdvd_a' : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (a : ℤ) := by
      have := dvd_add hdvd_diff hdvd_b1
      simpa using this
    have := (hp.pow_dvd_iff_le_factorization (ne_of_gt ha)).mp (Int.natCast_dvd_natCast.mp hdvd_a')
    omega
  omega

lemma deltaPlus_eq_zero_of_ne {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : a.factorization p ≠ b.factorization p) : deltaPlus p a b = 0 := by
  unfold deltaPlus
  rcases lt_or_gt_of_ne hne with h | h
  · rw [factorization_add_of_lt hp ha hb h, min_eq_left (le_of_lt h), Nat.sub_self]
  · rw [Nat.add_comm, factorization_add_of_lt hp hb ha h, min_eq_right (le_of_lt h), Nat.sub_self]

lemma deltaMinus_eq_zero_of_ne {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : a.factorization p ≠ b.factorization p) : deltaMinus p a b = 0 := by
  unfold deltaMinus
  rcases lt_or_gt_of_ne hne with h | h
  · rw [factorization_abs_sub_of_lt hp ha hb h, min_eq_left (le_of_lt h), Nat.sub_self]
  · have : Int.natAbs ((a : ℤ) - (b : ℤ)) = Int.natAbs ((b : ℤ) - (a : ℤ)) := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [this, factorization_abs_sub_of_lt hp hb ha h, min_eq_right (le_of_lt h), Nat.sub_self]

lemma deltaPlus_of_eq_val {p a b : ℕ} (hp : p.Prime) (ha : 0 < a)
    (heq : a.factorization p = b.factorization p) :
    deltaPlus p a b = (pFree p a + pFree p b).factorization p := by
  unfold deltaPlus
  rw [heq, min_self]
  set e := b.factorization p
  have ha' : p ^ e * pFree p a = a := by rw [← heq]; exact pFree_mul_pow
  have hb' : p ^ e * pFree p b = b := pFree_mul_pow
  have hsum : a + b = p ^ e * (pFree p a + pFree p b) := by rw [mul_add, ha', hb']
  rw [hsum, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (by have := pFree_pos (p := p) ha; omega)]
  simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
  omega

lemma deltaMinus_of_eq_val {p a b : ℕ} (hp : p.Prime) (hab : a ≠ b)
    (heq : a.factorization p = b.factorization p) :
    deltaMinus p a b = (Int.natAbs ((pFree p a : ℤ) - (pFree p b : ℤ))).factorization p := by
  unfold deltaMinus
  rw [heq, min_self]
  set e := b.factorization p
  have ha' : p ^ e * pFree p a = a := by rw [← heq]; exact pFree_mul_pow
  have hb' : p ^ e * pFree p b = b := pFree_mul_pow
  have huv : pFree p a ≠ pFree p b := by
    intro h; apply hab; rw [← ha', ← hb', h]
  have hdiff : Int.natAbs ((a : ℤ) - (b : ℤ)) = p ^ e * Int.natAbs ((pFree p a : ℤ) - (pFree p b : ℤ)) := by
    have ha_z : (a : ℤ) = ((p ^ e : ℕ) : ℤ) * (pFree p a : ℤ) := by exact_mod_cast ha'.symm
    have hb_z : (b : ℤ) = ((p ^ e : ℕ) : ℤ) * (pFree p b : ℤ) := by exact_mod_cast hb'.symm
    have : (a : ℤ) - (b : ℤ) = ((p ^ e : ℕ) : ℤ) * ((pFree p a : ℤ) - (pFree p b : ℤ)) := by
      rw [ha_z, hb_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hdiff, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast huv)))]
  simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
  omega

/-- Exact $p$-adic case analysis for odd prime $p$. -/
lemma odd_prime_cases {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (heq : a.factorization p = b.factorization p) :
    (epsSign p a = epsSign p b →
      deltaPlus p a b = 0 ∧ deltaMinus p a b = uVal p a b) ∧
    (epsSign p a ≠ epsSign p b →
      deltaMinus p a b = 0 ∧ deltaPlus p a b = uVal p a b) := by
  have hu_ndvd : ¬ p ∣ pFree p a := not_dvd_pFree hp (ne_of_gt ha)
  have hv_ndvd : ¬ p ∣ pFree p b := not_dvd_pFree hp (ne_of_gt hb)
  have hu_mod_pos : 0 < pFree p a % p := Nat.pos_of_ne_zero (fun h => hu_ndvd (Nat.dvd_of_mod_eq_zero h))
  have hv_mod_pos : 0 < pFree p b % p := Nat.pos_of_ne_zero (fun h => hv_ndvd (Nat.dvd_of_mod_eq_zero h))
  have hu_mod_lt : pFree p a % p < p := Nat.mod_lt _ hp.pos
  have hv_mod_lt : pFree p b % p < p := Nat.mod_lt _ hp.pos
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hdp := deltaPlus_of_eq_val hp ha heq
  have hdm := deltaMinus_of_eq_val hp hab heq
  have huval : uVal p a b = (Int.natAbs (zNorm p a - zNorm p b)).factorization p := by
    simp only [uVal, if_pos heq, if_neg hp2]
  constructor
  · intro hsame
    have hndvd_sum : ¬ p ∣ (pFree p a + pFree p b) := by
      intro hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : p ∣ (pFree p a % p + pFree p b % p) := by
        have hmod0 : (pFree p a % p + pFree p b % p) % p = 0 := by
          rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
        exact Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨k, hk⟩ := hdiv
      have hk1 : k = 1 := by nlinarith
      have hsum_eq : pFree p a % p + pFree p b % p = p := by nlinarith
      unfold epsSign at hsame
      simp only [if_neg hp2] at hsame
      split_ifs at hsame with h1 h2 h2 <;> omega
    have hdp0 : deltaPlus p a b = 0 := by
      rw [hdp]
      exact Nat.factorization_eq_zero_of_not_dvd hndvd_sum
    have hdm_u : deltaMinus p a b = uVal p a b := by
      rw [hdm, huval]
      congr 1
      unfold zNorm
      rw [hsame]
      have : epsSign p b * (pFree p a : ℤ) - epsSign p b * (pFree p b : ℤ) =
          epsSign p b * ((pFree p a : ℤ) - (pFree p b : ℤ)) := by ring
      rw [this, Int.natAbs_mul]
      rcases epsSign_cases p b with hb' | hb' <;> simp [hb']
    exact ⟨hdp0, hdm_u⟩
  · intro hdiff
    have hndvd_diff : ¬ p ∣ Int.natAbs ((pFree p a : ℤ) - (pFree p b : ℤ)) := by
      intro hdvd
      have hdvd_z : (p : ℤ) ∣ (pFree p a : ℤ) - (pFree p b : ℤ) := Int.natCast_dvd.mpr hdvd
      have hmod_eq : pFree p a % p = pFree p b % p := by
        have h1 : (pFree p a : ℤ) % (p : ℤ) = (pFree p b : ℤ) % (p : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_z)
        exact_mod_cast h1
      apply hdiff
      unfold epsSign
      simp only [if_neg hp2, hmod_eq]
    have hdm0 : deltaMinus p a b = 0 := by
      rw [hdm]
      exact Nat.factorization_eq_zero_of_not_dvd hndvd_diff
    have hdp_u : deltaPlus p a b = uVal p a b := by
      rw [hdp, huval]
      congr 1
      unfold zNorm
      rcases epsSign_cases p a with ha' | ha' <;> rcases epsSign_cases p b with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hdiff
      · simp only [ha', hb', one_mul, neg_mul, sub_neg_eq_add]
        have : ((pFree p a : ℤ) + (pFree p b : ℤ)) = ((pFree p a + pFree p b : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.natAbs_natCast]
      · simp only [ha', hb', neg_mul, one_mul]
        have : -(pFree p a : ℤ) - (pFree p b : ℤ) = -((pFree p a + pFree p b : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      · exact absurd (ha'.trans hb'.symm) hdiff
    exact ⟨hdm0, hdp_u⟩

/-- Exact $2$-adic case analysis for $p = 2$. -/
lemma two_prime_cases {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (heq : a.factorization 2 = b.factorization 2) :
    (epsSign 2 a = epsSign 2 b →
      deltaPlus 2 a b = 1 ∧ 1 ≤ deltaMinus 2 a b ∧ deltaMinus 2 a b - 1 = uVal 2 a b) ∧
    (epsSign 2 a ≠ epsSign 2 b →
      deltaMinus 2 a b = 1 ∧ 1 ≤ deltaPlus 2 a b ∧ deltaPlus 2 a b - 1 = uVal 2 a b) := by
  have hu_odd : pFree 2 a % 2 = 1 := by
    have h := not_dvd_pFree Nat.prime_two (ne_of_gt ha)
    omega
  have hv_odd : pFree 2 b % 2 = 1 := by
    have h := not_dvd_pFree Nat.prime_two (ne_of_gt hb)
    omega
  have hdp := deltaPlus_of_eq_val Nat.prime_two ha heq
  have hdm := deltaMinus_of_eq_val Nat.prime_two hab heq
  have huval : uVal 2 a b = (Int.natAbs (zNorm 2 a - zNorm 2 b)).factorization 2 - 1 := by
    simp only [uVal, if_pos heq, ite_true]
  have huv_ne : pFree 2 a ≠ pFree 2 b := by
    intro h
    apply hab
    rw [← pFree_mul_pow (p := 2) (a := a), ← pFree_mul_pow (p := 2) (a := b), heq, h]
  have hdiff_pos : 0 < Int.natAbs ((pFree 2 a : ℤ) - (pFree 2 b : ℤ)) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast huv_ne))
  have hsum_pos : 0 < pFree 2 a + pFree 2 b := Nat.add_pos_left (pFree_pos ha) (pFree 2 b)
  constructor
  · intro hsame
    have hmod4 : pFree 2 a % 4 = pFree 2 b % 4 := by
      unfold epsSign at hsame
      simp only [ite_true] at hsame
      split_ifs at hsame with h1 h2 h2 <;> omega
    have hsum_mod4 : (pFree 2 a + pFree 2 b) % 4 = 2 := by omega
    have hdp1 : deltaPlus 2 a b = 1 := by
      rw [hdp]
      have hge1 : 1 ≤ (pFree 2 a + pFree 2 b).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hsum_pos)).mp (by omega)
      have hlt2 : (pFree 2 a + pFree 2 b).factorization 2 < 2 := by
        by_contra h
        have h' : 2 ≤ (pFree 2 a + pFree 2 b).factorization 2 := by omega
        have hd4 : 4 ∣ pFree 2 a + pFree 2 b :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hsum_pos)).mpr h'
        omega
      omega
    have hdm_ge2 : 2 ≤ deltaMinus 2 a b := by
      rw [hdm]
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hdiff_pos)).mp
      have : (4 : ℤ) ∣ (pFree 2 a : ℤ) - (pFree 2 b : ℤ) := by omega
      exact Int.natCast_dvd.mp this
    have hdm_u : deltaMinus 2 a b - 1 = uVal 2 a b := by
      rw [hdm, huval]
      congr 2
      unfold zNorm
      rw [hsame]
      have : epsSign 2 b * (pFree 2 a : ℤ) - epsSign 2 b * (pFree 2 b : ℤ) =
          epsSign 2 b * ((pFree 2 a : ℤ) - (pFree 2 b : ℤ)) := by ring
      rw [this, Int.natAbs_mul]
      rcases epsSign_cases 2 b with hb' | hb' <;> simp [hb']
    exact ⟨hdp1, by omega, hdm_u⟩
  · intro hdiff
    have hmod4_ne : pFree 2 a % 4 ≠ pFree 2 b % 4 := by
      intro h
      apply hdiff
      unfold epsSign
      simp only [ite_true, h]
    have hsum_mod4 : (pFree 2 a + pFree 2 b) % 4 = 0 := by omega
    have hdm1 : deltaMinus 2 a b = 1 := by
      rw [hdm]
      have hge1 : 1 ≤ (Int.natAbs ((pFree 2 a : ℤ) - (pFree 2 b : ℤ))).factorization 2 := by
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hdiff_pos)).mp
        have : (2 : ℤ) ∣ (pFree 2 a : ℤ) - (pFree 2 b : ℤ) := by omega
        exact Int.natCast_dvd.mp this
      have hlt2 : (Int.natAbs ((pFree 2 a : ℤ) - (pFree 2 b : ℤ))).factorization 2 < 2 := by
        by_contra h
        have h' : 2 ≤ (Int.natAbs ((pFree 2 a : ℤ) - (pFree 2 b : ℤ))).factorization 2 := by omega
        have hd4 : (4 : ℤ) ∣ (pFree 2 a : ℤ) - (pFree 2 b : ℤ) :=
          Int.natCast_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hdiff_pos)).mpr h')
        omega
      omega
    have hdp_ge2 : 2 ≤ deltaPlus 2 a b := by
      rw [hdp]
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hsum_pos)).mp
      omega
    have hdp_u : deltaPlus 2 a b - 1 = uVal 2 a b := by
      rw [hdp, huval]
      congr 2
      unfold zNorm
      rcases epsSign_cases 2 a with ha' | ha' <;> rcases epsSign_cases 2 b with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hdiff
      · simp only [ha', hb', one_mul, neg_mul, sub_neg_eq_add]
        have : ((pFree 2 a : ℤ) + (pFree 2 b : ℤ)) = ((pFree 2 a + pFree 2 b : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.natAbs_natCast]
      · simp only [ha', hb', neg_mul, one_mul]
        have : -(pFree 2 a : ℤ) - (pFree 2 b : ℤ) = -((pFree 2 a + pFree 2 b : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      · exact absurd (ha'.trans hb'.symm) hdiff
    exact ⟨hdm1, by omega, hdp_u⟩

/-- Exact identity: $(\Delta_p^-(a,b) - \Delta_p^+(a,b)) = \epsilon_p(a)\epsilon_p(b) u_p(a,b)$. -/
lemma delta_sub_eq_eps_mul_uVal {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (deltaMinus p a b : ℝ) - (deltaPlus p a b : ℝ) =
      (epsSign p a : ℝ) * (epsSign p b : ℝ) * (uVal p a b : ℝ) := by
  by_cases heq : a.factorization p = b.factorization p
  · by_cases hp2 : p = 2
    · subst hp2
      have hc := two_prime_cases ha hb hab heq
      by_cases hsame : epsSign 2 a = epsSign 2 b
      · obtain ⟨h1, h2, h3⟩ := hc.1 hsame
        rw [hsame, epsSign_sq, one_mul, h1, ← h3]
        rw [Nat.cast_sub h2, Nat.cast_one]
      · obtain ⟨h1, h2, h3⟩ := hc.2 hsame
        have hprod : (epsSign 2 a : ℝ) * (epsSign 2 b : ℝ) = -1 := by
          rcases epsSign_cases 2 a with ha' | ha' <;> rcases epsSign_cases 2 b with hb' | hb'
          · exact absurd (ha'.trans hb'.symm) hsame
          · simp [ha', hb']
          · simp [ha', hb']
          · exact absurd (ha'.trans hb'.symm) hsame
        rw [hprod, h1, ← h3, Nat.cast_sub h2, Nat.cast_one]
        ring
    · have hc := odd_prime_cases hp hp2 ha hb hab heq
      by_cases hsame : epsSign p a = epsSign p b
      · obtain ⟨h1, h2⟩ := hc.1 hsame
        rw [hsame, epsSign_sq, one_mul, h1, h2]
        simp
      · obtain ⟨h1, h2⟩ := hc.2 hsame
        have hprod : (epsSign p a : ℝ) * (epsSign p b : ℝ) = -1 := by
          rcases epsSign_cases p a with ha' | ha' <;> rcases epsSign_cases p b with hb' | hb'
          · exact absurd (ha'.trans hb'.symm) hsame
          · simp [ha', hb']
          · simp [ha', hb']
          · exact absurd (ha'.trans hb'.symm) hsame
        rw [hprod, h1, h2]
        simp
  · rw [deltaPlus_eq_zero_of_ne hp ha hb heq, deltaMinus_eq_zero_of_ne hp ha hb heq]
    simp [uVal, if_neg heq]

/-- Exact representation of $\Delta_p^+(a, b)$ in terms of $u_p(a, b)$ and opposite signs. -/
lemma deltaPlus_eq_two_term_add_opp_uVal {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (deltaPlus p a b : ℝ) =
      (if p = 2 ∧ a.factorization 2 = b.factorization 2 then (1 : ℝ) else 0) +
      (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) else 0) := by
  by_cases heq : a.factorization p = b.factorization p
  · by_cases hp2 : p = 2
    · subst hp2
      have hc := two_prime_cases ha hb hab heq
      rw [if_pos ⟨rfl, heq⟩]
      by_cases hsame : epsSign 2 a = epsSign 2 b
      · obtain ⟨h1, _, _⟩ := hc.1 hsame
        rw [if_neg (not_not.mpr hsame), h1]; simp
      · obtain ⟨_, h2, h3⟩ := hc.2 hsame
        rw [if_pos hsame, ← h3, Nat.cast_sub h2, Nat.cast_one]; ring
    · have hc := odd_prime_cases hp hp2 ha hb hab heq
      rw [if_neg (fun h => hp2 h.1)]
      by_cases hsame : epsSign p a = epsSign p b
      · obtain ⟨h1, _⟩ := hc.1 hsame
        rw [if_neg (not_not.mpr hsame), h1]; simp
      · obtain ⟨_, h2⟩ := hc.2 hsame
        rw [if_pos hsame, h2]; simp
  · rw [deltaPlus_eq_zero_of_ne hp ha hb heq]
    have h1 : ¬ (p = 2 ∧ a.factorization 2 = b.factorization 2) := by
      rintro ⟨rfl, h⟩; exact heq h
    rw [if_neg h1]
    simp [uVal, if_neg heq]

/-- `uVal p a b ≤ max (deltaPlus p a b) (deltaMinus p a b)`. -/
lemma uVal_le_max_delta {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    uVal p a b ≤ max (deltaPlus p a b) (deltaMinus p a b) := by
  by_cases heq : a.factorization p = b.factorization p
  · by_cases hp2 : p = 2
    · subst hp2
      have hc := two_prime_cases ha hb hab heq
      by_cases hsame : epsSign 2 a = epsSign 2 b
      · obtain ⟨_, _, h3⟩ := hc.1 hsame
        rw [← h3]; exact le_trans (Nat.sub_le _ _) (le_max_right _ _)
      · obtain ⟨_, _, h3⟩ := hc.2 hsame
        rw [← h3]; exact le_trans (Nat.sub_le _ _) (le_max_left _ _)
    · have hc := odd_prime_cases hp hp2 ha hb hab heq
      by_cases hsame : epsSign p a = epsSign p b
      · obtain ⟨_, h2⟩ := hc.1 hsame
        rw [← h2]; exact le_max_right _ _
      · obtain ⟨_, h2⟩ := hc.2 hsame
        rw [← h2]; exact le_max_left _ _
  · simp [uVal, if_neg heq]

/-- `uVal p a b * log p ≤ sVal a b`, hence `uVal p a b ≤ ⌊D / log p⌋` when `sVal a b ≤ D`. -/
lemma uVal_mul_log_le_sVal {p a b : ℕ} {S : Finset ℕ}
    (hp : p ∈ S) (hSp : ∀ q ∈ S, q.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hS : (a + b).primeFactors ⊆ S) :
    (uVal p a b : ℝ) * Real.log (p : ℝ) ≤ sVal a b := by
  have hp_prime : p.Prime := hSp p hp
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast le_of_lt hp_prime.one_lt)
  have hle := uVal_le_max_delta hp_prime ha hb hab
  rcases le_max_iff.mp hle with h1 | h2
  · calc (uVal p a b : ℝ) * Real.log (p : ℝ)
        ≤ (deltaPlus p a b : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hlogp
      _ ≤ ∑ q ∈ S, (deltaPlus q a b : ℝ) * Real.log (q : ℝ) := by
          apply Finset.single_le_sum (fun q hq => mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast le_of_lt (hSp q hq).one_lt))) hp
      _ = sVal a b := (sVal_eq_sum_deltaPlus ha hb hS).symm
  · calc (uVal p a b : ℝ) * Real.log (p : ℝ)
        ≤ (deltaMinus p a b : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hlogp
      _ ≤ ∑ q ∈ S, (deltaMinus q a b : ℝ) * Real.log (q : ℝ) := by
          apply Finset.single_le_sum (fun q hq => mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast le_of_lt (hSp q hq).one_lt))) hp
      _ = dVal S a b := rfl
      _ ≤ sVal a b := le_of_lt (dVal_lt_sVal ha hb hab hSp)

lemma uVal_le_floor_div_log {p a b : ℕ} {S : Finset ℕ} {D : ℝ}
    (hp : p ∈ S) (hSp : ∀ q ∈ S, q.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hS : (a + b).primeFactors ⊆ S) (hD : sVal a b ≤ D) :
    uVal p a b ≤ Nat.floor (D / Real.log (p : ℝ)) := by
  have hp_prime : p.Prime := hSp p hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
  apply Nat.le_floor
  rw [le_div_iff₀ hlogp]
  exact le_trans (uVal_mul_log_le_sVal hp hSp ha hb hab hS) hD

/-- Equivalence `phiMap p r a = phiMap p r b ↔ r ≤ uVal p a b` for `1 ≤ r` and `a ≠ b`. -/
lemma phiMap_eq_iff_le_uVal {p r a b : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    phiMap p r a = phiMap p r b ↔ r ≤ uVal p a b := by
  unfold phiMap uVal
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨heq, hmod⟩
    rw [if_pos heq]
    have hne : zNorm p a - zNorm p b ≠ 0 := zNorm_sub_ne_zero ha hb hab heq
    have habs_ne : Int.natAbs (zNorm p a - zNorm p b) ≠ 0 := Int.natAbs_ne_zero.mpr hne
    have hdvd_z : ((p ^ (if p = 2 then r + 1 else r) : ℕ) : ℤ) ∣ zNorm p a - zNorm p b :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    have hdvd_n : p ^ (if p = 2 then r + 1 else r) ∣ Int.natAbs (zNorm p a - zNorm p b) :=
      Int.natCast_dvd.mp hdvd_z
    have hle := (hp.pow_dvd_iff_le_factorization habs_ne).mp hdvd_n
    by_cases hp2 : p = 2
    · subst hp2; simp only [ite_true] at hle ⊢; omega
    · simp only [if_neg hp2] at hle ⊢; exact hle
  · intro hle
    by_cases heq : a.factorization p = b.factorization p
    · rw [if_pos heq] at hle
      refine ⟨heq, ?_⟩
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      apply Int.natCast_dvd.mpr
      have hne : zNorm p a - zNorm p b ≠ 0 := zNorm_sub_ne_zero ha hb hab heq
      have habs_ne : Int.natAbs (zNorm p a - zNorm p b) ≠ 0 := Int.natAbs_ne_zero.mpr hne
      apply (hp.pow_dvd_iff_le_factorization habs_ne).mpr
      by_cases hp2 : p = 2
      · subst hp2; simp only [ite_true] at hle ⊢; omega
      · simp only [if_neg hp2] at hle ⊢; exact hle
    · rw [if_neg heq] at hle
      omega

/-- Discrete level decomposition of `uVal p a b` as a sum of fiber indicators. -/
lemma uVal_eq_sum_phiMap {p R a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hR : uVal p a b ≤ R) :
    (uVal p a b : ℝ) = ∑ r ∈ Finset.Icc 1 R, if phiMap p r a = phiMap p r b then (1 : ℝ) else 0 := by
  have h1 : ∀ r ∈ Finset.Icc 1 R,
      (if phiMap p r a = phiMap p r b then (1 : ℝ) else 0) =
      (if r ≤ uVal p a b then (1 : ℝ) else 0) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    simp [phiMap_eq_iff_le_uVal hp hr1 ha hb hab]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  have hfilt : (Finset.Icc 1 R).filter (fun r => r ≤ uVal p a b) = Finset.Icc 1 (uVal p a b) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  simp

/-- Sum of `sVal` in terms of opposite-sign `uVal` plus the optional $p = 2$ term. -/
lemma sVal_eq_two_term_add_sum_opp {a b : ℕ} {S : Finset ℕ}
    (hSp : ∀ p ∈ S, p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hS : (a + b).primeFactors ⊆ S) :
    sVal a b =
      (if 2 ∈ S ∧ a.factorization 2 = b.factorization 2 then Real.log 2 else 0) +
      ∑ p ∈ S, (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) := by
  rw [sVal_eq_sum_deltaPlus ha hb hS]
  have hterm : ∀ p ∈ S, (deltaPlus p a b : ℝ) * Real.log (p : ℝ) =
      (if p = 2 ∧ a.factorization 2 = b.factorization 2 then Real.log 2 else 0) +
      (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) := by
    intro p hp
    rw [deltaPlus_eq_two_term_add_opp_uVal (hSp p hp) ha hb hab, add_mul]
    congr 1
    · split_ifs with h
      · rw [h.1]; simp
      · simp
    · split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  by_cases h2 : 2 ∈ S ∧ a.factorization 2 = b.factorization 2
  · rw [if_pos h2]
    rw [Finset.sum_eq_single 2]
    · simp [h2.2]
    · intro p _ hp2; simp [hp2]
    · intro h2'; exact absurd h2.1 h2'
  · rw [if_neg h2]
    apply Finset.sum_eq_zero
    intro p hp
    split_ifs with h
    · exfalso; exact h2 ⟨h.1 ▸ hp, h.2⟩
    · rfl

/-- Exact identity: `dVal S a b - sVal a b = ∑ p ∈ S, ε_p(a) ε_p(b) u_p(a,b) log p`. -/
lemma dVal_sub_sVal_eq_sum_eps_uVal {a b : ℕ} {S : Finset ℕ}
    (hSp : ∀ p ∈ S, p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hS : (a + b).primeFactors ⊆ S) :
    dVal S a b - sVal a b =
      ∑ p ∈ S, (epsSign p a : ℝ) * (epsSign p b : ℝ) * (uVal p a b : ℝ) * Real.log (p : ℝ) := by
  rw [dVal, sVal_eq_sum_deltaPlus ha hb hS, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← sub_mul, delta_sub_eq_eps_mul_uVal (hSp p hp) ha hb hab]

/- ### Nonnegativity of Fiber PSD Kernels (Zero Linear Algebra Needed!) -/

/-- For any finite set `H`, fiber map `φ`, and weights `ε`, the fiber kernel sum is nonnegative. -/
lemma fiber_kernel_nonneg {α β : Type*} [DecidableEq β] (H : Finset α) (φ : α → β) (ε : α → ℝ) :
    0 ≤ ∑ a ∈ H, ∑ b ∈ H, (if φ a = φ b then ε a * ε b else 0) := by
  have hrewrite :
      ∑ a ∈ H, ∑ b ∈ H, (if φ a = φ b then ε a * ε b else 0) =
      ∑ c ∈ H.image φ, (∑ a ∈ H.filter (fun x => φ x = c), ε a) ^ 2 := by
    have hsq : ∀ c : β, (∑ a ∈ H.filter (fun x => φ x = c), ε a) ^ 2 =
        ∑ a ∈ H, ∑ b ∈ H, (if φ a = c ∧ φ b = c then ε a * ε b else 0) := by
      intro c
      rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_filter]
      by_cases ha : φ a = c
      · rw [if_pos ha]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : φ b = c
        · rw [if_pos hb, if_pos ⟨ha, hb⟩]
        · rw [if_neg hb, if_neg (fun h => hb h.2)]
      · rw [if_neg ha]
        symm
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg (fun h => ha h.1)]
    simp_rw [hsq]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (φ a)]
    · by_cases h : φ a = φ b
      · rw [if_pos h, if_pos ⟨rfl, h.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.2.symm)]
    · intro c _ hca
      rw [if_neg (fun h' => hca h'.1.symm)]
    · intro hna
      exfalso
      exact hna (Finset.mem_image_of_mem φ ha)
  rw [hrewrite]
  exact Finset.sum_nonneg (fun c _ => sq_nonneg _)

end Erdos126Proof
