import Submission.RoughPairs
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A harmonic version of the quadratic upper sieve

The vector of coefficients is indexed by **all** `j ≤ z`, with coordinate
`1/j`.  The basis vectors are products of the centred variables `1 - p [p∣n]`
over the *distinct* primes of `j`.  We only need an upper bound on the
harmonic mass of one radical to diagonalise the main term. This choice also
gives particularly simple, exact values on primes and semiprimes.
-/

noncomputable section
namespace Erdos972.Selberg
open Finset

variable {p j k z d : ℕ} {s t S : Finset ℕ} {w : ℕ → ℝ} {M D B : ℝ}

def H (z : ℕ) : ℝ := ∑ j ∈ Icc 1 z, (j:ℝ)⁻¹

def basis (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, (1 - (p:ℝ)*hit p n)

def root (z n : ℕ) := ∑ j ∈ Icc 1 z, (j:ℝ)⁻¹ * basis j.primeFactors n

lemma H_eq (z : ℕ) : H z = harmonic z := by simp [H,harmonic_eq_sum_Icc]

lemma H_nonneg (z : ℕ) : 0 ≤ H z := sum_nonneg fun _ _ => by positivity

lemma H_log (hz : 1 ≤ z) : Real.log z ≤ H z := by
  rw [H_eq]
  exact (Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast Nat.le_succ _)).trans
    (log_add_one_le_harmonic z)

lemma H_le (z : ℕ) : H z ≤ 1 + Real.log z := by
  rw [H_eq]; exact harmonic_le_one_add_log _

lemma H_mono (h : j ≤ k) : H j ≤ H k :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => by positivity)

lemma H_pos (hz : 1 ≤ z) : 0 < H z := by
  have h : H 1 = 1 := by simp [H]
  exact lt_of_lt_of_le (by simp [h] : 0 < H 1) (H_mono hz)

lemma H_mult (z : ℕ) (hd : 0 < d) :
    (∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ * hit d k) = (d:ℝ)⁻¹ * H (z/d) := by
  simp only [hit,mul_ite,mul_zero,mul_one,← sum_filter,H,mul_sum]
  symm
  refine sum_bij' (fun k _ => k*d) (fun k _ => k/d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h₁ hd, (Nat.le_div_iff_mul_le hd).mp h₂⟩,
      dvd_mul_left ..⟩
  · intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ h) hd, Nat.div_le_div_right h₂⟩
  · exact fun _ _ => Nat.mul_div_cancel _ hd
  · exact fun _ h => Nat.div_mul_cancel (mem_filter.mp h).2
  · intro a _; simp [mul_comm]

lemma root_prime (hp : p.Prime) (hz : z < p) : root z p = H z := by
  refine sum_congr rfl fun j hj => ?_
  have h : basis j.primeFactors p = 1 := by
    refine prod_eq_one fun q hq => ?_
    have hl := (Nat.le_of_mem_primeFactors hq).trans (mem_Icc.mp hj).2
    have hd : ¬q ∣ p := mt (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
      (hl.trans_lt hz).ne
    simp [hit,hd]
  rw [h,mul_one]

lemma root_semiprime (hp : p.Prime) (hk : k.Prime) (hz : z < k) :
    root z (p*k) = H z - H (z/p) := by
  have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh := congrArg (fun x : ℝ => p*x) (H_mult z hp.pos)
  rw [← mul_assoc,mul_inv_cancel₀ hp₀,one_mul] at hh
  rw [← hh,root,H,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h : basis j.primeFactors (p*k) = 1 - p * hit p j := by
    unfold basis
    rw [show 1 - p * hit p j = if p ∈ j.primeFactors then 1-(p:ℝ) else 1 by
      simp [Nat.mem_primeFactors, hp, Nat.ne_of_gt (mem_Icc.mp hj).1,hit]; split <;> simp_all]
    rw [← prod_ite_eq j.primeFactors p (fun q : ℕ => 1-(q:ℝ))]
    refine prod_congr rfl fun q hq => ?_
    have hl := (Nat.le_of_mem_primeFactors hq).trans (mem_Icc.mp hj).2
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hd : ¬q ∣ k := mt (Nat.prime_dvd_prime_iff_eq hq' hk).mp (hl.trans_lt hz).ne
    simp [hit,hq'.dvd_mul,hd,Nat.prime_dvd_prime_iff_eq hq' hp, eq_comm]
    split <;> simp_all
  rw [h]; ring

private def vol (s : Finset ℕ) := ∏ p ∈ s, ((p:ℝ)-1)

private def bucket (z : ℕ) (s : Finset ℕ) := (Icc 1 z).filter fun j : ℕ => j.primeFactors = s
private def mass (z : ℕ) (s : Finset ℕ) := ∑ j ∈ bucket z s, (j:ℝ)⁻¹

private lemma mass_step (z : ℕ) (hp : p.Prime) (hn : p ∉ s) :
    ((p:ℝ)-1)*mass z (insert p s) ≤ mass z s := by
  let t := bucket z (insert p s)
  have hin : Set.InjOn (fun n : ℕ => n/p) ↑t := by
    have h (n) (hn : n ∈ t) : p ∣ n := Nat.dvd_of_mem_primeFactors (by
      rw [(mem_filter.mp hn).2]; exact mem_insert_self ..)
    intro a ha b hb he
    exact (Nat.div_mul_cancel (h a ha)).symm.trans
      ((congrArg (· * p) he).trans (Nat.div_mul_cancel (h b hb)))
  have ha : t.image (· / p) ⊆ bucket z s ∪ t := by
    intro m hm
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hm
    obtain ⟨hl,he⟩ := mem_filter.mp hn'
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [he]; exact mem_insert_self ..)
    have hu := mem_Icc.mp hl
    have hh : n/p ∈ Icc 1 z := mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu.1 hd) hp.pos,
      (Nat.div_le_self ..).trans hu.2⟩
    have he' : insert p (n/p).primeFactors = insert p s := by
      have h₀ : n/p ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hh).1
      rw [← singleton_union,← hp.primeFactors,← Nat.primeFactors_mul hp.ne_zero h₀,
        Nat.mul_div_cancel' hd,he]
    rw [mem_union]
    by_cases hm : p ∈ (n/p).primeFactors
    · exact Or.inr (mem_filter.mpr ⟨hh, by rwa [insert_eq_of_mem hm] at he'⟩)
    left
    refine mem_filter.mpr ⟨hh,?_⟩
    simpa [erase_insert hn,erase_insert hm] using congrArg (fun u => erase u p) he'
  have hd : Disjoint (bucket z s) t := by
    rw [disjoint_left]
    intro n hn' ht
    have he := (mem_filter.mp hn').2.symm.trans (mem_filter.mp ht).2
    exact hn (he.symm ▸ mem_insert_self ..)
  have hh : p * mass z (insert p s) ≤ mass z s + mass z (insert p s) := by
    unfold mass
    rw [← sum_union hd]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity))
    rw [sum_image hin,mul_sum]
    refine sum_le_sum fun n hn' => le_of_eq ?_
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [(mem_filter.mp hn').2]; exact mem_insert_self ..)
    rw [Nat.cast_div hd (by exact_mod_cast hp.ne_zero), inv_div, div_eq_mul_inv]
  linarith only [hh]

private lemma mass_le (z : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    vol s * mass z s ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : bucket z ∅ ⊆ {1} := by
      intro i hi
      obtain ⟨hl,he⟩ := mem_filter.mp hi
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp he).resolve_left
        (Nat.ne_of_gt (mem_Icc.mp hl).1))
    have := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k:ℝ)⁻¹) h (fun _ _ _ => by positivity)
    simpa [vol,mass] using this
  | @insert p s hn ih =>
    have hs' : ∀ q ∈ s, Nat.Prime q := fun _ h => hs _ (mem_insert_of_mem h)
    have hv : 0 ≤ vol s := prod_nonneg fun q h => sub_nonneg.mpr (by exact_mod_cast (hs' q h).one_le)
    have he : vol (insert p s) = ((p:ℝ)-1)*vol s := prod_insert hn
    rw [he,mul_comm _ (vol s),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mass_step z (hs _ (mem_insert_self ..)) hn) hv).trans (ih hs')

/-- Control of all the individual divisor tests up to the quadratic level. -/
def Approx (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) (M D : ℝ) :=
  ∀ d : ℕ, 0 < d → d ≤ z^2 → |(∑ n ∈ S, w n * hit d n) * d - M| ≤ D

private lemma prod_expand (hs : ∀ p ∈ s, Nat.Prime p) (c : ℕ → ℝ) (n : ℕ) :
    (∏ p ∈ s, (1 + c p * (p:ℝ) * hit p n)) =
    ∑ u ∈ s.powerset, (∏ p ∈ u, c p) * (↑(∏ p ∈ u, p):ℝ) * hit (∏ p ∈ u, p) n := by
  rw [prod_one_add]
  refine sum_congr rfl fun u hu => ?_
  rw [prod_mul_distrib,prod_mul_distrib,Nat.cast_prod]
  rw [← Sieve.mon_sample (s := u) (fun p hp => hs p (mem_powerset.mp hu hp))]
  rfl

private lemma transfer (hw : Approx S w z M D) (hs : ∀ p ∈ s, Nat.Prime p)
    (hl : (∏ p ∈ s, p) ≤ z^2) (c : ℕ → ℝ) :
    |(∑ n ∈ S, w n * ∏ p ∈ s, (1 + c p * (p:ℝ) * hit p n)) - M * ∏ p ∈ s, (1+c p)| ≤
    D * ∏ p ∈ s, (1+|c p|) := by
  simp only [prod_expand hs c,prod_one_add,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun u hu => ?_
  let d := ∏ p ∈ u, p
  have hsub := mem_powerset.mp hu
  have hd : 0 < d := prod_pos fun p hp => (hs p (hsub hp)).pos
  have hdz : d ≤ z^2 := (prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
    (fun _ h _ => (hs _ h).one_le)).trans hl
  have he : ∀ n, w n * ((∏ p ∈ u, c p)*d*hit d n) =
      w n * hit d n * d * (∏ p ∈ u, c p) := by intro n; ring
  dsimp only [d] at he
  simp_rw [he]
  rw [← sum_mul, ← sum_mul, ← sub_mul, abs_mul, ← Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (hw d hd hdz) (abs_nonneg _)

private def joint (s t : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ s ∩ t then (p:ℝ)-2 else -1

private lemma basis_mul (s t : Finset ℕ) (n : ℕ) :
    basis s n * basis t n = ∏ p ∈ s ∪ t, (1 + joint s t p * p * hit p n) := by
  rw [basis,basis,← prod_union_inter]
  have h : s ∩ t = (s ∪ t).filter (· ∈ s ∩ t) := by ext; simp; tauto
  rw [h,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  unfold joint hit
  split <;> split <;> ring

private lemma diag (s t : Finset ℕ) :
    (∏ p ∈ s ∪ t, (1+joint s t p)) = if t = s then vol s else 0 := by
  split
  next he =>
    subst t
    rw [union_idempotent]
    refine prod_congr rfl fun p h => ?_
    simp [joint,h]; ring
  next he =>
    have hh : ¬s ∪ t ⊆ s ∩ t := by
      intro h
      exact he (Subset.antisymm (fun _ H => (mem_inter.mp (h (mem_union_right _ H))).1)
        (fun _ H => (mem_inter.mp (h (mem_union_left _ H))).2))
    obtain ⟨p,hp,hp'⟩ := not_subset.mp hh
    exact prod_eq_zero hp (by simp [joint,hp'])

private lemma offdiag (hs : ∀ p ∈ s, Nat.Prime p) (t : Finset ℕ) :
    (∏ p ∈ s ∪ t, (1+|joint s t p|)) ≤
      2^(#s + #t) * (↑(∏ p ∈ s ∩ t, p):ℝ) := by
  have h : s ∩ t = (s ∪ t).filter (· ∈ s ∩ t) := by ext; simp; tauto
  have h₁ : (2:ℝ)^#(s ∪ t) ≤ 2^(#s + #t) := pow_le_pow_right₀ (by norm_num) (card_union_le ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [Nat.cast_prod,h,prod_filter,← prod_const,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
  by_cases hp : p ∈ s ∩ t
  · have h₀ : (2:ℝ) ≤ p := by exact_mod_cast (hs _ (mem_inter.mp hp).1).two_le
    simp only [joint,if_pos hp,abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith
  norm_num [joint,hp]

private lemma mean_common (z : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ * (↑(∏ p ∈ s ∩ k.primeFactors, p):ℝ)) ≤
      2^#s * H z := by
  have he (k : ℕ) (hk : k ∈ Icc 1 z) :
      (↑(∏ p ∈ s ∩ k.primeFactors, p):ℝ) ≤ ∏ p ∈ s, (1 + (1:ℝ) * p * hit p k) := by
    rw [← filter_mem_eq_inter,Nat.cast_prod,prod_filter]
    refine prod_le_prod (by intro p _; split <;> positivity) fun p hp => ?_
    simp only [Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hk).1), hs _ hp,hit]
    by_cases hd : p ∣ k <;> simp [hd]
  refine (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (he k hk)
    (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans ?_
  simp only [prod_expand hs (fun _ => 1)]
  simp only [prod_const_one,one_mul,mul_sum]
  rw [sum_comm,← Nat.cast_ofNat (n := 2),← Nat.cast_pow,← card_powerset,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => ?_
  let d := ∏ p ∈ u, p
  have hd : 0 < d := prod_pos fun p h => (hs _ (mem_powerset.mp hu h)).pos
  change (∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ * (d * hit d k)) ≤ H z
  simp_rw [mul_left_comm _ (d:ℝ)]
  rw [← mul_sum,H_mult z hd,← mul_assoc,mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),one_mul]
  exact H_mono (Nat.div_le_self ..)

/-- An upper majorant for the number of squarefree divisors at the given scale. -/
def RangeBound (z : ℕ) (B : ℝ) := ∀ j ∈ Icc 1 z, (2:ℝ)^#j.primeFactors ≤ B

private lemma row (hw : Approx S w z M D) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hb : RangeBound z B) (hj : j ∈ Icc 1 z) :
    (∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ * ∑ n ∈ S, w n * (basis j.primeFactors n * basis k.primeFactors n)) ≤
      M + D * B^3 * H z := by
  let s := j.primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ => Nat.prime_of_mem_primeFactors
  have hB : 0 ≤ B := le_trans (by positivity) (hb _ hj)
  let C (k : ℕ) := (↑(∏ p ∈ s ∩ k.primeFactors, p):ℝ)
  have h (k : ℕ) (hk : k ∈ Icc 1 z) :
      (∑ n ∈ S, w n * (basis s n * basis k.primeFactors n)) ≤
        M * (if k.primeFactors = s then vol s else 0) + (D * B^2) * C k := by
    let t := k.primeFactors
    have hu : ∀ p ∈ s ∪ t, Nat.Prime p := by
      intro p hp
      rcases mem_union.mp hp with h|h <;> exact Nat.prime_of_mem_primeFactors h
    have hl : (∏ p ∈ s ∪ t, p) ≤ z^2 := by
      have hm : ∀ n ∈ Icc 1 z, (∏ p ∈ n.primeFactors, p) ≤ z := fun n h =>
        (Nat.le_of_dvd (mem_Icc.mp h).1 (Nat.prod_primeFactors_dvd _)).trans (mem_Icc.mp h).2
      rw [sq]
      refine le_trans (Nat.le_mul_of_pos_right _ (show 0 < ∏ p ∈ s ∩ t, p from
        prod_pos fun p hp => (hs p (mem_inter.mp hp).1).pos)) ?_
      rw [prod_union_inter]
      exact Nat.mul_le_mul (hm _ hj) (hm _ hk)
    have he := (abs_le.mp (transfer hw hu hl (joint s t))).2
    simp_rw [← basis_mul,diag] at he
    have h₂ : (2:ℝ)^(#s + #t) ≤ B^2 := by
      rw [pow_add,sq]
      exact mul_le_mul (hb _ hj) (hb _ hk) (by positivity) hB
    apply sub_le_iff_le_add'.mp
    rw [mul_assoc]
    exact he.trans <| mul_le_mul_of_nonneg_left ((offdiag hs t).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))) hD
  refine (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k hk) (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans ?_
  have h₁ : ∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ * (M * if k.primeFactors = s then vol s else 0) ≤ M := by
    simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
    change mass z s * (M*vol s) ≤ M
    rw [mul_comm,mul_assoc]
    exact mul_le_of_le_one_right hM (mass_le z hs)
  have h₂ : ∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ * ((D*B^2) * C k) ≤ D * B^3 * H z := by
    simp_rw [mul_left_comm _ (D*B^2)]
    rw [← mul_sum,pow_succ B 2,← mul_assoc, mul_assoc _ B]
    exact mul_le_mul_of_nonneg_left ((mean_common z hs).trans
      (mul_le_mul_of_nonneg_right (hb j hj) (H_nonneg z))) (by positivity)
  simp only [mul_add,sum_add_distrib]
  exact add_le_add h₁ h₂

/-- Quadratic sieve with unit leading constant and a relative divisor-test error. -/
theorem quadratic (hw : Approx S w z M D) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hb : RangeBound z B) :
    (∑ n ∈ S, w n * (root z n)^2) ≤ H z * (M + D * B^3 * H z) := by
  have h : (∑ n ∈ S, w n * (root z n)^2) =
      ∑ j ∈ Icc 1 z, (j:ℝ)⁻¹ * ∑ k ∈ Icc 1 z, (k:ℝ)⁻¹ *
        ∑ n ∈ S, w n * (basis j.primeFactors n * basis k.primeFactors n) := by
    simp only [sq,root,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
    ring
  rw [h]
  refine le_trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (row hw hM hD hb hj)
    (by positivity : 0 ≤ (j:ℝ)⁻¹)) (sum_mul ..).symm.le

theorem sift_primes (hw : Approx S w z M D) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hb : RangeBound z B) (hz : 1 ≤ z) (hw₀ : ∀ n ∈ S, 0 ≤ w n) :
    (∑ p ∈ S with p.Prime ∧ z < p, w p) * H z ≤ M + D * B^3 * H z := by
  apply le_of_mul_le_mul_left _ (H_pos hz)
  refine le_trans ?_ (quadratic hw hM hD hb)
  rw [mul_comm, mul_assoc,← sq, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p : ℕ => p.Prime ∧ z < p) S) fun n hn _ =>
    mul_nonneg (hw₀ n hn) (sq_nonneg _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hp',h⟩ := mem_filter.mp hp
  rw [root_prime hp' h]

/-- Subpower loss in the coefficient bound, stated with integer scales. -/
lemma range_bound {a T : ℕ} (hz : z ≤ T^a) (hT : (2^(a+1))^(2^(a+1)) ≤ T) :
    RangeBound z T := by
  intro j hj
  let r := 2^(a+1)
  let s := j.primeFactors
  let u := s.filter (· < r)
  have hu : u ⊆ s := filter_subset ..
  have h₁ : #u ≤ r := (card_le_card (show u ⊆ range r from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  have h₂ : r^#(s \ u) ≤ j := by
    rw [← prod_const]
    refine le_trans (prod_le_prod (s := s \ u) (f := fun _ => r) (fun _ _ => Nat.zero_le _)
      (g := fun p => p) ?_) ?_
    · intro p hp
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      exact le_of_not_gt fun he => h' (mem_filter.mpr ⟨h,he⟩)
    exact (prod_le_prod_of_subset_of_one_le sdiff_subset (fun _ _ => Nat.zero_le _)
      (fun _ h _ => (Nat.prime_of_mem_primeFactors h).one_le)).trans
      (Nat.le_of_dvd (mem_Icc.mp hj).1 (Nat.prod_primeFactors_dvd _))
  have h₃ : r^#s ≤ T^(a+1) := by
    rw [← card_sdiff_add_card_eq_card hu,pow_add,pow_succ]
    exact Nat.mul_le_mul (h₂.trans ((mem_Icc.mp hj).2.trans hz))
      ((Nat.pow_le_pow_right (by unfold r; positivity) h₁).trans hT)
  rw [show r = 2^(a+1) by rfl,← pow_mul, mul_comm, pow_mul] at h₃
  exact_mod_cast (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by omega : a+1 ≠ 0)).mp h₃

end Erdos972.Selberg
