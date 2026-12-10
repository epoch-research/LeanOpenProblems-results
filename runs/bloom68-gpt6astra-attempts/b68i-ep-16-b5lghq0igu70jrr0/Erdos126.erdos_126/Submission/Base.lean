import Mathlib

/-! Elementary tools for a prime-valuation bound on finite sum sets. -/

open scoped BigOperators
open Filter

namespace Erdos126Proof

/-- Use the same ordered product as the specification. -/
def sumProduct (A : Finset ℕ) : ℕ :=
  ∏ z ∈ A.offDiag, (z.1 + z.2)

def sumPrimes (A : Finset ℕ) : Finset ℕ := (sumProduct A).primeFactors

lemma sumProduct_ne_zero (A : Finset ℕ) : sumProduct A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro z hz heq
  have hne := (Finset.mem_offDiag.mp hz).2.2
  have hz0 := Nat.add_eq_zero_iff.mp heq
  exact hne (hz0.1.trans hz0.2.symm)

lemma pair_sum_primeFactors_subset (A : Finset ℕ) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ sumPrimes A := by
  apply Nat.primeFactors_mono _ (sumProduct_ne_zero A)
  exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
    (show (a,b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

lemma log_eq_sum_primeFactors (n : ℕ) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

lemma log_eq_sum_on_support (n : ℕ) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [log_eq_sum_primeFactors]
  apply Finset.sum_subset hS
  intro p hp hpnot
  have hz : n.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hpnot
  simp [hz]

lemma partial_factorization_sum_le_log (n : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [log_eq_sum_on_support n (S ∪ n.primeFactors) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p _ _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma factorization_weight_le_log (n p : ℕ) :
    (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  simpa using partial_factorization_sum_le_log n {p}

/-- The bound needed for a finite maximum depth, without a logarithmic floor. -/
lemma factorization_weight_le_log_bound {n : ℕ} (p : ℕ) {X : ℝ}
    (hn : 0 < n) (hX : (n : ℝ) ≤ X) :
    (n.factorization p : ℝ) * Real.log p ≤ Real.log X :=
  (factorization_weight_le_log n p).trans (Real.log_le_log (by exact_mod_cast hn) hX)

/-- Omitting numerator primes gives a lower bound, not an equality. -/
lemma log_ratio_lower_bound (u v : ℕ) (S : Finset ℕ) (hvS : v.primeFactors ⊆ S) :
    (∑ p ∈ S, ((u.factorization p : ℝ) - (v.factorization p : ℝ)) * Real.log p) ≤
      Real.log u - Real.log v := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, log_eq_sum_on_support v S hvS]
  exact sub_le_sub_right (partial_factorization_sum_le_log u S) _

/-- The collision energy estimate; negation of residues is a special case. -/
lemma sum_mul_perm_le_sum_sq {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (e : Equiv.Perm ι) :
    (∑ i, x i * x (e i)) ≤ ∑ i, (x i) ^ 2 := by
  have hsum : (∑ i, 2 * (x i * x (e i))) ≤
      ∑ i, ((x i) ^ 2 + (x (e i)) ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (x i - x (e i))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp e (fun i => (x i) ^ 2)] at hsum
  linarith

/-- Counting collisions via residue occupancies, before removing the diagonal. -/
lemma collision_identity {α β : Type*} [Fintype β] [DecidableEq β] (B : Finset α)
    (f g : α → β) :
    (∑ i ∈ B, ∑ j ∈ B, if f i = g j then (1 : ℝ) else 0) =
      ∑ r : β, (∑ i ∈ B, if f i = r then (1 : ℝ) else 0) *
        (∑ j ∈ B, if g j = r then (1 : ℝ) else 0) := by
  classical
  symm
  calc
    _ = ∑ i ∈ B, ∑ j ∈ B, ∑ r : β,
        (if f i = r then (1 : ℝ) else 0) * (if g j = r then (1 : ℝ) else 0) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp [mul_ite, eq_comm]

lemma full_opposite_le_equal {α β : Type*} [Fintype β] [DecidableEq β] (B : Finset α)
    (f : α → β) (e : Equiv.Perm β) :
    (∑ i ∈ B, ∑ j ∈ B, if f i = e (f j) then (1 : ℝ) else 0) ≤
      ∑ i ∈ B, ∑ j ∈ B, if f i = f j then (1 : ℝ) else 0 := by
  classical
  rw [collision_identity B f (fun j => e (f j)), collision_identity B f f]
  simp only [← e.eq_symm_apply]
  simpa only [pow_two] using
    sum_mul_perm_le_sum_sq (fun r => ∑ i ∈ B, if f i = r then (1 : ℝ) else 0) e.symm

lemma sum_offDiag_add_diag {α : Type*} (B : Finset α) (F : α × α → ℝ) :
    (∑ z ∈ B.offDiag, F z) + (∑ b ∈ B, F (b,b)) =
      ∑ b ∈ B, ∑ c ∈ B, F (b,c) := by
  classical
  rw [← Finset.sum_diag B F, add_comm,
    ← Finset.sum_union (Finset.disjoint_diag_offDiag B),
    Finset.diag_union_offDiag, Finset.sum_product]

/-- The precise ordered level bound.  Self-opposite residues need no special case. -/
lemma ordered_level_bound {α β : Type*} [Fintype β] [DecidableEq β] (B : Finset α)
    (f : α → β) (e : Equiv.Perm β) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag,
      ((if f z.1 = f z.2 then (1 : ℝ) else 0) -
        (if f z.1 = e (f z.2) then (1 : ℝ) else 0)) := by
  classical
  have heq := sum_offDiag_add_diag B
    (fun z => if f z.1 = f z.2 then (1 : ℝ) else 0)
  have hopp := sum_offDiag_add_diag B
    (fun z => if f z.1 = e (f z.2) then (1 : ℝ) else 0)
  have hfull := full_opposite_le_equal B f e
  have hdiag : 0 ≤ ∑ b ∈ B, if f b = e (f b) then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro b hb
    split_ifs <;> norm_num
  simp only [ite_true, Finset.sum_const, nsmul_eq_mul, mul_one] at heq
  rw [Finset.sum_sub_distrib]
  linarith

/-- This proves the integer divisibility behind the height triangle inequality. -/
lemma gcd_bridge_dvd (a b c : ℕ) :
    Nat.gcd a b * Nat.gcd b c ∣ b * Nat.gcd a c := by
  rw [← Nat.gcd_mul_left b a c]
  apply Nat.dvd_gcd
  · simpa [mul_comm] using
      mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
  · exact mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)

lemma max_bridge (a b c : ℕ) : max a c * b ≤ max a b * max b c := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, mul_comm c b]
    exact Nat.mul_le_mul (le_max_right a b) (le_max_right b c)
  · rw [max_eq_left h]
    exact Nat.mul_le_mul (le_max_left a b) (le_max_left b c)

noncomputable def height (a b : ℕ) : ℝ := (max a b : ℕ) / (Nat.gcd a b : ℕ)

/-- The sum after removing the common divisor. -/
def normSum (a b : ℕ) : ℕ := (a + b) / Nat.gcd a b

/-- The distance after removing the common divisor. -/
def normDist (a b : ℕ) : ℕ := Nat.dist a b / Nat.gcd a b

/-- Remove the unavoidable first factor of two from a primitive sum. -/
def excess (a b : ℕ) : ℕ := normSum a b / Nat.gcd (normSum a b) 2

/-- The ordered prime-valuation defect of a finite set. -/
noncomputable def defect (p : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ z ∈ B.offDiag,
    (((Nat.dist z.1 z.2).factorization p : ℝ) -
      ((z.1 + z.2).factorization p : ℝ))

lemma height_pos {a b : ℕ} (ha : 0 < a) : 0 < height a b := by
  apply div_pos
  · exact_mod_cast (lt_of_lt_of_le ha (le_max_left a b))
  · exact_mod_cast Nat.gcd_pos_of_pos_left b ha

lemma height_mul_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    height a c ≤ height a b * height b c := by
  have hab : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hbc : (0 : ℝ) < Nat.gcd b c := by exact_mod_cast Nat.gcd_pos_of_pos_left c hb
  have hac : (0 : ℝ) < Nat.gcd a c := by exact_mod_cast Nat.gcd_pos_of_pos_left c ha
  have hg : (Nat.gcd a b : ℝ) * Nat.gcd b c ≤ (b : ℝ) * Nat.gcd a c := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha))
      (gcd_bridge_dvd a b c)
  have hm : (max a c : ℝ) * (b : ℝ) ≤ (max a b : ℝ) * (max b c : ℝ) := by
    exact_mod_cast max_bridge a b c
  unfold height
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ hac (mul_pos hab hbc)).mpr
  push_cast
  calc
    (max a c : ℝ) * ((Nat.gcd a b : ℝ) * Nat.gcd b c)
        ≤ (max a c : ℝ) * ((b : ℝ) * Nat.gcd a c) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ((max a c : ℝ) * (b : ℝ)) * Nat.gcd a c := by ring
    _ ≤ ((max a b : ℝ) * (max b c : ℝ)) * Nat.gcd a c :=
      mul_le_mul_of_nonneg_right hm hac.le

lemma log_height_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (height a c) ≤ Real.log (height a b) + Real.log (height b c) := by
  calc
    Real.log (height a c) ≤ Real.log (height a b * height b c) :=
      Real.log_le_log (height_pos ha) (height_mul_triangle ha hb)
    _ = _ := Real.log_mul (height_pos ha).ne' (height_pos hb).ne'

/-- The primitive size estimate reduces to this one-line square inequality. -/
lemma half_sum_square_bound {M w : ℝ} (h : M + 1 ≤ 2 * w) : M ≤ w ^ 2 := by
  nlinarith [sq_nonneg (w - 1)]

lemma half_log_le_log_of_square_bound {M w : ℝ} (hM : 0 < M) (_hw : 0 < w)
    (h : M ≤ w ^ 2) : Real.log M / 2 ≤ Real.log w := by
  have hh := Real.log_le_log hM h
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

/-- Greatest uniform natural lower bounds are attained. -/
lemma uniform_minimum_attained (C : Finset ℕ → ℕ) (n k : ℕ)
    (hk : IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ C A} k) :
    ∃ A : Finset ℕ, A.card = n ∧ C A = k := by
  by_contra h
  have hnext : k + 1 ∈ {m | ∀ A : Finset ℕ, A.card = n → m ≤ C A} := by
    intro A hA
    have hle := hk.1 A hA
    have hne : C A ≠ k := fun heq => h ⟨A, hA, heq⟩
    omega
  have := hk.2 hnext
  omega

/-- The last constant manipulation, retaining the useful stronger intermediate bound. -/
lemma cubic_constant {n s m : ℝ} (hs : 1 ≤ s)
    (hn : n ≤ 2 * s * m) (hm : m ≤ 1 + 8 * s * (s - 1)) :
    n ≤ 16 * s ^ 3 := by
  have hs0 : 0 ≤ 2 * s := by linarith
  have hmul := mul_le_mul_of_nonneg_left hm hs0
  have hpoly : 2 * s * (1 + 8 * s * (s - 1)) ≤ 16 * s ^ 3 := by
    nlinarith [sq_nonneg s]
  exact hn.trans (hmul.trans hpoly)

/-- Only ordinary logarithmic little-o is needed; no cube roots or floors. -/
lemma cubic_bound_implies_log_growth (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 16 * (f n) ^ 3 + 2) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  let K : ℝ := max M 1
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_right M 1)
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (32 * K ^ 3)
  have hevent : ∀ᶠ n : ℕ in atTop,
      32 * K ^ 3 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) := by
    have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (hsmall.bound (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hh] with n hn
    simpa only [one_mul, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 32 * K ^ 3)
        (pow_nonneg (Real.log_natCast_nonneg n) 3))] using hn
  filter_upwards [hevent, eventually_ge_atTop (5 : ℕ)] with n hsmalln hn
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hbound : (n : ℝ) ≤ 16 * (f n : ℝ) ^ 3 + 2 := by exact_mod_cast hf n
  apply le_trans (le_max_left M 1)
  apply (le_div_iff₀ hlog).mpr
  by_contra h
  have hle : (f n : ℝ) ≤ K * Real.log (n : ℝ) := le_of_lt (not_le.mp h)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ f n) hle 3
  rw [mul_pow] at hpow
  nlinarith


end Erdos126Proof
