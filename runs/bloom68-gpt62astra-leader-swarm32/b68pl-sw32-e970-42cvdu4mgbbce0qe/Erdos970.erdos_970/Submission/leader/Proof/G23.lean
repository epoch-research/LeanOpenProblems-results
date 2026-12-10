import FormalConjecturesUtil
import Submission.Proof.Recip28

/-! A bounded-error harmonic approximation to the squarefree reciprocal-totient sum. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Harmonic23
open Finset Real
noncomputable section

private def fac (p n : ℕ) : ℝ :=
  if p^2 ∣ n then 0 else if p ∣ n then (p:ℝ)/(p-1) else 1

private def coeff (s : Finset ℕ) (n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * ∏ p ∈ s, fac p n
private def cum (s : Finset ℕ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, coeff s n
private def c (p : ℕ) : ℝ := 1 / ((p:ℝ)*(p-1))

private theorem coeff_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (n : ℕ) : 0 ≤ coeff s n := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  have : (1:ℝ) ≤ p := by exact_mod_cast (hs _ hp).one_lt.le
  unfold fac
  split_ifs <;> positivity

private theorem cum_mono {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : Monotone (cum s) := by
  intro a b h
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
  exact fun n _ _ ↦ coeff_nonneg hs n

private theorem c_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ c p := by
  have : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this))

private theorem coeff_scale {s : Finset ℕ} (r : ℕ) (hr : ∀ q ∈ s, q.Coprime r) (n : ℕ) :
    coeff s (n*r) = (r:ℝ)⁻¹ * coeff s n := by
  unfold coeff
  have h (q) (hq : q ∈ s) : fac q (n*r) = fac q n := by
    unfold fac
    simp only [((hr q hq).pow_left 2).dvd_mul_right, (hr q hq).dvd_mul_right]
  rw [prod_congr rfl h, Nat.cast_mul, mul_inv_rev, mul_assoc]

private theorem sum_multiples {s : Finset ℕ} (N r : ℕ) (hr : 0 < r)
    (hc : ∀ q ∈ s, q.Coprime r) :
    (∑ n ∈ Icc 1 N, if r ∣ n then coeff s n else 0) = (r:ℝ)⁻¹ * cum s (N/r) := by
  rw [← sum_filter]
  have himg : ((Icc 1 N).filter (r ∣ ·)) = (Icc 1 (N/r)).image (·*r) := by
    ext n
    constructor
    · intro h
      obtain ⟨⟨hn, hN⟩, hn'⟩ := (mem_filter.1 h).imp_left mem_Icc.1
      have he := Nat.div_mul_cancel hn'
      exact mem_image.2 ⟨n/r, mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn hn') hr,
        Nat.div_le_div_right hN⟩, he⟩
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by nlinarith [(mem_Icc.1 hj).1],
         (Nat.le_div_iff_mul_le hr).1 (mem_Icc.1 hj).2⟩, dvd_mul_left _ _⟩
  rw [himg, sum_image (mul_left_injective₀ hr.ne').injOn, cum, mul_sum]
  exact sum_congr rfl (fun n _ ↦ coeff_scale r hc n)

private theorem update (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (p : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (N : ℕ) :
    cum (insert p s) N = cum s N + c p * (cum s (N/p) - cum s (N/p^2)) := by
  have hcp (q : ℕ) (hq : q ∈ s) : q.Coprime p :=
    (Nat.coprime_primes (hs _ hq) hp).mpr (by rintro rfl; exact hps hq)
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have h0 : (p:ℝ)-1 ≠ 0 := by linarith
  have h (n : ℕ) : coeff (insert p s) n = coeff s n + c p * p *
      (if p ∣ n then coeff s n else 0) - c p * (p:ℝ)^2 * (if p^2 ∣ n then coeff s n else 0) := by
    have hfac : coeff (insert p s) n = fac p n * coeff s n := by simp [coeff,hps]; ring
    rw [hfac]; unfold fac
    by_cases hd : p^2 ∣ n
    · have hd' : p ∣ n := (dvd_pow_self _ (by decide : 2≠0)).trans hd
      simp [hd, hd', c]; field_simp; ring
    · by_cases hd' : p ∣ n
      · simp [hd, hd', c]; field_simp; ring
      · simp [hd, hd']
  unfold cum at ⊢
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [sum_multiples N p hp.pos hcp, sum_multiples N (p^2) (pow_pos hp.pos _) (fun q hq ↦ (hcp q hq).pow_right 2)]
  dsimp only [cum]
  push_cast
  field_simp
  ring

private theorem cum_empty (N : ℕ) : cum ∅ N = harmonic N := by
  simp [cum, coeff, harmonic_eq_sum_Icc]

private theorem harmonic_range (N p : ℕ) (hp : 0 < p) :
    (harmonic N:ℝ) - harmonic (N/p) ≤ 1 + log p := by
  by_cases hn : N=0
  · simp [hn]; exact le_trans zero_le_one (le_add_of_nonneg_right (log_natCast_nonneg _))
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlt : N < (N/p+1)*p := (Nat.div_lt_iff_lt_mul hp).1 (by omega)
  have hl := log_le_log hN (by exact_mod_cast hlt.le : (N:ℝ) ≤ ↑(N/p+1) * p)
  rw [log_mul (by positivity) (by positivity)] at hl
  linarith [harmonic_le_one_add_log N, log_add_one_le_harmonic (N/p)]

private theorem est (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    (0 ≤ cum s N - harmonic N) ∧ (cum s N - harmonic N ≤
       exp (∑ p ∈ s, c p) * (∑ p ∈ s, c p * (1+log p))) := by
  induction s using Finset.induction_on generalizing N with
  | empty => simp [cum_empty]
  | @insert p s hps IH =>
    have hp : p.Prime := hs _ (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs _ (mem_insert_of_mem hq)
    have h0 := IH hs' N
    have h1 := IH hs' (N/p)
    have h2 := IH hs' (N/p^2)
    have hca := c_nonneg hp
    have hdiff : 0 ≤ cum s (N/p) - cum s (N/p^2) := by
      refine sub_nonneg.mpr (cum_mono hs' ?_)
      simpa [Nat.div_div_eq_div_mul,pow_two] using Nat.div_le_self (N/p) p
    rw [update s hs' p hp hps N, sum_insert hps, sum_insert hps, exp_add]
    constructor
    · linarith [mul_nonneg hca hdiff]
    · have hh := harmonic_range (N/p) p hp.pos
      rw [Nat.div_div_eq_div_mul, ← pow_two] at hh
      let E := exp (∑ q ∈ s, c q) * (∑ q ∈ s, c q * (1+log q))
      have hD : cum s (N/p) - cum s (N/p^2) ≤ E + (1+log p) := by dsimp [E]; linarith [h1.2,h2.1]
      have hsn : 0 ≤ ∑ q ∈ s, c q := sum_nonneg fun q hq ↦ c_nonneg (hs' _ hq)
      have hsn' : 0 ≤ ∑ q ∈ s, c q*(1+log q) := sum_nonneg fun q hq ↦ mul_nonneg (c_nonneg (hs' _ hq)) (by linarith [log_natCast_nonneg q])
      have hlog := log_natCast_nonneg p
      have hE : 0 ≤ E := mul_nonneg (exp_pos _).le hsn'
      have hA := mul_le_mul_of_nonneg_right (add_one_le_exp (c p)) hE
      have hb1 : (1:ℝ) ≤ exp (c p) * exp (∑ q ∈ s,c q) := by
        rw [← exp_add]; exact one_le_exp_iff.2 (by positivity)
      have hQ := mul_le_mul_of_nonneg_right hb1 (show 0 ≤ c p * (1+log p) by positivity)
      have hsum := mul_le_mul_of_nonneg_left hD hca
      change 0 ≤ _ ∧ cum s N - harmonic N ≤ E at h0
      dsimp [E] at *
      nlinarith [h0.2]

private theorem c_log_bound {p : ℕ} (hp : p.Prime) :
    c p * (1+log p) ≤ 6 * (p:ℝ)^(-(3/2 : ℝ)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hp' : (p:ℝ)-1 > 0 := by linarith
  have hs : 1 ≤ √(p:ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hl : log p ≤ 2*√(p:ℝ) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
    rw [log_sqrt h0.le] at h
    linarith
  have he : (p:ℝ)^(3/2:ℝ) = p * √(p:ℝ) := by
    rw [sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by ring, rpow_add h0, rpow_one]
  rw [rpow_neg h0.le, he, c]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg (p:ℝ)), sq_sqrt h0.le]

private def K0 : ℝ := ∑' n : ℕ, 6 * (n:ℝ)^(-(3/2:ℝ))
private theorem K0_nonneg : 0 ≤ K0 := by unfold K0; positivity
private theorem sum_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, c p * (1+log p)) ≤ K0 := by
  have h := (summable_nat_rpow.2 (by norm_num : -(3/2:ℝ) < -1)).mul_left 6
  exact (sum_le_sum (fun p hp ↦ c_log_bound (hs p hp))).trans (h.sum_le_tsum _ (fun n _ ↦ by positivity))

/-- The squarefree reciprocal-totient density for the ordinary one-dimensional sieve. -/
def mass (d : ℕ) : ℝ := if Squarefree d then (d.totient:ℝ)⁻¹ else 0

private theorem coeff_primes {N n : ℕ} (hn0 : n ≠ 0) (hnN : n ≤ N) :
    coeff N.primesLE n = mass n := by
  have hP : n.primeFactors ⊆ N.primesLE := fun p hp ↦
    Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)).trans hnN,
      Nat.prime_of_mem_primeFactors hp⟩
  by_cases h : Squarefree n
  · simp only [mass,h,if_true]
    have he : (n.totient:ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
      have hq := congrArg (fun r : ℚ ↦ (r:ℝ)) (Nat.totient_eq_mul_prod_factors n)
      push_cast at hq
      exact hq
    rw [he, mul_inv_rev, ← prod_inv_distrib, mul_comm, coeff]
    congr 1
    have he' := prod_subset_one_on_sdiff (f := fun p : ℕ ↦ (1-(p:ℝ)⁻¹)⁻¹) (g := fun p : ℕ ↦ fac p n) hP
    apply Eq.symm
    apply he'
    · intro p hp
      obtain ⟨hpN,hpn⟩ := mem_sdiff.1 hp
      have hprime := (Nat.mem_primesLE.1 hpN).2
      have hndvd : ¬ p ∣ n := fun hd ↦ hpn (hprime.mem_primeFactors hd hn0)
      have hnsq : ¬ p^2 ∣ n := fun (hd : p^2 ∣ n) ↦ hndvd ((dvd_pow_self _ (by decide : 2≠0)).trans hd)
      simp [fac,hnsq,hndvd]
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hnotsq : ¬ p^2 ∣ n := by simpa [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp h) p hprime
      have h0 : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
      simp [fac,hnotsq,Nat.dvd_of_mem_primeFactors hp]
      field_simp
  · simp only [mass,h,if_false,coeff]
    obtain ⟨p,hp,hp2⟩ := by simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, Classical.not_imp, not_not] using h
    have hpd : p ∣ n := (dvd_mul_right p p).trans hp2
    have hfac : fac p n = 0 := by simp [fac,pow_two,hp2]
    rw [prod_eq_zero (hP (hp.mem_primeFactors hpd hn0)) hfac, mul_zero]

/-- Bounded-error approximation, with a constant independent of the cutoff. -/
theorem mass_sum_harmonic : ∃ C > (0:ℝ), ∀ N : ℕ,
    (harmonic N:ℝ) ≤ ∑ d ∈ Icc 1 N, mass d ∧ (∑ d ∈ Icc 1 N, mass d) ≤ harmonic N + C := by
  refine ⟨exp K0*K0+1, by have := K0_nonneg; positivity, fun N ↦ ?_⟩
  let s := N.primesLE
  have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have heq : cum s N = ∑ d ∈ Icc 1 N, mass d := sum_congr rfl (fun d hd ↦ coeff_primes (by have := (mem_Icc.1 hd).1; omega) (mem_Icc.1 hd).2)
  have h := est s hs N
  rw [heq] at h
  have hsum := sum_bound s hs
  have hc : ∑ p ∈ s, c p ≤ K0 := by
    refine le_trans (sum_le_sum (s:=s) fun p hp ↦ ?_) hsum
    nlinarith [mul_nonneg (c_nonneg (hs _ hp)) (log_natCast_nonneg p)]
  have h1 : 0 ≤ ∑ p ∈ s, c p*(1+log p) := sum_nonneg fun p hp ↦ mul_nonneg (c_nonneg (hs _ hp)) (by linarith [log_natCast_nonneg p])
  have hb := mul_le_mul (exp_le_exp.2 hc) hsum h1 (exp_pos K0).le
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem mass_sum_log : ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N →
    |(∑ d ∈ Icc 1 N, mass d) - log N| ≤ C := by
  obtain ⟨C,hC,h⟩ := mass_sum_harmonic
  refine ⟨C+1, by linarith, fun N hN ↦ ?_⟩
  have hL : log N ≤ harmonic N := by simpa using log_le_harmonic_floor (N:ℝ) (Nat.cast_nonneg _)
  exact abs_le.2 ⟨by linarith [(h N).1], by linarith [(h N).2,harmonic_le_one_add_log N]⟩
#print axioms mass_sum_log
end
end Erdos970.Harmonic23
