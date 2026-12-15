import Submission.SelDef

/-!
We start with the harmonic sum, and change its Euler factors one prime at a time.
At a prime `p` the correction is the convolution with the function supported at
`1,p,p²` with values `1, 1/(p(p-1)), -1/(p(p-1))`. Thus the correction to a
partial sum is nonnegative, and the logarithmic main term incurs only a summable
error. All Euler-factor manipulations below are finite.
-/

set_option autoImplicit false

noncomputable section
namespace E970
open Real Finset Filter

namespace MassAux

/-- Change variables in a sum over multiples. -/
lemma sum_seg_dvd (x : ℝ) {a : ℕ} (ha : 0 < a) (f : ℕ → ℝ) :
    ∑ n ∈ seg x with a ∣ n, f n = ∑ m ∈ seg (x / a), f (a*m) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have h (m : ℕ) : a*m ∈ seg x ↔ m ∈ seg (x/a) := by
    simp only [mem_seg, mul_pos_iff_of_pos_left ha, le_div_iff₀ ha', Nat.cast_mul]
    rw [mul_comm (m:ℝ)]
  symm
  refine sum_bij (fun m _ ↦ a*m) (fun m hm ↦ mem_filter.mpr ⟨(h m).mpr hm, dvd_mul_right a m⟩)
    (fun _ _ _ _ he ↦ Nat.mul_left_cancel ha he) ?_ (fun _ _ ↦ rfl)
  intro n hn
  obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
  exact ⟨m, (h m).mp hn, rfl⟩

private def factor (p n : ℕ) : ℝ :=
  if p*p ∣ n then 0 else if p ∣ n then (p:ℝ) / (p-1) else 1

private def wt (P : Finset ℕ) (n : ℕ) : ℝ := (∏ p ∈ P, factor p n) / n

private def F (P : Finset ℕ) (x : ℝ) : ℝ := ∑ n ∈ seg x, wt P n

private lemma wt_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    0 ≤ wt P n := by
  refine div_nonneg (prod_nonneg fun p hp ↦ ?_) (Nat.cast_nonneg _)
  have : 1 < (p:ℝ) := by exact_mod_cast (hP p hp).one_lt
  unfold factor
  split_ifs <;> positivity

private lemma F_mono {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : Monotone (F P) := by
  intro x y hxy
  refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ wt_nonneg hP n
  intro n hn
  exact mem_seg.mpr ⟨(mem_seg.mp hn).1, (mem_seg.mp hn).2.trans hxy⟩

private lemma factor_mul {p q : ℕ} (hpq : p.Coprime q) (n : ℕ) :
    factor p (q*n) = factor p n := by
  have h1 : p ∣ q*n ↔ p ∣ n :=
    ⟨hpq.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h q⟩
  have h2 : p*p ∣ q*n ↔ p*p ∣ n :=
    ⟨(hpq.mul_left hpq).dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h q⟩
  simp only [factor, h1, h2]

private lemma wt_mul {P : Finset ℕ} {p : ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    (hp : p.Prime) (hpP : p ∉ P) (n : ℕ) : wt P (p*n) = wt P n / p := by
  have h : ∏ q ∈ P, factor q (p*n) = ∏ q ∈ P, factor q n := by
    refine prod_congr rfl fun q hq ↦ factor_mul ((Nat.coprime_primes (hP q hq) hp).mpr ?_) n
    exact fun e ↦ hpP (e ▸ hq)
  rw [wt, h, Nat.cast_mul, mul_comm (p:ℝ), wt, div_div]

private lemma wt_insert {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) (n : ℕ) :
    wt (insert p P) n = wt P n + (if p ∣ n then wt P n else 0) / ((p:ℝ)-1) -
      (if p*p ∣ n then wt P n else 0) * p / ((p:ℝ)-1) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have : (p:ℝ)-1 ≠ 0 := by linarith
  rw [show wt (insert p P) n = factor p n * wt P n by
    rw [wt, prod_insert hpP, wt, mul_div_assoc]]
  unfold factor
  by_cases h : p*p ∣ n
  · rw [if_pos h, if_pos ((dvd_mul_right p p).trans h), if_pos h]
    field_simp; ring
  rw [if_neg h, if_neg h]
  split_ifs <;> field_simp <;> ring

/-- The exact local correction to the summatory function. -/
private lemma F_insert {P : Finset ℕ} {p : ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    (hp : p.Prime) (hpP : p ∉ P) (x : ℝ) :
    F (insert p P) x = F P x + (F P (x/p) - F P (x/((p:ℝ)*p))) / ((p:ℝ)*(p-1)) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  unfold F
  simp_rw [wt_insert hp hpP]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_mul,
    ← sum_filter, ← sum_filter, sum_seg_dvd x hp.pos, sum_seg_dvd x (Nat.mul_pos hp.pos hp.pos)]
  simp_rw [mul_assoc p p, wt_mul hP hp hpP, Nat.cast_mul, ← sum_div]
  field_simp; ring

private lemma F_empty (x : ℝ) : F ∅ x = harmonic ⌊x⌋₊ := by
  have h : seg x = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [seg, mem_Ioc, mem_Icc]; omega
  simp only [F, h, wt, prod_empty, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast]

/-- The modified weight, once all relevant primes have been included. -/
private lemma wt_full {n : ℕ} {P : Finset ℕ} (hn : 0 < n)
    (hP : ∀ p ∈ P, Nat.Prime p) (hsub : n.primeFactors ⊆ P) :
    wt P n = if Squarefree n then 1 / (n.totient:ℝ) else 0 := by
  have hprod : (∏ p ∈ P, factor p n) = ∏ p ∈ n.primeFactors, factor p n := by
    symm
    refine prod_subset hsub fun p hp hp' ↦ ?_
    have hd : ¬ p ∣ n := fun h ↦ hp' (Nat.mem_primeFactors.mpr ⟨hP p hp, h, hn.ne'⟩)
    simp only [factor, if_neg hd, if_neg (show ¬ p*p ∣ n from
      fun h ↦ hd ((dvd_mul_right p p).trans h))]
  rw [wt, hprod]
  split_ifs with hsf
  · have hfac : (∏ p ∈ n.primeFactors, factor p n) =
        ∏ p ∈ n.primeFactors, (p:ℝ) / (↑(p-1:ℕ):ℝ) := by
      refine prod_congr rfl fun p hp ↦ ?_
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
      rw [factor, if_neg (Nat.squarefree_iff_prime_squarefree.mp hsf p hpp), if_pos hpd,
        Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    have ht : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
        Nat.div_self hn, one_mul]
    have h0 : (n:ℝ) ≠ 0 := by positivity
    rw [hfac, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsf, ht, div_right_comm, div_self h0]
  · rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, hd⟩ := hsf
    have hm := Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, hn.ne'⟩
    rw [prod_eq_zero hm (by simp [factor, hd]), zero_div]

private lemma F_all (x : ℝ) : F (pr 0 x) x = mass ((seg x).filter Squarefree) := by
  rw [mass, sum_filter]
  refine sum_congr rfl fun n hn ↦ wt_full (mem_seg.mp hn).1
    (fun p hp ↦ (mem_pr.mp hp).1) ?_
  intro p hp
  obtain ⟨hp', hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hle : (p:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (mem_seg.mp hn).1 hpn
  exact mem_pr.mpr ⟨hp', by exact_mod_cast hp'.pos, hle.trans (mem_seg.mp hn).2⟩

-- A summable payment for the extra error from each corrected prime.
private def cost (p : ℕ) : ℝ := 6 / (p:ℝ) ^ (3/2:ℝ)

private lemma cost_summable : Summable cost := by
  have h := (summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)).mul_left 6
  simp only [← mul_div_assoc, mul_one] at h
  exact h

private lemma local_bound {p : ℕ} (hp : p.Prime) :
    (log p + 1) / ((p:ℝ) * (p-1)) ≤ cost p := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hs : 1 ≤ √(p:ℝ) := one_le_sqrt.mpr hp1.le
  have hl : log p + 1 ≤ 3 * √(p:ℝ) := by
    rw [sqrt_eq_rpow] at hs ⊢
    linarith [log_le_rpow_div hp0.le (show (0:ℝ) < 1/2 by norm_num)]
  rw [cost, show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add hp0, rpow_one, ← sqrt_eq_rpow]
  calc
    _ ≤ 3 * √(p:ℝ) / ((p:ℝ) * (p-1)) := by gcongr
    _ ≤ _ := by
      have h1 : 0 < (p:ℝ) - 1 := by linarith
      have h2 : 0 < √(p:ℝ) := by positivity
      field_simp
      nlinarith [sq_sqrt hp0.le]

private lemma F_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∀ x : ℝ, 0 < x → max (log x) 0 ≤ F P x ∧
      F P x ≤ max (log x) 0 + exp (∑ p ∈ P, cost p) := by
  induction P using Finset.induction_on with
  | empty =>
    intro x hx
    rw [F_empty, sum_empty, exp_zero]
    rcases le_or_gt 1 x with hx' | hx'
    · rw [max_eq_left (log_nonneg hx'), add_comm]
      exact ⟨log_le_harmonic_floor x hx.le, harmonic_floor_le_one_add_log x hx'⟩
    · rw [max_eq_right (log_nonpos hx.le hx'.le), Nat.floor_eq_zero.mpr hx', harmonic_zero]
      norm_num
  | @insert p P hpP ih =>
    intro x hx
    have hp := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    specialize ih hP'
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : 0 < (p:ℝ) := by linarith
    have hden : 0 < (p:ℝ) * (p-1) := by positivity
    have hE : 1 ≤ exp (∑ q ∈ P, cost q) :=
      one_le_exp (sum_nonneg fun q _ ↦ by unfold cost; positivity)
    have hlog := log_nonneg hp1.le
    rw [F_insert hP' hp hpP, sum_insert hpP, exp_add]
    constructor
    · -- Positivity of the increment gives the sharp lower bound.
      refine (ih x hx).1.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ?_) hden.le))
      apply F_mono hP'
      exact div_le_div_of_nonneg_left hx.le hp0 (by nlinarith)
    -- The two main terms in the correction differ by at most `log p`.
    have hdiff : max (log (x/p)) 0 ≤ max (log (x/((p:ℝ)*p))) 0 + log p := by
      apply max_le _ (add_nonneg (le_max_right _ _) hlog)
      refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
      rw [log_div hx.ne' hp0.ne', log_div hx.ne' (by positivity), log_mul hp0.ne' hp0.ne']
      linarith
    have hnum : F P (x/p) - F P (x/((p:ℝ)*p)) ≤
        (log p + 1) * exp (∑ q ∈ P, cost q) := by
      linarith [(ih (x/p) (by positivity)).2, (ih (x/((p:ℝ)*p)) (by positivity)).1,
        mul_le_mul_of_nonneg_left hE hlog]
    have hcorr : (F P (x/p) - F P (x/((p:ℝ)*p))) / ((p:ℝ)*(p-1)) ≤
        cost p * exp (∑ q ∈ P, cost q) := by
      refine (div_le_div_of_nonneg_right hnum hden.le).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (local_bound hp) (exp_nonneg _)
    linarith [(ih x hx).2, mul_le_mul_of_nonneg_right (add_one_le_exp (cost p))
      (exp_nonneg (∑ q ∈ P, cost q))]

end MassAux

open MassAux in
/-- The squarefree mass agrees with the harmonic main term up to an absolute constant. -/
theorem mass_interval : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |mass ((seg x).filter Squarefree) - log x| ≤ C := by
  refine ⟨exp (∑' p, cost p), fun x hx ↦ ?_⟩
  have h := F_bounds (pr 0 x) (fun p hp ↦ (mem_pr.mp hp).1) x (by linarith)
  rw [F_all, max_eq_left (log_nonneg hx)] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  refine le_trans (by linarith [h.2] : _ ≤ exp (∑ p ∈ pr 0 x, cost p)) ?_
  exact exp_le_exp.mpr (cost_summable.sum_le_tsum _ fun p _ ↦ by unfold cost; positivity)

end E970
