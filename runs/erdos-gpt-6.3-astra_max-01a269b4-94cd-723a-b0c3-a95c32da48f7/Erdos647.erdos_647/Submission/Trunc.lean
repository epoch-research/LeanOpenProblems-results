import FormalConjecturesUtil

/-! # A truncated-product sieve on an arbitrary interval

Use a finite collection of primes `p > 2*K`, and at each such prime put
weight `1/2` on hits of the labels `1, …, 2*K`. The full product of the
complementary weights is small on average even on many intervals shorter
than the product of the primes. -/

namespace Erdos647.Interval
open Finset
noncomputable section

variable {P : Finset ℕ} {K a H p Z r : ℕ}

def hit (K n p : ℕ) : ℝ := if n % p ∈ Icc 1 (2*K) then 1/2 else 0

lemma hit_mem (K n p : ℕ) : hit K n p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  split <;> norm_num

private lemma group (N p : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (N*p), f j) = ∑ b ∈ range p, ∑ i ∈ range N, f (N*b+i) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private lemma cycle (a N : ℕ) (hp : 2*K < p) (hc : p.Coprime N) :
    (∑ j ∈ range p, hit K (a+N*j) p) = K := by
  let f := fun j ↦ (a+N*j)%p
  have inj : Set.InjOn f ↑(range p) := by
    intro i hi j hj he
    have h : a+N*i ≡ a+N*j [MOD p] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' a h)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have heq : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ ↦ mem_range.mpr (Nat.mod_lt _ (by omega))
    rw [card_image_of_injOn inj]
  let g := fun t ↦ if t ∈ Icc 1 (2*K) then (1/2 : ℝ) else 0
  change ∑ j ∈ range p, g (f j) = _
  rw [← sum_image inj, heq]
  have hfilter : (range p).filter (· ∈ Icc 1 (2*K)) = Icc 1 (2*K) := by
    ext t
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  unfold g
  rw [← sum_filter, hfilter, sum_const, Nat.card_Icc]
  simp
  ring

private def period (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

private lemma period_pos (h : ∀ p ∈ P, Nat.Prime p) : 0 < period P :=
  prod_pos fun p hp ↦ (h p hp).pos

private lemma term_period (a b : ℕ) :
    (∏ p ∈ P, hit K (a+period P*b) p) = ∏ p ∈ P, hit K a p := by
  refine prod_congr rfl fun p hp ↦ ?_
  have hd : p ∣ period P := dvd_prod_of_mem id hp
  have hm : a+period P*b ≡ a [MOD p] := by
    simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd b)).add_left a
  unfold hit
  rw [show (a+period P*b)%p = a%p from hm]

private lemma full_period (h : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p) (a : ℕ) :
    (∑ i ∈ range (period P), ∏ p ∈ P, hit K (a+i) p) =
      period P * ∏ p ∈ P, ((K : ℝ) / p) := by
  induction P using Finset.induction_on with
  | empty => simp [period]
  | @insert p P hp ih =>
    obtain ⟨h₁,h₂⟩ := h p (mem_insert_self _ _)
    have hP := fun q (hq : q ∈ P) ↦ h q (mem_insert_of_mem hq)
    have hc : p.Coprime (period P) := by
      apply h₁.coprime_iff_not_dvd.mpr
      intro hd
      have hpp : (period P).primeFactors = P := Nat.primeFactors_prod fun q hq ↦ (hP q hq).1
      apply hp
      rw [← hpp]
      exact Nat.mem_primeFactors.mpr ⟨h₁,hd,(period_pos (fun q hq ↦ (hP q hq).1)).ne'⟩
    have he : period (insert p P) = period P*p := by
      rw [period, prod_insert hp, mul_comm]; rfl
    rw [he, group, sum_comm, prod_insert hp]
    have hi (i b : ℕ) : (∏ q ∈ insert p P, hit K (a+(period P*b+i)) q) =
        hit K (a+i+period P*b) p * ∏ q ∈ P, hit K (a+i) q := by
      rw [Nat.add_comm (period P*b), ← Nat.add_assoc, prod_insert hp, term_period]
    simp_rw [hi, ← sum_mul, fun i ↦ cycle (a+i) (period P) h₂ hc]
    rw [← mul_sum, ih hP, Nat.cast_mul]
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast h₁.ne_zero
    field_simp

private lemma interval_term (h : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p) (a H : ℕ) :
    |(∑ i ∈ range H, ∏ p ∈ P, hit K (a+i) p) -
      H * ∏ p ∈ P, ((K : ℝ) / p)| ≤ period P := by
  let Q := period P
  let v := ∏ p ∈ P, ((K : ℝ) / p)
  have hQ : 0 < Q := period_pos fun p hp ↦ (h p hp).1
  have hv : 0 ≤ v := prod_nonneg fun p _ ↦ by positivity
  have hv' : v ≤ 1 := prod_le_one (fun p _ ↦ by positivity) fun p hp ↦ by
    have hlt := (h p hp).2
    exact (div_le_one (by exact_mod_cast (h p hp).1.pos : (0:ℝ)<p)).mpr (by exact_mod_cast (show K ≤ p by omega))
  let u := fun i ↦ ∏ p ∈ P, hit K (a+i) p
  have full (b : ℕ) : (∑ i ∈ range Q, u (Q*b+i)) = Q*v := by
    simpa [u, v, Q, Nat.add_assoc] using full_period h (a+Q*b)
  have he (b r : ℕ) : |(∑ i ∈ range (Q*b+r), u i) - ↑(Q*b+r) * v| ≤ r := by
    rw [sum_range_add, group]
    simp_rw [full]
    have h₀ : 0 ≤ ∑ i ∈ range r, u (Q*b+i) := sum_nonneg fun i _ ↦
      prod_nonneg fun p _ ↦ (hit_mem _ _ _).1
    have h₁ : (∑ i ∈ range r, u (Q*b+i)) ≤ (r:ℝ) := by
      simpa using (sum_le_sum (s := range r) (g := fun _ ↦ (1:ℝ)) fun i _ ↦
        (show u (Q*b+i) ≤ 1 from prod_le_one (fun p _ ↦ (hit_mem _ _ _).1)
          (fun p _ ↦ (hit_mem _ _ _).2)))
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hv
    have h₃ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) hv'
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
    apply abs_le.mpr
    constructor <;> linarith
  have ht := he (H/Q) (H%Q)
  rw [Nat.div_add_mod] at ht
  exact ht.trans (by exact_mod_cast (Nat.mod_lt H hQ).le)

/-- Alternating elementary symmetric functions through degree `r`. -/
private def trunc (P : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, if S.card ≤ r then (∏ p ∈ S, -f p) else 0

private lemma trunc_succ (hp : p ∉ P) (r : ℕ) (f : ℕ → ℝ) :
    trunc (insert p P) (r+1) f = trunc P (r+1) f - f p * trunc P r f := by
  rw [trunc, sum_powerset_insert hp, trunc, trunc, sub_eq_add_neg, ← neg_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun S hS ↦ ?_
  have h : p ∉ S := fun h' ↦ hp (mem_powerset.mp hS h')
  rw [card_insert_of_notMem h, prod_insert h]
  simp

private lemma trunc_prod (r : ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, f p ∈ Set.Icc (0:ℝ) 1) :
    (Even r → (∏ p ∈ P, (1 - f p)) ≤ trunc P r f) ∧
    (¬Even r → trunc P r f ≤ ∏ p ∈ P, (1 - f p)) := by
  induction P using Finset.induction_on generalizing r with
  | empty => simp [trunc]
  | @insert p P hp ih =>
    have hf' := fun q (hq : q ∈ P) ↦ hf q (mem_insert_of_mem hq)
    have hfp := (hf p (mem_insert_self _ _)).1
    cases r with
    | zero =>
      have hz : trunc (insert p P) 0 f = 1 := by
        simp [trunc]
      rw [hz]
      refine ⟨fun _ ↦ prod_le_one (fun i hi ↦ sub_nonneg.mpr (hf i hi).2)
        (fun i hi ↦ sub_le_self _ (hf i hi).1), fun h ↦ (h (by simp)).elim⟩
    | succ r =>
      rw [prod_insert hp, trunc_succ hp, sub_mul, one_mul, Nat.even_add_one]
      constructor
      · intro hr
        exact sub_le_sub ((ih (r+1) hf').1 (Nat.even_add_one.mpr hr))
          (mul_le_mul_of_nonneg_left ((ih r hf').2 hr) hfp)
      · intro hr
        exact sub_le_sub ((ih (r+1) hf').2 (mt Nat.even_add_one.mp hr))
          (mul_le_mul_of_nonneg_left ((ih r hf').1 (not_not.mp hr)) hfp)

private lemma trunc_main (P : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) :
    trunc P r f ≤ (∏ p ∈ P, (1 - f p)) + (∏ p ∈ P, (1 + 2*f p)) / 2^r := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  simp_rw [trunc, sub_eq_add_neg (1:ℝ), prod_one_add, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun S hS ↦ ?_
  have h₀ : 0 ≤ ∏ p ∈ S, f p := prod_nonneg fun p hp ↦ hf p (mem_powerset.mp hS hp)
  rw [prod_mul_distrib, prod_const, prod_neg]
  split
  · rw [sub_self, zero_mul]
    positivity
  · rename_i hr
    rw [zero_sub, neg_mul]
    apply (neg_le_abs _).trans
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg h₀, abs_of_pos (by positivity : (0:ℝ)<2^r), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) h₀

private lemma trunc_interval (h : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p ∧ p ≤ Z)
    (hZ : 1 ≤ Z) (r a H : ℕ) :
    (∑ i ∈ range H, trunc P r (hit K (a+i))) ≤
      H * trunc P r (fun p ↦ (K:ℝ) / p) + (Z:ℝ)^(2*r) := by
  let T := P.powerset.filter (·.card ≤ r)
  have sub (S : Finset ℕ) (hS : S ∈ T) : S ⊆ P := mem_powerset.mp (mem_filter.mp hS).1
  have hpri (S : Finset ℕ) (hS : S ∈ T) := fun p (hp : p ∈ S) ↦ (h p (sub S hS hp)).1
  have hq (S : Finset ℕ) (hS : S ∈ T) : period S ≤ Z^r := calc
    _ ≤ ∏ _p ∈ S, Z := prod_le_prod' fun p hp ↦ (h p (sub S hS hp)).2.2
    _ = Z^S.card := prod_const Z
    _ ≤ Z^r := Nat.pow_le_pow_right hZ (mem_filter.mp hS).2
  have hT : T.card ≤ Z^r := by
    have hc : T.card ≤ (Icc 1 (Z^r)).card := by
      apply card_le_card_of_injOn period
      · exact fun S hS ↦ mem_Icc.mpr ⟨period_pos (hpri S hS), hq S hS⟩
      intro S hS S' hS' he
      rw [← Nat.primeFactors_prod (hpri S hS), ← Nat.primeFactors_prod (hpri S' hS')]
      exact congrArg Nat.primeFactors he
    simpa using hc
  have hx (S : Finset ℕ) (hS : S ∈ T) :
      (∑ i ∈ range H, ∏ p ∈ S, -hit K (a+i) p) -
        H * (∏ p ∈ S, -((K:ℝ)/p)) ≤ (Z:ℝ)^r := by
    have hv := interval_term (P := S) (K := K) (fun p hp ↦
      ⟨hpri S hS p hp, (h p (sub S hS hp)).2.1⟩) a H
    simp_rw [prod_neg, ← mul_sum]
    rw [mul_left_comm (H:ℝ), ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hv.trans (by exact_mod_cast hq S hS)
  have htot := sum_le_sum hx
  rw [sum_sub_distrib, ← mul_sum, sum_comm, sum_const, nsmul_eq_mul] at htot
  rw [← sub_le_iff_le_add']
  simp_rw [trunc, ← sum_filter]
  apply htot.trans
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)

theorem weight_sum (h : ∀ p ∈ P, Nat.Prime p ∧ 2*K < p ∧ p ≤ Z)
    (hZ : 1 ≤ Z) (hr : Even r) (a H : ℕ) :
    (∑ i ∈ range H, ∏ p ∈ P, (1 - hit K (a+i) p)) ≤
    H * ((∏ p ∈ P, (1 - (K:ℝ)/p)) + (∏ p ∈ P, (1 + 2*((K:ℝ)/p))) / 2^r) + (Z:ℝ)^(2*r) := by
  refine (sum_le_sum fun i _ ↦ (trunc_prod (P := P) r (hit K (a+i))
    (fun p _ ↦ hit_mem K (a+i) p)).1 hr).trans ((trunc_interval h hZ r a H).trans ?_)
  gcongr
  exact trunc_main P r (fun p ↦ (K:ℝ) / p) (fun p _ ↦ by positivity)

end
end Erdos647.Interval
