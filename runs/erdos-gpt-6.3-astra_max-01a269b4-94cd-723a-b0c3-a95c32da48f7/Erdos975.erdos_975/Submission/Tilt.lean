import Submission.PrimeRoots
import Submission.LogPrimeBound
import Submission.DivisorSums

/-!
# Exponential tilts of the small-divisor sum

For a parameter `s ∈ [0,1/2]` and a fixed `A`, weight the `d`th summand of the
root sum by `d^s` if `s log p ≤ A` for every prime divisor `p` of `d`, and by
zero otherwise. The sum increases by at most a constant factor independent
of `s`. We insert the primes one at a time, using a bound for the total change
at the powers of each prime.
-/

noncomputable section
open Finset Polynomial Real

namespace Erdos975

def tilt (s A : ℝ) (d : ℕ) : ℝ :=
  if ∀ p ∈ d.primeFactors, s * log p ≤ A then exp (s * log d) else 0

lemma tilt_nonneg (s A : ℝ) (d : ℕ) : 0 ≤ tilt s A d := by
  unfold tilt
  split <;> positivity

private def weighted (f : ℤ[X]) (s : ℝ) (P : Finset ℕ) (d : ℕ) : ℝ :=
  exp (∑ q ∈ P, (d.factorization q : ℝ) * (s * log q)) * ((rho f d : ℝ) / d)

private def inc (f : ℤ[X]) (x : ℝ) (p k : ℕ) : ℝ :=
  (exp (k * x) - 1) * ((rho f (p ^ k) : ℝ) / (p : ℝ) ^ k)

private lemma weighted_nonneg (f : ℤ[X]) (s : ℝ) (P : Finset ℕ) (d : ℕ) :
    0 ≤ weighted f s P d := by
  unfold weighted; positivity

private lemma inc_nonneg (f : ℤ[X]) {x : ℝ} (hx : 0 ≤ x) (p k : ℕ) :
    0 ≤ inc f x p k :=
  mul_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) (by positivity)

variable {f : ℤ[X]} {A s x : ℝ} {p D : ℕ} {P : Finset ℕ}

private def G (k : ℕ) : ℝ := k * (3/4 : ℝ) ^ k

private lemma G_summable : Summable G := by
  unfold G
  simpa only [pow_one] using
    summable_pow_mul_geometric_of_norm_lt_one 1 (r := (3/4 : ℝ)) (by norm_num)

private lemma G_nonneg (k : ℕ) : 0 ≤ G k := by unfold G; positivity

private lemma inc_bound (hp : p.Prime) (hD : ∀ k : ℕ, rho f (p ^ k) ≤ D)
    (hx : 0 ≤ x) (hx' : 2 * x ≤ log p) (hxA : x ≤ A) (k : ℕ) :
    inc f x p k ≤ G k * (4 / 3 * D * exp A * (x / p)) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have he : exp x / p ≤ 3 / 4 := by
    have he : exp x * exp x ≤ (p : ℝ) := by
      rw [← exp_add, ← two_mul]
      exact (exp_le_exp.mpr hx').trans (exp_log hp0).le
    rw [div_le_iff₀ hp0]
    nlinarith [exp_pos x]
  have he' : exp (k * x) - 1 ≤ k * x * exp (k * x) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(k * x))) (exp_nonneg (k * x))
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  calc
    _ ≤ k * x * exp (k * x) * (D / (p : ℝ) ^ k) := by
      apply mul_le_mul he' _ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hD k)) (by positivity)
    _ = (k : ℝ) * (exp x / p) ^ k * D * x := by
      rw [exp_nat_mul, div_pow]; ring
    _ ≤ G k * (4 / 3 * D * exp A * (x / p)) := by
      cases k with
      | zero => simp [G]
      | succ k =>
        rw [pow_succ]
        calc
          _ ≤ (↑(k + 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) ^ k * (exp A / p)) * D * x := by
            gcongr
          _ = _ := by unfold G; rw [pow_succ]; ring

private def K (A : ℝ) (D : ℕ) := (∑' k, G k) * (4 / 3 * D * exp A)

private lemma K_nonneg (A : ℝ) (D : ℕ) : 0 ≤ K A D :=
  mul_nonneg (tsum_nonneg G_nonneg) (by positivity)

private lemma inc_sum_bound (hp : p.Prime) (hD : ∀ k : ℕ, rho f (p ^ k) ≤ D)
    (hx : 0 ≤ x) (hx' : 2 * x ≤ log p) (hxA : x ≤ A) (J : Finset ℕ) :
    ∑ k ∈ J, inc f x p k ≤ K A D * (x / p) := by
  rw [K, mul_assoc]
  refine le_trans (sum_le_sum (fun k _ => inc_bound hp hD hx hx' hxA k)) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (G_summable.sum_le_tsum J (fun k _ => G_nonneg k))
    (by positivity)

private lemma insert_diff (hp : p.Prime) (hp' : p ∉ P) (s : ℝ) {d : ℕ} (hd : d ≠ 0) :
    weighted f s (insert p P) d - weighted f s P d =
      inc f (s * log p) p (d.factorization p) * weighted f s P (ordCompl[p] d) := by
  have he : ((rho f d : ℝ) / d) =
      ((rho f (ordProj[p] d) : ℝ) / (p : ℝ) ^ d.factorization p) *
        ((rho f (ordCompl[p] d) : ℝ) / (ordCompl[p] d : ℕ)) := by
    have hm := (rhoFun_isMultiplicative f).2 ((Nat.coprime_ordCompl hp hd).pow_left
      (d.factorization p))
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hm
    simp only [rhoFun_apply] at hm
    rw [div_mul_div_comm, ← Nat.cast_pow, ← Nat.cast_mul (ordProj[p] d) (ordCompl[p] d),
      Nat.ordProj_mul_ordCompl_eq_self, hm]
  unfold weighted inc
  rw [sum_insert hp', exp_add, he, Nat.factorization_ordCompl]
  have hsum : ∑ q ∈ P, (((d.factorization.erase p) q : ℝ) * (s * log q)) =
      ∑ q ∈ P, ((d.factorization q : ℝ) * (s * log q)) := by
    refine sum_congr rfl fun q hq => ?_
    rw [Finsupp.erase_ne (show q ≠ p by rintro rfl; contradiction)]
  rw [hsum]
  ring

private lemma insert_bound (hp : p.Prime) (hp' : p ∉ P) (hD : ∀ k : ℕ, rho f (p ^ k) ≤ D)
    (hs : 0 ≤ s) (hs' : 2 * s ≤ 1) (hxA : s * log p ≤ A) (N : ℕ) :
    ∑ d ∈ Icc 1 N, weighted f s (insert p P) d ≤
      exp (K A D * (s * log p / p)) * ∑ d ∈ Icc 1 N, weighted f s P d := by
  let S := Icc 1 N
  let g (d : ℕ) := (d.factorization p, ordCompl[p] d)
  let J := S.image (fun d => d.factorization p)
  let F (i : ℕ × ℕ) := inc f (s * log p) p i.1 * weighted f s P i.2
  have hx := mul_nonneg hs hp.log_pos.le
  have hx' : 2 * (s * log p) ≤ log p := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hp.log_pos.le hs'
  have h₁ : Set.InjOn g ↑S := by
    intro d _ e _ h
    simpa only [g, Nat.ordProj_mul_ordCompl_eq_self] using
      congrArg (fun i : ℕ × ℕ => p ^ i.1 * i.2) h
  have h₂ : S.image g ⊆ J ×ˢ S := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    exact mem_product.mpr ⟨mem_image_of_mem _ hd, mem_Icc.mpr
      ⟨Nat.ordCompl_pos p (Nat.one_le_iff_ne_zero.mp h₁), (Nat.ordCompl_le d p).trans h₂⟩⟩
  have h₀ : 0 ≤ ∑ d ∈ S, weighted f s P d := sum_nonneg (fun _ _ => weighted_nonneg ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h₀)
  rw [add_mul, one_mul, ← sub_le_iff_le_add, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ S.image g, F i := by
      rw [sum_image h₁]
      exact sum_congr rfl fun d hd => insert_diff hp hp' s
        (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1)
    _ ≤ ∑ i ∈ J ×ˢ S, F i := sum_le_sum_of_subset_of_nonneg h₂
      (fun _ _ _ => mul_nonneg (inc_nonneg f hx _ _) (weighted_nonneg ..))
    _ ≤ _ := by
      rw [sum_product]
      simp only [F, ← mul_sum, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (inc_sum_bound hp hD hx hx' hxA J) h₀

private lemma weighted_bound (hD : ∀ p : ℕ, p.Prime → ∀ k : ℕ, rho f (p ^ k) ≤ D)
    (hs : 0 ≤ s) (hs' : 2 * s ≤ 1) (hP : ∀ p ∈ P, p.Prime ∧ s * log p ≤ A) (N : ℕ) :
    ∑ d ∈ Icc 1 N, weighted f s P d ≤
      exp (K A D * ∑ p ∈ P, s * log p / p) * logRoots f N := by
  induction P using Finset.induction_on with
  | empty => simp [weighted, logRoots]
  | @insert p P hp ih =>
    obtain ⟨hp₁,hp₂⟩ := hP p (mem_insert_self ..)
    refine (insert_bound hp₁ hp (hD p hp₁) hs hs' hp₂ N).trans ?_
    rw [sum_insert hp, mul_add, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih fun q hq => hP q (mem_insert_of_mem hq)) (exp_nonneg _)

theorem tilt_bound (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → 2 * s ≤ 1 → ∀ N : ℕ,
      ∑ d ∈ Icc 1 N, tilt s A d * ((rho f d : ℝ) / d) ≤ C * logRoots f N := by
  obtain ⟨D, hD⟩ := rho_prime_pow_bound f hd hi
  refine ⟨exp (K A D * (2 * A)), exp_pos _, fun s hs hs' N => ?_⟩
  let P := N.primesLE.filter (fun p : ℕ => s * log p ≤ A)
  have hP : ∀ p ∈ P, p.Prime ∧ s * log p ≤ A := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp h₁).2,h₂⟩
  refine le_trans ?_ <| (weighted_bound hD hs hs' hP N).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_prime_sum_bound hs hA P hP) (K_nonneg ..))) (by unfold logRoots; positivity))
  refine sum_le_sum fun d hd => ?_
  unfold tilt
  split_ifs with h
  · have hsub : d.primeFactors ⊆ P := fun q hq => mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hq).trans (mem_Icc.mp hd).2,
        Nat.prime_of_mem_primeFactors hq⟩, h q hq⟩
    apply le_of_eq
    unfold weighted
    rw [log_nat_eq_sum_factorization d, Finsupp.sum, Nat.support_factorization, mul_sum]
    congr 2
    apply (sum_congr rfl (g := fun q => (d.factorization q : ℝ) * (s * log q))
      (fun q _ => mul_left_comm s _ _)).trans
    apply sum_subset hsub
    intro q _ hq
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hq
    simp [hq]
  · rw [zero_mul]; exact weighted_nonneg ..

end Erdos975
