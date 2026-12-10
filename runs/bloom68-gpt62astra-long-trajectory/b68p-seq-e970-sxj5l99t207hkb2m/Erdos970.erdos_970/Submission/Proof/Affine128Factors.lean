import Mathlib

/-! # Factoring the nonzero magnitude and stopping before a large smooth part -/
namespace Erdos970.Research.Affine128
open Finset Real
noncomputable section

def smallPart (E : Finset ℕ) (v : ℕ) := (v.primeFactorsList.filter (·∈E)).prod
def roughPart (E : Finset ℕ) (v : ℕ) := (v.primeFactorsList.filter (·∉E)).prod

theorem split_parts (E : Finset ℕ) {v : ℕ} (hv : v≠0) : smallPart E v * roughPart E v = v := by
  simpa [smallPart,roughPart,Nat.prod_primeFactorsList hv] using List.prod_map_filter_mul_prod_map_filter_not (fun q => q∈E) id v.primeFactorsList

theorem small_support (E : Finset ℕ) (v : ℕ) : smallPart E v ∈ Nat.factoredNumbers E := Nat.prod_mem_factoredNumbers ..

theorem rough_free {q v : ℕ} (pr : q.Prime) {E : Finset ℕ} (hd : q∣roughPart E v) : q∉E := by
  have h := mem_list_primes_of_dvd_prod pr.prime (fun x hx => (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)).prime) hd
  simpa using (List.mem_filter.mp h).2

/-- Literal prime or ordered pair of primes, including the diagonal. -/
theorem prime_or_semiprime {u : ℕ} {z : ℝ} (hu : 1<u) (zp : 0<z) (size : (u:ℝ)<z^3)
    (rough : ∀ q : ℕ, q.Prime → q∣u → z<(q:ℝ)) :
    u.Prime ∨ ∃ t s : ℕ, Nat.Prime t ∧ Nat.Prime s ∧ z < (t : ℝ) ∧ t ≤ s ∧ u = t * s := by
  by_cases hp : u.Prime; · exact Or.inl hp
  let t := u.minFac; let s := u/t
  have ht : t.Prime := Nat.minFac_prime hu.ne'
  have du : t*s=u := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have ts : t ≤ s := Nat.minFac_le_div (by omega) hp
  have s1 := ht.one_lt.trans_le ts
  have zt := rough t ht (Nat.minFac_dvd _)
  refine Or.inr ⟨t,s,ht,?_,zt,ts,du.symm⟩
  by_contra hn
  have q := s.minFac_prime s1.ne'
  have zq := rough _ q ((Nat.minFac_dvd s).trans (du ▸ dvd_mul_left ..))
  have ss : (s.minFac:ℝ)^2 ≤ s := by exact_mod_cast Nat.minFac_sq_le_self (by omega) hn
  have zz := (pow_le_pow_left₀ zp.le zq.le 2).trans ss
  have bill := mul_le_mul zt.le zz (sq_nonneg _) (Nat.cast_nonneg t)
  rw [← Nat.cast_mul,du] at bill; linarith

private theorem stop_list (l : List ℕ) {U Y : ℝ} (hU : 1≤U) (hY : 1≤Y)
    (pos : ∀ p∈l,0<p) (cap : ∀ p∈l,(p:ℝ)≤Y) (big : U<(l.prod:ℝ)) :
    ∃ d : ℕ, d∣l.prod ∧ U/Y < (d:ℝ) ∧ (d:ℝ)≤U := by
  induction l with
  | nil => simp at big; linarith
  | cons p l ih =>
    have pp := pos p (by simp); have py := cap p (by simp)
    have he : (l.prod:ℝ)≥0 := l.prod.cast_nonneg
    by_cases large : U < (l.prod:ℝ)
    · obtain ⟨d,hd,lo,hi⟩ := ih (fun q h => pos q (List.mem_cons_of_mem _ h)) (fun q h => cap q (List.mem_cons_of_mem _ h)) large
      exact ⟨d,hd.trans (dvd_mul_left ..),lo,hi⟩
    · refine ⟨l.prod,dvd_mul_left ..,(div_lt_iff₀ (zero_lt_one.trans_le hY)).mpr ?_,le_of_not_gt large⟩
      simp only [List.prod_cons,Nat.cast_mul] at big
      exact big.trans_le ((mul_le_mul_of_nonneg_right py he).trans_eq (mul_comm ..))

/-- There is no `+1` charge for every possible *large* head part. Only test
smooth divisors up to U in the interval `(U/Y,U]`. -/
theorem stop_divisor {m : ℕ} {E : Finset ℕ} (supp : m∈Nat.factoredNumbers E) {U Y : ℝ}
    (hU : 1≤U) (hY : 1≤Y) (bound : ∀ q∈E,(q:ℝ)≤Y) (big : U<(m:ℝ)) :
    ∃ d : ℕ, d∣m ∧ d∈Nat.factoredNumbers E ∧ U/Y < (d:ℝ) ∧ (d:ℝ)≤U := by
  have he := Nat.prod_primeFactorsList supp.1
  obtain ⟨d,hd,lo,hi⟩ := stop_list m.primeFactorsList hU hY (fun _ h => Nat.pos_of_mem_primeFactorsList h)
    (fun q h => bound q (supp.2 q h)) (by rwa [he])
  rw [he] at hd; exact ⟨d,hd,Nat.mem_factoredNumbers_of_dvd supp hd,lo,hi⟩

end
end Erdos970.Research.Affine128
