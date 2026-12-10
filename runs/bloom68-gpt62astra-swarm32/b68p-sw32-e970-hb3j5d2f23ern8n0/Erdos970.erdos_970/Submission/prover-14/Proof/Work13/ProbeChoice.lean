import Submission.Proof.Work26.RationalProbe

/-!
# Choosing the parity correction and the tiny prime set of a rational probe

An integer row label `a` is used for every selected prime, including primes dividing the
denominator. If `v` is odd and the row at `2` is off the center `u/v`, use multiplier `2`;
otherwise use `1`. Neither the multiplier nor the tiny set needs an admissibility assumption
on the input family. Rows are imposed only at the selected off-center primes not dividing
the multiplier. The same set works at either sign of the probe, all its subproducts have
unit progression labels at the *full* modulus `v * d`.
-/

set_option autoImplicit false

namespace Probe13

open Finset Erdos970.RationalProbe

/-- Parity correction for common row label `a` (in offset coordinates take `a = -A`). -/
def multiplier (v : ℕ) (u a : ℤ) : ℕ :=
  if (¬2 ∣ v) ∧ ¬ (2 : ℤ) ∣ (v:ℤ)*a-u then 2 else 1

/-- The actual selected, off-center primes at or below the inclusive tiny cutoff
that do not divide the multiplier `m`. -/
def screened (P : Finset ℕ) (v m z : ℕ) (u a : ℤ) : Finset ℕ :=
  P.filter fun p => p ≤ z ∧ ¬(p:ℤ) ∣ (v:ℤ)*a-u ∧ ¬p ∣ m

@[simp] theorem mem_screened {P : Finset ℕ} {v m z p : ℕ} {u a : ℤ} :
    p ∈ screened P v m z u a ↔ p ∈ P ∧ p ≤ z ∧ ¬(p:ℤ) ∣ (v:ℤ)*a-u ∧ ¬p ∣ m :=
  mem_filter

theorem screened_subset (P : Finset ℕ) (v m z : ℕ) (u a : ℤ) :
    screened P v m z u a ⊆ P := filter_subset ..

theorem screened_subset_primesLE {P : Finset ℕ} {v m z : ℕ} {u a : ℤ}
    (hp : ∀ p ∈ P, p.Prime) : screened P v m z u a ⊆ Nat.primesLE z := by
  intro p h
  obtain ⟨hm,hz,_,_⟩ := mem_screened.mp h
  exact Nat.mem_primesLE.mpr ⟨hz,hp p hm⟩

@[simp] theorem multiplier_eq_two {v : ℕ} {u a : ℤ} :
    multiplier v u a = 2 ↔ (¬2 ∣ v) ∧ ¬(2:ℤ) ∣ (v:ℤ)*a-u := by
  simp [multiplier]

theorem multiplier_cases (v : ℕ) (u a : ℤ) :
    multiplier v u a = 1 ∨ multiplier v u a = 2 := by
  unfold multiplier; split <;> simp

theorem multiplier_pos (v : ℕ) (u a : ℤ) : 0 < multiplier v u a := by
  rcases multiplier_cases v u a with h | h <;> omega

theorem multiplier_coprime (v : ℕ) (u a : ℤ) : (multiplier v u a).Coprime v := by
  unfold multiplier
  split_ifs with h
  · exact Nat.prime_two.coprime_iff_not_dvd.mpr h.1
  · exact Nat.coprime_one_left _

theorem two_not_screened {P : Finset ℕ} {v z : ℕ} {u a : ℤ} (h : ¬2 ∣ v) :
    2 ∉ screened P v (multiplier v u a) z u a := by
  intro hmem
  obtain ⟨_,_,hn,hnd⟩ := mem_screened.mp hmem
  rw [multiplier_eq_two.mpr ⟨h, by simpa using hn⟩] at hnd
  exact hnd dvd_rfl

/-- The compensation at `2` excludes no genuinely possible probe: if an off-center
selected tiny row was not included because its prime divides the multiplier, a probe
`v*n − u = σ*m*t` cannot hit that row. This also works with negative `n` or `σ`. -/
theorem avoids_all_tiny {P : Finset ℕ} {v z p : ℕ} {u a σ n t : ℤ}
    (hP : p ∈ P) (hpz : p ≤ z) (hoff : ¬(p:ℤ) ∣ (v:ℤ)*a-u)
    (he : (v:ℤ)*n-u=σ*(multiplier v u a:ℤ)*t)
    (hs : ∀ q ∈ screened P v (multiplier v u a) z u a, ¬ n ≡ a [ZMOD (q:ℤ)]) :
    ¬ n ≡ a [ZMOD (p:ℤ)] := by
  by_cases h : p ∣ multiplier v u a
  · intro hna
    apply hoff
    apply ((hna.mul_left (v:ℤ)).sub_right u).dvd_iff.mp
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast h : (p:ℤ) ∣ (multiplier v u a:ℤ)) _) _
  · exact hs p (mem_screened.mpr ⟨hP,hpz,hoff,h⟩)

/-- Unit modulus for *every* tiny squarefree row. No coprimality between `v` and
the small primes or between `v` and the product of `J` is required. -/
theorem multiplier_coprime_modulus {P J : Finset ℕ} {v z : ℕ} {u a : ℤ}
    (hp : ∀ p ∈ P, p.Prime) (hJ : J ⊆ screened P v (multiplier v u a) z u a) :
    (multiplier v u a).Coprime (v * modulus J) := by
  apply (multiplier_coprime v u a).mul_right
  rw [modulus, Nat.coprime_prod_right_iff]
  intro p h
  obtain ⟨hpP, _, _, hnd⟩ := mem_screened.mp (hJ h)
  exact ((hp p hpP).coprime_iff_not_dvd.mpr hnd).symm

theorem signed_multiplier_coprime_modulus {P J : Finset ℕ} {v z : ℕ} {u a σ : ℤ}
    (hp : ∀ p ∈ P, p.Prime) (hJ : J ⊆ screened P v (multiplier v u a) z u a)
    (hσ : σ = 1 ∨ σ = -1) :
    IsCoprime (σ*(multiplier v u a:ℤ)) ((v:ℤ)*(modulus J:ℕ)) := by
  have h : IsCoprime (multiplier v u a:ℤ) ((v*modulus J:ℕ):ℤ) :=
    (multiplier_coprime_modulus hp hJ).isCoprime
  rw [Nat.cast_mul] at h
  rcases hσ with rfl | rfl
  · simpa using h
  · simpa using h.neg_left

/-- Local density hypotheses needed for a general-weight lower sieve, rather than a
prescription of independent errors. At a prime dividing `v` the density really is `1/p`. -/
theorem screened_density {P : Finset ℕ} {v z p : ℕ} {u a : ℤ}
    (hpP : ∀ p ∈ P, p.Prime) (hp : p ∈ screened P v (multiplier v u a) z u a) :
    0 ≤ g v p ∧ g v p ≤ 1/2 ∧ g v p ≤ 2/(p:ℝ) := by
  obtain ⟨hmem,_,_,_⟩ := mem_screened.mp hp
  have hp' := hpP p hmem
  have h2n := hp'.two_le
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast h2n
  have hpos : 0 < (p:ℝ) := by linarith
  unfold g
  split_ifs with h
  · constructor
    · positivity
    · rw [← one_div]; constructor
      · exact one_div_le_one_div_of_le (by positivity) h2
      · exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  · have hne : p ≠ 2 := by
      rintro rfl
      exact two_not_screened h hp
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    rw [← one_div]
    refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
    exact (div_le_div_iff₀ hp1 hpos).mpr (by linarith)

end Probe13
