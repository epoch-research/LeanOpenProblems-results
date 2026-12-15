import Submission.Symbol

/-!
# Reduction to the existence of signed Fourier tests

This isolates the remaining analytic estimate. It is phrased on integers
and finite grids and makes no mention of a decomposition of the primes.
-/
namespace Erdos431
open Finset Real Filter
open scoped Pointwise
noncomputable section

def momentCost (r N m : ℕ) : ℝ := 516 * (((shortScale (r^4))^m:ℕ):ℝ)^2 * N

def Strong (r N m n : ℕ) (ρ : ℝ) (e : ℕ → ℝ) :=
  ((∑ i ∈ range N, (e i)^3) * momentCost r N m * momentCost r N n)^2 * (log r)^3 <
    (log 2/16 * (ρ * N)^2)^3

/-- The analytic condition: obtain arbitrarily large scales at which the
signal-to-error ratio of the test beats any prescribed polylogarithm. -/
def Cancellation : Prop :=
  ∀ m n M : ℕ, ∃ r z : ℕ, M ≤ r ∧ M ≤ z ∧ ∀ D, Packet z D →
    let t := ∏ p ∈ D, p
    ∀ U V : Finset ℕ, (#(residues U t):ℝ) ≤ (2/3)^(z^2)*t →
      (#(residues V t):ℝ) ≤ (2/3)^(z^2)*t →
    ∀ b : ℕ, 0 < b → ∃ (N : ℕ) (ρ : ℝ) (h : ℕ → ℂ) (e : ℕ → ℝ),
      r^4 < N ∧ b ∣ N ∧ (∏ p ∈ D, p) ∣ N ∧
      Symbol r (∏ p ∈ D, p) z N U V ρ h e ∧ Strong r N m n ρ e

variable {t z r m n N : ℕ} {ρ : ℝ} {h : ℕ → ℂ} {e : ℕ → ℝ} {U V : Finset ℕ}

private theorem bias_lower (hr : 0 < r) (hrc : PrimeRectangle r U V)
    (hs : Symbol r t z N U V ρ h e) (hu : U.Nonempty) (hv : V.Nonempty) :
    log 2/16 * (ρ * N)^2 ≤ ‖signal U V N h‖^2 * log r := by
  have h₀ := hs.bias hrc hu hv
  have h₁ : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
  have h₂ := pow_le_pow_left₀ (by have := hs.positive; positivity) h₀ 2
  rw [mul_pow, mul_pow (√(#U:ℝ)) (√(#V:ℝ)),sq_sqrt (by positivity),sq_sqrt (by positivity)] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ h₁
  have h₄ := mul_le_mul_of_nonneg_right hrc.size (sq_nonneg (ρ * N))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (r:ℝ)^4 by positivity)
  linarith only [h₃,h₄]

theorem Symbol.not_strong (hs : Symbol r t z N U V ρ h e)
    (hr : 0 < r) (hrc : PrimeRectangle r U V) (ht : 0 < t) (hn : 0 < N) (hd : t ∣ N)
    (hu : (#(residues U t):ℝ) ≤ (2/3)^(z^2)*t)
    (hv : (#(residues V t):ℝ) ≤ (2/3)^(z^2)*t)
    (hm : (∑ i ∈ range N, amp U N i ^ 3) ≤ momentCost r N m)
    (hk : (∑ i ∈ range N, amp V N i ^ 3) ≤ momentCost r N n) :
    ¬Strong r N m n ρ e := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 2/16*(r:ℝ)^4 := by positivity
  have hp := h₃.trans_le hrc.size
  have heU : U.Nonempty := by
    by_contra! hu; simp [hu] at hp
  have heV : V.Nonempty := by
    by_contra! hv; simp [hv] at hp
  have ha := bias_lower hr hrc hs heU heV
  have hb := hs.upper hn ht hd hu hv
  have hi : 0 ≤ ∑ i ∈ range N, (e i)^3 := sum_nonneg fun i _ ↦ pow_nonneg (hs.nonneg _) _
  have hj : 0 ≤ ∑ i ∈ range N, amp V N i ^ 3 :=
    sum_nonneg fun _ _ ↦ pow_nonneg (amp_nonneg ..) _
  have hl : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
  have hc := hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm hi) hk hj
    (mul_nonneg hi (by unfold momentCost; positivity)))
  unfold Strong
  apply not_lt_of_ge
  refine (pow_le_pow_left₀ (by positivity) ha 3).trans ?_
  rw [mul_pow,← pow_mul,show (2:ℕ)*3 = 3*2 by decide,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)

theorem Cancellation.disproof (hc : Cancellation) :
    ¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
      (A+B : Set ℕ) =ᶠ[cofinite] {n | n.Prime} := by
  rintro ⟨A,B,hA,hB,he⟩
  obtain ⟨k,h⟩ := decomposition_of_eventualEq he
  obtain ⟨m,_,hm⟩ := h.restriction hA hB
  obtain ⟨n,_,hn⟩ := h.symm.restriction hB hA
  obtain ⟨M,hM⟩ := eventually_atTop.mp (((h.rectangles hA hB).and (h.masks hA hB)).and (hm.and hn))
  obtain ⟨r,z,hr,hz,hs⟩ := hc m n (M+1)
  have hr' : 0 < r := by omega
  obtain ⟨U,V,hrect,hU,hV⟩ := (hM r (by omega)).1.1
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hp := lt_of_lt_of_le (by positivity) hrect.size
  have heU : U.Nonempty := by by_contra! hu; simp [hu] at hp
  have heV : V.Nonempty := by by_contra! hv; simp [hv] at hp
  obtain ⟨D,hD,hmask⟩ := (hM z (by omega)).1.2 U V heU heV hU hV
  obtain ⟨hu,hv⟩ := hmask _ rfl
  let b (m : ℕ) := ((shortScale (r^4))^m).factorial
  obtain ⟨N,ρ,H,e,hN,hb,hd,ht,hg⟩ := hs D hD U V hu hv (b m * b n) (Nat.mul_pos
    (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hdiv (a : ℕ) (hba : b a ∣ b m * b n) (p : ℕ) (hp : p ∈ ((shortScale (r^4))^a).primesLE) :
      p ∣ N := (Nat.dvd_factorial (Nat.prime_of_mem_primesLE hp).pos
        (Nat.le_of_mem_primesLE hp)).trans (hba.trans hb)
  have hh := (hM (r^4) (le_trans (show M ≤ r by omega) (Nat.le_self_pow (by decide) _))).2
  exact ht.not_strong hr' hrect hD.pos (Nat.zero_lt_of_lt hN) hd hu hv
    (hh.1 N hN (hdiv m (dvd_mul_right ..)) U heU fun w hw ↦ ⟨hU w hw,(hrect.left w hw).2⟩)
    (hh.2 N hN (hdiv n (dvd_mul_left ..)) V heV fun w hw ↦ ⟨hV w hw,(hrect.right w hw).2⟩) hg
end
end Erdos431
