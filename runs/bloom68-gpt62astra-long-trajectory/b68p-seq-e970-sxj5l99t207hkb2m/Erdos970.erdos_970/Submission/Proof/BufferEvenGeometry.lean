import Submission.Proof.BufferDefs
import Submission.Proof.EdgeBoundaryFactors

/-! # Centered windows at the buffered last rows

Write `c = log t`. The stop test gives `c-H < 2*log p`, not necessarily
`√t < p`. Nevertheless the *whole* window is below `p³`; on the even
sign the only nonzero sites are rough semiprimes. Both the strict sieve
and the upper support cut retain their possible endpoint atoms.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

/-- Child-scale consequences of a buffered stop. `cut` also gives room for
an untruncated odd prime window; no odd mass estimate is used here. -/
structure LastRowGeometry (p : ℕ) (H t : ℝ) : Prop where
  prime : p.Prime
  pos : 0 < t
  nonneg : 0 ≤ H
  room : 50*(H+1) ≤ log t
  stop : log t < 2*log p + H
  cut : log p + H ≤ log t

/-- The upper cut of the parent and its buffer suffice. In particular no
separate V-dependent threshold is needed. -/
theorem lastRow_geometry {T V s H : ℝ} {p : ℕ} (hT : 0 < T) (hH : 0 ≤ H)
    (hL : 100*(H+1) ≤ log T) (hb : buffered T s H) (hp : p ∈ lastRows T V s H) :
    LastRowGeometry p H (T/p) := by
  obtain ⟨he,hstop⟩ := mem_filter.mp hp
  obtain ⟨hpr,_,hpz⟩ := mem_edgeChildren.mp he
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hz := log_le_log hp₀ hpz
  rw [log_rpow hT] at hz
  change 2*(1/s*log T) + H ≤ log T at hb
  have hc := log_div hT.ne' hp₀.ne'
  exact ⟨hpr, div_pos hT hp₀, hH, by linarith only [hc,hz,hb,hL,hH],
    by linarith only [hc,hstop], by linarith only [hc,hz,hb]⟩

theorem LastRowGeometry.square_lower {p : ℕ} {H t : ℝ} (g : LastRowGeometry p H t) :
    t*exp (-H) < (p : ℝ)^2 := by
  apply (log_lt_log_iff (mul_pos g.pos (exp_pos _)) (pow_pos (Nat.cast_pos.mpr g.prime.pos) 2)).mp
  rw [log_mul g.pos.ne' (exp_pos _).ne', log_exp, log_pow]
  push_cast
  linarith only [g.stop]

theorem LastRowGeometry.end_lt_cube {p : ℕ} {H t : ℝ} (g : LastRowGeometry p H t) :
    t*exp H < (p : ℝ)^3 := by
  apply (log_lt_log_iff (mul_pos g.pos (exp_pos _)) (pow_pos (Nat.cast_pos.mpr g.prime.pos) 3)).mp
  rw [log_mul g.pos.ne' (exp_pos _).ne', log_exp, log_pow]
  push_cast
  linarith only [g.stop,g.room,g.nonneg]

theorem LastRowGeometry.log_prime_lower {p : ℕ} {H t : ℝ} (g : LastRowGeometry p H t) :
    log t / 3 ≤ log p := by linarith only [g.stop,g.room,g.nonneg]

/-- The boundary `p² = t exp H` is **in** the strip. -/
theorem mem_stripRows_iff_square {T V s H : ℝ} {p : ℕ} (hT : 0 < T) (hp : p ∈ lastRows T V s H) :
    p ∈ stripRows T V s H ↔ (p:ℝ)^2 ≤ (T/p)*exp H := by
  have hpr := (mem_edgeChildren.mp (mem_filter.mp hp).1).1
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  simp only [stripRows, mem_filter, hp, true_and]
  rw [← log_le_log_iff (pow_pos hp₀ 2) (mul_pos (div_pos hT hp₀) (exp_pos _)), log_pow,
    log_mul (div_pos hT hp₀).ne' (exp_pos _).ne', log_exp, log_div hT.ne' hp₀.ne']
  push_cast
  constructor <;> intro he <;> linarith only [he]

/-- The closed factor band `[p, p exp(2H)]` for a prime `p` and `H ≥ 0`.
Keeping the separate atom `p` allows the EdgePrime half-open band estimate. -/
def evenFactorBand (p : ℕ) (H : ℝ) : Finset ℕ := insert p (Boundary.primeBand p (p*exp (2*H)))

theorem mem_evenFactorBand {p q : ℕ} {H : ℝ} (hp : p.Prime) (hH : 0 ≤ H) :
    q ∈ evenFactorBand p H ↔ q.Prime ∧ p ≤ q ∧ (q:ℝ) ≤ p*exp (2*H) := by
  rw [evenFactorBand, mem_insert, Boundary.mem_primeBand]
  constructor
  · rintro (rfl | ⟨hq,hlo,hhi⟩)
    · exact ⟨hp, le_rfl, le_mul_of_one_le_right (Nat.cast_nonneg _)
        (one_le_exp_iff.mpr (by linarith only [hH]))⟩
    · exact ⟨hq, (Nat.cast_lt.mp hlo).le, hhi⟩
  · rintro ⟨hq,hlo,hhi⟩
    rcases hlo.eq_or_lt with e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨hq, Nat.cast_lt.mpr e, hhi⟩

/-- Every *nonzero* even site is a product of two primes in the closed
band. No distinctness condition: the representation includes `p*p`. -/
theorem even_last_factors {j p n : ℕ} {h t : ℝ} (hh : 0 < h)
    (g : LastRowGeometry p (radius j h) t)
    (hn : n ∈ Model.sites (Nat.primesBelow p) 1 (supportEnd j h t)) (hw : rowWeight j 1 h 0 t n ≠ 0) :
    ∃ q r : ℕ, q ∈ evenFactorBand p (radius j h) ∧ r ∈ evenFactorBand p (radius j h) ∧
      n = q*r ∧ (n:ℝ) ≤ t*exp (radius j h) := by
  obtain ⟨hi,_,hrough⟩ := mem_filter.mp hn
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hi).1
  have hs : spline j h (log n-log t) ≠ 0 := by
    intro hz; apply hw
    rw [rowWeight, sub_zero, log_div g.pos.ne' hn₀.ne', neg_sub, hz, mul_zero]
  have hx := support_spline j hh (show log n-log t ∈ Function.support (spline j h) from hs)
  have hn₁ : 1 < n := Nat.one_lt_cast.mp ((log_lt_log_iff zero_lt_one hn₀).mp (by
    rw [log_one]; linarith only [hx.1,g.room,g.nonneg]))
  have hend : (n:ℝ) ≤ t*exp (radius j h) := (log_le_log_iff hn₀ (mul_pos g.pos (exp_pos _))).mp (by
    rw [log_mul g.pos.ne' (exp_pos _).ne', log_exp]; linarith only [hx.2])
  have hc : n < p^3 := by exact_mod_cast hend.trans_lt g.end_lt_cube
  have hnp : ¬n.Prime := fun hpr => hw (by simp [rowWeight,lam_prime hpr])
  obtain ⟨q,r,hq,hr,hpq,hpr,he⟩ := (Boundary.rough_cases hn₁ hc hrough).resolve_left hnp
  have bound (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hpa : p ≤ a) (hpb : p ≤ b) (e : n = a*b) :
      a ∈ evenFactorBand p (radius j h) := by
    have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr g.prime.pos
    apply (mem_evenFactorBand g.prime g.nonneg).mpr ⟨ha,hpa,?_⟩
    apply (log_le_log_iff (Nat.cast_pos.mpr ha.pos) (mul_pos hp₀ (exp_pos _))).mp
    rw [log_mul hp₀.ne' (exp_pos _).ne', log_exp]
    have he' : log n = log a + log b := by
      rw [e, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr ha.ne_zero) (Nat.cast_ne_zero.mpr hb.ne_zero)]
    linarith only [he',hx.2,log_le_log hp₀ (Nat.cast_le.mpr hpb),g.stop]
  exact ⟨q,r,bound q r hq hr hpq hpr he, bound r q hr hq hpr hpq (he.trans (Nat.mul_comm ..)),he,hend⟩

/-- Beyond the closed upper square cut the even model vanishes identically. -/
theorem even_sifted_zero_of_square {j p : ℕ} {h t : ℝ} (hh : 0 < h)
    (g : LastRowGeometry p (radius j h) t) (hsq : t*exp (radius j h) < (p:ℝ)^2) :
    sifted j 1 h t (Nat.primesBelow p) = 0 := by
  unfold sifted rowMass
  refine sum_eq_zero fun n hn => ?_
  by_contra hne
  obtain ⟨q,r,hq,hr,he,hend⟩ := even_last_factors hh g hn hne
  have hle : p^2 ≤ n := by
    rw [sq,he]; exact Nat.mul_le_mul ((mem_evenFactorBand g.prime g.nonneg).mp hq).2.1
      ((mem_evenFactorBand g.prime g.nonneg).mp hr).2.1
  exact hsq.not_ge ((show (p:ℝ)^2 ≤ n by exact_mod_cast hle).trans hend)

end
end Erdos970.Research.Brun.Edge.Buffer
