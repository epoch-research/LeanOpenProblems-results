import Submission.Proof.Affine128Brun

/-! # Independent distribution input for ordinary positive endpoints

A weaker form of two-sided Siegel--Walfisz: one common main mass for
all reduced classes, bounded by the trivial upper bound on the Li increment.
It suffices to difference the classical endpoint estimates, absorb the
possible lower endpoint and increase the fixed precision by one. No masks,
physical word, affine form, or condition on microscopic interval length.
-/
namespace Erdos970.Research.Affine128
open Finset Real Filter
open scoped Classical
noncomputable section

def primes (l u : ℝ) := (Nat.primesLE ⌊u⌋₊).filter (fun p : ℕ => l≤(p:ℝ))

theorem mem_primes {l u : ℝ} {p : ℕ} : p ∈ primes l u ↔ p.Prime ∧ l≤p ∧ (p:ℝ)≤u := by
  simp only [primes,mem_filter,Nat.mem_primesLE]; constructor
  · rintro ⟨⟨h,pr⟩,lo⟩; exact ⟨pr,lo,(Nat.le_floor_iff (by by_contra! neg; rw [Nat.floor_of_nonpos neg.le] at h; have := pr.pos; omega)).mp h⟩
  · rintro ⟨pr,lo,hi⟩; exact ⟨⟨Nat.le_floor hi,pr⟩,lo⟩

def classCount (l u : ℝ) (k : ℕ) (v : ZMod k) := ((primes l u).filter (fun p : ℕ => (p:ZMod k)=v)).card

def SW : Prop := ∀ T D : ℕ, ∀ᶠ N : ℝ in atTop, ∀ l u : ℝ,
  N^(1/5:ℝ) ≤ l → l ≤ u → u ≤ N^2 → ∃ M : ℝ, 0≤M ∧ M ≤ (u-l)/log l ∧
    ∀ (k : ℕ), 0<k → (k:ℝ) ≤ (log N)^T → ∀ v : ZMod k, IsUnit v →
      |(classCount l u k v:ℝ) - M/k.totient| ≤ u/(log N)^D

/-- Cost of summing the *absolute* two-endpoint error over a set of reduced classes. -/
theorem class_union {l u M e : ℝ} {k : ℕ} (U : Finset (ZMod k)) (units : ∀ v∈U, IsUnit v)
    (est : ∀ v : ZMod k, IsUnit v → |(classCount l u k v:ℝ)-M/k.totient|≤e) :
    |(((primes l u).filter (fun p : ℕ => (p:ZMod k) ∈ U)).card:ℝ) - U.card*(M/k.totient)| ≤ U.card*e := by
  have eqn := sum_card_fiberwise_eq_card_filter (primes l u) U (fun p : ℕ => (p:ZMod k))
  rw [← eqn,Nat.cast_sum]; change |(∑ v∈U,(classCount l u k v:ℝ)) - _|≤_
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun v hv => est v (units v hv)).trans_eq (by simp))

end
end Erdos970.Research.Affine128
