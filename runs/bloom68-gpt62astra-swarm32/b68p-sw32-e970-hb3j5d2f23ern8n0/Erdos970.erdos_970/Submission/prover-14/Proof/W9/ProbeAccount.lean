import FormalConjecturesUtil

/-!
# Finite accounting for signed prime probes

`probe_account` supplies the exceptional points and the hit classification for the
integer rows of `W9.EndSum`. The cutoff is a natural number, and a hit exactly at
the cutoff cannot survive. The result needs neither an interval containing `X`
nor a CRT description of the avoided rows.
-/

namespace W9
open Finset

/-- The selected rows whose label is off-center. -/
def probeOff (P : Finset ℕ) (v : ℕ) (u : ℤ) (r : ℕ → ℤ) : Finset ℕ :=
  P.filter fun p => ¬ (p : ℤ) ∣ (v : ℤ) * r p - u

variable {P T : Finset ℕ} {X : Finset ℤ} {r : ℕ → ℤ} {v m yNat : ℕ} {u sig : ℤ}

@[simp] theorem mem_probeOff {p : ℕ} :
    p ∈ probeOff P v u r ↔ p ∈ P ∧ ¬ (p : ℤ) ∣ (v : ℤ) * r p - u := mem_filter

theorem probeOff_subset : probeOff P v u r ⊆ P := filter_subset _ _

/-- On a hit, alignment is equivalent to the prime dividing the multiplier or
being the prime witness itself. No coprimality with `v` is needed. -/
theorem probe_hit_aligned_iff {p t : ℕ} {n b : ℤ} (hp : p.Prime) (ht : t.Prime)
    (hsig : sig = 1 ∨ sig = -1) (hrow : (v : ℤ) * n - u = sig * m * t)
    (hhit : n ≡ b [ZMOD (p : ℤ)]) :
    (p : ℤ) ∣ (v : ℤ) * b - u ↔ p ∣ m ∨ p = t := by
  calc
    (p : ℤ) ∣ (v : ℤ) * b - u ↔ (p : ℤ) ∣ (v : ℤ) * n - u :=
      ((hhit.mul_left (v : ℤ)).sub_right u).dvd_iff.symm
    _ ↔ (p : ℤ) ∣ ((m * t : ℕ) : ℤ) := by
      rw [hrow, Nat.cast_mul]
      rcases hsig with rfl | rfl <;> simp
    _ ↔ p ∣ m ∨ p = t := by
      rw [Int.natCast_dvd_natCast, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ht]

/-- After removing at most one point per selected prime, every remaining hit
is off-center and strictly above `yNat`. Only containment of the indicated
small primes in `T` is required, not an exact description of `T`.

In the compensated case `m = 2`, only the off-center condition at `2` is needed
here; oddness of `v` is unnecessary. Positivity of `m` follows from `hm`. -/
theorem probe_account (hP : ∀ p ∈ P, p.Prime) (hv : 0 < v) (hm : m = 1 ∨ m = 2)
    (h₂ : m = 2 → ¬ (2 : ℤ) ∣ (v : ℤ) * r 2 - u) (hsig : sig = 1 ∨ sig = -1)
    (hT : ∀ p ∈ P, p ≤ yNat → ¬ (p : ℤ) ∣ (v : ℤ) * r p - u → ¬ p ∣ m → p ∈ T)
    (hX : ∀ n ∈ X, ∃ t : ℕ, t.Prime ∧ yNat < t ∧ (v : ℤ) * n - u = sig * m * t ∧
      ∀ q ∈ T, ¬ (n ≡ r q [ZMOD (q : ℤ)])) :
    ∃ holes : Finset ℤ, holes ⊆ X ∧ holes.card ≤ P.card ∧
      ∀ n ∈ X, n ∉ holes → ∀ p ∈ P, n ≡ r p [ZMOD (p : ℤ)] →
        p ∈ probeOff P v u r ∧ yNat < p := by
  let pos (p : ℕ) : ℤ := (u + sig * m * p) / v
  refine ⟨X ∩ P.image pos, inter_subset_left,
    (card_le_card inter_subset_right).trans card_image_le, ?_⟩
  intro n hn hnh
  obtain ⟨t, ht, _, hrow, havoid⟩ := hX n hn
  -- If the witness were selected, the exact quotient for that prime would be `n`.
  have htP : t ∉ P := by
    intro htmem
    apply hnh
    refine mem_inter.mpr ⟨hn, mem_image.mpr ⟨t, htmem, ?_⟩⟩
    change (u + sig * m * t) / (v : ℤ) = n
    rw [← (sub_eq_iff_eq_add'.mp hrow)]
    exact Int.mul_ediv_cancel_left n (Int.natCast_ne_zero.mpr hv.ne')
  intro p hp hhit
  have hclass := probe_hit_aligned_iff (hP p hp) ht hsig hrow hhit
  have hpm : ¬ p ∣ m := by
    intro hd
    rcases hm with rfl | hm
    · exact (hP p hp).not_dvd_one hd
    · obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq (hP p hp) Nat.prime_two).mp (hm ▸ hd)
      exact h₂ hm (hclass.mpr (Or.inl hd))
  have hoff : ¬ (p : ℤ) ∣ (v : ℤ) * r p - u := by
    intro ha
    rcases hclass.mp ha with hd | rfl
    · exact hpm hd
    · exact htP hp
  exact ⟨mem_probeOff.mpr ⟨hp, hoff⟩,
    lt_of_not_ge fun hpy => havoid p (hT p hp hpy hoff hpm) hhit⟩

end W9
