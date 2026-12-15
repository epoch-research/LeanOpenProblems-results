import Submission.SelectedPrime172

/-! A nonperiodic nested-valuation profile, independent of the conjecture. -/
namespace Nonperiodic172

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def exponentProfile (e : ℕ) : ℕ := padicValNat 2 e % 2

/-- Arbitrarily far out, identical residues modulo any fixed positive modulus
can have opposite nested-valuation parity. -/
theorem same_residue_different_profile (d N : ℕ) (hd : 0 < d) :
    ∃ x y : ℕ, N ≤ x ∧ N ≤ y ∧ x % d = y % d ∧ exponentProfile x ≠ exponentProfile y := by
  let D := d * (N + 1)
  have hD : 0 < D := Nat.mul_pos hd (by omega)
  have hbound : N ≤ D := by dsimp [D]; nlinarith
  have h2 : padicValNat 2 (2*D) = 1 + padicValNat 2 D := by
    rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) hD.ne']
    norm_num
  have h3 : padicValNat 2 (3*D) = padicValNat 2 D := by
    rw [padicValNat.mul (by decide : (3:ℕ) ≠ 0) hD.ne']
    norm_num
  refine ⟨2*D, 3*D, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · dsimp [D]
    simp [Nat.mul_mod]
  · intro heq
    dsimp [exponentProfile] at heq
    rw [h2, h3] at heq
    omega

/-- Even after discarding a finite prefix, no fixed residue modulus determines
this two-color exponent profile. -/
theorem profile_not_eventually_residue (d N : ℕ) (hd : 0 < d) :
    ¬ ∃ f : ℕ → ℕ, ∀ e : ℕ, N ≤ e → exponentProfile e = f (e % d) := by
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hx, hy, hxy, hne⟩ := same_residue_different_profile d N hd
  apply hne
  rw [hf x hx, hf y hy, hxy]


/-- The nested profile separates twice and three times any positive exponent. -/
theorem profile_two_ne_three (D : ℕ) (hD : 0 < D) :
    exponentProfile (2*D) ≠ exponentProfile (3*D) := by
  have h2 : padicValNat 2 (2*D) = 1 + padicValNat 2 D := by
    rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) hD.ne']
    norm_num
  have h3 : padicValNat 2 (3*D) = padicValNat 2 D := by
    rw [padicValNat.mul (by decide : (3:ℕ) ≠ 0) hD.ne']
    norm_num
  intro heq
  dsimp [exponentProfile] at heq
  rw [h2, h3] at heq
  omega

/-- No finite monoid state of a power can encode the nested profile. This
holds even when the postprocessing map is arbitrary. -/
theorem profile_not_finite_monoid {M : Type*} [Monoid M] [Finite M] (a : M) :
    ¬ ∃ f : M → ℕ, ∀ e : ℕ, 0 < e → exponentProfile e = f (a^e) := by
  rintro ⟨f, hf⟩
  obtain ⟨E, hE, hid⟩ := FiniteMonoid172.common_idempotent_power (M := M)
  have h2 : a^(2*E) = a^E := by
    simpa [two_mul, pow_add] using hid a
  have h3 : a^(3*E) = a^E := by
    calc
      a^(3*E) = a^(2*E) * a^E := by rw [show 3*E = 2*E+E by omega, pow_add]
      _ = a^E * a^E := by rw [h2]
      _ = a^E := hid a
  apply profile_two_ne_three E hE
  rw [hf _ (by omega : 0 < 2*E), hf _ (by omega : 0 < 3*E), h2, h3]


/-- In particular, a finite multiplicative invariant of positive naturals
cannot encode this profile even when restricted to powers of one fixed base. -/
theorem no_multiplicative_encoding {M : Type*} [Monoid M] [Finite M]
    (psi : ℕ → M) (hone : psi 1 = 1)
    (hmul : ∀ x y, 0 < x → 0 < y → psi (x*y) = psi x * psi y)
    (p : ℕ) (hp : 0 < p) :
    ¬ ∃ f : M → ℕ, ∀ e : ℕ, 0 < e → exponentProfile e = f (psi (p^e)) := by
  rintro ⟨f, hf⟩
  apply profile_not_finite_monoid (psi p)
  refine ⟨f, ?_⟩
  intro e he
  have h := hf e he
  rw [FiniteMonoid172.map_pow psi hone hmul hp e] at h
  exact h

#print axioms no_multiplicative_encoding
#print axioms profile_not_finite_monoid
#print axioms profile_two_ne_three
#print axioms same_residue_different_profile
#print axioms profile_not_eventually_residue
end Nonperiodic172
