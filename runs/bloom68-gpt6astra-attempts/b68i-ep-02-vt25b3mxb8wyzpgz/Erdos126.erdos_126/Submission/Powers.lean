import Submission.Normalization

/-!
Odd-power images cannot lose a restricted-sum prime. Consequently, if an
odd-power image is globally power-critical, taking its roots preserves its
entire prime support and criticality. These reductions do not assert the
asymptotic bound in the specification.
-/

namespace Bounds126

/-- Apply a fixed natural power to every vertex. -/
def powSet (A : Finset ℕ) (m : ℕ) : Finset ℕ := A.image (fun a => a ^ m)

lemma powSet_card (A : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    (powSet A m).card = A.card :=
  Finset.card_image_of_injective A (Nat.pow_left_injective hm)

lemma odd_powSet_primeFactors_subset (A : Finset ℕ) {m : ℕ} (hm : Odd m) :
    (pairProd A).primeFactors ⊆ (pairProd (powSet A m)).primeFactors := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  unfold pairProd at hpd
  obtain ⟨⟨a, b⟩, hab, hsum⟩ :=
    (hprime.prime.dvd_finsetProd_iff (fun ab : ℕ × ℕ => ab.1 + ab.2)).mp hpd
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  have hpowne : a ^ m ≠ b ^ m :=
    fun heq => hne (Nat.pow_left_injective hm.pos.ne' heq)
  apply (Nat.mem_primeFactors_of_ne_zero (pairProd_pos (powSet A m)).ne').mpr
  refine ⟨hprime, (hsum.trans (hm.nat_add_dvd_pow_add_pow a b)).trans ?_⟩
  apply Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (a := (a ^ m, b ^ m))
  exact Finset.mem_offDiag.mpr
    ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, hpowne⟩

lemma odd_powSet_pairCount_le (A : Finset ℕ) {m : ℕ} (hm : Odd m) :
    pairCount A ≤ pairCount (powSet A m) :=
  Finset.card_le_card (odd_powSet_primeFactors_subset A hm)

/-- A root set of an odd-power critical configuration is itself critical. -/
lemma odd_root_powerCritical {k r m : ℕ} {A : Finset ℕ} (hm : Odd m)
    (hA : IsPowerCritical k r (powSet A m)) : IsPowerCritical k r A :=
  powerCritical_of_card_eq_of_pairCount_le hA
    (powSet_card A hm.pos.ne').symm (odd_powSet_pairCount_le A hm)

/-- At a critical configuration, odd-root descent cannot remove even one
actual support prime. -/
lemma odd_root_primeFactors_eq {k r m : ℕ} {A : Finset ℕ} (hm : Odd m)
    (hA : IsPowerCritical k r (powSet A m)) :
    (pairProd A).primeFactors = (pairProd (powSet A m)).primeFactors := by
  apply Finset.eq_of_subset_of_card_le (odd_powSet_primeFactors_subset A hm)
  change pairCount (powSet A m) ≤ pairCount A
  rw [hA.2.1, (odd_root_powerCritical hm hA).2.1]

end Bounds126
