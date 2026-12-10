import FormalConjecturesUtil

/-! # Rational squareclass independence from private prime divisors -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace Erdos66.Squareclass

private theorem nonsquare_of_ord_one {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hpp : ¬p^2 ∣ m) : ¬IsSquare (m : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨b,rfl⟩
  have hb : p ∣ b := (hp.dvd_mul.mp hpm).elim id id
  exact hpp (by simpa only [pow_two] using Nat.mul_dvd_mul hb hb)

/-- Twisting integers with private prime divisors of exact multiplicity one by
powers of a common integer coprime to those primes preserves squareclass independence. -/
theorem prod_nonsquare_of_private_primes {ι : Type*} (d ℓ : ι → ℕ) (η : ℕ)
    (hp : ∀ i, (ℓ i).Prime) (hone : ∀ i, ℓ i ∣ d i) (hnot : ∀ i, ¬ℓ i ^ 2 ∣ d i)
    (hother : ∀ i j, i ≠ j → ¬ℓ i ∣ d j) (hη : ∀ i, ¬ℓ i ∣ η)
    (a : ι → ℕ) {S : Finset ι} (hS : S.Nonempty) :
    ¬IsSquare (∏ i ∈ S, (d i : ℚ) * (η : ℚ) ^ a i) := by
  classical
  let f (i : ι) := d i * η ^ a i
  have eq : (∏ i ∈ S, (d i : ℚ) * (η : ℚ) ^ a i) = ↑(∏ i ∈ S, f i) := by simp [f]
  rw [eq]
  obtain ⟨i, hi⟩ := hS
  apply nonsquare_of_ord_one (hp i)
  · exact (hone i).trans ((dvd_mul_right (d i) _).trans (Finset.dvd_prod_of_mem f hi))
  · let R := (η ^ a i) * ∏ j ∈ S.erase i, f j
    have hc : (ℓ i).Coprime R := by
      apply Nat.Coprime.mul_right <| ((hp i).coprime_iff_not_dvd.mpr (hη i)).pow_right _
      apply Nat.Coprime.prod_right
      intro j hj
      exact ((hp i).coprime_iff_not_dvd.mpr (hother i j (Finset.ne_of_mem_erase hj).symm)).mul_right
        (((hp i).coprime_iff_not_dvd.mpr (hη i)).pow_right _)
    have he : ∏ j ∈ S, f j = d i * R := by
      rw [← Finset.mul_prod_erase _ _ hi]; exact mul_assoc ..
    rw [he]
    exact fun h ↦ hnot i <| (hc.pow_left 2).dvd_of_dvd_mul_right h

end Erdos66.Squareclass
