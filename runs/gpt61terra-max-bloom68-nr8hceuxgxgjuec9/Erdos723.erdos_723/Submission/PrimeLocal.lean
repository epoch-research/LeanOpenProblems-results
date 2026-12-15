import Mathlib

/-! Local residue-ring facts used by the first-valuation obstruction. -/
namespace JointLattice.Local

variable (p : ℕ) [Fact p.Prime]

abbrev K := ZMod p
abbrev R := ZMod (p ^ 2)

def red : R p →+* K p := ZMod.castHom (by exact dvd_pow_self p (by decide : 2 ≠ 0)) (K p)

lemma red_nat (n : ℕ) : red p (n : R p) = (n : K p) := by simp [red]

lemma red_eq_zero_iff (a : R p) : red p a = 0 ↔ p ∣ a.val := by
  have hv : red p a = (a.val : K p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    simp [red]
  rw [hv, ZMod.natCast_eq_zero_iff]

lemma red_product_zero (a b : R p) (ha : red p a = 0) (hb : red p b = 0) : a * b = 0 := by
  have ha' := (red_eq_zero_iff p a).mp ha
  have hb' := (red_eq_zero_iff p b).mp hb
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  simpa [pow_two] using mul_dvd_mul ha' hb'

lemma red_of_mul_zero (a b : R p) (ha : red p a = 0) (han : a ≠ 0)
    (hab : a * b = 0) : red p b = 0 := by
  have ha' := (red_eq_zero_iff p a).mp ha
  have hprod : p ^ 2 ∣ a.val * b.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hab
  obtain ⟨k, hk⟩ := ha'
  have hknot : ¬ p ∣ k := by
    intro hpk
    have hzero : p ^ 2 ∣ a.val := by
      rw [hk, pow_two]
      exact mul_dvd_mul (dvd_refl p) hpk
    have : a = 0 := by
      rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
      exact hzero
    exact han this
  have hcancel : p ∣ k * b.val := by
    apply Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos
    simpa [hk, pow_two, Nat.mul_assoc] using hprod
  have hb : p ∣ b.val := ((Fact.out : p.Prime).dvd_mul.mp hcancel).resolve_left hknot
  exact (red_eq_zero_iff p b).mpr hb

end JointLattice.Local
