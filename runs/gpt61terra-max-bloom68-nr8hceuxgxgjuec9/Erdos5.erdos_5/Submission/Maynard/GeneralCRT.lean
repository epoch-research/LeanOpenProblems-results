import Mathlib

/-!
# A finite Chinese remainder theorem without coprime moduli

A family of congruences with positive, possibly overlapping moduli has a
solution if and only if every pair of residues agrees modulo the gcd of
the corresponding moduli.  The proof combines the binary generalized CRT
with gcd–lcm distributivity and works for an arbitrary finite index set.
-/

open Finset

namespace Maynard.GeneralCRT

/-- Distributivity of natural-number gcd over lcm for positive inputs. -/
theorem gcd_lcm_distrib {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  have hab : Nat.gcd a b ≠ 0 := by
    intro hz
    exact ha (Nat.gcd_eq_zero_iff.mp hz).1
  have hac : Nat.gcd a c ≠ 0 := by
    intro hz
    exact ha (Nat.gcd_eq_zero_iff.mp hz).1
  have hleft : Nat.gcd a (Nat.lcm b c) ≠ 0 := by
    intro hz
    exact ha (Nat.gcd_eq_zero_iff.mp hz).1
  have hright := Nat.lcm_ne_zero hab hac
  apply Nat.eq_of_factorization_eq hleft hright
  intro p
  simp only [Nat.factorization_gcd ha (Nat.lcm_ne_zero hb hc),
    Nat.factorization_lcm hb hc, Nat.factorization_lcm hab hac,
    Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc,
    Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left _ _ _

/-- gcd distributes over an arbitrary finite lcm of positive moduli. -/
theorem gcd_finset_lcm {ι : Type*} (s : Finset ι) (q : ι → ℕ) {a : ℕ}
    (ha : a ≠ 0) (hq : ∀ i ∈ s, q i ≠ 0) :
    Nat.gcd a (s.lcm q) = s.lcm (fun i => Nat.gcd a (q i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hqi : q i ≠ 0 := hq i (Finset.mem_insert_self i s)
    have hqs : ∀ j ∈ s, q j ≠ 0 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hs : s.lcm q ≠ 0 := Finset.lcm_ne_zero_iff.mpr hqs
    rw [Finset.lcm_insert, Finset.lcm_insert]
    change Nat.gcd a (Nat.lcm (q i) (s.lcm q)) =
      Nat.lcm (Nat.gcd a (q i)) (s.lcm (fun i => Nat.gcd a (q i)))
    rw [gcd_lcm_distrib ha hqi hs, ih hqs]

/-- Modulo each member of a finite family entails modulo the finite lcm. -/
theorem modEq_finset_lcm {ι : Type*} (s : Finset ι) (q : ι → ℕ) {a b : ℕ}
    (h : ∀ i ∈ s, a ≡ b [MOD q i]) : a ≡ b [MOD s.lcm q] := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one : a ≡ b [MOD 1])
  | @insert i s hi ih =>
    rw [Finset.lcm_insert]
    exact Nat.mod_lcm (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The generalized finite CRT, in the forward direction: compatible
residues give a simultaneous solution. -/
theorem exists_of_pairwise_compatible {ι : Type*} (s : Finset ι) (q r : ι → ℕ)
    (hq : ∀ i ∈ s, q i ≠ 0)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, r i ≡ r j [MOD Nat.gcd (q i) (q j)]) :
    ∃ x : ℕ, ∀ i ∈ s, x ≡ r i [MOD q i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    have hqi : q i ≠ 0 := hq i (Finset.mem_insert_self i s)
    have hqs : ∀ j ∈ s, q j ≠ 0 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hcs : ∀ j ∈ s, ∀ l ∈ s,
        r j ≡ r l [MOD Nat.gcd (q j) (q l)] := by
      intro j hj l hl
      exact hcompat j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl)
    obtain ⟨x, hx⟩ := ih hqs hcs
    have hix : r i ≡ x [MOD Nat.gcd (q i) (s.lcm q)] := by
      rw [gcd_finset_lcm s q hqi hqs]
      apply modEq_finset_lcm
      intro j hj
      have h₁ := hcompat i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
      have h₂ := (hx j hj).of_dvd (Nat.gcd_dvd_right (q i) (q j))
      exact h₁.trans h₂.symm
    let z := Nat.chineseRemainder' hix
    refine ⟨z, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact z.property.1
    · exact (z.property.2.of_dvd (Finset.dvd_lcm hj)).trans (hx j hj)

/-- Full solvability criterion.  Moduli are positive but otherwise arbitrary. -/
theorem exists_iff_pairwise_compatible {ι : Type*} (s : Finset ι) (q r : ι → ℕ)
    (hq : ∀ i ∈ s, q i ≠ 0) :
    (∃ x : ℕ, ∀ i ∈ s, x ≡ r i [MOD q i]) ↔
      (∀ i ∈ s, ∀ j ∈ s, r i ≡ r j [MOD Nat.gcd (q i) (q j)]) := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    have hxi := (hx i hi).of_dvd (Nat.gcd_dvd_left (q i) (q j))
    have hxj := (hx j hj).of_dvd (Nat.gcd_dvd_right (q i) (q j))
    exact hxi.symm.trans hxj
  · exact exists_of_pairwise_compatible s q r hq

#print axioms gcd_lcm_distrib
#print axioms gcd_finset_lcm
#print axioms exists_of_pairwise_compatible
#print axioms exists_iff_pairwise_compatible

end Maynard.GeneralCRT
