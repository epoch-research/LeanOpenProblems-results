import Submission.GPY.IndependentCRT
import Submission.GPY.RootDensity

/-!
# Translated reduced classes and tuple roots

Translation by a fixed shift permutes a complete residue system.  Its
coprime classes therefore have exactly Euler-totient cardinality.  Combining
this with the independent CRT count gives an exact finite count of reduced
tuple roots at one modulus and unrestricted reduced classes at a coprime
complementary modulus.
-/

open Finset
open scoped BigOperators

namespace GPY.ShiftedTotient

open GPY.Detector GPY.DivisorExpansion GPY.RootCRT GPY.RootDensity GPY.IndependentCRT

/-- Residues whose shift is coprime to the modulus. -/
noncomputable def shiftedReduced (q h : ℕ) : Finset ℕ :=
  classes q (fun a => Nat.Coprime (a + h) q)

/-- Translation by the prime shift preserves the number of reduced residue
classes. -/
theorem card_shiftedReduced (q h : ℕ) : (shiftedReduced q h).card = q.totient := by
  classical
  by_cases hq : q = 0
  · subst q
    simp [shiftedReduced, classes]
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  letI : NeZero q := ⟨hq⟩
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_bij (fun a _ => (a + h) % q)
  · intro a ha
    have ha' : a < q ∧ Nat.Coprime (a + h) q := by
      simpa [shiftedReduced, classes] using ha
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hqpos),
      ((coprime_mod_iff (a + h) q).2 ha'.2).symm⟩
  · intro a ha b hb hab
    have ha' : a < q ∧ Nat.Coprime (a + h) q := by
      simpa [shiftedReduced, classes] using ha
    have hb' : b < q ∧ Nat.Coprime (b + h) q := by
      simpa [shiftedReduced, classes] using hb
    have heq := (shifted_residue_iff (q := q) (a := b) (n := a) (h := h) hb'.1).1 hab
    simpa [Nat.mod_eq_of_lt ha'.1] using heq
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hblt : b < q := Finset.mem_range.mp hb'.1
    let a := ((b : ZMod q) - (h : ZMod q)).val
    have halt : a < q := ZMod.val_lt _
    have hz : ((a + h : ℕ) : ZMod q) = (b : ZMod q) := by
      dsimp [a]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have hmod : (a + h) % q = b := by
      have hv := congrArg ZMod.val hz
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hblt] using hv
    have hcop : Nat.Coprime (a + h) q := by
      apply (coprime_mod_iff (a + h) q).1
      rw [hmod]
      exact hb'.2.symm
    refine ⟨a, ?_, hmod⟩
    simpa [shiftedReduced, classes] using ⟨halt, hcop⟩

/-- A tuple-root condition at `m` combined with reducedness at the whole
coprime product `m*n`. -/
noncomputable def reducedRootPeriod (m n h : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m * n)).filter (fun a =>
    m ∣ tupleProduct S a ∧ Nat.Coprime (a + h) (m * n))

/-- Exact count of reduced tuple roots over a coprime enlarged period. -/
theorem card_reducedRootPeriod (m n h : ℕ) (hcop : Nat.Coprime m n)
    (S : Finset ℕ) :
    (reducedRootPeriod m n h S).card =
      (reducedRoots m S h).card * n.totient := by
  classical
  let P : ℕ → Prop := fun a => m ∣ tupleProduct S a ∧ Nat.Coprime (a + h) m
  let Q : ℕ → Prop := fun a => Nat.Coprime (a + h) n
  have hP : ∀ a, P (a % m) ↔ P a := by
    intro a
    exact and_congr (tuple_dvd_mod_iff m S a) (shifted_coprime_mod_iff a m h)
  have hQ : ∀ a, Q (a % n) ↔ Q a := fun a => shifted_coprime_mod_iff a n h
  have hleft : mixedClasses m n P Q = reducedRootPeriod m n h S := by
    ext a
    simp only [mixedClasses, reducedRootPeriod, Finset.mem_filter, P, Q,
      Nat.coprime_mul_iff_right]
    tauto
  have hfirst : classes m P = reducedRoots m S h := by
    ext a
    simp [classes, reducedRoots, roots, P, and_assoc]
  have hsecond : (classes n Q).card = n.totient := by
    exact card_shiftedReduced n h
  simpa only [hleft, hfirst, hsecond] using card_mixedClasses m n hcop P Q hP hQ

#print axioms card_shiftedReduced
#print axioms card_reducedRootPeriod

end GPY.ShiftedTotient
