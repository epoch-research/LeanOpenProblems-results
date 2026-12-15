import Submission.GPY.RootCRT

/-!
# Prime local GPY root counts

At a prime modulus, tuple roots are precisely the negatives of the occupied
shift classes.  The reduced roots omit the negative of the distinguished
prime shift.  Thus the two root counts match the local singular-series
counts used in the GPY main terms.
-/

open Finset
open scoped BigOperators

namespace GPY.RootPrime

open GPY.Detector GPY.DivisorExpansion GPY.SingularSubsets GPY.RootCRT

/-- The representative in `[0,p)` of the negative of a shift. -/
noncomputable def negativeResidue (p h : ℕ) : ℕ := (-(h : ZMod p)).val

/-- A tuple root modulo a prime is exactly the negative of one of the
shifts; this equality is valid whether or not residues collide. -/
theorem roots_prime_eq_image (p : ℕ) (hp : p.Prime) (S : Finset ℕ) :
    roots p S = S.image (negativeResidue p) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  ext a
  constructor
  · intro ha
    have har := Finset.mem_filter.mp ha
    have halt : a < p := Finset.mem_range.mp har.1
    have hd : p ∣ ∏ h ∈ S, (a + h) := har.2
    obtain ⟨h, hh, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hz : ((a : ZMod p) + (h : ZMod p)) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (a + h) p).2 hdiv
    have heq : (a : ZMod p) = -(h : ZMod p) := eq_neg_iff_add_eq_zero.mpr hz
    have hval : ((a : ZMod p)).val = a := by simp [ZMod.val_natCast, Nat.mod_eq_of_lt halt]
    apply Finset.mem_image.mpr
    refine ⟨h, hh, ?_⟩
    dsimp [negativeResidue]
    rw [← heq, hval]
  · intro ha
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    apply (hp.prime.dvd_finsetProd_iff _).mpr
    refine ⟨h, hh, ?_⟩
    apply (ZMod.natCast_eq_zero_iff (negativeResidue p h + h) p).mp
    push_cast
    simp [negativeResidue]

/-- Prime tuple-root counts are the number of occupied shift classes. -/
theorem card_roots_prime_eq_card_setResidues (p : ℕ) (hp : p.Prime) (S : Finset ℕ) :
    (roots p S).card = (setResidues p S).card := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let T : Finset (ZMod p) := S.image (fun h : ℕ => (h : ZMod p))
  have hinj : Function.Injective (fun z : ZMod p => (-z).val) := by
    intro a b hab
    apply neg_inj.mp
    exact ZMod.val_injective p hab
  have hroot : (roots p S).card = T.card := by
    calc
      _ = (T.image (fun z : ZMod p => (-z).val)).card := by
        dsimp only [T]
        rw [roots_prime_eq_image p hp S, Finset.image_image]
        rfl
      _ = _ := Finset.card_image_of_injective T hinj
  have hres : (setResidues p S).card = T.card := by
    calc
      _ = (T.image (fun z : ZMod p => z.val)).card := by
        dsimp only [T]
        rw [Finset.image_image]
        simp [setResidues, Function.comp_def, ZMod.val_natCast]
      _ = _ := Finset.card_image_of_injective T (ZMod.val_injective p)
  exact hroot.trans hres.symm

/-- A shifted class is divisible by a prime precisely when it is the
negative of the shift in the complete residue system. -/
theorem dvd_add_iff_eq_negativeResidue (p : ℕ) (hp : p.Prime) (a h : ℕ)
    (ha : a < p) : p ∣ a + h ↔ a = negativeResidue p h := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hz : p ∣ a + h ↔ (a : ZMod p) = -(h : ZMod p) := by
    rw [← ZMod.natCast_eq_zero_iff (a + h) p]
    push_cast
    exact eq_neg_iff_add_eq_zero.symm
  rw [hz]
  constructor
  · intro h'
    have hv := congrArg ZMod.val h'
    simpa [negativeResidue, ZMod.val_natCast, Nat.mod_eq_of_lt ha] using hv
  · intro h'
    rw [h']
    simp [negativeResidue]

/-- At a prime, the reduced roots are all roots for the enlarged tuple,
with the distinguished prime-shift root removed. -/
theorem reducedRoots_prime_eq_erase (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (h : ℕ) :
    reducedRoots p S h = (roots p (insert h S)).erase (negativeResidue p h) := by
  classical
  have hins : roots p (insert h S) = insert (negativeResidue p h) (roots p S) := by
    rw [roots_prime_eq_image p hp (insert h S), Finset.image_insert,
      ← roots_prime_eq_image p hp S]
  rw [hins]
  ext a
  simp only [reducedRoots, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨har, hc⟩
    have ha : a < p := Finset.mem_range.mp (Finset.mem_filter.mp har).1
    have hne : a ≠ negativeResidue p h := by
      have hn : ¬p ∣ a + h := (hp.coprime_iff_not_dvd).mp hc.symm
      exact fun he => hn ((dvd_add_iff_eq_negativeResidue p hp a h ha).2 he)
    exact ⟨hne, Or.inr har⟩
  · rintro ⟨hne, ha | har⟩
    · exact (hne ha).elim
    · refine ⟨har, ?_⟩
      have halt : a < p := Finset.mem_range.mp (Finset.mem_filter.mp har).1
      apply Nat.Coprime.symm
      apply (hp.coprime_iff_not_dvd).2
      exact fun hd => hne ((dvd_add_iff_eq_negativeResidue p hp a h halt).1 hd)

/-- For every shift, the reduced-root count is one less than the number of
occupied residues of the enlarged set. -/
theorem card_reducedRoots_prime_add_one (p : ℕ) (hp : p.Prime)
    (S : Finset ℕ) (h : ℕ) :
    (reducedRoots p S h).card + 1 = (setResidues p (insert h S)).card := by
  classical
  rw [reducedRoots_prime_eq_erase p hp]
  have hm : negativeResidue p h ∈ roots p (insert h S) := by
    rw [roots_prime_eq_image p hp]
    exact Finset.mem_image.mpr ⟨h, Finset.mem_insert_self _ _, rfl⟩
  rw [Finset.card_erase_add_one hm, card_roots_prime_eq_card_setResidues p hp]

/-- The inside-shift specialization of the prime reduced-root formula. -/
theorem card_reducedRoots_prime_inside (p : ℕ) (hp : p.Prime)
    (S : Finset ℕ) (h : ℕ) (hh : h ∈ S) :
    (reducedRoots p S h).card + 1 = (setResidues p S).card := by
  simpa [Finset.insert_eq_of_mem hh] using card_reducedRoots_prime_add_one p hp S h

#print axioms roots_prime_eq_image
#print axioms card_roots_prime_eq_card_setResidues
#print axioms dvd_add_iff_eq_negativeResidue
#print axioms reducedRoots_prime_eq_erase
#print axioms card_reducedRoots_prime_add_one
#print axioms card_reducedRoots_prime_inside

end GPY.RootPrime
