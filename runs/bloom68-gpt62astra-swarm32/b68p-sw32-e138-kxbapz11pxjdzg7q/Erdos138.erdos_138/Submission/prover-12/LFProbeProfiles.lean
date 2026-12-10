import Submission.LFQuadratic

/-! # Nat-valued quadratic probe profiles

Both catalogs use natural numbers so that a modular or integer readout can be
paired with its primary label without changing the address type. The time set
need only lie in a single label fiber; it need not be the entire fiber.
-/

namespace Erdos138.LF

variable {k : ℕ}

/-- Residue profiles recorded by their standard natural-number representatives. -/
noncomputable def modProfilesNat (p : ℕ) (I : Finset (Fin k)) : Finset (I → ℕ) := by
  classical
  exact (modQProfiles p I).image fun q t => (q t).val

/-- Bounded integer profiles recorded as natural numbers. -/
noncomputable def intProfilesNat (m : ℕ) (I : Finset (Fin k)) : Finset (I → ℕ) := by
  classical
  exact (intQProfiles m I).image fun q t => (q t).val

theorem modProfilesNat_card {p : ℕ} (I : Finset (Fin k)) :
    (modProfilesNat p I).card ≤ p ^ 3 := by
  classical
  exact Finset.card_image_le.trans (modQProfiles_card I)

theorem intProfilesNat_card {m : ℕ} (hm : 0 < m) (I : Finset (Fin k)) :
    (intProfilesNat m I).card ≤ m ^ 3 := by
  classical
  exact Finset.card_image_le.trans (intQProfiles_card hm I)

variable {h : ℕ} {Z : Type*} {L : Fin k → Z} {x : Fin k → Fin h → ℕ}
  {g : ℕ} {v : Fin h → ℤ} {z : Z} {I : Finset (Fin k)}

theorem modProfilesNat_mem {p : ℕ} [Fact p.Prime]
    (H : ParallelDigits L x g v) (hg : 0 < g) (hgp : g < p) (hI : ∀ t ∈ I, L t = z) :
    (fun t : I => normRead (x t.val) % p) ∈ modProfilesNat p I := by
  classical
  exact Finset.mem_image.mpr ⟨_, mod_profile_mem H hg hgp hI,
    funext fun t => ZMod.val_natCast p (normRead (x t.val))⟩

theorem intProfilesNat_mem {m : ℕ} (H : ParallelDigits L x g v) (hg : 0 < g)
    (hI : ∀ t ∈ I, L t = z) (hb : ∀ t ∈ I, normRead (x t) < m) :
    (fun t : I => normRead (x t.val)) ∈ intProfilesNat m I := by
  classical
  exact Finset.mem_image.mpr ⟨_, int_profile_mem H hg hI hb, rfl⟩

/-- A label-dependent modulus is constant on any time set with fixed primary label. -/
theorem modProfilesNat_mem_var (r : Z → ℕ) [Fact (r z).Prime]
    (H : ParallelDigits L x g v) (hg : 0 < g) (hgr : g < r z) (hI : ∀ t ∈ I, L t = z) :
    (fun t : I => normRead (x t.val) % r (L t.val)) ∈ modProfilesNat (r z) I := by
  have hr (t : I) : r (L t.val) = r z := congrArg r (hI t.val t.property)
  simpa only [hr] using modProfilesNat_mem H hg hgr hI

end Erdos138.LF
