import Submission.Proof.Support20
import Submission.Proof.HostFreeze29

/-!
# The safe base and tagged extension as host-freezing arms

The allowed prime bank on *both* arms is `B.primesLE`. The baseline support
retains its squareful integers: `block_rawLambda` only tests membership on
squarefree inputs. On the tagged arm the off-host primary part agrees, on
those inputs, with the exact `Shell20.offPart` used by `Shell20.extra`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ArmSupport23

open Finset HostFreeze29
open scoped Classical
noncomputable section

/-- The matched set and the prime tags are supplied by the caller. The prime
cutoff is on the arms, not on the palette. -/
abbrev palette (F : Set ℕ) (T : Finset ℕ) (hprime : ∀ p ∈ T, p.Prime)
    (hmatch : ∀ p ∈ T, p ∈ F) : Palette := ⟨F, T, hprime, hmatch⟩

abbrev A0 (X R B : ℕ) : Arm := Arm.D0 X R B (↑B.primesLE)

abbrev A1 (X R B U : ℕ) : Arm := Arm.D1 X R B U (↑B.primesLE)

/-- This is the original f296 support, not a new support defined via `Orth`. -/
abbrev extra (C : Palette) (B R U : ℕ) : Finset ℕ :=
  Shell20.extra B R C.T (B.primesLE.filter (· ∉ C.F)) U

/-- To identify the finite off-host bank with an external matching predicate,
it suffices to identify the two predicates on primes. -/
theorem off_eq_filter_of_iff (C : Palette) (B : ℕ) (M : ℕ → Prop)
    (hF : ∀ p, p.Prime → (p ∈ C.F ↔ M p)) :
    B.primesLE.filter (· ∉ C.F) = B.primesLE.filter (fun p ↦ ¬ M p) := by
  ext p
  by_cases hp : p ∈ B.primesLE
  · simp [hp, hF p (Nat.prime_of_mem_primesLE hp)]
  · simp [hp]

theorem on_primesLE_iff (B : ℕ) {d : ℕ} (hd : 0 < d) :
    On (↑B.primesLE) d ↔ ∀ p ∈ d.primeFactors, p ≤ B := by
  rw [on_iff_primeFactors hd]
  exact ⟨fun h p hp ↦ Nat.le_of_mem_primesLE (h p hp),
    fun h p hp ↦ Nat.mem_primesLE.mpr ⟨h p hp, Nat.prime_of_mem_primeFactors hp⟩⟩

/-- The radical product in f296 computes the full unmatched part on squarefree
inputs supported on the allowed prime bank. -/
theorem part_compl_eq_offPart (C : Palette) {B d : ℕ} (hd : Squarefree d)
    (hB : ∀ p ∈ d.primeFactors, p ≤ B) :
    part C.Fᶜ d = Shell20.offPart (B.primesLE.filter (· ∉ C.F)) d := by
  rw [part_eq_prod_primeFactors hd, Shell20.offPart]
  refine prod_congr ?_ (fun _ _ ↦ rfl)
  ext p
  simp only [mem_filter, mem_inter, Set.mem_compl_iff]
  exact ⟨fun ⟨hp, hm⟩ ↦ ⟨hp, Nat.mem_primesLE.mpr ⟨hB p hp, Nat.prime_of_mem_primeFactors hp⟩, hm⟩,
    fun ⟨hp, _, hm⟩ ↦ ⟨hp, hm⟩⟩

theorem mem_base_iff (C : Palette) (X R B d : ℕ) (hd : Squarefree d) :
    d ∈ Icc 1 B ↔ Orth C (A0 X R B) d := by
  constructor
  · intro h
    obtain ⟨hpos, hB⟩ := mem_Icc.mp h
    refine ⟨hpos, hB, hd, ⟨hpos, fun p hp hpd ↦ ?_⟩, ?_⟩
    · exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hpos hpd).trans hB, hp⟩
    · intro htag; cases htag
  · rintro ⟨hpos, hB, _, _, _⟩
    exact mem_Icc.mpr ⟨hpos, hB⟩

theorem mem_extra_iff (C : Palette) (X R B U d : ℕ) (hd : Squarefree d) :
    d ∈ extra C B R U ↔ Orth C (A1 X R B U) d := by
  have hpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have htag : (tags C d).card = (d.primeFactors ∩ C.T).card := by
    rw [tags_eq_inter C hpos, inter_comm C.T]
  constructor
  · intro h
    obtain ⟨hi, _, hcount, hoff, hB⟩ := mem_filter.mp h
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    exact ⟨hlo, hhi, hd, (on_primesLE_iff B hpos).mpr hB,
      fun _ ↦ ⟨(part_compl_eq_offPart C hd hB).le.trans hoff, htag.trans hcount⟩⟩
  · rintro ⟨hlo, hhi, _, hon, h⟩
    have hB := (on_primesLE_iff B hpos).mp hon
    obtain ⟨hoff, hcount⟩ := h rfl
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hd, htag.symm.trans hcount,
      (part_compl_eq_offPart C hd hB).ge.trans hoff, hB⟩

theorem base_J (X R B : ℕ) (hBR : B ≤ R) :
    (A0 X R B).dHi / ((A0 X R B).mLo + 1) ≤ R / (X + 1) :=
  Nat.div_le_div_right hBR

theorem extra_J (X R B U : ℕ) :
    (A1 X R B U).dHi / ((A1 X R B U).mLo + 1) ≤ R / (X + 1) := le_rfl

theorem max_J_eq (X R B U : ℕ) (hBR : B ≤ R) :
    max ((A0 X R B).dHi / ((A0 X R B).mLo + 1)) ((A1 X R B U).dHi / ((A1 X R B U).mLo + 1)) =
      R / (X + 1) := max_eq_right (base_J X R B hBR)

theorem clean_base (C : Palette) (X R B b : ℕ) : Clean C (A0 X R B) b := by
  intro htag; cases htag

theorem clean_extra (C : Palette) (X R B U : ℕ) {j g r : ℕ}
    (hj : 0 < j) (hg : 0 < g) (hr : 0 < r) (h : ∀ p ∈ C.T, max j (max g r) < p) :
    Clean C (A1 X R B U) (j * (g * r)) :=
  clean_of_large_tags C _ hj hg hr (fun p hp ↦ by simpa only [max_lt_iff] using h p hp)

/-- Uniform cleanliness in the exact form used for a tagged `block_rawLambda` slot. -/
theorem clean_extra_Icc (C : Palette) (X R B U J : ℕ) {g r : ℕ}
    (hg : 0 < g) (hr : 0 < r) (h : ∀ p ∈ C.T, max J (max g r) < p) :
    ∀ j ∈ Icc 1 J, Clean C (A1 X R B U) (j * (g * r)) := by
  intro j hj
  obtain ⟨hpos, hJ⟩ := mem_Icc.mp hj
  exact clean_extra C X R B U hpos hg hr (fun p hp ↦
    (max_le_max_right (max g r) hJ).trans_lt (h p hp))

end
end Erdos970.ArmSupport23
