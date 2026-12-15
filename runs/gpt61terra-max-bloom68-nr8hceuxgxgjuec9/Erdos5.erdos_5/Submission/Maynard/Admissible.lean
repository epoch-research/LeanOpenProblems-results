import Submission.GPY.SelbergBridge

/-!
# Admissible moving tuples

Rounding to a fixed factorial wheel gives an admissible tuple while preserving
any prescribed collection of distinct nonnegative real positions on the
logarithmic scale.  The wheel depends on the tuple size, not on the analytic
scale; no prime-tuple theorem is used.
-/

open Filter Finset Real Set
open scoped Topology

namespace Maynard.Admissible

open GPY.SingularSubsets GPY.SelbergBridge

/-- A set of `k` multiples of `k!` avoids 1 modulo all primes at most `k`;
for larger primes its cardinality alone prevents it from covering all residues. -/
theorem factorial_multiples_admissible (k : ℕ) (S : Finset ℕ)
    (hcard : S.card = k) (hmul : ∀ h ∈ S, k.factorial ∣ h) :
    GPY.SelbergBridge.Admissible S := by
  classical
  intro p hp
  by_cases hpk : p ≤ k
  · have hpdiv : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
    have hres : setResidues p S ⊆ {0} := by
      intro a ha
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ha
      have hph : p ∣ h := hpdiv.trans (hmul h hh)
      simpa using Nat.mod_eq_zero_of_dvd hph
    have hc : (setResidues p S).card ≤ 1 := by
      have h := Finset.card_le_card hres
      simpa using h
    exact lt_of_le_of_lt hc (by have := hp.two_le; omega)
  · have hc : (setResidues p S).card ≤ k := by
      have h : (S.image (fun h => h % p)).card ≤ S.card := Finset.card_image_le
      simpa [setResidues, hcard] using h
    exact lt_of_le_of_lt hc (by omega)

/-- Round a target position down to a multiple of the fixed factorial wheel. -/
noncomputable def roundedShift (k : ℕ) (x : ℝ) (X : ℕ) : ℕ :=
  k.factorial * ⌊(x / (k.factorial : ℝ)) * Real.log (X : ℝ)⌋₊

theorem factorial_dvd_roundedShift (k : ℕ) (x : ℝ) (X : ℕ) :
    k.factorial ∣ roundedShift k x X := dvd_mul_right _ _

/-- The rounding never moves a nonnegative position to the right. -/
theorem roundedShift_le (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (X : ℕ) :
    (roundedShift k x X : ℝ) ≤ x * Real.log (X : ℝ) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hv : 0 ≤ (x / (k.factorial : ℝ)) * Real.log (X : ℝ) := by
    exact mul_nonneg (div_nonneg hx hf.le) (Real.log_natCast_nonneg X)
  have h := Nat.floor_le hv
  have hm := mul_le_mul_of_nonneg_left h hf.le
  simp only [roundedShift, Nat.cast_mul]
  calc
    _ ≤ (k.factorial : ℝ) * ((x / (k.factorial : ℝ)) * Real.log (X : ℝ)) := hm
    _ = x * Real.log (X : ℝ) := by field_simp

/-- Factorial-wheel rounding is asymptotically exact after division by log X. -/
theorem tendsto_roundedShift_ratio (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun X : ℕ => (roundedShift k x X : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 x) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_mul_div_atTop (div_nonneg hx hf.le)).comp hlog
  have hm := h.const_mul (k.factorial : ℝ)
  have he : (k.factorial : ℝ) * (x / (k.factorial : ℝ)) = x := by field_simp
  rw [he] at hm
  apply hm.congr'
  filter_upwards [] with X
  dsimp [roundedShift]
  push_cast
  ring

/-- Distinct ordered real positions remain strictly ordered after rounding,
eventually uniformly over all finitely many pairs. -/
theorem eventually_roundedShift_strictMono {k : ℕ} (β : Fin k → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ : StrictMono β) :
    ∀ᶠ X : ℕ in atTop, StrictMono (fun i : Fin k => roundedShift k (β i) X) := by
  have hpairs : ∀ᶠ X : ℕ in atTop,
      ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
        i < j → roundedShift k (β i) X < roundedShift k (β j) X := by
    apply (Filter.eventually_all_finset _).2
    intro i hi
    apply (Filter.eventually_all_finset _).2
    intro j hj
    by_cases hij : i < j
    · have h := (tendsto_roundedShift_ratio k (β i) (hβ0 i)).eventually_lt
          (tendsto_roundedShift_ratio k (β j) (hβ0 j)) (hβ hij)
      filter_upwards [h, eventually_ge_atTop 2] with X hX h2 _
      have hlog : 0 < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hc : (roundedShift k (β i) X : ℝ) < roundedShift k (β j) X :=
        (div_lt_div_iff_of_pos_right hlog).1 hX
      exact_mod_cast hc
    · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)
  filter_upwards [hpairs] with X hX i j hij
  exact hX i (Finset.mem_univ _) j (Finset.mem_univ _) hij

/-- The rounded `k`-tuple is eventually admissible, with exactly `k`
distinct shifts, and lies in the prescribed logarithmic window. -/
theorem eventually_rounded_tuple {k : ℕ} (β : Fin k → ℝ) {a : ℝ}
    (hβ0 : ∀ i, 0 ≤ β i) (hβa : ∀ i, β i ≤ a) (hβ : StrictMono β) :
    ∀ᶠ X : ℕ in atTop,
      let H := Finset.univ.image (fun i : Fin k => roundedShift k (β i) X)
      H.card = k ∧ GPY.SelbergBridge.Admissible H ∧
        ∀ h ∈ H, (h : ℝ) ≤ a * Real.log (X : ℝ) := by
  classical
  filter_upwards [eventually_roundedShift_strictMono β hβ0 hβ] with X hmono
  let H := Finset.univ.image (fun i : Fin k => roundedShift k (β i) X)
  have hc : H.card = k := by
    simp only [H, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
      Fintype.card_fin]
  have ha : GPY.SelbergBridge.Admissible H := by
    apply factorial_multiples_admissible k H hc
    intro h hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact factorial_dvd_roundedShift k (β i) X
  refine ⟨hc, ha, ?_⟩
  intro h hh
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
  exact (roundedShift_le k (β i) (hβ0 i) X).trans
    (mul_le_mul_of_nonneg_right (hβa i) (Real.log_natCast_nonneg X))

#print axioms factorial_multiples_admissible
#print axioms roundedShift_le
#print axioms tendsto_roundedShift_ratio
#print axioms eventually_roundedShift_strictMono
#print axioms eventually_rounded_tuple

end Maynard.Admissible
