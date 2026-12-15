import Submission.Maynard.CantelliConsecutive

/-!
# Fixed-tuple consecutive-prime DHL

The uniform short-window theorem specializes to every fixed admissible
1,476-element tuple: its fixed width is eventually smaller than the positive
logarithmic window, and the growing wheel eventually contains all primes
dividing fixed shift differences.  Thus arbitrarily large translates
contain two tuple entries which are globally consecutive primes.

This is the qualitative fixed-tuple consequence of `DHL*(1476,2)`.  It
is not the stronger quantitative almost-prime/counting formulation of
Pintz's theorem, and it does not imply the full normalized-gap conjecture.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.StrongDHL

open Maynard.CantelliConsecutive Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.WeightedPintz GPY.SelbergBridge

/-- Every fixed injective admissible tuple has two consecutive-prime entries
at every sufficiently large dyadic scale. -/
theorem eventually_fixed_tuple_consecutive (a : Fin 1476 → ℕ)
    (hinj : Function.Injective a) (hadm : Admissible (Finset.univ.image a)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 1476,
      a i < a j ∧ (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime := by
  let H := tupleWidth a
  have hbound : ∀ i, a i ≤ H := tuple_le_width a
  have hsep := eventually_separates_fixed a hinj hbound
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth a : ℝ) ≤ cantelliWindow * Real.log (X : ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop ((H : ℝ) / cantelliWindow)] with X hX
    have h := (div_le_iff₀ cantelliWindow_pos).mp hX
    change (H : ℝ) ≤ cantelliWindow * Real.log (X : ℝ)
    simpa only [mul_comm] using h
  filter_upwards [eventually_uniform_short_separated, hsep, hwidth] with X hu hs hw
  exact hu a hs hinj hadm hw

/-- **Qualitative fixed-tuple DHL*(1476,2):** every fixed admissible set of
1,476 shifts has arbitrarily large translates containing two globally
consecutive primes at tuple positions. -/
theorem dhl_star_1476_2 (S : Finset ℕ) (hcard : S.card = 1476)
    (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime := by
  classical
  let e : Fin 1476 ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let a : Fin 1476 → ℕ := fun i => (e i).1
  have hinj : Function.Injective a := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have himage : Finset.univ.image a = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    · intro hx
      refine Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp [a]
  have hadm' : Admissible (Finset.univ.image a) := by rw [himage]; exact hadm
  intro N
  obtain ⟨X, ⟨⟨n, hn, i, j, hij, hp, hq, hvoid⟩, hX⟩⟩ :=
    ((eventually_fixed_tuple_consecutive a hinj hadm').and (eventually_ge_atTop N)).exists
  exact ⟨n, hX.trans (Finset.mem_Ioc.mp hn).1.le, a i, (e i).2, a j, (e j).2,
    hij, hp, hq, hvoid⟩

#print axioms eventually_fixed_tuple_consecutive
#print axioms dhl_star_1476_2

end Maynard.StrongDHL
