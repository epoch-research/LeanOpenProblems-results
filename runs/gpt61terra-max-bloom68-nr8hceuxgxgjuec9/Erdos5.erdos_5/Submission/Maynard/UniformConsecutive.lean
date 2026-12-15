import Submission.Maynard.MovingConsecutive

/-!
# Uniformity over all short wheel-separated tuples

A diagonal-choice argument upgrades the family-by-family moving-tuple result
to a statement uniform over every admissible injective tuple in the short
window at each sufficiently large scale, provided its differences are
separated by the explicit wheel.  This is not the unrestricted strong tuple
hypothesis: the wheel-separation condition remains visible in the theorem.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.UniformConsecutive

open Maynard.MovingConsecutive Maynard.PintzInterval Maynard.OutsideMainBound
open Maynard.WeightedSupply Maynard.WeightedPintz Maynard.GrowingWheel
open Maynard.BoundedGaps Maynard.SeparatedLocal Maynard.SmoothDilates
open Maynard.PrimeDifferenceLimits Maynard.SparsePintz GPY.SelbergBridge

/-- Uniformize an eventual conclusion from arbitrary moving families.  A
fallback family ensures the hypotheses hold even at scales with no bad
witness. -/
theorem eventually_forall_of_moving_families {α : Type*}
    (P Q : ℕ → α → Prop) (d : ℕ → α)
    (hd : ∀ᶠ X : ℕ in atTop, P X (d X))
    (hmoving : ∀ f : ℕ → α, (∀ᶠ X : ℕ in atTop, P X (f X)) →
      ∀ᶠ X : ℕ in atTop, Q X (f X)) :
    ∀ᶠ X : ℕ in atTop, ∀ a, P X a → Q X a := by
  classical
  let f : ℕ → α := fun X =>
    if h : ∃ a, P X a ∧ ¬ Q X a then Classical.choose h else d X
  have hf : ∀ᶠ X : ℕ in atTop, P X (f X) := by
    filter_upwards [hd] with X hX
    dsimp [f]
    split_ifs with hbad
    · exact (Classical.choose_spec hbad).1
    · exact hX
  have hq := hmoving f hf
  filter_upwards [hq] with X hqX a ha
  by_contra hnot
  have hbad : ∃ a, P X a ∧ ¬ Q X a := ⟨a, ha, hnot⟩
  have hchosen : ¬ Q X (f X) := by
    dsimp [f]
    rw [dif_pos hbad]
    exact (Classical.choose_spec hbad).2
  exact hchosen hqX

/-- The standard factorial tuple supplies a fallback satisfying the short
window and separation hypotheses at all sufficiently large scales. -/
theorem eventually_factorial_fallback (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      SeparatesDifferences (factorialTuple 10000) (wheel X) ∧
      Function.Injective (factorialTuple 10000) ∧
      Admissible (Finset.univ.image (factorialTuple 10000)) ∧
      (tupleWidth (factorialTuple 10000) : ℝ) ≤ η * Real.log (X : ℝ) := by
  let H := Nat.factorial 10000 * 9999
  have hbound : ∀ i : Fin 10000, factorialTuple 10000 i ≤ H := by
    intro i
    simpa only [H, show 10000 - 1 = 9999 by norm_num] using factorialTuple_le 10000 i
  have hw : tupleWidth (factorialTuple 10000) ≤ H := by
    exact Finset.sup_le (fun i hi => hbound i)
  have hsep := eventually_separates_fixed (factorialTuple 10000)
    (factorialTuple_injective 10000) hbound
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsep, hlog.eventually_ge_atTop ((H : ℝ) / η)] with X hs hl
  refine ⟨hs, factorialTuple_injective 10000, factorialTuple_admissible 10000, ?_⟩
  have hwR : (tupleWidth (factorialTuple 10000) : ℝ) ≤ H := by exact_mod_cast hw
  have hlogbound : (H : ℝ) ≤ η * Real.log (X : ℝ) := by
    have hh := (div_le_iff₀ hη).mp hl
    simpa only [mul_comm] using hh
  exact hwR.trans hlogbound

/-- Uniform short-interval consecutive-tuple theorem, under the explicit
wheel-separation condition and the strict weighted budget. -/
theorem eventually_uniform_short_separated (η : ℝ) (hη : 0 < η)
    (hmargin : outsideMainConstant 10000 * η < pairFraction) :
    ∀ᶠ X : ℕ in atTop, ∀ a : Fin 10000 → ℕ,
      SeparatesDifferences a (wheel X) → Function.Injective a →
      Admissible (Finset.univ.image a) →
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ) →
      ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 10000, a i < a j ∧
        (n + a i).Prime ∧ (n + a j).Prime ∧
        ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime := by
  let P : ℕ → (Fin 10000 → ℕ) → Prop := fun X a =>
    SeparatesDifferences a (wheel X) ∧ Function.Injective a ∧
      Admissible (Finset.univ.image a) ∧
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ)
  let Q : ℕ → (Fin 10000 → ℕ) → Prop := fun X a =>
    ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 10000, a i < a j ∧
      (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime
  have hd : ∀ᶠ X : ℕ in atTop, P X (factorialTuple 10000) :=
    eventually_factorial_fallback η hη
  have hmoving (f : ℕ → Fin 10000 → ℕ) (hf : ∀ᶠ X : ℕ in atTop, P X (f X)) :
      ∀ᶠ X : ℕ in atTop, Q X (f X) := by
    have hs := hf.mono (fun X hX => hX.1)
    have hi := hf.mono (fun X hX => hX.2.1)
    have ha := hf.mono (fun X hX => hX.2.2.1)
    have hw := hf.mono (fun X hX => hX.2.2.2)
    have h := eventually_consecutive_of_short_separated η hη hmargin f hs hi ha hw
    filter_upwards [h] with X hX
    obtain ⟨n, hn, hres, i, j, hij, hp, hq, hvoid⟩ := hX
    exact ⟨n, hn, i, j, hij, hp, hq, hvoid⟩
  have huniform := eventually_forall_of_moving_families P Q
    (fun _ => factorialTuple 10000) hd hmoving
  filter_upwards [huniform] with X hX a hs hi ha hw
  exact hX a ⟨hs, hi, ha, hw⟩

/-- The same uniform theorem with the explicitly constructed positive
Pintz window. -/
theorem eventually_uniform_pintz_window :
    ∀ᶠ X : ℕ in atTop, ∀ a : Fin 10000 → ℕ,
      SeparatesDifferences a (wheel X) → Function.Injective a →
      Admissible (Finset.univ.image a) →
      (tupleWidth a : ℝ) ≤ pintzWindow * Real.log (X : ℝ) →
      ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin 10000, a i < a j ∧
        (n + a i).Prime ∧ (n + a j).Prime ∧
        ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime :=
  eventually_uniform_short_separated pintzWindow pintzWindow_pos pintzWindow_budget


/-- Every fixed factorial-grid tuple in the Pintz window has globally
consecutive prime entries on every sufficiently large tower scale. -/
theorem eventually_sparse_grid_consecutive (b : ℕ) (a : Fin 10000 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 10000 ∣ a i)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ pintzWindow) :
    ∀ᶠ t : ℕ in atTop, ∃ i j : Fin 10000, i < j ∧ ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a i * twoDilate b (tower t) < a j * twoDilate b (tower t) ∧
      (n + a i * twoDilate b (tower t)).Prime ∧
      (n + a j * twoDilate b (tower t)).Prime ∧
      ∀ r : ℕ, n + a i * twoDilate b (tower t) < r →
        r < n + a j * twoDilate b (tower t) → ¬ r.Prime := by
  let h := dilatedTuple b a
  have hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X) :=
    eventually_separates_dilates a hmono.injective (twoDilate b)
      (eventually_twoDilate_support b)
  have hu := tendsto_tower.eventually eventually_uniform_pintz_window
  have hs := tendsto_tower.eventually hsep
  filter_upwards [hu, hs, eventually_ge_atTop b,
    tendsto_tower.eventually_ge_atTop 2] with t huX hsX ht hX
  have hinj : Function.Injective (h (tower t)) := by
    intro i j hij
    apply hmono.injective
    exact Nat.mul_right_cancel (twoDilate_pos b (tower t)) hij
  have hadm : Admissible (Finset.univ.image (h (tower t))) :=
    dilates_admissible a hmono.injective hmul (twoDilate_pos b (tower t))
  have hw := tower_dilated_width_le b t a pintzWindow ht hX hgrid
  obtain ⟨n, hn, i, j, hij, hp, hq, hvoid⟩ := huX (h (tower t)) hsX hinj hadm hw
  have hindices : i < j := by
    have hcoeff : a i < a j := (Nat.mul_lt_mul_right (twoDilate_pos b (tower t))).mp hij
    exact (hmono.lt_iff_lt).1 hcoeff
  exact ⟨i, j, hindices, n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
    hij, hp, hq, hvoid⟩

/-- The sparse consecutive property used in the original reduction is now
unconditional for the constructed window. -/
theorem sparse_grid_consecutive_pintz : SparseGridConsecutive pintzWindow := by
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hgrid
  exact (eventually_sparse_grid_consecutive b a hmono hmul hgrid).frequently

#print axioms eventually_sparse_grid_consecutive
#print axioms sparse_grid_consecutive_pintz

#print axioms eventually_forall_of_moving_families
#print axioms eventually_factorial_fallback
#print axioms eventually_uniform_short_separated
#print axioms eventually_uniform_pintz_window

end Maynard.UniformConsecutive
